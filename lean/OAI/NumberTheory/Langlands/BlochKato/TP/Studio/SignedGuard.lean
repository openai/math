module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Deck
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Basin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.TestAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Signed.SignedSeal
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tone

/-!
# Monicity via null-padded increments; guards via glint
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

section
variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace Packets

variable (P : Packets K) {p q : Seam K} {x y z : ℕ}

@[expose] public def SplitsPads : Prop :=
  ∀ p q : Seam K, HasCompactSupport p → HasCompactSupport q →
    ∃ u ∈ P.null, ∃ v ∈ P.null, p ≤ u ∧ q ≤ v ∧
      ((∀ z, p z = 0 ∨ q z = 0) → ∀ z, min (u z) (v z) ≤ 0)

def Padded (a b : Paint K) : Prop :=
  ∃ u v, a ≤ u ∧ b ≤ v ∧ P.Null u ∧ P.Null v ∧
    u.1 ⊓ v.1 ≤ 0 ∧ ∀ r z, min (u.2 r z) (v.2 r z) ≤ 0

variable {P}

lemma pad_same (h : P.SplitsPads) (ne : x ≠ y)
    (kp : HasCompactSupport p) (kq : HasCompactSupport q)
    (d : ∀ z, p z = 0 ∨ q z = 0) :
    P.Padded (seam x y p) (seam x y q) := by
  obtain ⟨u,nu,v,nv,pu,qv,k⟩ := h p q kp kq
  refine ⟨_, _, seam_mono _ _ pu, seam_mono _ _ qv,
    null_seam nu _ _, null_seam nv _ _, by simp, fun r t => ?_⟩
  rcases ne.lt_or_gt with xy|yx
  · rw [seam_of_lt xy, seam_of_lt xy]
    by_cases e : r = ⟨_,_,xy⟩
    · simpa [e] using k d t
    · simp [e]
  · rw [seam_of_gt yx, seam_of_gt yx]
    by_cases e : r = ⟨_,_,yx⟩
    · simp [e, Seam.turn_eq_flip, Seam.flip_apply]
      exact (min_le_iff.mp (k d (t⁻¹))).imp
        (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le)
        (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le)
    · simp [e]

lemma seam_loc (p : Seam K) (ne : x ≠ y) (r : Pair)
    (n : (seam x y p : Paint K).2 r ≠ 0) :
    (r.i = x ∧ r.j = y) ∨ (r.i = y ∧ r.j = x) := by
  rcases ne.lt_or_gt with xy|yx
  · by_cases e : r = ⟨_,_,xy⟩
    · left; subst e; exact ⟨rfl,rfl⟩
    · simp [seam_of_lt xy,e] at n
  · by_cases e : r = ⟨_,_,yx⟩
    · right; subst e; exact ⟨rfl,rfl⟩
    · simp [seam_of_gt yx,e] at n

lemma pad_secure (h : P.SplitsPads) {a b} (s : Secure a b) : P.Padded a b := by
  cases s with
  | @marks i j _ _ ne =>
    refine ⟨_, _, le_rfl, le_rfl, P.null_mark _ _, P.null_mark _ _, (fun k => ?_), by simp⟩
    by_cases e : i = k
    · subst k; simp [ne]
    · simp [e]
  | seam_mark _ _ _ kp =>
    obtain ⟨_,nu,_,_,pu,_⟩ := h _ _ kp kp
    exact ⟨_, _, seam_mono _ _ pu, le_rfl, null_seam nu _ _, P.null_mark _ _, by simp, by simp⟩
  | mark_seam _ _ _ kp =>
    obtain ⟨_,nu,_,_,pu,_⟩ := h _ _ kp kp
    exact ⟨_, _, le_rfl, seam_mono _ _ pu, P.null_mark _ _, null_seam nu _ _, by simp, by simp⟩
  | apart ne _ _ kp kq d =>
    refine pad_same h ne kp kq fun t => ?_
    by_contra! n
    have := d n.1 n.2
    rw [sub_self, abs_zero] at this
    exact not_le_of_gt zero_lt_one this
  | @fork x y z p q xy xz yz _ _ kp kq =>
    obtain ⟨u,nu,v,nv,pu,qv,_⟩ := h _ _ kp kq
    refine ⟨_, _, seam_mono _ _ pu, seam_mono _ _ qv,
      null_seam nu _ _, null_seam nv _ _, by simp, fun r t => ?_⟩
    by_cases ep : (seam x y u : Paint K).2 r = 0
    · simp [ep]
    by_cases eq : (seam x z v : Paint K).2 r = 0
    · simp [eq]
    have := seam_loc u xy r ep
    have := seam_loc v xz r eq
    omega

end Packets

namespace Signed

variable {P : Packets K} {E : Point} {c : Catalog (Profile K) (Pole K)}
variable {S : Signed P E}

lemma OK.monic (h : S.OK c) (hb : 0 ≤ S.t.w)
    {a b} (ha : 0 ≤ a) (hc : 0 ≤ b) (pad : P.Padded a b) :
    (P.paint S.t.w S.W).Monic {b} a := by
  obtain ⟨u,v,au,bv,nu,nv,l,d⟩ := pad
  refine ((P.dye_paint _ _).monic (h.source hb).toSeed hc ha).mpr (.symm ?_)
  intro e
  refine Bar.le_sat fun _ f nf => le_trans ?_ (h.meet_add nf.1 nu nv l d)
  refine inf_le_inf ?_ ?_
  · rw [← h.sat hb (show P.Null (_ + u) from Packets.Null.add nf.1 nu)]
    exact Bar.sat_mono (add_le_add f au)
  · rw [← h.sat hb (show P.Null (_ + v) from Packets.Null.add nf.1 nv)]
    exact Bar.sat_mono (add_le_add f bv)

end Signed
end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace Signed

variable {P : Packets K} {E : Point} {R : Rates K} {S : Signed P E}

/-- All horizontal guards available even before boosting,
via the rectangular/single-seam/binomial calculations. -/
public lemma OK.guards (h : S.OK R.catalog.pulse) (hb : 0 ≤ S.t.w)
    (test : TestAPI K) (pad : P.SplitsPads)
    {n} (g : P.Glint S.t.w S.W n) :
    let F := P.paint S.t.w S.W
    F.Elite ∧ F.BasicWeft ∧
    ∀ {i j} {p : Seam K} {x y}, i ≠ j → 0 ≤ p → p.Grip x y →
      F.Guard {mark i x, mark j y} (seam i j p) := by
  intro F
  have m {a b} (s : Secure a b) : F.Monic {b} a :=
    h.monic hb s.left s.right (Packets.pad_secure pad s)
  have elite : F.Elite := by
    constructor
    · intro a b _ ha hc monic eligible
      obtain ⟨hn, hs⟩ := h.seal test hb eligible
      exact g.guard ha ((Fabric.monic_meet ha hc).mpr
        ((Fabric.monic_meet hc ha).mp monic).symm) hn hs
    · intro _ _ _ _ ne hp hq kp kq d
      exact h.monic hb (seam_nonneg hp) (seam_nonneg hq) (Packets.pad_same pad ne kp kq d)
  refine ⟨elite, ⟨m, fun s => elite.guard s.left s.right (m s)⟩, ?_⟩
  intro _ _ _ _ _ ne hp grip
  exact g.guard (mark_nonneg.mpr grip.left)
    (m (.marks (Ne.symm ne) grip.right grip.left)) (seam_nonneg hp)
    (h.seal_grip hb ne hp grip)

end Signed
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
