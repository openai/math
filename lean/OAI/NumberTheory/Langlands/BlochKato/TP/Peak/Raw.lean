module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.FeedWire

/-!
# Cost of feeding with catalyst

Infimum, allowing arbitrary nonzero rational tensor catalysts.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor

variable {X I J R A : Type} [Ring A] [Algebra ℚ A]

private def bid (x y : X) (p : Price X ℚ) (F : Table X I) (f : I → A) : Set EReal :=
  {d | ∃ (J : Type) (_ : Finite J) (G : Table X J) (t : J → ℚ) (r : ℝ),
    G.quote p t = r ∧ Fed x y p (F.prod G) (times f t) (d + r)}

public def raw (x y : X) (p : Price X ℚ) (F : Table X I) (f : I → A) : EReal :=
  sInf (bid x y p F f)

variable {x y : X} {p : Price X ℚ} {F : Table X I} {G : Table X J}
    {f : I → A} {g : J → A} {δ : ℝ}

private theorem to_raw {d} (h : d ∈ bid x y p F f) : raw x y p F f ≤ d :=
  sInf_le h

private theorem estimate_raw {b : EReal}
    (h : ∀ d ∈ bid x y p F f, b ≤ d + δ) :
    b ≤ raw x y p F f + δ := by
  have e (d) : b ≤ d + δ ↔ b - δ ≤ d :=
    (EReal.sub_le_iff_le_add (.inl (by simp)) (.inl (by simp))).symm
  exact (e _).mpr (le_sInf fun d hd => (e d).mp (h d hd))

private def spectator (w : Wire x y F f G g δ R) {L : Type}
    (H : Table X L) (t : L → ℚ) :
    Wire x y (F.prod H) (times f t) (G.prod H) (times g t) δ R where
  site := w.site
  menu j := w.menu j.1
  pick j r := (w.pick j.1 r,j.2)
  coeff := w.coeff
  left := w.left
  right := w.right
  local_menu _ _ h := w.local_menu _ _ h.1
  local_pick _ _ _ _ a b z h c := ⟨w.local_pick _ _ _ _ a b z h.1 c,h.2⟩
  left_one := w.left_one
  right_one := w.right_one
  fee j r h := (add_le_add (w.fee j.1 r h) le_rfl).trans_eq (add_right_comm ..)
  signal j := by
    simp only [times,w.signal,Finset.smul_sum]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    rw [mul_smul_comm,smul_mul_assoc,smul_comm]

namespace Raw

open Analysis.Langlands

variable [ScoreAPI] (hp : p.Law .trivial)
include hp

public theorem wire [Finite J] [Finite R] (w : Wire x y F f G g δ R) :
    raw x y p G g ≤ raw x y p F f + δ := by
  apply estimate_raw
  rintro d ⟨L,_,H,t,r,e,h⟩
  exact to_raw ⟨L, inferInstance,H,t,r,e, add_right_comm d (δ:EReal) r ▸
    h.wire hp (spectator w H t)⟩

public theorem copy [Finite J] (e : J → I)
    (h : ∀ z j k, G.fmt.eqAt z j k → F.fmt.eqAt z (e j) (e k))
    (hs : ∀ j, G.s j ≤ F.s (e j)) (hg : ∀ j, g j = f (e j)) :
    raw x y p G g ≤ raw x y p F f := by
  simpa using wire hp (.deterministic x y e h hs hg)

variable [Finite I] [Finite J]

omit [Finite I] in
private theorem fed_copy {d} (old : Fed x y p F f d) (e : J → I)
    (h : ∀ z j k, G.fmt.eqAt z j k → F.fmt.eqAt z (e j) (e k))
    (hs : ∀ j, G.s j ≤ F.s (e j)) (hg : ∀ j, g j = f (e j)) :
    Fed x y p G g d := by
  simpa using old.wire hp (.deterministic x y e h hs hg)

public theorem scalar_eq {D : Club} (hD : D.Stable)
    (ha : Activates D p x y) (ok : D.ok A) (F : Table X I) (t : I → ℚ) :
    raw x y p F (scalar A t) = wExtend (F.quote p t) := by
  apply le_antisymm
  · let G := Table.single x (fun _ : Unit => 0)
    have : G.quote p 1 ≠ ⊥ :=
      mt hp.score.bot_iff.mp (by simp)
    obtain ⟨r,e⟩ := WithBot.ne_bot_iff_exists.mp this
    refine to_raw ⟨_, inferInstance,G,1,r,e.symm,?_⟩
    simpa only [← e,wExtend_coe] using
      (Fed.of_scalar (A := A) (F := F) (x := x) (y := y) t).tensor hp G 1
  apply le_sInf
  rintro d ⟨L,_,H,u,r,e,h⟩
  rw [show times (scalar A t) u = scalar A (fun z => t z.1 * u z.2) by
    funext z; exact (mul_smul ..).symm.trans (by rw [mul_comm]) ] at h
  have low := h.scalar_le hp hD ha ok _
  rw [show (F.prod H).quote p _ = F.quote p t + H.quote p u
      from hp.score.prod t u F.valid H.valid, e, wExtend_add,wExtend_coe] at low
  exact ((EReal.le_sub_iff_add_le (.inl (by simp)) (.inl (by simp))).mpr low).trans_eq
    EReal.add_sub_cancel_right

public theorem product (F : Table X I) (f : I → A) (G : Table X J) (t : J → ℚ)
    (s : ℝ) (hs : G.quote p t = s) :
    raw x y p (F.prod G) (times f t) = raw x y p F f + s := by
  apply le_antisymm
  · apply estimate_raw
    rintro d ⟨L,_,H,u,r,e,h⟩
    refine to_raw ⟨L, inferInstance,H,u,r,e,?_⟩
    rw [add_right_comm, ← wExtend_coe s, ← hs]
    refine fed_copy hp (h.tensor hp G t) (fun z => ((z.1.1,z.2),z.1.2)) ?_ ?_ ?_
    · rintro _ _ _ ⟨⟨a,b⟩,c⟩; exact ⟨⟨a,c⟩,b⟩
    · intro z; exact (add_right_comm ..).le
    · intro z; exact smul_comm ..
  apply le_sInf
  rintro d ⟨L,_,H,u,r,e,h⟩
  refine (EReal.le_sub_iff_add_le (.inl (by simp)) (.inl (by simp))).mp (to_raw
    ⟨_,inferInstance, G.prod H, fun z => t z.1 * u z.2, s+r, ?_, ?_⟩)
  · rw [WithBot.coe_add, ← hs, ← e]; exact hp.score.prod _ _ G.valid H.valid
  · rw [EReal.coe_add, ← add_assoc, EReal.sub_add_cancel]
    refine fed_copy hp h (fun z => ((z.1,z.2.1),z.2.2)) ?_ ?_ ?_
    · rintro _ _ _ ⟨a,b,c⟩; exact ⟨⟨a,b⟩,c⟩
    · intro z; exact (add_assoc ..).ge
    · intro z
      dsimp only [times]
      rw [mul_comm,mul_smul]

end Raw
end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
