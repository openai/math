module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Track
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Fare

/-!
# Sector CRT at one finite level
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open Studio Filter Finset Function
open scoped NNReal ENNReal Classical

section
variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {B k : Submodule E.R X} {C : Type} [Fintype C] (p : C → Submodule E.R X)

private theorem gap_crt (pk : ∀ c, k ≤ p c)
    (kb : k ≤ B) (hk : Shut k)
    (free : ∀ c, B ≤ p c ⊔ (B ⊓ ⨅ e, ⨅ (_ : e ≠ c), p e))
    (fin : gap B k ≠ ⊤) (price : gap B k ≤ ∑ c, gap B (p c)) :
    B ⊓ (⨅ c, p c) ≤ k := by
  let q (s : Finset C) := B ⊓ ⨅ c ∈ s, p c
  have step (s : Finset C) : ∑ c ∈ s, gap B (p c) ≤ gap B (q s) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert c s h ih =>
      have cover : B ≤ p c ⊔ q s :=
        (free c).trans (sup_le_sup le_rfl (inf_le_inf le_rfl
          (le_iInf₂ fun e he => iInf₂_le e (show e ≠ c from by rintro rfl; exact h he))))
      have e : q (insert c s) = q s ⊓ p c := by
        simp only [q,Finset.iInf_insert]
        exact (inf_left_comm ..).trans (inf_comm ..)
      rw [sum_insert h,e, ← gap_add inf_le_left (show q s ≤ B from inf_le_left),gap_inf (q s) (p c),
        add_comm (gap B (p c))]
      refine add_le_add ih ((gap_mono (cover.trans (sup_comm ..).le) le_rfl).trans
        (gap_sup ..).le)
  have z : gap B k + gap (q univ) k ≤ gap B k :=
    (add_le_add (price.trans (step univ)) le_rfl).trans
      (gap_add (le_inf kb (le_iInf₂ (fun c _ => pk c))) inf_le_left).le
  have g : gap (q univ) k = 0 :=
    le_bot_iff.mp ((ENNReal.add_le_add_iff_left fin).mp (by simpa using z))
  simpa [q] using gap_zero hk g

end

namespace Oven

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] (F : Oven K)
  {A B : Finset ℕ} {i j : ℕ} {c d e : ℕ → Paint K} {a b : ℝ}

structure Score (C : Type) [Fintype C] where
  oil : F.Oil
  play : C → Track K
  tight (c : C) : (play c).Tight
  share : C → ℝ
  nn (c : C) : 0 ≤ share c
  total : ∑ c, share c = 1
  cost (c : C) : (play c).Cost (share c)
  skew {c d : C} : c ≠ d → F.Skew (play c) (play d)
  buys (c : C) (s : ℝ≥0) : 0 < s →
    ∀ᶠ n in atTop, F.Pays (s • play c n) (F.b F.z) s

/-- Marked box. -/
structure Flag (A : Finset ℕ) (d : ℕ → Paint K) (i : ℕ) : Prop
    extends F.Good A d where
  perm : F.z ∈ A
  here : i ∈ A
  ne : i ≠ F.z

abbrev muff (A d i) (w : Track K) := F.box A (d - w.cut i F.z)
abbrev damp (A d i) (w : Track K) (s : ℝ≥0) := F.muff A d i (s • w)
def hole (A d i w) := ⨅ s, F.damp A d i w s

variable {w v : Track K}

section
omit [Stabilizers K]

theorem muff_box : F.muff A d i w ≤ F.box A d :=
  F.box_less (Eventually.of_forall (w.cut_nonneg _ _))

theorem muff_mono (p : A ⊆ B) (h : F.Below d e) :
    F.muff A d i w ≤ F.muff B e i w :=
  F.box_mono p (h.mono fun _ g => sub_le_sub g le_rfl)

theorem muff_anti (h : ∀ᶠ n in atTop, w n ≤ v n) :
    F.muff A d i v ≤ F.muff A d i w :=
  F.box_mono le_rfl ((h.filter_mono F.late).mono fun _ g =>
    sub_le_sub le_rfl (Rail.cut_mono _ _ g))

theorem damp_anti (A d i w) : Antitone (F.damp A d i w) :=
  fun _ _ h => F.muff_anti (Eventually.of_forall fun n z =>
    mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr h) ((w n).nn z))

theorem hole_mono (p : A ⊆ B) (h : F.Below d e) :
    F.hole A d i w ≤ F.hole B e i w := iInf_mono fun _ => F.muff_mono p h

theorem hole_le (s) : F.hole A d i w ≤ F.damp A d i w s := iInf_le _ _

theorem hole_box : F.hole A d i w ≤ F.box A d := (F.hole_le 1).trans F.muff_box

variable {F}

end

variable {F}

theorem Skew.smaller (h : F.Skew w v) (s : ℝ≥0) : F.Skew (s • w) v :=
  h.mono fun _ k x e p q z u => k x e p q z (pos_of_mul_pos_right u s.coe_nonneg)

namespace Flag

variable (o : F.Oil) (m : F.Flag A d i)
include o m

theorem less (h : w.Tight) : F.Flag A (d - w.cut i F.z) i :=
  ⟨m.toGood.less_track o h m.here m.perm m.ne m.ne,m.perm,m.here,m.ne⟩

theorem solid_muff (h : w.Tight) : Solid (F.muff A d i w) :=
  (m.less o h).toGood.solid

theorem solid_hole (h : w.Tight) : Solid (F.hole A d i w) :=
  solid_iInf fun _ => m.solid_muff o (h.smul _)

theorem compact_hole {p : Submodule F.target.R F.Y} (hp : Shut p) (hw : w.Tight)
    (h : ∀ s, F.box A d ≤ p ⊔ F.damp A d i w s) :
    F.box A d ≤ p ⊔ F.hole A d i w := by
  rw [hole, sup_iInf_of_solid hp _
    (fun s => (m.solid_muff o (hw.smul s)).shut)
    ⟨0,m.solid_muff o (hw.smul _)⟩ (F.damp_anti ..).directed_ge]
  exact le_iInf h

theorem displace (hw : w.Tight) (hv : v.Tight) (h : F.Skew w v) :
    F.box A d ≤ F.hole A d i w ⊔ F.muff A d i v := by
  rw [sup_comm]
  refine m.compact_hole o (m.solid_muff o hv).shut hw (fun s => ?_)
  rw [sup_comm]
  exact m.toGood.skew o m.here m.perm m.ne (h.smaller s)

theorem scatter {C : Type} (u : C → Track K)
    (hw : w.Tight) (t : ∀ c, (u c).Tight)
    (s : Finset C) (apart : ∀ c ∈ s, F.Skew w (u c)) :
    F.box A d ≤ F.hole A d i w ⊔ (F.box A d ⊓ (⨅ c ∈ s, F.hole A d i (u c))) := by
  induction s using Finset.induction_on generalizing d with
  | empty => simp
  | @insert c s _ ih =>
    let q := F.box A d ⊓ (⨅ c ∈ s, F.hole A d i (u c))
    let r (a) := F.damp A d i (u c) a ⊓ q
    have qc : Shut q := m.toGood.solid.shut.inf (shut_iInf fun _ => shut_iInf
      fun _ => (m.solid_hole o (t _)).shut)
    have rc (a) : Solid (r a) := (m.solid_muff o ((t c).smul a)).inf qc
    have ra : Antitone r := fun _ _ e => inf_le_inf (F.damp_anti _ _ _ _ e) le_rfl
    rw [Finset.iInf_insert,inf_left_comm]
    suffices F.box A d ≤ F.hole A d i w ⊔ ⨅ a, r a from
      this.trans (sup_le_sup le_rfl (le_inf (iInf_mono fun a => inf_le_left)
        ((iInf_le r 0).trans inf_le_right)))
    rw [sup_iInf_of_solid (m.solid_hole o hw).shut r (fun _ => (rc _).shut)
      ⟨0,rc _⟩ ra.directed_ge]
    refine le_iInf fun a => ?_
    let u' := a • u c
    have tight : u'.Tight := (t c).smul _
    have sep : F.Skew w u' :=
      (apart c (mem_insert_self ..)).mono fun _ k x e _ _ z p l =>
        k x e _ _ z p (pos_of_mul_pos_right l a.coe_nonneg)
    refine (m.displace o hw tight sep).trans (sup_le le_sup_left ?_)
    have down : F.Below (d-u'.cut i F.z) d :=
      Eventually.of_forall fun _ => sub_le_self _ (u'.cut_nonneg ..)
    exact (ih (m.less o tight) (fun _ h => apart _ (mem_insert_of_mem h))).trans
      (sup_le_sup (F.hole_mono le_rfl down)
        (le_inf inf_le_left (inf_le_inf F.muff_box
          (iInf_mono fun _ => iInf_mono fun _ => F.hole_mono le_rfl down))))

end Flag

namespace Score

variable {C : Type} [Fintype C] (S : F.Score C) (o : F.Oil) (m : F.Flag A d i)

private theorem fee (r a : ℝ) (ha : 0 ≤ a) :
    ENNReal.ofReal (r * a) ≤ ∑ c, ENNReal.ofReal (r * (a * S.share c)) := by
  rcases le_total 0 r with hr | hr
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hr
      (mul_nonneg ha (S.nn _))), ← Finset.mul_sum, ← Finset.mul_sum,S.total,mul_one]
  rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hr ha)]
  exact zero_le

def rest (A d i c) :=
  F.box A d ⊓ ⨅ e, ⨅ (_ : e ≠ c), F.hole A d i (S.play e)

include m o in
theorem wide (c) : F.box A d ≤ F.hole A d i (S.play c) ⊔ S.rest A d i c := by
  simpa [rest] using m.scatter o S.play (S.tight c) S.tight (univ.erase c)
    (fun _ h => S.skew (Ne.symm (mem_erase.mp h).1))

include m in
theorem mute (s : ℝ≥0) (hs : 0 < s) (c) :
    F.box A (d - F.nail i s) ≤ F.damp A d i (S.play c) s :=
  m.toGood.buys m.here m.perm m.ne (S.buys c s hs)

include m o
theorem detect (s : ℝ≥0) (hs : 0 < s) :
    F.box A d ⊓ (⨅ c, F.damp A d i (S.play c) s) ≤ F.box A (d - F.nail i s) := by
  have hp := F.nail_pass m.here (m.sub m.here) m.ne s
  apply m.toGood.approx ((m.toGood.less hp).solid.shut)
  intro a
  obtain ⟨D,hi,e⟩ : ∃ D, i ∉ D ∧ insert i D = A :=
    ⟨_,notMem_erase _ _,insert_erase m.here⟩
  subst A
  have hz := Finset.mem_of_mem_insert_of_ne m.perm (Ne.symm m.ne)
  let A := insert i D
  let k := F.claw D i d (F.nail i s) a
  let w c := s • S.play c
  let p c := F.claw D i d ((w c).cut i F.z) a
  have kw := F.twig_token (F.nail_twig hi m.ne s.coe_nonneg) a
  have kb := kw.bill m.toGood (F.nail_price i s)
  have pb c : gap (F.box A d) (p c) =
      ENNReal.ofReal (F.rate A D d a * (s * S.share c)) :=
    (F.twig_token (((S.tight c).smul s).twig o hi hz m.ne) a).bill m.toGood
      (((S.cost c).smul s).price F m.ne)
  suffices F.box A d ⊓ (⨅ c, p c) ≤ k by
    exact (inf_le_inf le_rfl (iInf_mono fun c => le_sup_left)).trans
      (this.trans (sup_le_sup le_rfl (F.nib_more (Finset.subset_insert ..))))
  refine gap_crt p (fun c => sup_le_sup (S.mute m s hs c) le_rfl)
    (kw.top m.toGood) (kw.solid m.toGood).shut ?_ ?_ ?_
  · have sub c : F.hole A d i (S.play c) ≤ p c :=
      (F.hole_le s).trans le_sup_left
    exact fun c => (S.wide o m c).trans (sup_le_sup (sub c)
      (inf_le_inf le_rfl (iInf_mono fun _ => iInf_mono fun _ => sub _)))
  · rw [kb]; exact ENNReal.ofReal_ne_top
  · rw [kb, Finset.sum_congr rfl (fun c _ => pb c)]
    exact S.fee _ _ s.coe_nonneg

theorem silent {x : F.Y} (hx : x ∈ F.box A d)
    (h : ∀ c, x ∈ F.hole A d i (S.play c)) : x = 0 := by
  have g : x ∈ ⨅ a, F.nib A d A a := by
    refine (Submodule.mem_iInf _).mpr fun a => F.nib_one m.here ?_
    let s : ℝ≥0 := ⟨F.depth a i + 1, add_nonneg (F.depth_nonneg ..) zero_le_one⟩
    have hs : 0 < s := add_pos_of_nonneg_of_pos (F.depth_nonneg ..) one_pos
    refine F.box_mono le_rfl ?_ (S.detect o m s hs ⟨hx,(Submodule.mem_iInf _).mpr
      (fun c => F.hole_le s (h c))⟩)
    exact Eventually.of_forall fun _ =>
      sub_le_sub le_rfl (F.nail_mono (le_add_of_nonneg_right zero_le_one) _)
  rw [m.toGood.clear] at g
  exact g

end Score

end Oven
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
