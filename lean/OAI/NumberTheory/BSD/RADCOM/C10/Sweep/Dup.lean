module
public import OAI.NumberTheory.BSD.RADCOM.C10.Sweep.Bill
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic
import OAI.NumberTheory.BSD.RADCOM.HMat.Schur
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBlock
import OAI.NumberTheory.BSD.RADCOM.HMat.Update

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C10

namespace Sweep
open C09 Filter
open scoped Quaternion Topology Classical

variable {G : QGroup} {a : ℕ} (S : Sky G a) [S.MatrixLaw]

variable {I J K : Type}

def dup (r s : ℝ) (C : HMat (K ⊕ Unit)) : HMat (Unit ⊕ (K ⊕ Unit)) :=
  let h := C.lr - 1
  HMat.block (1 + s • h) (Real.sqrt s • (C.ur.adj.hcat h.mat))
    (C.ul.block C.ur (h - rate r s • 1))

/-- Outgoing edge from base to duplicate. -/
def dupEdge (s : ℝ) (B : QMat I (K ⊕ Unit)) : QMat I (Unit ⊕ (K ⊕ Unit)) :=
  (Real.sqrt s • B.right).hcat B

variable [Fintype I] [Fintype J] [Fintype K]
variable (r : ℝ)

def doubled (s : ℝ) (D : HMat (I ⊕ (K ⊕ Unit))) : HMat ((I ⊕ Unit) ⊕ (K ⊕ Unit)) :=
  (D.ul.block (dupEdge s D.ur) (dup r s D.lr)).select (Equiv.sumAssoc ..)

lemma continuous_doubled (hr : 0 < r) :
    Continuous (fun x : Interval × HMat (I ⊕ (K ⊕ Unit)) => doubled r x.1 x.2) := by
  have : Continuous (fun x : Interval × HMat (I ⊕ (K ⊕ Unit)) => rate r x.1) :=
    (continuous_rate hr).comp continuous_fst
  dsimp only [doubled, dupEdge, dup]; fun_prop

omit [Fintype K] in
lemma schur_dup (s : Interval) (A : HMat I) (B : QMat I (K ⊕ Unit)) (C : HMat (K ⊕ Unit)) :
    A.schur (dupEdge s B) (dup r s C) = dup r s (A.schur B C) := by
  simp only [dupEdge, dup, HMat.schur]
  hmat [Real.sq_sqrt s.prop.1]

omit [S.MatrixLaw] in
lemma spreadVol_dup (s : Interval) {c : ℝ} (hc : 0 < c) (b : QCol K) (C : HMat K) :
    S.spreadVol 0 (dup r s (C.aug b c)) = path c s ^ a * S.center 0 (test r c b C s) := by
  have hg := path_pos hc s.prop
  simp only [dup, HMat.aug, HMat.lr_block, HMat.ur_block, HMat.ul_block, S.spreadVol_block]
  rw [show 1 + s.val • (HMat.scalar c - 1) = .scalar (path c s) by unfold path; hmat,
    HMat.detP_scalar, max_eq_left hg.le]
  congr 2
  rw [HMat.schur, HMat.inv_scalar_of_ne_zero hg.ne', test]
  simp only [rate, path] at *
  hmat [hg, Real.sq_sqrt s.prop.1]

lemma doubled_zero (D : HMat (I ⊕ (K ⊕ Unit))) (i : (I ⊕ Unit) ⊕ (K ⊕ Unit)) :
    (doubled r 0 D - 1) (.inl (.inr ())) i = 0 := by
  rcases i with (i|i)|i <;>
    simp [doubled, dup, dupEdge, QMat.one_apply]

lemma spreadVol_doubled_le (s : Interval)
    (A : HMat I) (B : QMat I (K ⊕ Unit)) (C₀ : HMat (K ⊕ Unit))
    (hr : 0 < r) (hA : A.PosDef) {c : ℝ} {C : HMat K} {b : QCol K}
    (hc : 0 < c) (hs : A.schur B C₀ = C.aug b c) :
    S.spreadVol 0 (doubled r s (A.block B C₀)) ≤ A.det ^ a * bill (center S) a r c b C := by
  rw [doubled, HMat.ul_block, HMat.ur_block, HMat.lr_block, S.spreadVol_elim, schur_dup,
      hs, spreadVol_dup S r s hc, HMat.detP, ite_eq_left hA]
  exact mul_le_mul_of_nonneg_left (le_bill S hr hc b C s) (pow_nonneg hA.det_pos.le _)

/-! ## Expanding the double: n leaves except i leaves for spread copy -/

abbrev Leaves (I : Type) {n : ℕ} (i : Fin n) := (I × Fin n) ⊕ Fin i.val
abbrev LeavesPlus (I K : Type) {n : ℕ} (i : Fin n) := Leaves I i ⊕ (K ⊕ Unit)

variable {n : ℕ} (i : Fin n)

def leafMap : Leaves I i → I ⊕ Unit := Sum.map Prod.fst (fun _ => ())

def frac : Interval := ⟨_, frac_mem i⟩

def replicate (a : ℕ) (r : ℝ) (D : HMat (I ⊕ (K ⊕ Unit))) : HMat (LeavesPlus I K i) :=
  expandMat a (leafMap i) (doubled r (frac i) D)

omit [Fintype I] in
lemma fiberSize_leafMap_inl (j : I) : fiberSize (leafMap i) (.inl j) = n := by
  let f : Fin n → {l : Leaves I i // leafMap i l = .inl j} := fun k => ⟨.inl (j, k), rfl⟩
  have hf : f.Bijective := by
    constructor
    · intro x y; simp [f]
    · rintro ⟨(⟨j', k⟩ | k), h⟩
      · cases h; exact ⟨k, rfl⟩
      · cases h
  simpa [fiberSize] using (Nat.card_congr (Equiv.ofBijective f hf)).symm

omit [Fintype I] in
lemma fiberSize_leafMap_inr (x : Unit) : fiberSize (leafMap (I := I) i) (.inr x) = i.val := by
  let f : Fin i.val → {l : Leaves I i // leafMap i l = .inr ()} := fun k => ⟨.inr k, rfl⟩
  have hf : f.Bijective := by
    constructor
    · intro x y; simp [f]
    · rintro ⟨(l|k), h⟩
      · cases h
      · exact ⟨k, rfl⟩
  simpa [fiberSize] using (Nat.card_congr (Equiv.ofBijective f hf)).symm

variable {ι : Type} {u : Filter ι}

lemma tendsto_replicate (hr : 0 < r)
    {D : HMat (I ⊕ (K ⊕ Unit))} {D' : ι → HMat (I ⊕ (K ⊕ Unit))}
    (hD : Tendsto D' u (𝓝 D))
    {N : ι → ℕ} (hN : Tendsto N u atTop)
    {s : Interval} (j : ∀ t, Fin (N t))
    (hs : Tendsto (fun t => frac (j t)) u (𝓝 s)) :
    Tendsto (fun t => S.center 0 (replicate (j t) a r (D' t))) u
      (𝓝 (S.spreadVol 0 (doubled r s D))) := by
  have ht : Tendsto (fun t => doubled r (frac (j t)) (D' t)) u (𝓝 (doubled r s D)) := by
    simpa only [Function.comp_def] using
      ((continuous_doubled r hr).tendsto (s, D)).comp (hs.prodMk_nhds hD)
  have hh := S.tendsto_center_expand 0 ht (fun t => leafMap (j t))
  simp only [Edges.block_zero] at hh
  apply hh
  rintro (k|⟨⟩)
  · right; simpa only [fiberSize_leafMap_inl]
  · rcases s.prop.1.eq_or_lt with hz|hp
    · left; rw [← hz]; exact doubled_zero _ _
    · right
      simp only [fiberSize_leafMap_inr]
      apply tendsto_natCast_atTop_iff (R := ℝ) |>.mp
      refine (Tendsto.pos_mul_atTop hp
        (continuous_subtype_val.continuousAt.tendsto.comp hs)
        (tendsto_natCast_atTop_iff.mpr hN)).congr fun t =>
          div_mul_cancel₀ _ (by exact_mod_cast (j t).pos.ne')

lemma eventually_replicate (hr : 0 < r)
    (A : HMat I) (B : QMat I (K ⊕ Unit)) (C₀ : HMat (K ⊕ Unit))
    (hA : A.PosDef) {c : ℝ} {C : HMat K} {b : QCol K}
    (hc : 0 < c) (hs : A.schur B C₀ = C.aug b c)
    {D' : ι → HMat (I ⊕ (K ⊕ Unit))} (hD : Tendsto D' u (𝓝 (A.block B C₀)))
    {N : ι → ℕ} (hN : Tendsto N u atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in u, ∀ j : Fin (N t), S.center 0 (replicate j a r (D' t)) ≤
      A.det ^ a * bill (center S) a r c b C + ε := by
  suffices ∀ᶠ t in u, ∀ x : (t : ι) × Fin (N t), x.1 = t →
      S.center 0 (replicate x.2 a r (D' x.1)) ≤ A.det ^ a * bill (center S) a r c b C + ε from
    this.mono fun t ht j => ht ⟨t, j⟩ rfl
  apply eventually_forall_compact (β := (t : ι) × Fin (N t)) Sigma.fst (fun x => frac x.2)
  intro v z ht hz
  exact (tendsto_replicate S r hr (N := fun x => N x.1) (hD.comp ht) (hN.comp ht)
    (fun x => x.2) hz).eventually
    (ge_mem_nhds ((spreadVol_doubled_le S r z A B C₀ hr hA hc hs).trans_lt
      (lt_add_of_pos_right _ hε)))

end Sweep
end OAI.NumberTheory.BSD.RADCOM.C10
