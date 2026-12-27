module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Turn.Coframe

/-!
# Split monomial bases

A basis of covectors indexed by `ι ⊕ κ` gives a basis of blades
indexed by `Finset ι × Finset κ`. Thus no lexicographic order needed.

Application: complex coframes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.Blade

open Module

variable {E : Type} [AddCommGroup E] [Module ℝ E]

lemma scan_mul_right (a b : Blade E) {us} (ha : ∀ u ∈ us, contract u a = 0) :
    scan us (a*b) = scalar a * scan us b := by
  induction us generalizing a b with
  | nil => simp
  | cons u us ih =>
    rw [scan_cons,contract_mul,ha _ (by simp),zero_mul,zero_add,scan_cons,ih,scalar_odd]
    intro v hv
    rw [contract_odd,ha _ (by simp [hv])]; simp

lemma scan_append_mul {a b : Blade E} {us vs}
    (ha : ∀ v ∈ vs, contract v a = 0) (hb : ∀ u ∈ us, contract u b = 0) :
    scan (us ++ vs) (a*b) = scan us a * scan vs b := by
  induction us generalizing a with
  | nil => rw [List.nil_append,scan_mul_right a b ha,scan_nil]
  | cons u us ih =>
    rw [List.cons_append,scan_cons,contract_mul,hb _ (by simp),mul_zero,add_zero,scan_cons]
    exact ih (fun v hv => by rw [contract_swap,ha v hv,map_zero,neg_zero]) (fun _ hu => hb _ (by simp [hu]))

variable {ι κ : Type} [LinearOrder ι] [LinearOrder κ]

lemma contract_mono_zero {u : CVec E} {z : ι → Cov E} (hu : ∀ i, u (z i) = 0) (s) :
    contract u (mono z s) = 0 := by simp [contract_mono,hu]

lemma scan_pair_mono (z : ι → Cov E) (w : κ → Cov E)
    (u : ι → CVec E) (v : κ → CVec E)
    (hz : ∀ i j, u i (z j) = if i = j then 1 else 0)
    (hw : ∀ i j, v i (w j) = if i = j then 1 else 0)
    (hv : ∀ i j, v i (z j) = 0) (hu : ∀ i j, u i (w j) = 0)
    (s : Finset ι) (t : Finset κ) (s' t') :
    scan ((s.sort (· ≤ ·)).map u ++ (t.sort (· ≤ ·)).map v) (mono z s' * mono w t') =
      if s = s' ∧ t = t' then 1 else 0 := by
  rw [scan_append_mul, scan_mono_dual _ _ hz, scan_mono_dual _ _ hw]
  · split_ifs <;> simp_all
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact contract_mono_zero (hv i) _
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact contract_mono_zero (hu i) _

variable [Finite ι] [Finite κ] (b : Basis (ι ⊕ κ) ℂ (Cov E))

lemma exists_twoBasis : ∃ c : Basis (Finset ι × Finset κ) ℂ (Blade E), ∀ p,
    c p = mono (b ∘ Sum.inl) p.1 * mono (b ∘ Sum.inr) p.2 ∧
    c.coord p = scan (((p.1.sort (· ≤ ·)).map (b.coord ∘ Sum.inl)) ++
      ((p.2.sort (· ≤ ·)).map (b.coord ∘ Sum.inr))) := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  let c := basis (b.reindex (Fintype.equivFin _))
  have := Module.Finite.of_basis c
  apply Turn.exists_basis_of_dual
  · rw [finrank_eq_card_basis c]
    simp [Nat.card_eq_fintype_card,pow_add]
  · rintro _ ⟨s,t⟩ ⟨s',t'⟩
    rw [scan_pair_mono]
    · simp
    all_goals simp [Basis.coord_apply,Finsupp.single_apply,eq_comm]

/-- Split monomial basis. -/
def twoBasis : Basis (Finset ι × Finset κ) ℂ (Blade E) :=
  (exists_twoBasis b).choose

lemma twoBasis_apply (p) :
    twoBasis b p = mono (b ∘ Sum.inl) p.1 * mono (b ∘ Sum.inr) p.2 :=
  ((exists_twoBasis b).choose_spec p).1

lemma twoBasis_coord (p) :
    (twoBasis b).coord p = scan (((p.1.sort (· ≤ ·)).map (b.coord ∘ Sum.inl)) ++
      ((p.2.sort (· ≤ ·)).map (b.coord ∘ Sum.inr))) :=
  ((exists_twoBasis b).choose_spec p).2

end BSD.Plate.Blade

namespace BSD.Plate.Turn

open Module Blade

variable {E ι : Type} [AddCommGroup E] [Module ℝ E]
    (J : Turn E) [LinearOrder ι] {z : ι → Cov E}

lemma both_mono (hz : ∀ i, J.Blue (z i)) (s : Finset ι) : J.Both s.card 0 (mono z s) := by
  apply J.bi.both_of_right _ ((deg_mono _ _).congr (by omega))
  simpa [mono] using J.rightTint.deg_pword (s := s) (d := fun _ => 0) (fun i _ => (hz i).right)

lemma both_mono_red (hz : ∀ i, J.Red (z i)) (s : Finset ι) : J.Both 0 s.card (mono z s) :=
  J.neg_both.mp ((-J).both_mono (fun i => (hz i).flip) s)

namespace Coframe
variable [Finite ι] {J} (h : J.Coframe z)
include h

/-- Basis of monomial products from the coframe. -/
def basis : Basis (Finset ι × Finset ι) ℂ (Blade E) := twoBasis h.covBasis

lemma basis_apply (p) : h.basis p = mono z p.1 * Blade.bar (mono z p.2) := by
  rw [basis,twoBasis_apply,bar_mono,
    show h.covBasis ∘ Sum.inl = z from funext h.covBasis_inl,
    show h.covBasis ∘ Sum.inr = _ from funext h.covBasis_inr]

lemma basis_coord (p) :
    h.basis.coord p = scan (((p.1.sort (· ≤ ·)).map (J.plus ∘ h.vec)) ++
      ((p.2.sort (· ≤ ·)).map (J.minus ∘ h.vec))) := by
  rw [basis,twoBasis_coord,
    show h.covBasis.coord ∘ Sum.inl = _ from funext h.coord_inl,
    show h.covBasis.coord ∘ Sum.inr = _ from funext h.coord_inr]
  rfl

lemma both_basis (p : Finset ι × Finset ι) : J.Both p.1.card p.2.card (h.basis p) := by
  rw [h.basis_apply]
  exact ((J.both_mono h.blue _).mul (J.bar_both (J.both_mono h.blue _))).congr (add_zero _) (zero_add _)

variable {p q : ℤ} {a : Blade E}

lemma repr_left (p a s) :
    h.basis.repr (J.left p a) s = if p = s.1.card then h.basis.repr a s else 0 :=
  J.leftTint.repr_part h.basis _ (fun s => (h.both_basis s).left) p a s

lemma left_iff : J.Left p a ↔ ∀ s : Finset ι × Finset ι, p ≠ s.1.card → h.basis.repr a s = 0 :=
  J.leftTint.deg_iff_repr h.basis _ (fun s => (h.both_basis s).left)

lemma repr_right (p a s) :
    h.basis.repr (J.right p a) s = if p = s.2.card then h.basis.repr a s else 0 :=
  J.rightTint.repr_part h.basis _ (fun s => (h.both_basis s).right) p a s

lemma right_iff : J.Right p a ↔ ∀ s : Finset ι × Finset ι, p ≠ s.2.card → h.basis.repr a s = 0 :=
  J.rightTint.deg_iff_repr h.basis _ (fun s => (h.both_basis s).right)

lemma high_iff : J.High p a ↔ ∀ s : Finset ι × Finset ι, (s.1.card : ℤ) < p → h.basis.repr a s = 0 :=
  J.leftTint.high_iff_repr h.basis _ (fun s => (h.both_basis s).left)

lemma linearIndependent_mono : LinearIndependent ℂ (mono z) :=
  Blade.linearIndependent_mono z h.linearIndependent

lemma basis_mono (s) : h.basis (s,∅) = mono z s := by simp [basis_apply]

lemma repr_mono (s) : h.basis.repr (mono z s) = Finsupp.single (s,∅) 1 := by
  rw [← h.basis_mono,Basis.repr_self]

omit [Finite ι] in
lemma eval_mono (s t) : eval ((s.sort (· ≤ ·)).map h.vec) (mono z t) = if s = t then 1 else 0 := by
  rw [eval_eq,List.map_map]
  exact scan_mono_dual _ _ (fun i j => h.apply_vec j i) _ _

lemma repr_blue (a s) :
    h.basis.repr a (s,∅) = eval ((s.sort (· ≤ ·)).map h.vec) (J.right 0 a) := by
  rw [← Basis.coord_apply,basis_coord,right_zero,eval_eq,scan_map,List.map_map,List.map_map]
  simp only [Finset.sort_empty,List.map_nil,List.append_nil]
  congr 2


lemma repr_blue_of_right (ha : J.Right 0 a) (s) :
    h.basis.repr a (s,∅) = eval ((s.sort (· ≤ ·)).map h.vec) a := by rw [repr_blue,ha.eq]

end Coframe

namespace Coframe
variable [Fintype ι] {J} (h : J.Coframe z) {a : Blade E}
include h

lemma sum_mono (a) : ∑ s, h.basis.repr a (s,∅) • mono z s = J.right 0 a := by
  have e := h.basis.sum_repr (J.right 0 a)
  simpa [-Basis.sum_repr,Fintype.sum_prod_type,repr_right,eq_comm (a := (0:ℤ)),ite_smul,basis_mono] using e

lemma sum_eval (ha : J.Right 0 a) :
    ∑ s, eval ((s.sort (· ≤ ·)).map h.vec) a • mono z s = a := by
  simpa only [repr_blue,ha.eq] using h.sum_mono a

lemma repr_sum_mono (c : Finset ι → ℂ) (s) :
    h.basis.repr (∑ t, c t • mono z t) (s,∅) = c s := by
  simp [h.repr_mono, Finsupp.single_apply]

end Coframe

open Submodule

variable {J} in
lemma Coframe.right_iff_span [Finite ι] (h : J.Coframe z) {a} :
    J.Right 0 a ↔ a ∈ Submodule.span ℂ (Set.range (mono z)) := by
  constructor
  · intro ha
    cases nonempty_fintype ι
    rw [← h.sum_eval ha]
    exact Submodule.sum_mem _ (fun s _ => smul_mem _ _ (subset_span ⟨s,rfl⟩))
  · intro ha
    induction ha using Submodule.span_induction with
    | mem => obtain ⟨_,rfl⟩ := ‹_ ∈ _›; exact (J.both_mono h.blue _).right
    | zero => exact J.rightTint.deg_zero _
    | add => exact Tint.Deg.add ‹_› ‹_›
    | smul => exact Tint.Deg.smul ‹_› _

/-! ### Degree bounds -/

variable [FiniteDimensional ℝ E] {p q : ℤ} {a : Blade E}

lemma left_bound {N : ℤ} (hN : ((finrank ℝ E / 2 : ℕ) : ℤ) ≤ N) :
    J.leftTint.Bound (Finset.Icc 0 N) := by
  obtain ⟨z,h⟩ := J.exists_coframe
  exact J.leftTint.bound_of_basis h.basis _ (fun s => (h.both_basis s).left)
    fun s => Finset.mem_Icc.mpr ⟨by positivity,
      le_trans (by exact_mod_cast (by simpa using s.1.card_le_univ)) hN⟩

lemma right_bound {N : ℤ} (hN : ((finrank ℝ E / 2 : ℕ) : ℤ) ≤ N) :
    J.rightTint.Bound (Finset.Icc 0 N) := (-J).left_bound hN

local notation "topDeg" => ((finrank ℝ E / 2 : ℕ) : ℤ)

lemma left_of_lt (hp : topDeg < p) (a) : J.left p a = 0 :=
  J.left_bound le_rfl p (fun e => hp.not_ge (Finset.mem_Icc.mp e).2) a

lemma right_of_lt (hq : topDeg < q) (a) : J.right q a = 0 := (-J).left_of_lt hq a

lemma sum_left (a) : ∑ p ∈ Finset.Icc 0 topDeg, J.left p a = a :=
  J.leftTint.sum_part fun _ hp => J.left_bound le_rfl _ hp a

lemma sum_right (a) : ∑ q ∈ Finset.Icc 0 topDeg, J.right q a = a := (-J).sum_left a

lemma zero_of_high (ha : J.High p a) (hp : topDeg < p) : a = 0 :=
  J.leftTint.zero_of_high (J.left_bound le_rfl) ha fun _ e =>
    lt_of_le_of_lt (Finset.mem_Icc.mp e).2 hp

lemma left_of_high_top (ha : J.High topDeg a) : J.Left topDeg a :=
  (sub_eq_zero.mp (J.zero_of_high ha.sub_part (by omega))).symm

/-- Total degrees ≥ `p + cdim` must lie in left (and right) degrees ≥ `p`. -/
lemma high_of_total (ha : total.High (p + topDeg) a) : J.High p a := by
  intro i hi
  apply J.rightTint.part_ext
  intro j
  rw [map_zero]
  rcases lt_or_ge topDeg j with h|h
  · exact J.right_of_lt h _
  · rw [← J.bi.comm,J.bi.fuse, ← J.bi.left_total, ha _ (by omega),map_zero]

lemma top_both (ha : Deg (finrank ℝ E) a) : J.Both topDeg topDeg a :=
  J.bi.both_of_left (J.left_of_high_top (J.high_of_total ((ha.congr (by have := J.twice; omega)).high)))
    (ha.congr (by have := J.twice; omega))

lemma top_part (a) :
    part (finrank ℝ E) a = J.left topDeg (J.right topDeg a) := by
  rw [J.bi.fuse, show topDeg + topDeg = finrank ℝ E by have := J.twice; omega,
    ← J.bi.left_total, (J.top_both (deg_part ..)).left.eq]

lemma top_part_left (p a) :
    part (finrank ℝ E) (J.left p a) =
      if p = topDeg then part (finrank ℝ E) a else 0 := by
  rw [← J.left_part]
  exact (J.top_both (deg_part ..)).left.part p

lemma top_part_right (q a) :
    part (finrank ℝ E) (J.right q a) =
      if q = topDeg then part (finrank ℝ E) a else 0 := (-J).top_part_left ..

lemma top_mul_left (a b) (p) :
    part (finrank ℝ E) (J.left p a * b) =
      part (finrank ℝ E) (a * J.left (topDeg - p) b) := by
  have h (x) : part (finrank ℝ E) x = part (finrank ℝ E) (J.left topDeg x) := by
    rw [J.top_part_left,_root_.ite_eq_left rfl]
  rw [h (J.left p a * b), h (a * J.left _ b),
    (J.leftTint.deg_part _ _).part_mul, (J.leftTint.deg_part (topDeg - p) b).part_mul_right]
  simp

lemma top_mul_right (a b) (q) :
    part (finrank ℝ E) (J.right q a * b) =
      part (finrank ℝ E) (a * J.right (topDeg - q) b) := (-J).top_mul_left ..

end BSD.Plate.Turn

end OAI.NumberTheory.BirchSwinnertonDyer
