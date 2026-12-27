module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GeometryPoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteValues

/-!
# Partial evaluations in a product of pencils

These feed both the upper bound on the mixed blocks and
the construction of low-cost tests used for the upper bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed

open Filter Classical

variable {K : Type} [DecidableEq K] {P : K → Pencil}

abbrev Pt (P : K → Pencil) := ∀ i, (P i).Point

def tip (Q : Pencil) (x : Q.Point) (m : Q.Mon) : Qbar := (Q.term x m).constantCoeff

@[simp] lemma tip_one (Q : Pencil) (x : Q.Point) : tip Q x Q.mOne = 1 := by simp [tip]

def clear (m : MMon P) (S : Finset K) : MMon P :=
  fun i => if i ∈ S then (P i).mOne else m i

variable [Fintype K]
variable {S : Finset K} {x y : Pt P} {d : K → ℕ} {s : Sec P} {i : K}

def plug (P : K → Pencil) (i : K) (z : (P i).Point) : Sec P →ₐ[Qbar] Sec P where
  __ := PowerSeries.constantCoeff.comp (Sec.jet P i z).toRingHom
  commutes' := by simp [Algebra.algebraMap_eq_smul_one]

omit [DecidableEq K] in
lemma plug_ne_iff {z : (P i).Point} : plug P i z s ≠ 0 ↔ s.order i z = 0 := by
  rw [← Sec.order_jet]
  exact not_iff_comm.mp PowerSeries.order_ne_zero_iff_constCoeff_eq_zero

omit [DecidableEq K] in
lemma plug_ofMon (m) (z : (P i).Point) :
    plug P i z (Sec.ofMon P m) =
      tip (P i) z (m i) • Sec.ofMon P (MMon.put P m i (P i).mOne) := by
  simp [plug,Sec.jet_ofMon,tip,Algebra.smul_def]
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map]

def Matches (S : Finset K) (x : Pt P) (r : Sec P →ₐ[Qbar] Sec P) : Prop :=
  ∀ m, r (Sec.ofMon P m) =
    (∏ i ∈ S, tip (P i) (x i) (m i)) • Sec.ofMon P (clear m S)

lemma Matches.unique {r r'} (hr : Matches S x r) (hr' : Matches S x r') : r = r' :=
  AlgHom.ext fun s => by rw [← s.sum_ofMon]; simp [hr _,hr' _]

lemma matches_empty (x : Pt P) : Matches ∅ x (.id _ _) := by
  intro m
  rw [show clear m ∅ = m by funext j; simp [clear]]
  simp

lemma Matches.putCoord {r} (hr : Matches S x r) (i) :
    Matches (insert i S) x ((plug P i (x i)).comp r) := by
  intro m
  have h : MMon.put P (clear m S) i (P i).mOne = clear m (insert i S) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [clear]
    · simp [hj,clear]
  rw [AlgHom.comp_apply,hr,map_smul,plug_ofMon,h,← mul_smul]
  congr 1
  by_cases hi : i ∈ S
  · simp [hi,clear]
  · simp [hi,clear,mul_comm]

lemma exists_rest (S : Finset K) (x : Pt P) : ∃ r, Matches S x r := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_,matches_empty _⟩
  | insert i S _ ih => exact ⟨_,ih.choose_spec.putCoord i⟩

/-- Restrict at the coordinates `S`, in point frames. This is an
algebra hom since a one-coordinate restriction is obtained by
taking the constant term of the jet map (`plug`). -/
def rest (S : Finset K) (x : Pt P) : Sec P →ₐ[Qbar] Sec P :=
  (exists_rest S x).choose

lemma matches_rest (S : Finset K) (x : Pt P) : Matches S x (rest S x) :=
  (exists_rest S x).choose_spec

lemma rest_ofMon (S : Finset K) (x : Pt P) (m) :
    rest S x (Sec.ofMon P m) =
      (∏ i ∈ S, tip (P i) (x i) (m i)) • Sec.ofMon P (clear m S) :=
  matches_rest _ _ _

lemma rest_congr (h : ∀ i ∈ S, x i = y i) : rest S x = rest S y := by
  apply (matches_rest S x).unique
  intro m
  rw [rest_ofMon]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [h i hi]

@[simp] lemma rest_empty (x : Pt P) (s : Sec P) : rest ∅ x s = s := by
  rw [(matches_rest _ _).unique (matches_empty x)]
  rfl

lemma plug_rest (s : Sec P) (S) (x : Pt P) (i) :
    plug P i (x i) (rest S x s) = rest (insert i S) x s := by
  rw [(matches_rest _ _).unique ((matches_rest S x).putCoord i)]
  rfl

lemma rest_pure (hs : s.Pure d) (S : Finset K) (x : Pt P) :
    (rest S x s).Pure (fun i => if i ∈ S then 0 else d i) := by
  rw [← s.sum_ofMon,map_sum]
  refine Sec.pure_sum fun m hm => ?_
  rw [map_smul,rest_ofMon,← hs m ((s.mem_support m).mp hm)]
  apply Sec.Pure.smul
  apply Sec.Pure.smul
  convert Sec.pure_ofMon P (clear m S) using 1
  funext j; simp [clear,MMon.weight]; split <;> simp



lemma rest_all_coeff (x : Pt P) (s : Sec P) :
    rest Finset.univ x s = (rest Finset.univ x s).coeff (MMon.one P) • (1 : Sec P) := by
  induction s using Sec.induction_on with
  | zero => simp
  | mon m =>
    have h : clear m Finset.univ = MMon.one P := by funext j; simp [clear]
    simp [rest_ofMon,h,← Sec.one_def]
  | smul a s ih =>
    simp [mul_smul]
    exact congrArg _ ih
  | add s t hs ht => simp [add_smul]; exact congrArg₂ _ hs ht

/-- Simultaneous point value (in frames determined by the pencil expansions). -/
def ptEval (x : Pt P) : Sec P →ₐ[Qbar] Qbar where
  toFun s := (rest Finset.univ x s).coeff (MMon.one P)
  map_one' := by simp
  map_add' := by simp
  map_zero' := by simp
  map_mul' s t := by
    conv_lhs => rw [map_mul,rest_all_coeff,rest_all_coeff x t]
    simp
    exact mul_comm ..
  commutes' := by simp [Algebra.algebraMap_eq_smul_one]

lemma rest_all (x : Pt P) (s : Sec P) :
    rest Finset.univ x s = ptEval x s • (1 : Sec P) :=
  rest_all_coeff x s

lemma ptEval_ofMon (x : Pt P) (m) :
    ptEval x (Sec.ofMon P m) = ∏ i, tip (P i) (x i) (m i) := by
  have h : clear m Finset.univ = MMon.one P := by funext j; simp [clear]
  simp [ptEval,rest_ofMon,h]

lemma ptEval_ne_iff : ptEval x s ≠ 0 ↔ rest Finset.univ x s ≠ 0 := by simp [rest_all]

def pad (P : K → Pencil) (d : K → ℕ) (S : Finset K) :=
  ∏ i ∈ S, Sec.Y P i ^ d i

def fill (s : Sec P) (d : K → ℕ) (S) (x : Pt P) :=
  rest S x s * pad P d S

@[simp] lemma fill_empty (d) (x : Pt P) (s : Sec P) : fill s d ∅ x = s := by simp [fill,pad]

lemma pad_pure (d) (S) : (pad P d S).Pure (fun i => if i ∈ S then d i else 0) := by
  induction S using Finset.induction_on with
  | empty => simp [pad]; exact Sec.pure_one P
  | insert i S hi ih =>
    rw [pad,Finset.prod_insert hi, ← pad]
    convert ((Sec.pure_Y P i).pow (d i)).mul ih using 1
    funext j
    by_cases h : j = i
    · subst j; simp [hi]
    · simp [h]

lemma fill_pure (hs : s.Pure d) (S) (x : Pt P) : (fill s d S x).Pure d := by
  unfold fill
  convert (rest_pure hs S x).mul (pad_pure _ _) using 1
  funext j; simp; split <;> simp

lemma fill_order_insert (s : Sec P) (d) (hi : i ∉ S) (hx : (P i).y0 (x i) = 1) :
    1 ≤ (fill s d S x - fill s d (insert i S) x).order i (x i) := by
  have h : plug P i (x i) (Sec.Y P i) = 1 := by
    simp [plug,Sec.Y,Sec.jet_solo,Pencil.tY_of_y0 _ hx]
  rw [← Sec.order_jet,PowerSeries.one_le_order_iff_constCoeff_eq_zero]
  change plug _ _ _ _ = 0
  simp [fill,plug_rest,pad,hi,h]

lemma off_order_zero_iff :
    (rest (Finset.univ.erase i) x s).order i (x i) = 0 ↔ ptEval x s ≠ 0 := by
  rw [← plug_ne_iff, plug_rest, Finset.insert_erase (Finset.mem_univ _)]
  exact ptEval_ne_iff.symm

lemma off_ne (hx : ptEval x s ≠ 0) (i) : rest (Finset.univ.erase i) x s ≠ 0 :=
  fun h => by simpa [h] using (off_order_zero_iff (i:=i)).mpr hx

omit [DecidableEq K] in
lemma order_finite (hs : s.Pure d) (he : s ≠ 0) (i) :
    ∀ᶠ z in cofinite, s.order i z = 0 := by
  obtain ⟨m,hm⟩ := Sec.exists_coeff_ne_zero he
  obtain ⟨D,hD,-⟩ := (P i).good.divisor _ _ (hs.slice i m)
    (fun h => hm (by rw [s.coeff_eq_slice m i, h]; rfl))
  apply D.support.finite_toSet.subset
  intro z hz
  suffices D z ≠ 0 from Finsupp.mem_support_iff.mpr this
  intro h
  apply hz
  have hh := (s.le_order (i:=i) (p:=z)).mp le_rfl m
  rw [hD,h] at hh
  exact nonpos_iff_eq_zero.mp hh

lemma rest_solo (hi : i ∉ S) (x : Pt P) (m) :
    rest S x (Sec.ofMon P (MMon.solo P i m)) = Sec.ofMon P (MMon.solo P i m) := by
  have h (j) (hj : j ∈ S) : MMon.solo P i m j = (P j).mOne :=
    MMon.solo_apply_of_ne P (ne_of_mem_of_not_mem hj hi) m
  rw [rest_ofMon, Finset.prod_eq_one (fun j hj => by simp [h j hj]), one_smul]
  congr 1
  funext j; by_cases hj : j ∈ S
  · simp [clear,hj,h j hj]
  · simp [clear,hj]



/-- Low evaluation site (affine integral coordinate of archimedean
house at most two). -/
def Low (Q : Pencil) : Set Q.Point :=
  {z | Q.y0 z = 1 ∧ ∀ v : AbsPlace, v.abs (Q.x0 z) ≤ if v.IsArch then 2 else 1}

variable {ok : (i : K) → Finset (P i).Point → Prop}

private theorem grid_aux {α : Type} [Finite α] (s : α → Sec P)
    (hs : ∀ a, s a ≠ 0 ∧ ∃ d, (s a).Pure d)
    (h : ∀ i, ∀ A ∈ cofinite, ∃ G, ok i G ∧ (G : Set (P i).Point) ⊆ A)
    (S : Finset K) :
    ∃ G : ∀ i, Finset (P i).Point, (∀ i ∈ S, ok i (G i)) ∧
      ∀ x : Pt P, (∀ i ∈ S, x i ∈ G i) → ∀ a, rest S x (s a) ≠ 0 := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => ∅, by simp,fun x _ a => by simpa using (hs a).1⟩
  | insert i S hi ih =>
    obtain ⟨G,hG,hx⟩ := ih
    let I := ∀ j : S, (G j)
    let r (x : I) : Pt P := fun j =>
      if hj : j ∈ S then (x ⟨j,hj⟩).val else Classical.ofNonempty
    have live : ∀ᶠ z in cofinite, ∀ (x : I) a, plug P i z (rest S (r x) (s a)) ≠ 0 := by
      simp only [plug_ne_iff,eventually_all]
      intro x a
      obtain ⟨d,hd⟩ := (hs a).2
      exact order_finite (rest_pure hd S (r x)) (hx _ (fun j hj => by simp [r,hj]) _) i
    obtain ⟨t,he,ht⟩ := h i _ live
    refine ⟨Function.update G i t, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [Function.update_self]; exact he
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]; exact hG _ hj
    intro y hy a
    have hy' (j) (hj : j ∈ S) : y j ∈ G j := by
      simpa [ne_of_mem_of_not_mem hj hi] using hy j (Finset.mem_insert_of_mem hj)
    let x : I := fun j => ⟨y j, hy' j j.property⟩
    have hxi : y i ∈ t := by simpa using hy i (Finset.mem_insert_self ..)
    have e : rest S y = rest S (r x) := rest_congr fun j hj => by simp [r,hj,x]
    rw [← plug_rest,e]
    exact ht hxi x a

/-- Generic grid: avoid zeros of any finite collection of
nonzero homogeneous sections. -/
theorem grid {α : Type} [Finite α] (s : α → Sec P)
    (hs : ∀ a, s a ≠ 0 ∧ ∃ d, (s a).Pure d)
    (h : ∀ i, ∀ A ∈ cofinite, ∃ G, ok i G ∧ (G : Set (P i).Point) ⊆ A) :
    ∃ G : ∀ i, Finset (P i).Point, (∀ i, ok i (G i)) ∧
      ∀ x : Pt P, (∀ i, x i ∈ G i) → ∀ a, ptEval x (s a) ≠ 0 := by
  simpa only [Finset.mem_univ,true_implies,ptEval_ne_iff] using grid_aux s hs h Finset.univ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed
