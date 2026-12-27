module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Regular

/-!
# Matrix equations and Zariski closure

Toolkit for `OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Regular`. Mainly:

* Helpers `RegFn` for `A : Subalgebra ℂ (S → ℂ)`.
* `regAlong`, `reg`, `regGL`: membership by generators; restriction; continuity.
* `RegularMap`: maps pulling back regular functions to regular functions.
* `ZClosed`, `zclosure`, `zcl`, `ZDense`.

Here and elsewhere `ZClosed` applied to a subgroup may need `ZClosed (n := n)`
or an explicit `Set (GL n ℂ)` annotation to elaborate.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

variable {S T : Type}
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable {M : Subgroup (GL m ℂ)} {N : Subgroup (GL n ℂ)}

namespace RegFn

/-! Helpers especially to match goals in unapplied form, `fun x => ..`. -/

variable {A : Subalgebra ℂ (S → ℂ)} {f g : S → ℂ}

lemma congr (hf : f ∈ A) (h : ∀ x, f x = g x) : g ∈ A :=
  (funext h : f = g) ▸ hf

lemma const (c : ℂ) : (fun _ => c) ∈ A := A.algebraMap_mem c

lemma add (hf : f ∈ A) (hg : g ∈ A) : (fun x => f x + g x) ∈ A := A.add_mem hf hg

lemma sub (hf : f ∈ A) (hg : g ∈ A) : (fun x => f x - g x) ∈ A := A.sub_mem hf hg

lemma neg (hf : f ∈ A) : (fun x => -f x) ∈ A := A.neg_mem hf

lemma mul (hf : f ∈ A) (hg : g ∈ A) : (fun x => f x * g x) ∈ A := A.mul_mem hf hg

lemma pow (hf : f ∈ A) (k : ℕ) : (fun x => f x ^ k) ∈ A := A.pow_mem hf k

variable {ι : Type*}

lemma sum {u : Finset ι} {f : ι → S → ℂ} (h : ∀ i ∈ u, f i ∈ A) :
    (fun x => ∑ i ∈ u, f i x) ∈ A :=
  congr (A.sum_mem h) (fun x => Finset.sum_apply x u f)

lemma prod {u : Finset ι} {f : ι → S → ℂ} (h : ∀ i ∈ u, f i ∈ A) :
    (fun x => ∏ i ∈ u, f i x) ∈ A :=
  congr (A.prod_mem h) (fun x => Finset.prod_apply x u f)

lemma matrix_mul {j k : Type*} [Fintype j]
    {u : S → Matrix ι j ℂ} {v : S → Matrix j k ℂ}
    (hu : ∀ i j, (fun x => u x i j) ∈ A) (hv : ∀ j k, (fun x => v x j k) ∈ A)
    (i : ι) (r : k) : (fun x => (u x * v x) i r) ∈ A := by
  simp only [Matrix.mul_apply]
  exact sum fun j _ => mul (hu _ j) (hv j _)

lemma det [Fintype ι] [DecidableEq ι] {u : S → Matrix ι ι ℂ}
    (hu : ∀ i j, (fun x => u x i j) ∈ A) :
    (fun x => (u x).det) ∈ A := by
  simp only [Matrix.det_apply']
  exact sum fun _ _ => mul (const _) (prod fun _ _ => hu _ _)

end RegFn

/-! ## The algebra of entries -/

lemma regAlong_entry (x : S → GL n ℂ) (i j : n) :
    (fun s => (x s).val i j) ∈ regAlong x := by
  unfold regAlong
  exact Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)

lemma regAlong_invEntry (x : S → GL n ℂ) (i j : n) :
    (fun s => (x s)⁻¹.val i j) ∈ regAlong x := by
  unfold regAlong
  exact Algebra.subset_adjoin (Or.inr ⟨(i, j), rfl⟩)

@[elab_as_elim]
lemma regAlong_induction {x : S → GL n ℂ}
    {P : (f : S → ℂ) → f ∈ regAlong x → Prop}
    (entry : ∀ i j : n, P (fun s => (x s).val i j) (regAlong_entry x i j))
    (invEntry : ∀ i j : n, P (fun s => (x s)⁻¹.val i j) (regAlong_invEntry x i j))
    (const : ∀ c, P (fun _ => c) (RegFn.const c))
    (add : ∀ f g hf hg, P f hf → P g hg → P (fun s => f s + g s) (RegFn.add hf hg))
    (mul : ∀ f g hf hg, P f hf → P g hg → P (fun s => f s * g s) (RegFn.mul hf hg))
    {f : S → ℂ} (hf : f ∈ regAlong x) : P f hf := by
  unfold regAlong at *
  refine Algebra.adjoin_induction (p := P) ?_ const add mul hf
  rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
  · exact entry i j
  · exact invEntry i j

lemma regAlong_le {x : S → GL n ℂ} {A : Subalgebra ℂ (S → ℂ)}
    (entry : ∀ i j, (fun s => (x s).val i j) ∈ A)
    (invEntry : ∀ i j, (fun s => (x s)⁻¹.val i j) ∈ A) :
    regAlong x ≤ A := by
  unfold regAlong
  apply Algebra.adjoin_le
  rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
  · exact entry i j
  · exact invEntry i j

lemma reg_entry (M : Subgroup (GL m ℂ)) (i j : m) :
    (fun g : M => g.val.val i j) ∈ reg M :=
  regAlong_entry M.subtype i j

lemma reg_invEntry (M : Subgroup (GL m ℂ)) (i j : m) :
    (fun g : M => g.val⁻¹.val i j) ∈ reg M :=
  regAlong_invEntry M.subtype i j

lemma regGL_entry (i j : n) :
    (fun g => g.val i j) ∈ regGL n :=
  regAlong_entry id i j

lemma regGL_invEntry (i j : n) :
    (fun g => g⁻¹.val i j) ∈ regGL n :=
  regAlong_invEntry id i j

lemma regAlong_comp (y : T → S) {x : S → GL n ℂ} {f : S → ℂ}
    (hf : f ∈ regAlong x) :
    (fun t => f (y t)) ∈ regAlong (fun t => x (y t)) := by
  induction hf using regAlong_induction with
  | entry i j => exact regAlong_entry _ i j
  | invEntry i j => exact regAlong_invEntry _ i j
  | const c => exact RegFn.const c
  | add _ _ _ _ hf hg => exact RegFn.add hf hg
  | mul _ _ _ _ hf hg => exact RegFn.mul hf hg

lemma regGL_comp (x : S → GL n ℂ) {f : GL n ℂ → ℂ} (hf : f ∈ regGL n) :
    (fun s => f (x s)) ∈ regAlong x :=
  regAlong_comp x (x := id) hf

lemma regGL_restrict (M : Subgroup (GL m ℂ)) {f : GL m ℂ → ℂ} (hf : f ∈ regGL m) :
    (fun x : M => f x) ∈ reg M :=
  regGL_comp M.subtype hf

lemma mem_regAlong_iff {x : S → GL n ℂ} {f : S → ℂ} :
    f ∈ regAlong x ↔ ∃ F ∈ regGL n, ∀ s, F (x s) = f s := by
  constructor
  · intro hf
    induction hf using regAlong_induction with
    | entry i j => exact ⟨_, regGL_entry i j, fun _ => rfl⟩
    | invEntry i j => exact ⟨_, regGL_invEntry i j, fun _ => rfl⟩
    | const c => exact ⟨_, RegFn.const c, fun _ => rfl⟩
    | add _ _ _ _ hf hg =>
      obtain ⟨F, hf, hf'⟩ := hf
      obtain ⟨G, hg, hg'⟩ := hg
      exact ⟨_, RegFn.add hf hg, fun s => by rw [hf', hg']⟩
    | mul _ _ _ _ hf hg =>
      obtain ⟨F, hf, hf'⟩ := hf
      obtain ⟨G, hg, hg'⟩ := hg
      exact ⟨_, RegFn.mul hf hg, fun s => by rw [hf', hg']⟩
  · rintro ⟨F, h, e⟩
    exact RegFn.congr (regGL_comp x h) e

lemma mem_reg_iff {f : M → ℂ} :
    f ∈ reg M ↔ ∃ F ∈ regGL m, ∀ x : M, F x = f x :=
  mem_regAlong_iff

lemma regAlong_const_le (x : GL n ℂ) (A : Subalgebra ℂ (S → ℂ)) :
    regAlong (fun _ : S => x) ≤ A :=
  regAlong_le (fun _ _ => RegFn.const _) (fun _ _ => RegFn.const _)

lemma regAlong_mul_le {x y : S → GL n ℂ} {A : Subalgebra ℂ (S → ℂ)}
    (hx : regAlong x ≤ A) (hy : regAlong y ≤ A) :
    regAlong (fun s => x s * y s) ≤ A := by
  apply regAlong_le
  · simp only [Units.val_mul]
    exact RegFn.matrix_mul
      (fun i j => hx (regAlong_entry x i j)) (fun i j => hy (regAlong_entry y i j))
  · simp only [mul_inv_rev, Units.val_mul]
    exact RegFn.matrix_mul
      (fun i j => hy (regAlong_invEntry y i j)) (fun i j => hx (regAlong_invEntry x i j))

lemma regAlong_inv (x : S → GL n ℂ) :
    regAlong (fun s => (x s)⁻¹) = regAlong x := by
  apply le_antisymm
  · apply regAlong_le
    · exact regAlong_invEntry x
    · simpa only [inv_inv] using regAlong_entry x
  · apply regAlong_le
    · simpa only [inv_inv] using regAlong_invEntry (fun s => (x s)⁻¹)
    · exact regAlong_entry (fun s => (x s)⁻¹)

lemma regGL_inv {f : GL n ℂ → ℂ} (hf : f ∈ regGL n) :
    (fun x => f x⁻¹) ∈ regGL n := by
  have h := regGL_comp (fun x => x⁻¹) hf
  rw [regAlong_inv (fun x => x)] at h
  exact h

lemma regGL_mul_left (x : GL n ℂ) {f : GL n ℂ → ℂ} (hf : f ∈ regGL n) :
    (fun y => f (x * y)) ∈ regGL n :=
  regAlong_mul_le (regAlong_const_le x _) le_rfl (regGL_comp _ hf)

lemma regGL_mul_right (x : GL n ℂ) {f : GL n ℂ → ℂ} (hf : f ∈ regGL n) :
    (fun y => f (y * x)) ∈ regGL n :=
  regAlong_mul_le le_rfl (regAlong_const_le x _) (regGL_comp _ hf)

/-! ## Continuity -/

lemma continuous_of_mem_regAlong [TopologicalSpace S] {x : S → GL n ℂ} (hx : Continuous x)
    {f : S → ℂ} (hf : f ∈ regAlong x) : Continuous f := by
  induction hf using regAlong_induction with
  | entry i j => exact (Units.continuous_iff.mp hx).1.matrix_elem i j
  | invEntry i j => exact (Units.continuous_iff.mp hx).2.matrix_elem i j
  | const => exact continuous_const
  | add _ _ _ _ hf hg => exact hf.add hg
  | mul _ _ _ _ hf hg => exact hf.mul hg

lemma continuous_of_mem_regGL {f : GL n ℂ → ℂ} (hf : f ∈ regGL n) :
    Continuous f :=
  continuous_of_mem_regAlong continuous_id hf

lemma continuous_of_mem_reg {f : M → ℂ} (hf : f ∈ reg M) :
    Continuous f :=
  continuous_of_mem_regAlong continuous_subtype_val hf

/-! ## Regular maps -/

namespace RegularMap

lemma id (M : Subgroup (GL m ℂ)) : RegularMap (fun x : M => x) :=
  fun _ hf => hf

lemma const (y : N) : RegularMap (fun _ : M => y) :=
  fun _ _ => RegFn.const _

lemma comp {k : Type} [Fintype k] [DecidableEq k] {L : Subgroup (GL k ℂ)}
    {φ : L → M} {ψ : M → N} (hψ : RegularMap ψ) (hφ : RegularMap φ) :
    RegularMap (fun x => ψ (φ x)) :=
  fun _ hf => hφ _ (hψ _ hf)

variable {φ ψ : M → N}

lemma of_le (h : regAlong (fun x => (φ x).val) ≤ reg M) : RegularMap φ :=
  fun _ hf => h (regAlong_comp φ hf)

lemma le (h : RegularMap φ) : regAlong (fun x => (φ x).val) ≤ reg M :=
  regAlong_le (fun i j => h _ (reg_entry N i j)) (fun i j => h _ (reg_invEntry N i j))

lemma mul (h : RegularMap φ) (k : RegularMap ψ) :
    RegularMap (fun x => φ x * ψ x) :=
  of_le (regAlong_mul_le h.le k.le)

lemma inv (h : RegularMap φ) : RegularMap (fun x => (φ x)⁻¹) :=
  of_le (le_trans (regAlong_inv (fun x => (φ x).val)).le h.le)

lemma inclusion {M' : Subgroup (GL m ℂ)} (h : M' ≤ M) :
    RegularMap (Subgroup.inclusion h) :=
  of_le le_rfl

lemma continuous (h : RegularMap φ) : Continuous φ := by
  apply Continuous.subtype_mk
  rw [Units.continuous_iff]
  exact ⟨continuous_matrix (fun i j =>
    continuous_of_mem_reg (h _ (reg_entry N i j))),
    continuous_matrix (fun i j =>
      continuous_of_mem_reg (h _ (reg_invEntry N i j)))⟩

end RegularMap

lemma reg_inv {f : M → ℂ} (hf : f ∈ reg M) :
    (fun x => f x⁻¹) ∈ reg M :=
  (RegularMap.id M).inv _ hf

lemma reg_mul_left (x : M) {f : M → ℂ} (hf : f ∈ reg M) :
    (fun y => f (x * y)) ∈ reg M :=
  (RegularMap.const x).mul (RegularMap.id M) _ hf

lemma reg_mul_right (x : M) {f : M → ℂ} (hf : f ∈ reg M) :
    (fun y => f (y * x)) ∈ reg M :=
  (RegularMap.id M).mul (RegularMap.const x) _ hf

lemma regularMap_iff (φ : M →* N) :
    RegularMap φ ↔ ∀ i j, (fun x => (φ x).val.val i j) ∈ reg M := by
  constructor
  · intro h i j
    exact h _ (reg_entry N i j)
  · intro h
    apply RegularMap.of_le
    apply regAlong_le h
    intro i j
    simpa only [map_inv, Subgroup.coe_inv] using reg_inv (h i j)

/-! ## Zariski closure `zclosure` -/

section

variable {s t : Set (GL n ℂ)}

lemma subset_zclosure : s ⊆ zclosure s :=
  fun _ hx _ _ h => h _ hx

lemma zclosure_mono (h : s ⊆ t) : zclosure s ⊆ zclosure t :=
  fun _ hx f hf ht => hx f hf (fun y hy => ht y (h hy))

lemma zclosed_zclosure : ZClosed (zclosure s) :=
  fun _ hx f hf hs => hx f hf (fun _ hy => hy f hf hs)

lemma zclosure_minimal (h : s ⊆ t) (ht : ZClosed t) : zclosure s ⊆ t :=
  (zclosure_mono h).trans ht

lemma ZClosed.zclosure_eq (hs : ZClosed s) : zclosure s = s :=
  Set.Subset.antisymm hs subset_zclosure

lemma ZClosed.univ : ZClosed (Set.univ : Set (GL n ℂ)) := Set.subset_univ _

lemma ZClosed.inter (hs : ZClosed s) (ht : ZClosed t) : ZClosed (s ∩ t) :=
  Set.subset_inter
    (zclosure_minimal Set.inter_subset_left hs)
    (zclosure_minimal Set.inter_subset_right ht)

lemma ZClosed.empty : ZClosed (∅ : Set (GL n ℂ)) := by
  intro x hx
  exact one_ne_zero (hx _ (RegFn.const 1) (by simp))

lemma ZClosed.iInter {ι : Sort*} {s : ι → Set (GL n ℂ)} (hs : ∀ i, ZClosed (s i)) :
    ZClosed (⋂ i, s i) :=
  Set.subset_iInter fun i => zclosure_minimal (Set.iInter_subset _ i) (hs i)

lemma ZClosed.union (hs : ZClosed s) (ht : ZClosed t) : ZClosed (s ∪ t) := by
  intro x hx
  by_cases hx' : x ∈ zclosure s
  · exact Or.inl (hs hx')
  rw [zclosure, _root_.Set.mem_ofPred] at hx'
  push Not at hx'
  obtain ⟨f, hf, hs, hfx⟩ := hx'
  apply Or.inr
  apply ht
  intro g hg ht
  have : f x * g x = 0 := by
    apply hx _ (RegFn.mul hf hg)
    rintro y (hy | hy)
    · exact mul_eq_zero_of_left (hs y hy) _
    · exact mul_eq_zero_of_right _ (ht y hy)
  exact (mul_eq_zero.mp this).resolve_left hfx

lemma zclosure_union : zclosure (s ∪ t) = zclosure s ∪ zclosure t := by
  apply Set.Subset.antisymm
  · exact zclosure_minimal (Set.union_subset_union subset_zclosure subset_zclosure)
      (zclosed_zclosure.union zclosed_zclosure)
  exact Set.union_subset
    (zclosure_mono Set.subset_union_left) (zclosure_mono Set.subset_union_right)

lemma zclosed_zero {f : GL n ℂ → ℂ} (hf : f ∈ regGL n) :
    ZClosed {x | f x = 0} :=
  fun _ hx => hx f hf (fun _ hy => hy)

lemma zclosed_eq {f g : GL n ℂ → ℂ} (hf : f ∈ regGL n) (hg : g ∈ regGL n) :
    ZClosed {x | f x = g x} := by
  simpa only [sub_eq_zero] using zclosed_zero (RegFn.sub hf hg)

lemma eqOn_zclosure {f g : GL n ℂ → ℂ} (hf : f ∈ regGL n) (hg : g ∈ regGL n)
    (h : Set.EqOn f g s) : Set.EqOn f g (zclosure s) :=
  zclosure_minimal h (zclosed_eq hf hg)

lemma ZClosed.singleton (x : GL n ℂ) : ZClosed ({x} : Set (GL n ℂ)) := by
  intro y hy
  rw [Set.mem_singleton_iff]
  apply Units.ext
  ext i j
  exact eqOn_zclosure (regGL_entry i j) (RegFn.const (x.val i j))
    (by simp [Set.EqOn]) hy

lemma ZClosed.isClosed (hs : ZClosed s) : IsClosed s := by
  apply isClosed_of_closure_subset
  apply Set.Subset.trans _ hs
  intro x hx f hf h
  exact closure_minimal (t := {x | f x = 0}) h
    (isClosed_eq (continuous_of_mem_regGL hf) continuous_const) hx

lemma ZClosed.preimage {φ : GL m ℂ → GL n ℂ}
    (hs : ZClosed s) (h : regAlong φ ≤ regGL m) :
    ZClosed (φ ⁻¹' s) :=
  fun _ hx => hs (fun _ hf hv =>
    hx _ (h (regGL_comp φ hf)) (fun y hy => hv (φ y) hy))

lemma ZClosed.preimage_mul_left (hs : ZClosed s) (g : GL n ℂ) :
    ZClosed ((g * ·) ⁻¹' s) :=
  hs.preimage (regAlong_mul_le (regAlong_const_le g _) le_rfl)

lemma ZClosed.preimage_mul_right (hs : ZClosed s) (g : GL n ℂ) :
    ZClosed ((· * g) ⁻¹' s) :=
  hs.preimage (regAlong_mul_le le_rfl (regAlong_const_le g _))

lemma ZClosed.preimage_inv (hs : ZClosed s) : ZClosed ((·⁻¹) ⁻¹' s) :=
  hs.preimage (regAlong_inv id).le

end

/-! ## Subgroup closure `zcl` -/

lemma mem_zcl {x : GL n ℂ} : x ∈ zcl N ↔ x ∈ zclosure (N : Set (GL n ℂ)) := by
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem => assumption
    | one => exact subset_zclosure N.one_mem
    | mul x y _ _ hx hy =>
      intro f hf h
      exact hx _ (regGL_mul_right y hf) fun a ha =>
        hy _ (regGL_mul_left a hf) fun b hb =>
          h _ (N.mul_mem ha hb)
    | inv x _ hx =>
      intro f hf h
      exact hx _ (regGL_inv hf) fun a ha => h _ (N.inv_mem ha)
  · exact fun hx => Subgroup.subset_closure hx

lemma coe_zcl : (zcl N : Set (GL n ℂ)) = zclosure N :=
  Set.ext fun _ => mem_zcl

lemma le_zcl : N ≤ zcl N :=
  fun _ hx => mem_zcl.mpr (subset_zclosure hx)

lemma zclosed_zcl : ZClosed (zcl N : Set (GL n ℂ)) := by
  rw [coe_zcl]
  exact zclosed_zclosure

lemma zcl_minimal {N' : Subgroup (GL n ℂ)} (h : N ≤ N')
    (h' : ZClosed (N' : Set (GL n ℂ))) : zcl N ≤ N' :=
  fun _ hx => zclosure_minimal h h' (mem_zcl.mp hx)

lemma zcl_mono {N' : Subgroup (GL n ℂ)} (h : N ≤ N') :
    zcl N ≤ zcl N' :=
  zcl_minimal (h.trans le_zcl) zclosed_zcl

lemma ZClosed.zcl_eq (h : ZClosed (N : Set (GL n ℂ))) :
    zcl N = N :=
  le_antisymm (zcl_minimal le_rfl h) le_zcl

lemma ZClosed.zero (h : ZClosed (N : Set (GL n ℂ))) {f : N → ℂ} (hf : f ∈ reg N) :
    ZClosed (Subtype.val '' {x | f x = 0}) := by
  obtain ⟨F, hF, hF'⟩ := mem_reg_iff.mp hf
  have : Subtype.val '' {x | f x = 0} = N.carrier ∩ {x | F x = 0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, (hF' y).trans hy⟩
    · rintro ⟨hx, hFx⟩
      exact ⟨⟨x, hx⟩, (hF' _).symm.trans hFx, rfl⟩
  rw [this]
  exact h.inter (zclosed_zero hF)

lemma ZClosed.eq (h : ZClosed (N : Set (GL n ℂ))) {f g : N → ℂ}
    (hf : f ∈ reg N) (hg : g ∈ reg N) :
    ZClosed (Subtype.val '' {x | f x = g x}) := by
  simpa only [sub_eq_zero] using h.zero (RegFn.sub hf hg)

lemma ZClosed.preimage_subgroup (hM : ZClosed (M : Set (GL m ℂ))) {s : Set (GL n ℂ)}
    (hs : ZClosed s) {φ : M → GL n ℂ} (hφ : regAlong φ ≤ reg M) :
    ZClosed (Subtype.val '' (φ ⁻¹' s)) := by
  intro x hx
  have hm : x ∈ M := zclosure_minimal (by rintro _ ⟨y, -, rfl⟩; exact y.property) hM hx
  refine ⟨⟨x, hm⟩, hs ?_, rfl⟩
  intro f hf hv
  obtain ⟨F, hF, hF'⟩ := mem_reg_iff.mp (hφ (regGL_comp _ hf))
  rw [← hF']
  exact hx _ hF (by rintro _ ⟨y, hy, rfl⟩; rw [hF']; exact hv _ hy)

/-! ## Density -/

lemma zdense_iff {s : Set N} :
    ZDense N s ↔ (N : Set (GL n ℂ)) ⊆ zclosure (Subtype.val '' s) := by
  constructor
  · intro h x hx f hf hv
    exact h _ (regGL_restrict N hf) (fun y hy => hv _ ⟨y, hy, rfl⟩) ⟨x, hx⟩
  · intro h f hf hv x
    obtain ⟨F, hF, hF'⟩ := mem_reg_iff.mp hf
    rw [← hF']
    exact h x.property F hF (by rintro _ ⟨y, hy, rfl⟩; rw [hF']; exact hv y hy)

lemma zdense_range_iff {φ : S → N} :
    ZDense N (Set.range φ) ↔ (N : Set (GL n ℂ)) ⊆ zclosure (Set.range (fun x => (φ x).val)) := by
  rw [zdense_iff, ← Set.range_comp]
  rfl

lemma ZDense.mono {s t : Set N} (hs : ZDense N s) (h : s ⊆ t) : ZDense N t :=
  fun f hf hv => hs f hf (fun x hx => hv x (h hx))

lemma ZDense.ext {s : Set N} (hs : ZDense N s)
    {f g : N → ℂ} (hf : f ∈ reg N) (hg : g ∈ reg N) (he : ∀ x ∈ s, f x = g x) : f = g :=
  funext fun x =>
    sub_eq_zero.mp (hs _ (RegFn.sub hf hg) (fun y hy => sub_eq_zero.mpr (he y hy)) x)

lemma ZDense.ext_range {φ : T → N} (h : ZDense N (Set.range φ))
    {f g : N → ℂ} (hf : f ∈ reg N) (hg : g ∈ reg N)
    (he : ∀ x, f (φ x) = g (φ x)) : f = g :=
  h.ext hf hg (by rintro _ ⟨x, rfl⟩; exact he x)

lemma zdense_range_id : ZDense N (Set.range (fun x => x)) :=
  fun _ _ hv x => hv x ⟨_, rfl⟩

lemma ZDense.of_dense {s : Set N} (hs : Dense s) : ZDense N s :=
  fun _ hf hv _ => closure_minimal
    (fun x hx => hv x hx)
    (isClosed_eq (continuous_of_mem_reg hf) continuous_const) (hs _)

lemma ZDense.comp {φ : M → N} {ψ : S → M} (h : ZDense N (Set.range φ))
    (hp : RegularMap φ) (h' : ZDense M (Set.range ψ)) :
    ZDense N (Set.range (fun x => φ (ψ x))) := by
  intro f hf hv
  apply h f hf
  rintro _ ⟨x, rfl⟩
  exact h' _ (hp f hf) (by rintro _ ⟨y, rfl⟩; exact hv _ ⟨y, rfl⟩) x

lemma zdense_inclusion_iff {N' : Subgroup (GL n ℂ)} (h : N' ≤ N) :
    ZDense N (Set.range (Subgroup.inclusion h)) ↔ N ≤ zcl N' := by
  rw [zdense_range_iff]
  change _ ⊆ zclosure (Set.range (fun x : N' => x.val)) ↔ _
  have e : Set.range (fun x : N' => x.val) = (N' : Set (GL n ℂ)) := Subtype.range_val
  rw [e]
  rw [← coe_zcl]
  rfl

lemma zdense_zcl : ZDense (zcl N) (Set.range (Subgroup.inclusion le_zcl)) :=
  (zdense_inclusion_iff le_zcl).mpr le_rfl

variable {G : Type} [Group G]

/-- A homomorphism into the Zariski closure of its range. -/
abbrev zfactor (φ : G →* GL n ℂ) : G →* zcl φ.range :=
  φ.codRestrict _ (fun g => le_zcl ⟨g, rfl⟩)

lemma zdense_zfactor (φ : G →* GL n ℂ) :
    ZDense (zcl φ.range) (Set.range (zfactor φ)) := by
  rw [zdense_range_iff, coe_zcl]
  exact Set.Subset.rfl

/-! ## Character kernels -/

lemma charKer_le (χ : N →* ℂ) : charKer χ ≤ N :=
  Subgroup.map_subtype_le χ.ker

lemma val_mem_charKer {χ : N →* ℂ} {x : N} : x.val ∈ charKer χ ↔ χ x = 1 :=
  Subgroup.mem_map_iff_mem N.subtype_injective

lemma charKer_subgroupOf (χ : N →* ℂ) : (charKer χ).subgroupOf N = χ.ker :=
  Subgroup.ext fun _ => val_mem_charKer

lemma ZClosed.charKer (h : ZClosed (N : Set (GL n ℂ)))
    {χ : N →* ℂ} (hχ : ⇑χ ∈ reg N) :
    ZClosed (charKer χ : Set (GL n ℂ)) :=
  h.eq hχ (RegFn.const 1)

/-! ## Accessors -/

lemma IsReductive.zclosed (h : IsReductive N) : ZClosed (N : Set (GL n ℂ)) := h.1

lemma IsMaxCompact.le {U : Subgroup (GL n ℂ)} (h : IsMaxCompact N U) : U ≤ N := h.1

lemma IsMaxCompact.isCompact {U : Subgroup (GL n ℂ)} (h : IsMaxCompact N U) :
    IsCompact (U : Set (GL n ℂ)) := h.2.1

lemma IsMaxCompact.compactSpace {U : Subgroup (GL n ℂ)} (h : IsMaxCompact N U) :
    CompactSpace U := isCompact_iff_compactSpace.mp h.isCompact

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
