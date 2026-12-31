module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd

/-!
# How to calculate a box integral

* Evaluate midpoint (resp. lattice) sums on representatives.
* Since the continuous box uses one fixed choice of representatives but in
  a calculation we may have any representatives of the endpoints, we prove
  invariance. For lattice boxes the issue doesn't arise since integer
  representatives are exact.
* Product, reindexing, some affine identities, lattice identities.
* Compactness and finiteness.

This and the subsequent proof files establish the results promised at the
integration API cuts. We use the generic integration theory.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.IntegrationProof

set_option autoImplicit false

public section
noncomputable section
open scoped FastAdd

section
open Ultra ZBox

/-! ## Raw midpoint sums -/

section

@[expose] def tick (n : ℕ) (j : Fin n) : ℝ :=
  ((j : ℕ) + 1/2 : ℝ) / n

theorem tick_mem (n : ℕ) (j : Fin n) : tick n j ∈ Set.Icc (0:ℝ) 1 := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Fin.pos j)
  have h : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
  unfold tick
  exact ⟨by positivity, (div_le_one hn).mpr ((add_le_add le_rfl (by norm_num)).trans h)⟩

variable {ι : Type} [Fintype ι]

@[expose] def width (u v : ι → ℝ) : ℝ :=
  ∏ i, (v i - u i)

omit [Fintype ι] in
@[expose] def affine (u v t : ι → ℝ) : ι → ℝ :=
  fun i => u i + (v i - u i) * t i

omit [Fintype ι] in
theorem raw_mem {u v x : ι → ℝ} :
    x ∈ Set.uIcc u v ↔ ∀ i, x i ∈ Set.uIcc (u i) (v i) :=
  ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

theorem between (a b : ℝ) {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) :
    a + (b - a) * t ∈ Set.uIcc a b := by
  rcases le_total a b with h' | h'
  · rw [Set.uIcc_of_le h']
    have h' := sub_nonneg.mpr h'
    exact ⟨le_add_of_nonneg_right (mul_nonneg h' h.1),
      add_le_of_le_sub_left (mul_le_of_le_one_right h' h.2)⟩
  · rw [Set.uIcc_of_ge h']
    have h' := sub_nonpos.mpr h'
    exact ⟨sub_le_iff_le_add'.mp ((mul_one _).symm.le.trans (mul_le_mul_of_nonpos_left h.2 h')),
      add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg h' h.1)⟩

theorem midpoint_sub (n : ℕ) (u v : ι → ℝ) :
    (midpointRule n u v).set ⊆ Set.uIcc u v := by
  rintro _ ⟨j, _, rfl⟩
  exact raw_mem.mpr fun i => between _ _ (tick_mem n (j i))

theorem midpoint_signed (n : ℕ) (u v : ι → ℝ) :
    (midpointRule n u v).Signed :=
  (le_total 0 _).imp (fun h _ _ => h) (fun h _ _ => h)

theorem midpoint_mass {n : ℕ} (hn : 0 < n) (u v : ι → ℝ) :
    (midpointRule n u v).mass = width u v := by
  classical
  change (∑ _ : ι → Fin n, ∏ i, ((v i - u i) / (n:ℝ))) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  exact mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_pos.mpr hn).ne')

variable {S : Type} [AddCommGroup S] [Module ℝ S]

open Classical in
theorem midpoint_eval (n : ℕ) (u v : ι → ℝ) (g : (ι → ℝ) → S) :
    (midpointRule n u v).eval g =
    ∑ j : ι → Fin n, (∏ i, ((v i - u i) / (n:ℝ))) • g (affine u v (fun i => tick n (j i))) :=
  rfl

theorem midpoint_unit (n : ℕ) (u v : ι → ℝ) (g : (ι → ℝ) → S) :
    (midpointRule n u v).eval g =
    width u v • (midpointRule n 0 1).eval (fun x => g (affine u v x)) := by
  have ha (x : ι → ℝ) : affine 0 1 x = x :=
    funext fun i => show 0 + (1 - 0) * x i = x i by rw [sub_zero, one_mul, zero_add]
  rw [midpoint_eval, midpoint_eval, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [ha, smul_smul, width, ← Finset.prod_mul_distrib]
  simp only [Pi.zero_apply, Pi.one_apply, sub_zero, mul_one_div]

end

variable [Zoom]

theorem mesh_fine : Fine mesh := by
  obtain ⟨η, hη, hp⟩ := Render.flat_overspill (fun η => 0 < η) (fun _ => .of_forall (stepR_pos _))
  obtain ⟨n, hn⟩ := ev_exists.mp (hp.mono fun h => exists_nat_one_div_lt h)
  refine Classical.epsilon_spec (show ∃ m : Hy ℕ, Fine m from ⟨n+1, .of_forall (Nat.succ_pos _),
    hη.of_bound (.of_abs_le ?_)⟩)
  exact hn.mono fun h => by
    rw [Nat.cast_add, Nat.cast_one, abs_of_nonneg (by positivity : 0 ≤ 1 / ((n:ℝ) + 1))]
    exact h.le.trans (le_abs_self _)

theorem mesh_pos : Ev (0 < mesh) := mesh_fine.1

/-! ## Coordinates -/

theorem reads_prod {ι : Type} {f : ι → K} {g : Hy (ι → ℝ)}
    (h : ∀ i, Reads (f i) (g i)) (s : Finset ι) :
    Reads (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact .one
  | insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

open Cart (Index coord)

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {R S : Type} [AddCommGroup S] [Module ℝ S] [Reps B S] [RepsCart B S]

@[expose] def CModels (f : A → B) (g : Hy ((Index A → ℝ) → S)) (s : Set A) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y : Hy (Index A → ℝ)⦄, Reads (coord x) y → Reads (f x) (g y)

theorem ofRule_reads [GenericTheory] {s : Set A} {q : Hy (Rule (Index A → ℝ))}
    (hq : Rule.Valid (coord.symm ⁻¹' s) q)
    {f : A → B} {g : Hy ((Index A → ℝ) → S)} (h : CModels f g s) :
    Reads (integralZ (ofRule s q) f) (Rule.eval q g) := by
  refine hq.samples.reads (f := fun x => f (coord.symm x)) ?_
  intro x hx y hy
  exact h hx (by rw [LinearEquiv.apply_symm_apply]; exact hy)

theorem ofRule_mass [GenericTheory] {s : Set A} {q : Hy (Rule (Index A → ℝ))}
    (hq : Rule.Valid (coord.symm ⁻¹' s) q) :
    Reads (ofRule s q).mass (Rule.mass q) :=
  hq.samples.mass

section
variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem ofRule_finite [GenericTheory] {s : Set A} {q : Hy (Rule (Index A → ℝ))}
    (hq : Rule.Valid (coord.symm ⁻¹' s) q) (hc : CompactZ (coord.symm ⁻¹' s)) :
    (ofRule s q).Finite := by
  have := hq.finite hc
  have hl := (Cart.reindex_coord (A:=A)).symm.lifts.mono (Set.subset_univ (coord.symm ⁻¹' s))
  refine MeasureZ.finite_map _ hl ?_
  have := hc.image hl
  rw [Set.image_preimage_eq s coord.symm.surjective] at this
  exact this

theorem reads_decoord {x : A} {y : Hy (Index A → ℝ)} (h : Reads (coord x) y) :
    Reads x ((RepsCart.coord (A:=A)).symm y) := by
  refine RepsCart.reads_coord.mp ?_
  exact h.congr (.of_forall (LinearEquiv.apply_symm_apply _ _).symm)

omit [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem c_models {f : A → B} {g : Hy (R → S)} {s : Set A} (h : ModelsOn f g s) :
    CModels f (fun x => g ((RepsCart.coord (A:=A)).symm x)) s :=
  fun _ hx _ hy => h hx (reads_decoord hy)

theorem c_model {f : A → B} {s : Set A} (h : LiftsOn f s) :
    ∃ g : Hy ((Index A → ℝ) → S), CModels f g s :=
  let ⟨_, h⟩ := h
  ⟨_, c_models h⟩

theorem CModels.lifts {f : A → B} {s : Set A} {g : Hy ((Index A → ℝ) → S)}
    (h : CModels f g s) : LiftsOn f s :=
  ⟨fun x => g (RepsCart.coord (A:=A) x), fun _ hx _ hy => h hx (RepsCart.reads_coord.mpr hy)⟩

end

/-! ## Compact continuous boxes -/

theorem recover_icc {a b : K} {u v y : Hy ℝ}
    (hu : Reads a u) (hv : Reads b v) (hy : Ev (y ∈ Set.Icc u v)) :
    ∃ x ∈ Set.Icc a b, Reads x y := by
  have hm : Moderate y := by
    refine (hu.abs.max hv.abs).moderate.of_bound (.of_abs_le (hy.mono ?_))
    intro _ h
    refine (abs_le'.mpr ⟨?_, ?_⟩).trans (le_abs_self (max |u| |v|))
    · exact le_max_of_le_right (h.2.trans (le_abs_self v))
    · exact le_max_of_le_left ((neg_le_neg h.1).trans (neg_le_abs u))
  obtain ⟨x, hx⟩ := hm.exists_value
  exact ⟨x, ⟨hu.le hx (hy.mono fun h => h.1), hx.le hv (hy.mono fun h => h.2)⟩, hx⟩

theorem recover_uicc {a b : K} {u v y : Hy ℝ}
    (hu : Reads a u) (hv : Reads b v) (hy : Ev (y ∈ Set.uIcc u v)) :
    ∃ x ∈ Set.uIcc a b, Reads x y :=
  recover_icc (hu.min hv) (hu.max hv) hy

@[expose] def clamp (a b x : ℝ) := max (min a b) (min (max a b) x)

omit [Zoom] in
theorem clamp_mem (a b x : ℝ) : clamp a b x ∈ Set.uIcc a b :=
  ⟨le_max_left _ _, max_le ((min_le_left _ _).trans (le_max_left _ _)) (min_le_left _ _)⟩

theorem reads_clamp {a b x : K} {u v y : Hy ℝ}
    (hu : Reads a u) (hv : Reads b v) (hy : Reads x y) (hx : x ∈ Set.uIcc a b) :
    Reads x (clamp u v y) := by
  have h := (hu.min hv).max ((hu.max hv).min hy)
  rw [min_eq_right hx.2, max_eq_right hx.1] at h
  exact h

variable {a b : A} {f : A → B}

section Midpoint
variable {u v : Hy (Index A → ℝ)}

theorem raw_model (hu : Reads (coord a) u) (hv : Reads (coord b) v) :
    CompactModel (coord.symm ⁻¹' Cart.uIcc a b) (Set.uIcc u v) := by
  constructor
  · intro y hy
    choose x hx hr using fun i =>
      recover_uicc (hu i) (hv i) (hy.mono fun h => raw_mem.mp h i)
    refine ⟨x, fun i => ?_, hr⟩
    rw [LinearEquiv.apply_symm_apply]
    exact hx i
  · intro x hx
    refine ⟨fun i => clamp (u i) (v i) (rep x i),
      .of_forall (raw_mem.mpr fun i => clamp_mem _ _ _),
      fun i => reads_clamp (hu i) (hv i) ((Reads.rep x) i) ?_⟩
    simpa only [LinearEquiv.apply_symm_apply] using hx i

theorem reads_affine (hu : Reads (coord a) u) (hv : Reads (coord b) v)
    {x : A} {y : Hy (Index A → ℝ)} (hy : Reads (coord x) y) :
    Reads (coord (Cart.boxMap a b x)) (affine u v y) := by
  intro i
  rw [Cart.coord_boxMap]
  exact (hu i).add (((hv i).sub (hu i)).mul (hy i))

omit [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup S] [Module ℝ S] [RepsCart B S] in
theorem CModels.affine (hu : Reads (coord a) u) (hv : Reads (coord b) v)
    {g : Hy ((Index A → ℝ) → S)} (hf : CModels f g (boxZ a b).set) :
    CModels (fun x => f (Cart.boxMap a b x)) (fun y => g (affine u v y)) unitZ.set :=
  fun _ hx _ hy => hf (Cart.mapsTo_boxMap a b hx) (reads_affine hu hv hy)

theorem reads_czero : Reads (coord (0 : A)) 0 := by rw [LinearEquiv.map_zero]; exact .zero

theorem reads_cone : Reads (coord (Cart.one : A)) 1 := by
  intro i; rw [Cart.coord_one]; exact .one

/-! ## Midpoint samples -/

section
variable [Fintype (Index A)]

theorem reads_width (hu : Reads (coord a) u) (hv : Reads (coord b) v) :
    Reads (Cart.content a b) (width u v) := by
  rw [Cart.content_def]
  exact reads_prod (fun i => (hv i).sub (hu i)) _

theorem reads_mid_mass (hu : Reads (coord a) u) (hv : Reads (coord b) v) :
    Reads (Cart.content a b) (Rule.mass (midpointRule mesh u v)) :=
  (reads_width hu hv).congr (mesh_pos.mono fun h => (midpoint_mass h ..).symm)

theorem mid_valid (hu : Reads (coord a) u) (hv : Reads (coord b) v) :
    Rule.Valid (coord.symm ⁻¹' Cart.uIcc a b) (midpointRule mesh u v) where
  signed := .of_forall (midpoint_signed ..)
  nodes hy := (raw_model hu hv).sound (hy.mono fun h => midpoint_sub _ _ _ h)
  mass := (reads_mid_mass hu hv).moderate

private theorem mid_invariant [GenericTheory]
    (hu : Reads (coord a) u) (hv : Reads (coord b) v)
    {g : Hy ((Index A → ℝ) → S)} (hf : CModels f g (boxZ a b).set) :
    Reads
      (Cart.content a b • integralZ (ofRule unitZ.set (midpointRule mesh 0 1))
        (fun x => f (Cart.boxMap a b x)))
      (Rule.eval (midpointRule mesh u v) g) :=
  ((reads_width hu hv).smul (ofRule_reads (mid_valid reads_czero reads_cone)
    (hf.affine hu hv))).congr (.of_forall (midpoint_unit ..).symm)

end

variable [GenericTheory]

private theorem via_eq (a b : A) : boxZ a b = viaRule a b := by
  let := Fintype.ofFinite (Index A)
  exact ZBox.box_eq a b ((ofRule_mass (mid_valid (.rep _) (.rep _))).uniq
    (reads_mid_mass (.rep _) (.rep _)))

theorem finite_boxZ [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    (a b : A) : (boxZ a b).Finite := by
  let := Fintype.ofFinite (Index A)
  rw [via_eq]
  exact ofRule_finite (mid_valid (.rep _) (.rep _)) ⟨_, raw_model (.rep _) (.rep _)⟩

theorem finite_unitZ [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] :
    (unitZ : MeasureZ A).Finite := finite_boxZ ..

attribute [scoped instance high] finite_boxZ finite_unitZ

/-- Box evaluation by midpoint rule, for arbitrary representatives of
the endpoints. The model hypothesis uses the coordinate representation. -/
theorem reads_mid [inst : Fintype (Index A)]
    (hu : Reads (coord a) u) (hv : Reads (coord b) v)
    {g : Hy ((Index A → ℝ) → S)} (hf : CModels f g (boxZ a b).set) :
    Reads (integralZ (boxZ a b) f) (Rule.eval (midpointRule mesh u v) g) := by
  obtain rfl := Subsingleton.elim inst (Fintype.ofFinite (Index A))
  let := Fintype.ofFinite (Index A)
  have e := (ofRule_reads (mid_valid (.rep _) (.rep _)) hf).uniq
    (mid_invariant (.rep _) (.rep _) hf)
  rw [via_eq]
  change integralZ (viaRule a b) f = _ at e
  rw [e]
  exact mid_invariant hu hv hf

variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem boxZ_eq_unitZ (hf : LiftsOn f (boxZ a b).set) :
    integralZ (boxZ a b) f =
    Cart.content a b • ∫ᶻ x, f (Cart.boxMap a b x) ∂unitZ := by
  let := Fintype.ofFinite (Index A)
  obtain ⟨_, hf⟩ := c_model hf
  have hu := Reads.rep (coord a)
  have hv := Reads.rep (coord b)
  exact (reads_mid hu hv hf).eq
    ((reads_width hu hv).smul (reads_mid reads_czero reads_cone (hf.affine hu hv)))
    (.of_forall (midpoint_unit ..))

theorem liftsOn_boxZ {α T : Type} [Reps α T]
    {s : Set α} {a b : α → A} {f : α → A → B}
    (ha : LiftsOn a s) (hb : LiftsOn b s)
    (hf : LiftsOn (Function.uncurry f) {z | z.1 ∈ s ∧ z.2 ∈ (boxZ (a z.1) (b z.1)).set}) :
    LiftsOn (fun t => integralZ (boxZ (a t) (b t)) (f t)) s := by
  let := Fintype.ofFinite (Index A)
  obtain ⟨u, hu⟩ := ha.coord
  obtain ⟨v, hv⟩ := hb.coord
  obtain ⟨g, hg⟩ := hf
  refine ⟨fun t => (midpointRule mesh (u t) (v t)).eval
    (fun y => g (t, (RepsCart.coord (A:=A)).symm y)), ?_⟩
  intro t ht y hy
  refine reads_mid (hu ht hy) (hv ht hy) ?_
  intro x hx z hz
  exact hg (a := (t,x)) ⟨ht, hx⟩ (hy.pair (reads_decoord hz))

end Midpoint

/-! ## Grid box representatives

Round endpoints **symbolically** (not on raw representatives). Thereafter
the raw lattice box has no endpoint ambiguity at all.
-/

omit [Zoom] in
theorem ev_all {ι : Type} [Finite ι] {P : Hy (ι → Prop)} (h : ∀ i, Ev (P i)) :
    Ev (∀ i, P i) := by
  apply (Filter.eventually_all (p := fun i j => @P j i)).mpr
  exact h

@[expose] def ceilK (x : K) : K := -(-x).floor

theorem ceil_le_iff {x y : K} (hy : IntK y) : ceilK x ≤ y ↔ x ≤ y := by
  rw [ceilK, neg_le, hy.neg.le_floor_iff, neg_le_neg_iff]

theorem ceil_int (x : K) : IntK (ceilK x) := (IntK.floor _).neg

theorem floor_eq {x : K} (hx : IntK x) : x.floor = x :=
  le_antisymm x.floor_le (hx.le_floor_iff.mpr le_rfl)

theorem ceil_eq {x : K} (hx : IntK x) : ceilK x = x := by
  rw [ceilK, floor_eq hx.neg, neg_neg]

theorem reads_round {x : K} {y : Hy ℝ} (hx : IntK x) (hy : Reads x y) :
    Reads x (↑(round y)) := by
  obtain ⟨z, hz⟩ := hx
  have hp : Reads ((1:K)/2) ((1:ℝ)/2) := by
    simpa only [map_div₀, map_one, map_ofNat] using Reads.real (1/2)
  have hp' : 0 < (1:K)/2 := one_half_pos
  have hl := (hz.sub hp).ev_lt hy (sub_lt_self _ hp')
  have hu := hy.ev_lt (hz.add hp) (lt_add_of_pos_right _ hp')
  exact hz.congr ((hl.and hu).mono fun h => by rw [round_eq_iff.mpr ⟨h.1.le,h.2⟩])

@[expose] def castPi {ι : Type} (x : ι → ℤ) : ι → ℝ := fun i => x i

@[expose] def roundPi {ι : Type} (x : ι → ℝ) : ι → ℤ := fun i => round (x i)

omit [Zoom] in
theorem roundPi_cast {ι : Type} (x : ι → ℤ) : roundPi (castPi x) = x :=
  funext fun i => round_intCast (x i)

@[expose] def ZReads (x : A) (y : Hy (Index A → ℤ)) : Prop :=
  ∀ i, Reads (coord x i) (↑(y i))

variable {u v y : Hy (Index A → ℤ)} {x : A}

theorem zround {y : Hy (Index A → ℝ)} (hx : CartInt x) (hy : Reads (coord x) y) :
    ZReads x (roundPi y) :=
  fun i => reads_round (hx i) (hy i)

theorem zrep (hx : CartInt x) : ∃ y : Hy (Index A → ℤ), ZReads x y :=
  ⟨_, zround hx (.rep _)⟩

theorem ZReads.reads (h : ZReads x y) : Reads (coord x) (castPi y) := h

theorem ZReads.int (h : ZReads x y) : CartInt x :=
  fun i => ⟨_, h i⟩

theorem ZReads.uniq (h : ZReads x u) (h' : ZReads x v) : Ev (u = v) :=
  (ev_all fun i => ((h i).eq_int_iff (h' i)).mp rfl).mono fun h => funext h

theorem ZReads.inj (h : ZReads a u) (h' : ZReads b v) (e : Ev (u = v)) : a = b :=
  coord.injective (h.reads.eq h'.reads (e.mono fun h => congrArg castPi h))

structure Ends (a b : A) (u v : Hy (Index A → ℤ)) : Prop where
  lo (i : Index A) : Reads (ceilK (coord a i)) (↑(u i))
  hi (i : Index A) : Reads (coord b i).floor (↑(v i))

theorem ends_exact (hu : ZReads a u) (hv : ZReads b v) : Ends a b u v where
  lo i := by rw [ceil_eq (hu.int i)]; exact hu i
  hi i := by rw [floor_eq (hv.int i)]; exact hv i

theorem reads_floor (x : K) : Reads x.floor (↑(rawFloor x)) :=
  (show ∃ z : Hy ℤ, Reads x.floor (↑z) from IntK.floor x).choose_spec

@[expose] def loRep (a : A) : Hy (Index A → ℤ) := fun i => -rawFloor (-(coord a i))
@[expose] def hiRep (a : A) : Hy (Index A → ℤ) := fun i => rawFloor (coord a i)

theorem ends (a b : A) : Ends a b (loRep a) (hiRep b) where
  lo _ := (reads_floor _).neg.congr (.of_forall (Int.cast_neg _).symm)
  hi _ := reads_floor _

namespace Ends

theorem uniq {u' v' : Hy (Index A → ℤ)} (h : Ends a b u v) (h' : Ends a b u' v') :
    Ev (u = u' ∧ v = v') :=
  ((ev_all fun i => ((h.lo i).eq_int_iff (h'.lo i)).mp rfl).mono fun h => funext h).and
    ((ev_all fun i => ((h.hi i).eq_int_iff (h'.hi i)).mp rfl).mono fun h => funext h)

theorem mem_iff (h : Ends a b u v) (hy : ZReads x y) :
    x ∈ (gridBoxZ a b).set ↔ Ev (y ∈ Set.Icc u v) := by
  have hlo (i) : coord a i ≤ coord x i ↔ Ev (u i ≤ y i) :=
    (ceil_le_iff (hy.int i)).symm.trans ((h.lo i).le_int_iff (hy i))
  have hhi (i) : coord x i ≤ coord b i ↔ Ev (y i ≤ v i) :=
    (hy.int i).le_floor_iff.symm.trans ((hy i).le_int_iff (h.hi i))
  exact ⟨fun hx => (ev_all fun i => (hlo i).mp (hx.2.1 i)).and
      (ev_all fun i => (hhi i).mp (hx.2.2 i)),
    fun e => ⟨hy.int, fun i => (hlo i).mpr (e.mono fun h => h.1 i),
      fun i => (hhi i).mpr (e.mono fun h => h.2 i)⟩⟩

theorem recover (h : Ends a b u v) (hy : Ev (y ∈ Set.Icc u v)) :
    ∃ x ∈ (gridBoxZ a b).set, ZReads x y := by
  choose z _ hz using fun i => recover_icc (h.lo i) (h.hi i) (y:=↑(y i))
    (hy.mono fun h => ⟨Int.cast_le.mpr (h.1 i), Int.cast_le.mpr (h.2 i)⟩)
  have hz' : ZReads (coord.symm z) y := by
    intro i; rw [LinearEquiv.apply_symm_apply]; exact hz i
  exact ⟨_, (h.mem_iff hz').mpr hy, hz'⟩

end Ends

omit [Zoom] in
theorem lattice_set {ι : Type} [Fintype ι] (u v : ι → ℤ) :
    (latticeRule u v).set = castPi '' Set.Icc u v := by
  classical
  change castPi '' (Finset.Icc u v : Set (ι → ℤ)) = _
  rw [Finset.coe_Icc]

omit [Zoom] in
theorem lattice_mass {ι : Type} [Fintype ι] (u v : ι → ℤ) :
    (latticeRule u v).mass = ∏ i, max 0 ((v i : ℝ) + 1 - u i) := by
  classical
  change ∑ _ ∈ Finset.Icc u v, (1:ℝ) = _
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Pi.card_Icc, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Int.card_Icc, ← Int.cast_natCast, Int.ofNat_toNat, Int.cast_max, Int.cast_sub,
    Int.cast_add, Int.cast_one, Int.cast_zero, max_comm]

namespace Ends

variable [Fintype (Index A)]

theorem model (h : Ends a b u v) :
    CompactModel (coord.symm ⁻¹' gridSet a b) (Rule.set (latticeRule u v)) := by
  constructor
  · intro z hz
    obtain ⟨y, hy⟩ := ev_exists.mp (hz.mono fun h => (lattice_set _ _).subset h)
    obtain ⟨x, hx, hr⟩ := h.recover hy.left
    exact ⟨coord x, show coord.symm (coord x) ∈ gridSet a b by
      rw [LinearEquiv.symm_apply_apply]; exact hx, hr.reads.congr hy.right⟩
  · intro z hz
    obtain ⟨y, hy⟩ := zrep hz.1
    have e := (h.mem_iff hy).mp hz
    exact ⟨_, e.mono fun h => (lattice_set _ _).symm.subset ⟨_, h,rfl⟩,
      by simpa only [LinearEquiv.apply_symm_apply] using hy.reads⟩

theorem mass (h : Ends a b u v) :
    Reads (∏ i, max 0 ((coord b i).floor + (-(coord a i)).floor + 1)) (Rule.mass (latticeRule u v)) := by
  have hr (i) : Reads (max 0 ((coord b i).floor + (-(coord a i)).floor + 1))
      (max 0 ((v i : ℝ) + 1 - u i)) := by
    have e : (coord b i).floor + (-(coord a i)).floor + 1 =
        (coord b i).floor + 1 - ceilK (coord a i) := by
      rw [ceilK, sub_neg_eq_add, add_right_comm]
    rw [e]
    exact Reads.zero.max (((h.hi i).add .one).sub (h.lo i))
  exact (reads_prod hr _).congr (.of_forall (lattice_mass ..).symm)

theorem valid (h : Ends a b u v) :
    Rule.Valid (coord.symm ⁻¹' gridSet a b) (latticeRule u v) where
  signed := .of_forall (Or.inl (fun _ _ => zero_le_one))
  nodes := h.model.sound
  mass := h.mass.moderate

end Ends

/-! ## Lattice sampling -/

variable [GenericTheory]

theorem gridBoxZ_mass [inst : Fintype (Index A)] (a b : A) :
    (gridBoxZ a b).mass = ∏ i, max 0 ((coord b i).floor + (-(coord a i)).floor + 1) := by
  obtain rfl := Subsingleton.elim inst (Fintype.ofFinite (Index A))
  let := Fintype.ofFinite (Index A)
  rw [grid_eq]
  exact (ofRule_mass (ends a b).valid).uniq (ends a b).mass

theorem finite_gridBoxZ [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    (a b : A) : (gridBoxZ a b).Finite := by
  let := Fintype.ofFinite (Index A)
  rw [grid_eq]
  exact ofRule_finite (ends a b).valid ⟨_, (ends a b).model⟩

attribute [scoped instance high] finite_gridBoxZ

theorem reads_lattice [inst : Fintype (Index A)] (h : Ends a b u v)
    {g : Hy ((Index A → ℝ) → S)} (hf : CModels f g (gridBoxZ a b).set) :
    Reads (integralZ (gridBoxZ a b) f) (Rule.eval (latticeRule u v) g) := by
  obtain rfl := Subsingleton.elim inst (Fintype.ofFinite (Index A))
  let := Fintype.ofFinite (Index A)
  rw [grid_eq]
  exact (ofRule_reads (ends a b).valid hf).congr (((ends a b).uniq h).mono fun h =>
    congrArg (fun q => Rule.eval q g) (congrArg₂ latticeRule h.1 h.2))

omit [Zoom] [GenericTheory] in
theorem lattice_round {ι : Type} [Fintype ι] [inst : DecidableEq ι]
    (u v : ι → ℤ) (g : (ι → ℤ) → S) :
    (latticeRule u v).eval (fun x => g (roundPi x)) = ∑ i ∈ Finset.Icc u v, g i := by
  obtain rfl := Subsingleton.elim inst (fun _ _ => Classical.propDecidable _)
  classical
  change ∑ i ∈ Finset.Icc u v, (1:ℝ) • g (roundPi (castPi i)) = _
  simp only [roundPi_cast, one_smul]

@[expose] def ZModels (f : A → B) (g : Hy ((Index A → ℤ) → S)) (s : Set A) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y : Hy (Index A → ℤ)⦄, ZReads x y → Reads (f x) (g y)

section
omit [GenericTheory] [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable {s : Set A}

theorem CModels.z {g : Hy ((Index A → ℝ) → S)} (h : CModels f g s) :
    ZModels f (fun y => g (castPi y)) s :=
  fun _ hx _ hy => h hx hy.reads

theorem ZModels.c {g : Hy ((Index A → ℤ) → S)} (h : ZModels f g s) (hs : s ⊆ gridZ.set) :
    CModels f (fun y => g (roundPi y)) s :=
  fun _ hx _ hy => h hx (zround (hs hx) hy)

theorem z_model [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] (h : LiftsOn f s) :
    ∃ g : Hy ((Index A → ℤ) → S), ZModels f g s :=
  let ⟨_, h⟩ := c_model h
  ⟨_, h.z⟩

end

theorem reads_grid [Fintype (Index A)] [DecidableEq (Index A)] (h : Ends a b u v)
    {g : Hy ((Index A → ℤ) → S)} (hf : ZModels f g (gridBoxZ a b).set) :
    Reads (integralZ (gridBoxZ a b) f) (∑ i ∈ Finset.Icc u v, g i) :=
  (reads_lattice h (hf.c (fun _ hx => hx.1))).congr (.of_forall (lattice_round ..))

theorem liftsOn_gridBoxZ [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {α T : Type} [Reps α T] {s : Set α} {a b : α → A} {f : α → A → B}
    (ha : LiftsOn a s) (hb : LiftsOn b s)
    (hai : ∀ t ∈ s, CartInt (a t)) (hbi : ∀ t ∈ s, CartInt (b t))
    (hf : LiftsOn (Function.uncurry f) {z | z.1 ∈ s ∧ z.2 ∈ (gridBoxZ (a z.1) (b z.1)).set}) :
    LiftsOn (fun t => integralZ (gridBoxZ (a t) (b t)) (f t)) s := by
  let := Fintype.ofFinite (Index A)
  obtain ⟨u, hu⟩ := ha.coord
  obtain ⟨v, hv⟩ := hb.coord
  obtain ⟨g, hg⟩ := hf
  refine ⟨fun t => (latticeRule (roundPi (u t)) (roundPi (v t))).eval
    (fun y => g (t, (RepsCart.coord (A:=A)).symm y)), ?_⟩
  intro t ht y hy
  refine reads_lattice (ends_exact (zround (hai t ht) (hu ht hy)) (zround (hbi t ht) (hv ht hy))) ?_
  intro x hx z hz
  exact hg (a := (t,x)) ⟨ht, hx⟩ (hy.pair (reads_decoord hz))

end

open Ultra ZBox
open Cart (Index coord)

/-! ## Structured sampler identities -/

section Raw
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {S : Type} [AddCommGroup S] [Module ℝ S]

theorem mid_reindex (σ : κ ≃ ι) (n : ℕ) (u v : ι → ℝ) (g : (κ → ℝ) → S) :
    (midpointRule n u v).eval (fun x => g (x ∘ σ)) =
      (midpointRule n (u ∘ σ) (v ∘ σ)).eval g := by
  classical
  rw [midpoint_eval, midpoint_eval, ← σ.prod_comp]
  exact Fintype.sum_equiv (σ.symm.arrowCongr (.refl _)) _ _ (fun _ => rfl)

omit [Module ℝ S] in
theorem grid_reindex [DecidableEq ι] [DecidableEq κ]
    (σ : κ ≃ ι) (u v : ι → ℤ) (g : (κ → ℤ) → S) :
    ∑ x ∈ Finset.Icc u v, g (x ∘ σ) =
      ∑ x ∈ Finset.Icc (u ∘ σ) (v ∘ σ), g x := by
  refine Finset.sum_equiv (σ.symm.arrowCongr (.refl _)) (fun i => ?_) (fun _ _ => rfl)
  rw [Finset.mem_Icc, Finset.mem_Icc]
  exact and_congr σ.surjective.forall σ.surjective.forall

theorem mid_prod (n : ℕ) (u v : ι → ℝ) (w z : κ → ℝ) (g : (ι ⊕ κ → ℝ) → S) :
    (midpointRule n (Sum.elim u w) (Sum.elim v z)).eval g =
    (midpointRule n u v).eval (fun x =>
      (midpointRule n w z).eval (fun y => g (Sum.elim x y))) := by
  classical
  simp only [midpoint_eval, Finset.smul_sum, smul_smul]
  rw [← Fintype.sum_prod_type', Fintype.prod_sum_type]
  let : DecidableEq (ι ⊕ κ) := fun _ _ => Classical.propDecidable _
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ..) _ _ (fun j => ?_)
  refine congrArg (fun x => _ • g x) ?_
  funext i
  cases i <;> rfl

omit [Module ℝ S] in
theorem grid_prod [DecidableEq ι] [DecidableEq κ]
    (u v : ι → ℤ) (w z : κ → ℤ) (g : (ι ⊕ κ → ℤ) → S) :
    ∑ x ∈ Finset.Icc (Sum.elim u w) (Sum.elim v z), g x =
    ∑ x ∈ Finset.Icc u v, ∑ y ∈ Finset.Icc w z, g (Sum.elim x y) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_equiv (Equiv.sumArrowEquivProdArrow ..).symm ?_ (fun _ _ => rfl)
  intro i
  simp only [Finset.mem_product, Finset.mem_Icc, Pi.le_def, Sum.forall]
  exact and_and_and_comm

end Raw

variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

section Reindex
variable {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable {T : Type} [Reps C T] [AddCommGroup T] [Module ℝ T] [RepsCart C T]
variable [GenericTheory]
variable {e : A → B} {f : B → C} {a b : A}

theorem boxZ_reindex (he : Cart.Reindex e)
    (hf : LiftsOn f (boxZ (e a) (e b)).set) :
    ∫ᶻ x, f (e x) ∂boxZ a b = integralZ (boxZ (e a) (e b)) f := by
  let := Fintype.ofFinite (Index A)
  let := Fintype.ofFinite (Index B)
  obtain ⟨g, hg⟩ := c_model hf
  obtain ⟨σ, h⟩ := id he
  have hr {x : A} {y : Hy (Index A → ℝ)} (hy : Reads (coord x) y) :
      Reads (coord (e x)) (y ∘ σ) :=
    fun i => by rw [h]; exact hy _
  refine (reads_mid (.rep _) (.rep _) ?_).eq (reads_mid (hr (.rep _)) (hr (.rep _)) hg)
    (.of_forall (mid_reindex ..))
  intro x hx y hy
  exact hg (he.mem_uIcc_iff.mpr hx) (hr hy)

theorem gridBoxZ_reindex (he : Cart.Reindex e)
    (hf : LiftsOn f (gridBoxZ (e a) (e b)).set) :
    ∫ᶻ x, f (e x) ∂gridBoxZ a b = integralZ (gridBoxZ (e a) (e b)) f := by
  classical
  let := Fintype.ofFinite (Index A)
  let := Fintype.ofFinite (Index B)
  obtain ⟨g, hg⟩ := z_model hf
  obtain ⟨σ,h⟩ := id he
  have hend : Ends (e a) (e b) (loRep a ∘ σ) (hiRep b ∘ σ) :=
    ⟨fun i => by rw [h]; exact (ends a b).lo _, fun i => by rw [h]; exact (ends a b).hi _⟩
  refine (reads_grid (ends a b) ?_).eq (reads_grid hend hg) (.of_forall (grid_reindex ..))
  intro x hx y hy
  exact hg (he.mem_gridBox_iff.mpr hx) (fun i => by rw [h]; exact hy _)

end Reindex

section Product

theorem reads_elim {x : A} {y : B} {u : Hy (Index A → ℝ)} {v : Hy (Index B → ℝ)}
    (hu : Reads (coord x) u) (hv : Reads (coord y) v) :
    Reads (coord (x,y)) (Sum.elim u v) := by
  rintro (i|i)
  · exact hu i
  · exact hv i

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable {T : Type} [Reps C T] [AddCommGroup T] [Module ℝ T] [RepsCart C T]
variable [GenericTheory] {f : A × B → C} {a b : A × B}

theorem boxZ_prod (hf : LiftsOn f (boxZ a b).set) :
    integralZ (boxZ a b) f =
    ∫ᶻ x, (∫ᶻ y, f (x,y) ∂boxZ a.2 b.2) ∂boxZ a.1 b.1 := by
  let := Fintype.ofFinite (Index A)
  let := Fintype.ofFinite (Index B)
  let : Fintype (Index (A × B)) := inferInstanceAs (Fintype (Index A ⊕ Index B))
  obtain ⟨g, hg⟩ := c_model hf
  refine (reads_mid (reads_elim (.rep _) (.rep _)) (reads_elim (.rep _) (.rep _)) hg).eq
    (reads_mid (.rep _) (.rep _) ?_) (.of_forall (mid_prod ..))
  intro x hx u hu
  refine reads_mid (.rep _) (.rep _) ?_
  intro y hy v hv
  exact hg ((boxZ_set_prod a b).symm.subset ⟨hx,hy⟩) (reads_elim hu hv)

theorem gridBoxZ_prod (hf : LiftsOn f (gridBoxZ a b).set) :
    integralZ (gridBoxZ a b) f =
    ∫ᶻ x, (∫ᶻ y, f (x,y) ∂gridBoxZ a.2 b.2) ∂gridBoxZ a.1 b.1 := by
  classical
  let := Fintype.ofFinite (Index A)
  let := Fintype.ofFinite (Index B)
  let : Fintype (Index (A × B)) := inferInstanceAs (Fintype (Index A ⊕ Index B))
  let : DecidableEq (Index (A × B)) := inferInstanceAs (DecidableEq (Index A ⊕ Index B))
  have hx := ends a.1 b.1
  have hy := ends a.2 b.2
  have he : Ends a b (Sum.elim (loRep a.1) (loRep a.2)) (Sum.elim (hiRep b.1) (hiRep b.2)) := by
    constructor <;> rintro (i|i)
    · exact hx.lo i
    · exact hy.lo i
    · exact hx.hi i
    · exact hy.hi i
  obtain ⟨g, hg⟩ := z_model hf
  refine (reads_grid he hg).eq (reads_grid hx ?_) (.of_forall (grid_prod ..))
  intro x hx u hu
  refine reads_grid hy ?_
  intro y hy v hv
  refine hg ((gridBoxZ_set_prod a b).symm.subset ⟨hx,hy⟩) ?_
  rintro (i|i)
  · exact hu i
  · exact hv i

end Product

section Update

theorem swap_reindex (i : Index A) :
    Cart.Reindex (fun p : K × A => (coord p.2 i, Cart.update p.2 i p.1)) := by
  classical
  let j : Index (K × A) := Sum.inl ()
  let k : Index (K × A) := Sum.inr i
  refine ⟨Equiv.swap j k, ?_⟩
  rintro p (u|l)
  · rw [show Sum.inl u = j from rfl, Equiv.swap_apply_left]
    rfl
  · change coord (Cart.update ..) l = _
    rw [Cart.update, LinearEquiv.apply_symm_apply]
    by_cases h : l = i
    · subst l
      rw [Function.update_self, show Sum.inr i = k from rfl, Equiv.swap_apply_right]
      rfl
    · rw [Function.update_of_ne h, Equiv.swap_apply_of_ne_of_ne (a:=j) (by simp [j]) (fun e => h (Sum.inr.inj e))]
      rfl

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable {T : Type} [Reps C T] [AddCommGroup T] [Module ℝ T] [RepsCart C T]
variable [GenericTheory]

theorem unit_prod {f : A × B → C} (hf : LiftsOn f unitZ.set) :
    integralZ unitZ f = ∫ᶻ x, (∫ᶻ y, f (x,y) ∂unitZ) ∂unitZ :=
  boxZ_prod (a := 0) (b := Cart.one) hf

theorem unitZ_update {f : A → B} (i : Index A) (hf : LiftsOn f unitZ.set) :
    integralZ unitZ f = ∫ᶻ t, (∫ᶻ x, f (Cart.update x i t) ∂unitZ) ∂unitZ := by
  let e := fun p : K × A => (coord p.2 i, Cart.update p.2 i p.1)
  have he : Cart.Reindex e := swap_reindex i
  have hg : LiftsOn (fun p : K × A => f p.2) unitZ.set :=
    hf.comp LiftsOn.id.snd (fun _ hp => (unitZ_set_prod.subset hp).2)
  have hge : LiftsOn (fun p => f (e p).2) unitZ.set := by
    refine hg.comp (he.lifts.mono (Set.subset_univ _)) (fun p hp => ?_)
    have h := he.mem_uIcc_iff.mpr hp
    rw [he.zero, he.one] at h
    exact h
  have h : ∫ᶻ p, f (e p).2 ∂unitZ = ∫ᶻ p : K × A, f p.2 ∂unitZ := by
    rw [unitZ, boxZ_reindex (f := fun p => f p.2) he]
    · rw [he.zero, he.one]
    · rw [he.zero, he.one]
      exact hg
  rw [unit_prod hge, unit_prod hg] at h
  change _ = ∫ᶻ _ : K, integralZ unitZ f ∂unitZ at h
  rw [integralZ_const, unitZ_mass, one_smul] at h
  exact h.symm

end Update

section Affine

variable {a b x : A}

theorem coord_add (a b : A) (i : Index A) : coord (a+b) i = coord a i + coord b i :=
  congrFun (coord.map_add a b) i

theorem coord_neg (a : A) (i : Index A) : coord (-a) i = -(coord a i) :=
  congrFun (map_neg coord a) i

theorem coord_smul (c : K) (a : A) (i : Index A) : coord (c • a) i = c * coord a i :=
  congrFun (coord.map_smul c a) i

theorem plus_box (h : x ∈ (boxZ a b).set) (t : A) :
    x+t ∈ (boxZ (a+t) (b+t)).set := by
  intro i
  simp only [coord_add]
  have hp : Monotone (· + coord t i) := fun _ _ h => add_le_add h le_rfl
  exact hp.mapsTo_uIcc (h i)

theorem scale_box (h : x ∈ (boxZ a b).set) (c : K) :
    c • x ∈ (boxZ (c • a) (c • b)).set := by
  intro i
  simp only [coord_smul]
  rcases le_total 0 c with hc|hc
  · have hp : Monotone (c * ·) := fun _ _ h => mul_le_mul_of_nonneg_left h hc
    exact hp.mapsTo_uIcc (h i)
  · have hp : Antitone (c * ·) := fun _ _ h => mul_le_mul_of_nonpos_left h hc
    exact hp.mapsTo_uIcc (h i)

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable [GenericTheory] {f : A → B}

theorem boxZ_translate {t : A} (hf : LiftsOn f (boxZ (a+t) (b+t)).set) :
    ∫ᶻ x in a..b, f (x+t) = integralZ (boxZ (a+t) (b+t)) f := by
  rw [boxZ_eq_unitZ (hf.comp (.add .id (.const _)) (fun _ hx => plus_box hx t)), boxZ_eq_unitZ hf]
  have ha (x) : Cart.boxMap a b x + t = Cart.boxMap (a+t) (b+t) x := by
    refine coord.injective (funext fun i => ?_)
    simp only [coord_add, Cart.coord_boxMap, add_sub_add_right_eq_sub]
    rw [add_right_comm]
  let := Fintype.ofFinite (Index A)
  simp only [ha, Cart.content_def, coord_add, add_sub_add_right_eq_sub]

theorem boxZ_scale {c : K} (hf : LiftsOn f (boxZ (c • a) (c • b)).set) :
    (c ^ Nat.card (Index A)) • (∫ᶻ x in a..b, f (c • x)) =
      integralZ (boxZ (c • a) (c • b)) f := by
  rw [boxZ_eq_unitZ (hf.comp (.smul (.const _) .id) (fun _ hx => scale_box hx c)),
    boxZ_eq_unitZ hf, smul_smul]
  have ha (x) : c • Cart.boxMap a b x = Cart.boxMap (c • a) (c • b) x := by
    refine coord.injective (funext fun i => ?_)
    simp only [coord_smul, Cart.coord_boxMap]
    rw [mul_add, ← mul_sub, ← mul_assoc]
  let := Fintype.ofFinite (Index A)
  simp only [ha, Cart.content_def, coord_smul, ← mul_sub,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]

end Affine

/-! ## Lattice identities -/

variable {a b x t : A} {u v y w : Hy (Index A → ℤ)}

theorem floor_add (a : K) {t : K} (ht : IntK t) : (a+t).floor = a.floor + t :=
  le_antisymm
    (sub_le_iff_le_add.mp (((IntK.floor _).sub ht).le_floor_iff.mpr
      (sub_le_iff_le_add.mpr (K.floor_le _))))
    (((IntK.floor _).add ht).le_floor_iff.mpr (add_le_add a.floor_le le_rfl))

theorem ceil_add (a : K) {t : K} (ht : IntK t) : ceilK (a+t) = ceilK a + t := by
  rw [ceilK, neg_add, floor_add _ ht.neg, neg_add, neg_neg, ceilK]

theorem ZReads.add (hy : ZReads x y) (hw : ZReads t w) : ZReads (x+t) (y+w) := by
  intro i
  rw [coord_add]
  exact ((hy i).add (hw i)).congr (.of_forall (Int.cast_add ..).symm)

theorem ZReads.neg (hy : ZReads x y) : ZReads (-x) (-y) := by
  intro i
  rw [coord_neg]
  exact (hy i).neg.congr (.of_forall (Int.cast_neg ..).symm)

theorem Ends.add (h : Ends a b u v) (hw : ZReads t w) :
    Ends (a+t) (b+t) (u+w) (v+w) where
  lo i := by
    rw [coord_add, ceil_add _ (hw.int i)]
    exact ((h.lo i).add (hw i)).congr (.of_forall (Int.cast_add ..).symm)
  hi i := by
    rw [coord_add, floor_add _ (hw.int i)]
    exact ((h.hi i).add (hw i)).congr (.of_forall (Int.cast_add ..).symm)

theorem Ends.neg (h : Ends a b u v) : Ends (-b) (-a) (-v) (-u) where
  lo i := by
    rw [coord_neg, ceilK, neg_neg]
    exact (h.hi i).neg.congr (.of_forall (Int.cast_neg ..).symm)
  hi i := by
    have e : (-(coord a i)).floor = -ceilK (coord a i) := (neg_neg _).symm
    rw [coord_neg, e]
    exact (h.lo i).neg.congr (.of_forall (Int.cast_neg ..).symm)

theorem plus_grid (hx : x ∈ (gridBoxZ a b).set) (ht : CartInt t) :
    x+t ∈ (gridBoxZ (a+t) (b+t)).set :=
  ⟨hx.1.add ht,
    fun i => by rw [coord_add, coord_add]; exact add_le_add (hx.2.1 i) le_rfl,
    fun i => by rw [coord_add, coord_add]; exact add_le_add (hx.2.2 i) le_rfl⟩

theorem neg_grid (hx : x ∈ (gridBoxZ a b).set) : -x ∈ (gridBoxZ (-b) (-a)).set :=
  ⟨hx.1.neg,
    fun i => by rw [coord_neg, coord_neg]; exact neg_le_neg (hx.2.2 i),
    fun i => by rw [coord_neg, coord_neg]; exact neg_le_neg (hx.2.1 i)⟩

variable {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

section
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable [GenericTheory] {f : A → B}

theorem gridBoxZ_translate (hf : LiftsOn f (gridBoxZ (a+t) (b+t)).set) (ht : CartInt t) :
    ∫ᶻ x, f (x+t) ∂gridBoxZ a b = integralZ (gridBoxZ (a+t) (b+t)) f := by
  classical
  let := Fintype.ofFinite (Index A)
  obtain ⟨w, hw⟩ := zrep ht
  obtain ⟨g,hg⟩ := z_model hf
  have gm : ZModels (fun x => f (x+t)) (fun y => g (y+w)) (gridBoxZ a b).set :=
    fun _ hx _ hy => hg (plus_grid hx ht) (hy.add hw)
  refine (reads_grid (ends a b) gm).eq (reads_grid ((ends a b).add hw) hg) ?_
  refine .of_forall (Finset.sum_equiv (Equiv.addRight w) (fun i => ?_) (fun _ _ => rfl))
  simp

theorem gridBoxZ_neg (hf : LiftsOn f (gridBoxZ (-b) (-a)).set) :
    ∫ᶻ x, f (-x) ∂gridBoxZ a b = integralZ (gridBoxZ (-b) (-a)) f := by
  classical
  let := Fintype.ofFinite (Index A)
  obtain ⟨g,hg⟩ := z_model hf
  have gm : ZModels (fun x => f (-x)) (fun y => g (-y)) (gridBoxZ a b).set :=
    fun _ hx _ hy => hg (neg_grid hx) hy.neg
  refine (reads_grid (ends a b) gm).eq (reads_grid (ends a b).neg hg) ?_
  refine .of_forall (Finset.sum_equiv (Equiv.neg _) (fun i => ?_) (fun _ _ => rfl))
  simp [and_comm]

omit [GenericTheory] in
theorem reads_indicator {U : Type} {s : Hy (Set U)} {i : Hy U} {g : Hy (U → S)} {z : B}
    (h : Ev (i ∈ s) → Reads z (g i)) (hn : z ≠ 0 → Ev (i ∈ s)) :
    Reads z (s.indicator g i) := by
  by_cases e : Ev (i ∈ s)
  · exact (h e).congr (e.mono fun e => (Set.indicator_of_mem e _).symm)
  · obtain rfl := not_not.mp (mt hn e)
    exact Reads.zero.congr ((ev_not.mpr e).mono fun e => (Set.indicator_of_notMem e _).symm)

theorem grid_compare {c d : A} (hf : LiftsOn f gridZ.set)
    (ha : ∀ x, CartInt x → f x ≠ 0 → x ∈ (gridBoxZ a b).set)
    (hc : ∀ x, CartInt x → f x ≠ 0 → x ∈ (gridBoxZ c d).set) :
    integralZ (gridBoxZ a b) f = integralZ (gridBoxZ c d) f := by
  classical
  let := Fintype.ofFinite (Index A)
  obtain ⟨g,hg⟩ := z_model hf
  have hm {a b c d : A} (h : ∀ x, CartInt x → f x ≠ 0 → x ∈ (gridBoxZ a b).set) :
      ZModels f ((Finset.Icc (loRep a) (hiRep b) : Set _).indicator g) (gridBoxZ c d).set :=
    fun x _ _ hy => reads_indicator (fun _ => hg hy.int hy) (fun e =>
      (((ends a b).mem_iff hy).mp (h x hy.int e)).mono fun h => Finset.mem_Icc.mpr h)
  refine (reads_grid (ends a b) (hm hc)).eq (reads_grid (ends c d) (hm ha)) (.of_forall ?_)
  intro _
  rw [Finset.sum_indicator_eq_sum_inter, Finset.sum_indicator_eq_sum_inter, Finset.inter_comm]

end

variable {f : A → B}

theorem single_model {s : Set A} (hy : ZReads x y) (h : ∀ z ∈ s, z ≠ x → f z = 0) :
    ZModels f (({y} : Set _).indicator (fun _ => rep (f x))) s := by
  intro z hz u hu
  refine reads_indicator (fun e => ?_) (fun e => ?_)
  · rw [hu.inj hy e]; exact .rep _
  · obtain rfl : z = x := not_not.mp (mt (h z hz) e)
    exact hu.uniq hy

theorem lifts_single {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {s : Set A} (hs : s ⊆ gridZ.set) (hx : CartInt x) (h : ∀ z ∈ s, z ≠ x → f z = 0) :
    LiftsOn f s :=
  let ⟨_, hy⟩ := zrep hx
  ((single_model hy h).c hs).lifts

variable [GenericTheory]

include S in
theorem gridBoxZ_eq_single (hx : x ∈ (gridBoxZ a b).set)
    (h : ∀ z ∈ (gridBoxZ a b).set, z ≠ x → f z = 0) :
    integralZ (gridBoxZ a b) f = f x := by
  classical
  let := Fintype.ofFinite (Index A)
  obtain ⟨y,hy⟩ := zrep hx.1
  refine (reads_grid (ends a b) (single_model hy h)).eq (.rep _)
    ((((ends a b).mem_iff hy).mp hx).mono fun e => ?_)
  have : y ∈ Finset.Icc (loRep a) (hiRep b) := Finset.mem_Icc.mpr e
  simp [Set.indicator, this]

section
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem pos_box (h : Cart.LE a b) : (boxZ a b).Pos :=
  pos_of_mass_nonneg (by rw [boxZ_mass]; exact Cart.content_nonneg h)

theorem pos_unit : (unitZ : MeasureZ A).Pos :=
  pos_box Cart.zero_le_one

theorem pos_gridBox (a b : A) : (gridBoxZ a b).Pos := by
  let := Fintype.ofFinite (Index A)
  apply pos_of_mass_nonneg
  rw [gridBoxZ_mass]
  exact Finset.prod_nonneg fun _ _ => le_max_left _ _

attribute [scoped instance high] pos_unit pos_gridBox

theorem le_gridBoxZ {f : A → K} (hf : LiftsOn f (gridBoxZ a b).set)
    (hn : ∀ z ∈ (gridBoxZ a b).set, 0 ≤ f z) (hx : x ∈ (gridBoxZ a b).set) :
    f x ≤ integralZ (gridBoxZ a b) f := by
  classical
  let g := fun z => if z = x then f z else 0
  have h : ∀ z ∈ (gridBoxZ a b).set, z ≠ x → g z = 0 := fun _ _ e => ite_eq_right e
  rw [← show g x = f x from ite_eq_left rfl, ← gridBoxZ_eq_single hx h]
  refine integralZ_mono (lifts_single (fun _ hz => hz.1) hx.1 h).integrableZ hf.integrableZ ?_
  intro z hz
  unfold g; split
  · exact le_rfl
  · exact hn z hz

end

/-! ### Unary and tuple transfers -/

theorem reads_grid_k {f : K → B} {a b} {u v : Hy ℤ} {g : Hy (ℤ → S)}
    (hu : Reads a (↑u)) (hv : Reads b (↑v))
    (hg : ∀ x ∈ (gridBoxZ a b).set, ∀ i : Hy ℤ, Reads x (↑i) → Reads (f x) (g i)) :
    Reads (integralZ (gridBoxZ a b) f) (∑ i ∈ Finset.Icc u v, g i) := by
  classical
  let := Fintype.ofFinite (Index K)
  let : Unique (Index K) := inferInstanceAs (Unique Unit)
  have he : Ends a b (fun _ => u) (fun _ => v) := ends_exact (fun _ => hu) (fun _ => hv)
  have gm : ZModels f (fun i => g (i ())) (gridBoxZ a b).set :=
    fun _ hx _ hy => hg _ hx _ (hy ())
  refine (reads_grid he gm).congr
    (.of_forall (Finset.sum_equiv (Equiv.funUnique ..) (fun i => ?_) (fun _ _ => rfl)))
  rw [Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨fun h => ⟨h.1 (), h.2 ()⟩, fun h => ⟨fun _ => h.1, fun _ => h.2⟩⟩

theorem reads_gridBoxZ_k {f : K → B} {a b} {g : Hy (ℝ → S)} {u v : Hy ℤ}
    (hg : ModelsOn f g (gridBoxZ a b).set) (hu : Reads a (↑u)) (hv : Reads b (↑v)) :
    Reads (integralZ (gridBoxZ a b) f) (∑ i ∈ Finset.Icc u v, g (i : ℝ)) :=
  reads_grid_k (g := fun i => g i) hu hv (fun _ hx _ hy => hg hx hy)

section
omit [Zoom] [GenericTheory] [Module ℝ S]

theorem sum_cast (g : ℤ → S) (a b : ℤ) :
    ∑ i ∈ Finset.Icc a b, g i =
    ∑ i ∈ Finset.range (b+1-a).toNat, g (a+i) := by
  symm
  refine Finset.sum_nbij' (fun i => a+i) (fun i => (i-a).toNat) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals simp only [Finset.mem_range, Finset.mem_Icc]; omega

theorem sum_nat (g : ℕ → S) (n : ℕ) :
    ∑ i ∈ Finset.Icc (0:ℤ) n, g i.toNat = ∑ i ∈ Finset.range (n+1), g i := by
  rw [sum_cast]
  simp

theorem telescope (g : ℤ → S) {a b : ℤ} (h : a ≤ b) :
    ∑ i ∈ Finset.Icc a (b-1), (g (i+1) - g i) = g b - g a := by
  rw [sum_cast, sub_add_cancel]
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero,
    Int.toNat_of_nonneg (sub_nonneg.mpr h), add_sub_cancel, ← add_assoc]
    using Finset.sum_range_sub (fun i => g (a+i)) (b-a).toNat

end

theorem reads_gridBoxZ_nat {f : K → B} {g : Hy (ℕ → S)} {n : K} {N : Hy ℕ}
    (hn : Reads n (↑N))
    (hg : ∀ (i : Hy ℕ) (x : K), Ev (i ≤ N) → Reads x (↑i) → Reads (f x) (g i)) :
    Reads (integralZ (gridBoxZ 0 n) f) (∑ i ∈ Finset.range (N+1), g i) := by
  have hu : Reads (0 : K) (↑(0:ℤ)) := Reads.zero.congr (.of_forall Int.cast_zero.symm)
  have hv : Reads n (↑(N:ℤ)) := hn.congr (.of_forall (Int.cast_natCast _).symm)
  refine (reads_grid_k hu hv ?_).congr (.of_forall (sum_nat ..))
  intro x hx i hi
  obtain ⟨_, hx, hx'⟩ := mem_gridBoxZ_set_k.mp hx
  refine hg _ _ (((hi.le_int_iff hv).mp hx').mono fun h => Int.toNat_le.mpr h)
    (hi.congr (((hu.le_int_iff hi).mp hx).mono fun h => ?_))
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h]

theorem gridBoxZ_telescope {f : K → B} {a b : K} (ha : IntK a) (hb : IntK b) (h : a ≤ b)
    (hf : LiftsOn f (gridBoxZ a b).set) :
    ∫ᶻ x, f (x+1) - f x ∂gridBoxZ a (b-1) = f b - f a := by
  obtain ⟨u,hu⟩ := id ha
  obtain ⟨v,hv⟩ := id hb
  obtain ⟨g,hg⟩ := hf
  have hv' : Reads (b-1) (↑(v-1:ℤ)) :=
    (hv.sub .one).congr (.of_forall (by intro _; rw [Int.cast_sub, Int.cast_one]))
  have hra := hg (mem_gridBoxZ_set_k.mpr ⟨ha, le_rfl, h⟩) hu
  have hrb := hg (mem_gridBoxZ_set_k.mpr ⟨hb, h, le_rfl⟩) hv
  refine (reads_grid_k hu hv' ?_).eq (hrb.sub hra)
    (((hu.le_int_iff hv).mp h).mono fun h => telescope (fun i => g i) h)
  intro x hx i hi
  obtain ⟨hx, hl, hu⟩ := mem_gridBoxZ_set_k.mp hx
  have hs := le_sub_iff_add_le.mp hu
  have h' : x ≤ x + 1 := le_add_of_nonneg_right zero_le_one
  refine (hg (mem_gridBoxZ_set_k.mpr ⟨hx.add .one, hl.trans h', hs⟩) ?_).sub
    (hg (mem_gridBoxZ_set_k.mpr ⟨hx, hl, h'.trans hs⟩) hi)
  exact (hi.add .one).congr (.of_forall (by intro _; rw [Int.cast_add, Int.cast_one]))

@[expose] def ixPi (ι : Type) [Finite ι] : Index (ι → K) ≃ ι where
  toFun i := i.1
  invFun i := ⟨i,()⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem reads_gridBoxZ_pi {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : (ι → K) → B} {g : Hy ((ι → ℝ) → S)} {a b} {u v : Hy (ι → ℤ)}
    (hg : ModelsOn f g (gridBoxZ a b).set)
    (hu : Reads a (castPi u)) (hv : Reads b (castPi v)) :
    Reads (integralZ (gridBoxZ a b) f) (∑ i ∈ Finset.Icc u v, g (castPi i)) := by
  classical
  let := Fintype.ofFinite (Index (ι → K))
  have he : Ends a b (u ∘ ixPi ι) (v ∘ ixPi ι) :=
    ends_exact (fun i => hu i.1) (fun i => hv i.1)
  have gm : ZModels f (fun x => g (fun i => ↑(x ((ixPi ι).symm i)))) (gridBoxZ a b).set :=
    fun _ hx _ hy => hg hx (fun i => hy ⟨i,()⟩)
  exact (reads_grid he gm).congr (.of_forall (grid_reindex ..).symm)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.IntegrationProof
