import OAI.CategoryTheory.BigradedDG.BarFiltration
import OAI.CategoryTheory.BigradedDG.Morita.Fractions

/-!
The bar length filtration transfers an elementwise Koszul torsion test from the graded bar complex
to total cohomology.
-/

namespace OAI.CategoryTheory.BigradedDG.KoszulTest

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

open BarFiltration BarFiltration.LeadingTerm
attribute [local implicit_reducible] BarData.bar BarData.lengthComplex

variable {W : BarData}

structure FilteredAction (v : CohomologyOperator W.bar)
    (c : CentralFamily (cohomologyBar W).D) where
  layer : ∀ n, CohomologyOperator (W.layer n)
  map_inc n x : v.onC (W.inc n x) = W.inc n ((layer n).onC x)
  map_graded n x : (layer n).onCohomology (CohomologyComparison.layerEquiv W n x) = CohomologyComparison.layerEquiv W n (c.actLeftLayer n x)

namespace FilteredAction
variable {v : CohomologyOperator W.bar} {c : CentralFamily (cohomologyBar W).D}
  (k : FilteredAction v c)
include k

lemma pow_preserves_length {i x} (h : x ∈ filtration W i) (m : ℕ) :
    (v.onC^m) x ∈ filtration W i :=
  (decomposition W).pow_below v k.layer k.map_inc h m

lemma pow_layer {i x} (h : x ∈ filtration W (i+1)) (m : ℕ) :
    project W i ((v.onC^m) x) = ((k.layer i).onC^m) (project W i x) := by
  obtain ⟨x, y, rfl, hx⟩ := h
  change project W i ((v.onC^m) ((show W.bar.V from x)+W.inc i y)) =
    ((k.layer i).onC^m) (project W i ((show W.bar.V from x)+W.inc i y))
  rw [map_add, map_add, project_eq_zero W i _ (k.pow_preserves_length hx m),
      commute_pow_of_commute _ (k.map_inc i), project_include,
      map_add, project_eq_zero W i _ hx, project_include, zero_add, zero_add]

lemma pow_graded {x : W.bar} {n} (h : x ∈ filtration W (n+1))
    (p : W.bar.d x = 0) (i) :
    leadingClass ((v.onC^i) x) (k.pow_preserves_length h _) (v.cycle_pow _ p) =
      (c.actLeftLayer n ^ i) (leadingClass x h p) := by
  unfold leadingClass
  apply (CohomologyComparison.layerEquiv W n).injective
  rw [LinearEquiv.apply_symm_apply]
  change _ = (CohomologyComparison.layerEquiv W n).toLinearMap ((c.actLeftLayer n ^ i) _)
  rw [← commute_pow_of_commute (CohomologyComparison.layerEquiv W n).toLinearMap
    (f := c.actLeftLayer n) (g := (k.layer n).onCohomology) (k.map_graded n) i]
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact ((W.layer n).cl_congr (k.pow_layer h i)).trans
    ((k.layer n).pow_move i (leadingTerm_cycle x h p)).symm

variable (R : LocallyNilpotent (c.leftHom (zeroInternalDifferentials_cohomologyBar
        W)).mapCohomology)
include R

lemma pow_lowers_length {x : W.bar} {n} (h : x ∈ filtration W (n+1)) (g : W.bar.d x = 0) :
    ∃ i : ℕ, ∃ y, (v.onC^i) x - W.bar.d y ∈ filtration W n := by
  let L := cohomologyBar W
  let F :=
    DifferentialModule.toCohomologyAction (c.leftHom (zeroInternalDifferentials_cohomologyBar W))
  obtain ⟨i, z, p⟩ := F.kill_iff.mp R (leadingClass_cycle x h g)
  refine ⟨i, exists_lower_degree_representative _ (k.pow_preserves_length h i) (v.cycle_pow i g)
    (Eq.symm (show L.faceSum n (project L (n+1) z) = _ from ?_))⟩
  have m := project_d L z n
  rw [(zeroInternalDifferentials_cohomologyBar W).layer (x := project L n z), smul_zero,
      add_zero] at m
  change L.bar.d z = (c.actLeft^i) (L.inc n (leadingClass x h g)) at p
  rw [← m, p, commute_pow_of_commute (L.inc n) (c.actLeft_include n) i, project_include,
      k.pow_graded h g]

lemma locally_nilpotent : LocallyNilpotent v.onCohomology := by
  rw [v.kill_iff]
  intro x hx
  obtain ⟨n, q⟩ := W.lengthComplex.filtrationFinite x
  induction n generalizing x with
  | zero =>
    change x = 0 at q
    rw [q]
    exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨i, y, p⟩ := k.pow_lowers_length R q hx
    obtain ⟨a, z, j⟩ := ih (show W.bar.d ((v.onC ^ i) x - W.bar.d y) = 0 by
      rw [map_sub, v.cycle_pow i hx, W.bar.dd, sub_zero]) p
    refine ⟨a+i, z+(v.onC^a) y, ?_⟩
    rw [map_add, j, map_sub, v.pow_commute, sub_add_cancel, pow_add, Module.End.mul_apply]

end FilteredAction

namespace RightOp
variable (W : BarData) {E : Cochain} (F : W.L.TerminalAction W.L E)
    (c : CentralFamily (cohomologyBar W).D) (u : E.coh)
    (match_op : ∀ i x, (F.pairAt i).H.e x u = (c.leftAction (W := cohomologyBar W)).f i x)

lemma cons_coh (n i j x y) :
    (F.extendT (n+1) j).H.e ((W.L.cons n i j).H.e x y) u =
    (W.L.cons n i j).H.e x ((F.extendT n i).H.e y u) := by
  rw [LeftModule.TerminalAction.extendT]
  exact TensorSum.bindLast_coh ..

lemma pureTensor_coh (n i x y) :
    (F.carrier W.R n).H.e ((W.pairLayer n i).H.e x y) u =
    (W.pairLayer n i).H.e x ((F.extendT n i).H.e y u) :=
  TensorSum.bindLast_coh ..

include match_op

lemma tail (n i x) :
    (F.extendT n i).H.e (CohomologyComparison.tailEquiv W n i x) u =
    CohomologyComparison.tailEquiv W n i ((c.leftAction (W := cohomologyBar W)).onTail n i x) := by
  induction n generalizing i with
  | zero => exact match_op i x
  | succ n ih =>
    induction x using (cohomologyBar W).L.cons_induction with
    | _zero => simp
    | _add => simp [*]
    | _cons => erw [CohomologyComparison.tailEquiv_cons, LeftModule.UngradedMap.onTail_cons, CohomologyComparison.tailEquiv_cons, cons_coh]; congr 1; exact ih ..

lemma layer (n x) :
    (F.carrier W.R n).H.e (CohomologyComparison.layerEquiv W n x) u =
    CohomologyComparison.layerEquiv W n (c.actLeftLayer n x) := by
  induction x using (cohomologyBar W).layer_induction with
  | _zero => simp
  | _add => simp [*]
  | _box =>
    erw [CohomologyComparison.layerEquiv_tmul, pureTensor_coh, CentralFamily.actLeftLayer_tmul, CohomologyComparison.layerEquiv_tmul]; congr 1; exact tail W F c u match_op ..

theorem transfer (R : LocallyNilpotent (c.leftHom (zeroInternalDifferentials_cohomologyBar
          W)).mapCohomology) :
    LocallyNilpotent ((F.total W.R).H.e.flip u) := by
  obtain ⟨x, h, rfl⟩ := E.surj u
  let k : FilteredAction (W := W) (CohomologyOperator.rightAction (F.total W.R) x h) c := {
    layer := fun n => CohomologyOperator.rightAction (F.carrier W.R n) x h
    map_inc := fun n y => F.total_inc W.R n y x
    map_graded := layer W F c _ match_op }
  exact k.locally_nilpotent R

end RightOp

end

end OAI.CategoryTheory.BigradedDG.KoszulTest

namespace OAI.CategoryTheory.BigradedDG.KoszulTest

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {V R : Type} [AddCommGroup V] [Module ℂ V] [CommRing R]

structure PowerCongruence (z : R) (I : Ideal R) where
  exponent : ℕ
  representative : R
  mem : z ^ exponent - representative ∈ I

def PowerAnnihilatesMod (ρ : R →+* Module.End ℂ V) (z : R) (I : Ideal R) (x : V) : Prop :=
  ∃ w : PowerCongruence z I, ρ w.representative x = 0

namespace PowerAnnihilatesMod
variable {ρ : R →+* Module.End ℂ V} {z : R} {I : Ideal R}

def trivial (z : R) (I : Ideal R) : PowerCongruence z I := ⟨0, 1, by simp⟩

lemma zero : PowerAnnihilatesMod ρ z I 0 := ⟨trivial z I, map_zero _⟩

def join (v w : PowerCongruence z I) : PowerCongruence z I where
  exponent := v.exponent + w.exponent
  representative := v.representative * w.representative
  mem := by
    rw [pow_add, ← sub_add_sub_cancel _ (z^v.exponent*w.representative), ← mul_sub, ← sub_mul]
    exact I.add_mem (I.mul_mem_left _ w.mem) (I.mul_mem_right _ v.mem)

lemma join_right (v w : PowerCongruence z I) {x} (h : ρ w.representative x = 0) :
    ρ (join v w).representative x = 0 := by
  change ρ (v.representative * w.representative) x = 0
  rw [map_mul, Module.End.mul_apply, h, map_zero]

lemma join_left (v w : PowerCongruence z I) {x} (h : ρ v.representative x = 0) :
    ρ (join v w).representative x = 0 := by
  change ρ (v.representative * w.representative) x = 0
  rw [mul_comm]
  exact join_right w v h

lemma add {x y} (hx : PowerAnnihilatesMod ρ z I x) (hy : PowerAnnihilatesMod ρ z I y) :
    PowerAnnihilatesMod ρ z I (x+y) := by
  obtain ⟨v, hv⟩ := hx
  obtain ⟨w, hw⟩ := hy
  exact ⟨join v w, by rw [map_add, join_left v w hv, join_right v w hw, add_zero]⟩

lemma finite (h : ∀ x, PowerAnnihilatesMod ρ z I x) (s : Finset V) :
    ∃ v : PowerCongruence z I, ∀ x ∈ s, ρ v.representative x = 0 := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨trivial .., by simp⟩
  | insert x s _ ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨v, hv⟩ := h x
    refine ⟨join v w, ?_⟩
    rw [Finset.forall_mem_insert]
    exact ⟨join_left v w hv, fun y hy => join_right v w (hw y hy)⟩

lemma pull {W S : Type} [AddCommGroup W] [Module ℂ W] [CommRing S]
    {σ : S →+* Module.End ℂ W}
    (f : R →+* S) (hf : Function.Surjective f)
    (g : W →ₗ[ℂ] V) (hg : ∀ r y, ρ r (g y) = g (σ (f r) y))
    {y} (h : PowerAnnihilatesMod σ (f z) (I.map f) y) :
    PowerAnnihilatesMod ρ z I (g y) := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨r, hr, e⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp w.mem
  refine ⟨⟨w.exponent, z^w.exponent-r, by simpa using hr⟩, ?_⟩
  change ρ (z^w.exponent-r) (g y) = 0
  rw [hg, map_sub, map_pow, e, sub_sub_cancel, hw, map_zero]

def annihilator (ρ : R →+* Module.End ℂ V) (x : V) : Ideal R where
  carrier := {a | ρ a x = 0}
  zero_mem' := by change ρ 0 x = 0; simp
  add_mem' := by
    intro a b ha hb
    rw [Set.mem_ofPred_eq] at *
    rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  smul_mem' := by
    intro a b hb
    rw [Set.mem_ofPred_eq] at *
    rw [smul_eq_mul, map_mul, Module.End.mul_apply, hb, map_zero]

lemma of_tests [_root_.Algebra ℂ R]
    (test : ∀ {k : Type} [Field k] [_root_.Algebra ℂ k] (χ : R →ₐ[ℂ] k),
      (∀ r, LocallyNilpotent (ρ r) → χ r = 0) → (∀ r ∈ I, χ r = 0) → χ z = 0)
    (x : V) : PowerAnnihilatesMod ρ z I x := by
  have rad : z ∈ (I ⊔ annihilator ρ x).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro p ⟨h, p'⟩
    obtain ⟨i, a⟩ := sup_le_iff.mp h
    apply Ideal.algebraMap_residueField_eq_zero.mp
    apply test (IsScalarTower.toAlgHom ℂ R p.ResidueField)
    · intro r hr
      obtain ⟨n, hn⟩ := hr x
      exact Ideal.algebraMap_residueField_eq_zero.mpr (p'.mem_of_pow_mem n
        (a (show ρ (r^n) x = 0 by rw [map_pow, hn])))
    · exact fun _ hr => Ideal.algebraMap_residueField_eq_zero.mpr (i hr)
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp rad
  obtain ⟨b, hb, a, ha, e⟩ := Submodule.mem_sup.mp hn
  exact ⟨⟨n, a, by rwa [← e, add_sub_cancel_right]⟩, ha⟩

end PowerAnnihilatesMod

end

end OAI.CategoryTheory.BigradedDG.KoszulTest

namespace OAI.CategoryTheory.BigradedDG.KoszulTest

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

/-! We work on the graded bar complex (after Künneth, ungraded except by length). -/

variable {V R J : Type} [AddCommGroup V] [Module ℂ V] [CommRing R]
    {d : Module.End ℂ V} {ρ : R →+* Module.End ℂ V} {z : R} {δ : J → R}
    {short : ℕ → V → Prop}

def relationIdeal (δ : J → R) : Ideal R := Ideal.span (Set.range δ)

structure KoszulData (d : Module.End ℂ V) (short : ℕ → V → Prop)
    (ρ : R →+* Module.End ℂ V) (z : R) (δ : J → R) where
  eq_zero_of_length_zero x : short 0 x → x = 0
  d_lowers_length n x : short (n+1) x → short n (d x)
  d_sq x : d (d x) = 0
  preserves_length r n x : short n x → short n (ρ r x)
  d_comm_action : Commute d (ρ z)
  d_comm_relation i : Commute d (ρ (δ i))
  homotopy : J → Module.End ℂ V
  homotopy_comm i j : Commute (homotopy i) (ρ (δ j))
  lift i x : d x = 0 → d (homotopy i x) = ρ (δ i) x
  annihilates_mod x : PowerAnnihilatesMod ρ z (relationIdeal δ) x

namespace KoszulData
variable (k : KoszulData d short ρ z δ)

def FiniteAnnihilation (_ : KoszulData d short ρ z δ) (n : ℕ) : Prop :=
  ∀ s : Finset V, (∀ x ∈ s, short n x ∧ d x = 0) →
    ∃ (m : ℕ) (H : Module.End ℂ V),
      (∀ i, Commute H (ρ (δ i))) ∧
      ∀ x ∈ s, d (H x) = (ρ z ^ m) x

lemma commute (ρ : R →+* Module.End ℂ V) (a b : R) : Commute (ρ a) (ρ b) :=
  (show Commute a b from mul_comm a b).map ρ

lemma correct {n} (ih : k.FiniteAnnihilation n) (s : Finset V) (h : ∀ x ∈ s, short (n+1) x) :
    ∃ (m : ℕ) (C : Module.End ℂ V),
      (∀ i, Commute C (ρ (δ i))) ∧
      (∀ x, d x = 0 → C x = (ρ z ^ m) x) ∧
      (∀ x ∈ s, d (C x) = 0) := by
  classical
  obtain ⟨m, H, c, e⟩ := ih (s.image d) (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨k.d_lowers_length n x (h x hx), k.d_sq x⟩)
  refine ⟨m, ρ z ^ m - H*d, ?_, ?_, ?_⟩
  · exact fun i => ((commute ρ _ _).pow_left m).sub_left ((c i).mul_left (k.d_comm_relation i))
  · intro x dx
    rw [LinearMap.sub_apply, Module.End.mul_apply, dx, map_zero, sub_zero]
  · intro x hx
    rw [LinearMap.sub_apply, Module.End.mul_apply, map_sub,
      e _ (Finset.mem_image_of_mem d hx)]
    exact sub_eq_zero.mpr (LinearMap.congr_fun (k.d_comm_action.pow_right m).eq x)

lemma finite_annihilation (n) : k.FiniteAnnihilation n := by
  classical
  induction n with
  | zero =>
    intro s h
    exact ⟨0, 0, fun _ => Commute.zero_left _,
        fun x hx => by simp [k.eq_zero_of_length_zero x (h x hx).1]⟩
  | succ n ih =>
    intro s h
    obtain ⟨w, hw⟩ := PowerAnnihilatesMod.finite k.annihilates_mod s
    obtain ⟨r, e⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp w.mem
    change ∑ i ∈ r.support, r i * δ i = z ^ w.exponent - w.representative at e
    let t := r.support.biUnion (fun i => s.image (ρ (r i)))
    obtain ⟨m, C, c, cz, cy⟩ := k.correct ih t (by
      intro y hy
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      exact k.preserves_length _ _ _ (h x hx).1)
    refine ⟨m+w.exponent, ∑ i ∈ r.support, k.homotopy i * C * ρ (r i), ?_, ?_⟩
    · intro j
      apply Commute.sum_left
      exact fun i _ => ((k.homotopy_comm i j).mul_left (c j)).mul_left (commute ρ _ _)
    · intro x hx
      have dzx : d ((ρ z ^ w.exponent) x) = 0 :=
        (LinearMap.congr_fun (k.d_comm_action.pow_right w.exponent).eq x).trans
          (show (ρ z ^ w.exponent) (d x) = 0 by rw [(h x hx).2, map_zero])
      rw [pow_add, Module.End.mul_apply, ← cz _ dzx]
      rw [← map_pow, ← sub_add_cancel (z ^ w.exponent) w.representative, ← e, map_add,
          LinearMap.add_apply, hw x hx, add_zero,
          map_sum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have ht : ρ (r i) x ∈ t := Finset.mem_biUnion.mpr
        ⟨i, hi, Finset.mem_image_of_mem _ hx⟩
      rw [Module.End.mul_apply, Module.End.mul_apply, k.lift _ _ (cy _ ht),
          mul_comm (r i), map_mul, Module.End.mul_apply]
      exact LinearMap.congr_fun (c i).symm.eq _

lemma exists_pow_mem_range (k : KoszulData d short ρ z δ) (x : V)
    (hx : d x = 0) (hs : ∃ n, short n x) :
    ∃ m : ℕ, (ρ z ^ m) x ∈ LinearMap.range d := by
  obtain ⟨n, hn⟩ := hs
  obtain ⟨m, H, _, e⟩ := k.finite_annihilation n {x} (by simpa using And.intro hn hx)
  exact ⟨m, H x, e x (Finset.mem_singleton_self _)⟩

end KoszulData

end

end OAI.CategoryTheory.BigradedDG.KoszulTest

namespace OAI.CategoryTheory.BigradedDG.KoszulTest

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

open BarFiltration

/-! ## Arbitrary coefficient action and its commutation with slides -/

attribute [local implicit_reducible] BarData.bar BarData.lengthComplex
variable (W : BarData)

lemma pureTensor_ind (P : W.bar → Prop)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (box : ∀ n i x y, P (W.inc n ((W.pairLayer n i).e x y))) (x) : P x := by
  refine bar_induction P zero add (fun n t => ?_) x
  induction t using W.layer_induction with
  | _zero => rwa [map_zero]
  | _add => rw [map_add]; apply add <;> assumption
  | _box => apply box

lemma pureTensor_ext {f g : Module.End ℂ W.bar}
    (box : ∀ n i x y, f (W.inc n ((W.pairLayer n i).e x y)) =
      g (W.inc n ((W.pairLayer n i).e x y))) : f = g := by
  apply LinearMap.ext
  intro x
  induction x using pureTensor_ind with
  | zero => simp
  | add => simp [*]
  | box => apply box

lemma step (p : ZeroInternalDifferentials W) (n x) (hx : DegreeLT W (n+1) x) :
    DegreeLT W n (W.bar.d x) := by
  obtain ⟨a, b, rfl, h⟩ := hx
  change W.bar.V at a
  change DegreeLT W n (W.bar.d (a + W.inc n b))
  rw [map_add]
  refine (decomposition W).add ((decomposition W).d_below h) ?_
  cases n with
  | zero => exact p.d_include_zero _
  | succ n => rw [p.d_include_succ]; exact (decomposition W).put_below _ _

namespace Operator
variable {S : Type} [CommRing S] (σ : ∀ i, S →+* Module.End ℂ (W.R.C i))

def layer (s : S) (n) : Module.End ℂ (W.layer n) :=
  TensorSum.extendL fun i => (W.pairLayer n i).e ∘ₗ σ i s

def total (s : S) : Module.End ℂ W.bar :=
  W.lengthComplex.caseL fun n => W.inc n ∘ₗ layer W σ s n

lemma inc (s n x) : total W σ s (W.inc n x) = W.inc n (layer W σ s n x) :=
  W.lengthComplex.caseL_inc (fun n => W.inc n ∘ₗ layer W σ s n) ..

lemma pureTensor (s n i x y) : total W σ s (W.inc n ((W.pairLayer n i).e x y)) =
    W.inc n ((W.pairLayer n i).e (σ i s x) y) := by
  rw [inc]
  exact congrArg _ (TensorSum.extendL_apply ..)

def op : S →+* Module.End ℂ W.bar where
  toFun := total W σ
  map_zero' := pureTensor_ext W (by simp [pureTensor])
  map_one' := pureTensor_ext W (by simp [pureTensor])
  map_add' a b := pureTensor_ext W (by simp [pureTensor])
  map_mul' a b := pureTensor_ext W (by simp [pureTensor])

lemma op_pureTensor (s n i x y) : op W σ s (W.inc n ((W.pairLayer n i).e x y)) =
    W.inc n ((W.pairLayer n i).e (σ i s x) y) := pureTensor ..

lemma preserves_length (s n x) (h : DegreeLT W n x) : DegreeLT W n (op W σ s x) := by
  induction n generalizing x with
  | zero => change x = 0 at h; rw [h, map_zero]; rfl
  | succ n ih =>
    obtain ⟨a, b, rfl, h⟩ := h
    change W.bar.V at a
    change DegreeLT W (n+1) (total W σ s (a + W.inc n b))
    rw [map_add, inc]
    exact ⟨_, _, rfl, ih _ h⟩

lemma comm (c : CentralFamily W.D) (s) : Commute c.homotopy (op W σ s) :=
  pureTensor_ext W
    (by simp [op_pureTensor, CentralFamily.homotopy_include, CentralFamily.insertLayer_tmul])

def ActsOnRight (c : CentralFamily W.D) (s : S) : Prop :=
  ∀ i x, σ i s x = (W.R.act i i).e x (c.value i)

variable {W σ}

lemma eq_right_action {c s} (h : ActsOnRight W σ c s) : op W σ s = c.actRight :=
  pureTensor_ext W fun _ _ _ _ => by rw [op_pureTensor,h,CentralFamily.actRight_include,CentralFamily.actRightLayer_tmul]

lemma commutes_d (p : ZeroInternalDifferentials W) {c s} (h : ActsOnRight W σ c s) :
    Commute W.bar.d (op W σ s) := by
  rw [eq_right_action h]
  exact LinearMap.ext fun x => c.commutes_actRight p x

def AnnihilatesLeft (W : BarData) (c : CentralFamily W.D) : Prop :=
  ∀ i x, (W.L.act i i).e (c.value i) x = 0

lemma left_action_eq_zero {c : CentralFamily W.D} (q : AnnihilatesLeft W c) (x : W.bar) :
    c.actLeft x = 0 := by
  have e : c.left W.L = LeftModule.UngradedMap.zero W.L W.L := by
    have ext (f g : W.L.UngradedMap W.L) (p : f.f = g.f) : f = g := by
      cases f; cases g; cases p; rfl
    exact ext _ _ (funext fun i => LinearMap.ext (q i))
  change (c.left W.L).total W.R x = 0
  rw [e, LeftModule.UngradedMap.zero_total]

lemma lift (p : ZeroInternalDifferentials W) {c s} (h : ActsOnRight W σ c s)
    (q : AnnihilatesLeft W c)
    (x) (dx : W.bar.d x = 0) :
    W.bar.d (c.homotopy x) = op W σ s x := by
  rw [eq_right_action h]
  simpa only [dx, map_zero, add_zero, left_action_eq_zero q, sub_zero] using c.homotopy_identity p x

lemma power_annihilates_mod {z I}
    (h : ∀ i x, PowerAnnihilatesMod (σ i) z I x) (x : W.bar) :
    PowerAnnihilatesMod (op W σ) z I x := by
  induction x using pureTensor_ind with
  | zero => exact PowerAnnihilatesMod.zero
  | add _ _ hx hy => exact hx.add hy
  | box n i x y =>
    obtain ⟨w, hw⟩ := h i x
    exact ⟨w, by rw [op_pureTensor, hw]; simp⟩

theorem locally_nilpotent (p : ZeroInternalDifferentials W) {c z} (hz : ActsOnRight W σ c z)
    {J : Type} (δ : J → S) (u : J → CentralFamily W.D)
    (hs : ∀ j, ActsOnRight W σ (u j) (δ j))
    (q : ∀ j, AnnihilatesLeft W (u j))
    (h : ∀ i x, PowerAnnihilatesMod (σ i) z (relationIdeal δ) x) :
    LocallyNilpotent (c.leftHom p).mapCohomology := by
  let k : KoszulData W.bar.d (DegreeLT W) (op W σ) z δ := {
    eq_zero_of_length_zero := fun _ => id
    d_lowers_length := KoszulTest.step W p
    d_sq := W.bar.dd
    preserves_length := preserves_length W σ
    d_comm_action := commutes_d p hz
    d_comm_relation := fun j => commutes_d p (hs j)
    homotopy := fun j => (u j).homotopy
    homotopy_comm := fun j _ => comm W σ (u j) _
    lift := fun j => lift p (hs j) (q j)
    annihilates_mod := power_annihilates_mod h }
  rw [← c.mapCohomology_right_eq_left p]
  apply (DifferentialModule.toCohomologyAction (c.rightHom p)).kill_iff.mpr
  intro x dx
  change ∃ m : ℕ, (c.actRight ^ m) x ∈ LinearMap.range W.bar.d
  rw [← eq_right_action hz]
  exact k.exists_pow_mem_range x dx (W.lengthComplex.filtrationFinite x)

end Operator

end

end OAI.CategoryTheory.BigradedDG.KoszulTest

namespace OAI.CategoryTheory.BigradedDG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

namespace KoszulTest
open BarFiltration

variable {I J L : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {d : L → Degree} (v : ∀ a, Morita.EvenCentralFamily A (d a))
    (P : Morita.RightModule A) (Q : Morita.Bimodule A B) (j : J)

structure EqualActions where
  a : L
  b : L
  degree_eq : d a = d b
  act_eq : ∀ i (x : Q.cohomology i j), (v a).val i ▷ x = (v b).val i ▷ x

def centralOperator (a : L) : CentralFamily (cohomologyIndex A.semicategory) where
  value := (v a).val
  commutes _ _ x := (v a).comm x

variable {v Q j}

def difference (g : EqualActions v Q j) : CentralFamily (cohomologyIndex A.semicategory) where
  value i := (v g.a).val i - (v g.b).val i
  commutes i k x := by
    change ((v g.a).val k - (v g.b).val k) ⋄ x =
      x ⋄ ((v g.a).val i - (v g.b).val i)
    erw [map_sub, LinearMap.sub_apply, map_sub]
    exact congrArg₂ (· - ·) ((v g.a).comm x) ((v g.b).comm x)

abbrev barPair (P : Morita.RightModule A) (Q : Morita.Bimodule A B) (j : J) : BarData :=
  (P.underlying.right ()).barData (Q.underlying.left j)

lemma annihilatesLeft (g : EqualActions v Q j) :
    Operator.AnnihilatesLeft (cohomologyBar (barPair P Q j)) (difference g) := by
  change ∀ i (x : Q.cohomology i j), ((v g.a).val i - (v g.b).val i) ▷ x = 0
  intro i x
  rw [map_sub, LinearMap.sub_apply, g.act_eq, sub_self]

variable {P} (h : ∀ i, Morita.ScalarRealization v P i)

abbrev CoeffRing := ∀ i, (h i).R

def generator (a : L) : CoeffRing h := fun i => (h i).scalar a

def δ (g : EqualActions v Q j) : CoeffRing h := generator h g.a - generator h g.b

abbrev ev (i : I) : CoeffRing h →+* (h i).R := Pi.evalRingHom _ i

def σ (i : I) : CoeffRing h →+* Module.End ℂ (P.cohomology () i) :=
  (h i).action.toRingHom.comp (ev h i)

lemma actsOnRight (g : EqualActions v Q j) :
    Operator.ActsOnRight (cohomologyBar (barPair P Q j)) (σ h) (difference g) (δ h g) := by
  change ∀ i (x : P.cohomology () i),
    (h i).action ((h i).scalar g.a - (h i).scalar g.b) x =
      x ◁ ((v g.a).val i - (v g.b).val i)
  intro i x
  rw [map_sub, LinearMap.sub_apply, Morita.ScalarRealization.action_eq,
      Morita.ScalarRealization.action_eq, map_sub]

lemma power_annihilates_mod {z} (tests : ∀ i, (h i).CharacterTest Q j z) (i x) :
    PowerAnnihilatesMod (σ h i) (generator h z) (relationIdeal (δ (Q := Q) (j := j) h)) x := by
  change PowerAnnihilatesMod _ _ _ (LinearMap.id (R := ℂ) x)
  apply PowerAnnihilatesMod.pull (σ := (h i).action.toRingHom)
    (ev h i) (Function.surjective_eval i) _ (fun _ _ => rfl)
  apply PowerAnnihilatesMod.of_tests
  intro k _ _ χ nil kill
  apply tests i χ
  · intro r hr
    exact nil r ((Morita.locallyNilpotent_iff _).mpr hr)
  · intro a b e u
    let g : EqualActions v Q j := ⟨a, b, e, u⟩
    rw [← sub_eq_zero, ← map_sub]
    exact kill (ev h i (δ h g)) (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨g, rfl⟩))

theorem locallyNilpotent_tensor {z} (tests : ∀ i, (h i).CharacterTest Q j z)
    {u : B.cohomHom j j} (right : ∀ i (x : Q.cohomology i j), (v z).val i ▷ x = x ◁ u) :
    Morita.LocallyNilpotent ((P ⊚ Q).rightEndAction () u) := by
  apply (Morita.locallyNilpotent_iff ((P ⊚ Q).rightAction.flip u)).mp
  refine RightOp.transfer (barPair P Q j) (Q.underlying.terminalAct j j)
    (centralOperator v z) u (fun i x => (right i x).symm) ?_
  have hz :
      Operator.ActsOnRight (cohomologyBar (barPair P Q j)) (σ h) (centralOperator v z)
        (generator h z) :=
    fun i x => (h i).action_eq z x
  refine Operator.locally_nilpotent (zeroInternalDifferentials_cohomologyBar (barPair P Q j)) hz
    (δ (Q := Q) (j := j) h) difference (actsOnRight h)
    (annihilatesLeft P) ?_
  exact power_annihilates_mod h tests

end KoszulTest

theorem koszul_support_test : Morita.BarNilpotenceCriterion := by
  intro I J L A B d v P Q j z u _ right test
  choose h tests using test
  exact KoszulTest.locallyNilpotent_tensor h tests right

end

end OAI.CategoryTheory.BigradedDG
