import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import OAI.AlgebraicTopology.SingularHomology.PathChains
import OAI.AlgebraicTopology.GroupoidVanKampen.Holonomy

/-!
Local fillings modulo boundaries glue to determine the top homology of closed simply connected
manifolds. In dimension four, Euler characteristic two then gives the integral homology of the
four-sphere.
-/

/-!
## Inclusion for complements of bounded nonempty convex subsets of model space

Build deformation equivalence with punctured outside any point of the subset.
-/

namespace OAI.AlgebraicTopology.SingularHomology

noncomputable section

open Function Metric Set Filter _root_.Topology TopologicalSpace ContinuousMap NatChainComplex
  Spheres
open scoped unitInterval
universe u v
variable {k : Type u} [CommRing k]

def inclusionOfSubset {V : Type v} [TopologicalSpace V] {A B : Set V} (h : A ⊆ B) : C(A, B) :=
  ⟨Set.inclusion h, continuous_inclusion ..⟩

lemma subtype_comp_inclusion {V : Type v} [TopologicalSpace V] {A B : Set V} (h : A ⊆ B) :
    (subtypeInclusion B).comp (inclusionOfSubset h) = subtypeInclusion A := rfl

namespace LocalHomology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S : Set E} {p : E}
variable (r : ℝ) (P : p ∈ S)

private def displacement (x : PuncturedSpace p) := x.1-p

omit [NormedSpace ℝ E] in
private lemma continuous_displacement : Continuous (fun x : PuncturedSpace p => displacement x) :=
  continuous_subtype_val.sub continuous_const

omit [NormedSpace ℝ E] in
private lemma norm_displacement_pos (x : PuncturedSpace p) : 0 < ‖displacement x‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr x.2)

private def radialPush (a : ℝ) (x : PuncturedSpace p) := p+(1+a*r/‖displacement x‖) • displacement x

private lemma continuous_radialPush :
    Continuous (fun w : I × PuncturedSpace p => radialPush r w.1 w.2) := by
  unfold radialPush; apply Continuous.add continuous_const
  exact Continuous.smul (continuous_const.add (Continuous.div (f := fun w : I ×
          PuncturedSpace p => w.1.val*r) (by fun_prop)
    ((continuous_displacement.comp continuous_snd).norm) (fun x => (norm_displacement_pos x.2).ne'))) (continuous_displacement.comp continuous_snd)

private lemma dist_radialPush (E : 0 ≤ r) (t : I) (x : PuncturedSpace p) :
    dist (radialPush r t x) p = ‖displacement x‖+t.val*r := by
  rw [dist_eq_norm, radialPush, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg]
  · rw [add_mul, one_mul, div_mul_cancel₀ _ (norm_displacement_pos x).ne']
  exact add_nonneg zero_le_one (div_nonneg (mul_nonneg t.2.1 E) (norm_nonneg _))

private lemma radialPush_zero (x : PuncturedSpace p) : radialPush r 0 x = x.val := by
  simp [radialPush, displacement]

private lemma radialPush_ne_center {r : ℝ} (h : 0 ≤ r) (t : I) (x : PuncturedSpace p) :
    radialPush r t x ∈ complementPoint p :=
  dist_pos.mp
    (by rw [dist_radialPush r h]; exact add_pos_of_pos_of_nonneg (norm_displacement_pos x) (mul_nonneg t.2.1 h))

variable {r} (G : 0 ≤ r) (v : S ⊆ closedBall p r) (K : Convex ℝ S)

abbrev compl_subset_puncture (P : p ∈ S) : Sᶜ ⊆ complementPoint p :=
  compl_subset_compl.mpr (singleton_subset_iff.mpr P)

include v G in
private lemma radialPush_one_mem_compl (x : PuncturedSpace p) : radialPush r 1 x ∈ Sᶜ := fun s => by
  have u : dist (radialPush r (1 : I) x) p ≤ r := v s
  rw [dist_radialPush r G] at u; simp at u; exact (norm_pos_iff.mp (norm_displacement_pos x)) u

private def pushToComplement : C(PuncturedSpace p,↥(Sᶜ)) :=
  ⟨fun x => ⟨radialPush r 1 x, radialPush_one_mem_compl G v x⟩,
 by apply Continuous.subtype_mk; exact (continuous_radialPush (p:=p) r).comp (f:=fun x => (1,x)) (by fun_prop)⟩

include G P K in
private lemma radialPush_mem_compl (x : PuncturedSpace p) (hx : x.val ∉ S) (t : I) :
    radialPush r t x ∉ S := fun p1 => by
  let a := 1+t.val*r/‖displacement x‖
  have E : (1 : ℝ) ≤ a := le_add_of_nonneg_right (div_nonneg (mul_nonneg t.2.1 G) (norm_nonneg _))
  have A := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) E
  have W : x.val = (1-a⁻¹)•p+a⁻¹• radialPush r t x := by
    rw [show radialPush r t x = p+a•(x.val-p) from rfl, smul_add, smul_smul, inv_mul_cancel₀ A.ne', sub_smul, one_smul, one_smul]; abel
  exact hx (by rw [W]; exact K P p1 (sub_nonneg.mpr (inv_le_one_of_one_le₀ E)) (inv_pos.mpr A).le (sub_add_cancel ..))

include K in
theorem inclusion_compl_quasiIso (H : Bornology.IsBounded S) :
    (pushforward (k := k) (inclusionOfSubset (compl_subset_puncture P))).QuasiIso := by
  obtain ⟨r, hr, W⟩ := H.subset_closedBall_lt 0 p
  apply quasiIso_of_homotopyInverse (g := pushToComplement hr.le W)
  ·
    apply Homotopic.symm; refine ⟨{
      toFun := fun (w : I × (Sᶜ : Set E)) => ⟨radialPush r w.1 (inclusionOfSubset (compl_subset_puncture P) w.2), radialPush_mem_compl P hr.le K (inclusionOfSubset (compl_subset_puncture P) w.2) w.2.2 w.1⟩
      continuous_toFun := ?_, map_zero_left := fun x => Subtype.ext (radialPush_zero _ _), map_one_left := fun _ => rfl }⟩
    apply Continuous.subtype_mk; exact (continuous_radialPush r).comp (f := fun (w : I × (Sᶜ : Set E)) => (w.1, inclusionOfSubset (compl_subset_puncture P) w.2)) (by fun_prop)
  apply Homotopic.symm; exact ⟨{
      toFun := fun w => ⟨radialPush r w.1 w.2, radialPush_ne_center hr.le w.1 w.2⟩
      continuous_toFun := (continuous_radialPush r).subtype_mk _, map_zero_left := fun x => Subtype.ext (radialPush_zero _ _), map_one_left := fun _ => rfl }⟩

end LocalHomology

end

end OAI.AlgebraicTopology.SingularHomology

/-!
## Local homology on charts restricted to position of shells

`localChains` standard relative homology complex.
-/

namespace OAI.AlgebraicTopology.SingularHomology.LocalHomology

noncomputable section

open Function Metric Set Filter _root_.Topology TopologicalSpace ContinuousMap NatChainComplex
  NatChainComplex.Subcomplex Spheres
open scoped unitInterval
universe u v w
variable {k : Type u} [CommRing k]
variable {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L M : Set X} {a : X} {n m : ℕ} {x : Chains k X n}

abbrev complementChains (k : Type u) [CommRing k] (K : Set X) := subspaceChains k Kᶜ

abbrev localChains (k : Type u) [CommRing k] (K : Set X) := (complementChains k K).rel

abbrev complementChains_antitone (h : K ⊆ L) :
    IsSubcomplexOf (complementChains k L) (complementChains k K) :=
  subspaceChains_mono (compl_subset_compl.mpr h)

abbrev restrictMap (h : K ⊆ L) : Hom (localChains k L) (localChains k K) :=
  quotientOfLE (complementChains_antitone h)

theorem restrictMap_class (hx : (complementChains k L).IsRelCycle x) (p : K ⊆ L) :
    (LocalHomology.restrictMap p (k := k)).homologyMap n (relClass x hx) =
      relClass x (hx.mono (complementChains_antitone p)) := rfl

structure HasBallLocalHomology (k : Type u) [CommRing k] (m : ℕ) (K : Set X) : Prop where
  singleGenerator : HasSingleGenerator (localChains k K) (m+1)
  restrict_quasiIso : ∀ x : X, ∀ h : x ∈ K, (LocalHomology.restrictMap (k := k) (singleton_subset_iff.mpr h)).QuasiIso

-- Number of parameters `m`.
lemma hasBallLocalHomology_of_convex (K : Set (CoordSpace m)) (H : Convex ℝ K) (U : K.Nonempty)
    (p : IsCompact K) :
    HasBallLocalHomology k m K := by
 let L (x : CoordSpace m) (u : x ∈ K) := inclusion_compl_quasiIso (k := k) u H p.isBounded
 refine ⟨?_, fun x a => ?_⟩
 · obtain ⟨x, hx⟩ := U
   exact hasSingleGenerator_succ (shortExact_pair Kᶜ) ((Hom.hasSingleGenerator_iff (L x hx)).mpr
       (Spheres.punctured_space _)) fun i => Spheres.contractible_exactAt
 refine ShortExact.quasiIso_right (q := (Hom.id (chain k _))) (shortExact_pair (k := k) Kᶜ)
   (shortExact_pair (k := k) (complementPoint x)) (p := pushforward
     (inclusionOfSubset (compl_subset_puncture a))) ?_ ?_ (L x a) ?_
 · rw [pushforward_comp, subtype_comp_inclusion]; apply Hom.ext; intro _ _; rfl
 · apply Hom.ext; intro n y; rfl
 exact (Hom.id _).quasiIso_of_bijective (fun _ => ⟨fun _ _ e => e, fun x => ⟨x, rfl⟩⟩)

variable {f : C(Y, X)} (h : IsOpenEmbedding f)

abbrev chartMap (f : C(Y, X)) (K : Set X) : Hom (localChains k (f ⁻¹' K)) (localChains k K) :=
  relativePushforward f Kᶜ

lemma restrict_chartMap (f : C(Y, X)) (p : K ⊆ L) :
    (LocalHomology.restrictMap (Set.preimage_mono (f := f) p)).trans (chartMap (k := k) f K) =
      (chartMap f L).trans (LocalHomology.restrictMap p) := by
 ext n x; obtain ⟨y, rfl⟩ := (complementChains k (f ⁻¹' L)).repr x; rfl

include h
lemma chartMap_quasiIso (p : IsClosed K) (w : K ⊆ Set.range f) :
    (chartMap f (k := k) K).QuasiIso := by
 apply excision f h.isEmbedding (B := Kᶜ)
 rw [IsOpen.interior_eq p.isOpen_compl, IsOpen.interior_eq h.isOpen_range]; intro x _; by_cases x ∈ K; exacts [Or.inl (w ‹_›), Or.inr ‹_›]

lemma hasBallLocalHomology_of_chart [T2Space X] (p : IsCompact K) (w : K ⊆ Set.range f)
    (c : HasBallLocalHomology k m (f ⁻¹' K)) :
    HasBallLocalHomology k m K := by
 refine ⟨(Hom.hasSingleGenerator_iff (chartMap_quasiIso h p.isClosed w)).mp c.singleGenerator,
     fun x a => ?_⟩
 obtain ⟨y, rfl⟩ := w a; let l := singleton_subset_iff.mpr a
 let d := Set.preimage_mono (f := f) l
 have e : (LocalHomology.restrictMap d (k := k)).QuasiIso := by
   suffices g :
       ∀ M : Set Y, M = {y} → ∀ z : M ⊆ f ⁻¹' K, (LocalHomology.restrictMap
           (k := k) z).QuasiIso from g _ (Set.ext fun x => h.injective.eq_iff) d
   rintro _ rfl w; exact c.restrict_quasiIso y a
 have q :=
   Hom.QuasiIso.comp e (chartMap_quasiIso h (K := {f y}) isClosed_singleton
       (singleton_subset_iff.mpr (mem_range_self _)))
 rw [restrict_chartMap f l] at q
 intro n; have Q := q n; rw [Hom.homologyMap_comp] at Q; let e := chartMap_quasiIso (k := k) h p.isClosed w n
 exact Function.Bijective.of_comp_iff ((LocalHomology.restrictMap (k := k) l).homologyMap n) e |>.mp
   Q

end

end OAI.AlgebraicTopology.SingularHomology.LocalHomology

namespace OAI.AlgebraicTopology.SingularHomology.LocalHomology

noncomputable section

open Function Metric Set Filter _root_.Topology TopologicalSpace ContinuousMap NatChainComplex
  NatChainComplex.Subcomplex Spheres
open scoped unitInterval
universe u v
variable {k : Type u} [CommRing k] {X : Type v} [TopologicalSpace X]
 {K L M : Set X} {n : ℕ} {z : Chains k X n} {a b c : Chains k X (n+1)}

abbrev Fills (K : Set X) (z : Chains k X n) (a : Chains k X (n+1)) :=
  SupportedOn Kᶜ ((chain k X).d a-z)

lemma relBoundary_iff_exists_filling : (complementChains k K).IsRelBoundary z ↔ ∃ a, Fills K z a :=
  (complementChains k K).isRelBoundary_iff _

lemma fills_zero_iff : Fills K 0 a ↔ (complementChains k K).IsRelCycle a := by
  rw [isRelCycle_iff]; simp [Fills, SupportedOn, complementChains]

lemma Fills.restrict (hx : Fills L z a) (w : K ⊆ L) : Fills K z a :=
  complementChains_antitone w n hx

lemma Fills.of_equiv (h : Fills K z a) (p : (complementChains k K).IsRelBoundary (b-a)) :
    Fills K z b := by
 have Z : (complementChains k K).IsRelCycle (b-a) := IsBoundary.isCycle p
 replace Z := ((complementChains k K).isRelCycle_iff _).mp Z
 rw [map_sub] at Z
 rw [Fills, show (chain k X).d b-z = (chain k X).d b-(chain k X).d a+((chain k X).d a-z) by abel]
 exact SupportedOn.add Z h

lemma Fills.diff_relCycle (h : Fills K z a) (p : Fills K z b) :
    (complementChains k K).IsRelCycle (a-b) := by
 rw [isRelCycle_iff, map_sub]; exact (show (chain k X).d a-(chain k X).d b = ((chain k X).d a-z)-((chain k X).d b-z) by abel).symm ▸ SupportedOn.sub h p

lemma Fills.add_relCycle (ha : Fills K z a) (p : (complementChains k K).IsRelCycle b) :
    Fills K z (b+a) := by
 rw [Fills, map_add, add_sub_assoc]; exact SupportedOn.add (((complementChains k K).isRelCycle_iff _).mp p) ha

private def fillingSetoid (K : Set X) (z : Chains k X n) : Setoid {a // Fills K z a} :=
 Setoid.ker (fun (y : {a // Fills K z a}) => (LinearMap.range (localChains k K).d).mkQ
     ((complementChains k K).proj.f y.1))

def FillingClasses (K : Set X) (z : Chains k X n) := Quotient (fillingSetoid K z)

def fillingClass (hx : Fills K z a) : FillingClasses K z := Quotient.mk (fillingSetoid K z) ⟨a, hx⟩

lemma fillingClass_eq (h : Fills K z a) (p : Fills K z b) :
    fillingClass h = fillingClass p ↔ (complementChains k K).IsRelBoundary (a-b) := by
 change Quotient.mk (fillingSetoid K z) _ = Quotient.mk _ _ ↔ _; rw [Quotient.eq]
 change ((LinearMap.range (localChains k K).d).mkQ _ = (LinearMap.range (localChains k K).d).mkQ
     _) ↔ _
 rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, IsRelBoundary, map_sub]

lemma exists_fillingClass (x : FillingClasses K z) :
    ∃ (a : _) (h : Fills K z a), fillingClass h = x :=
  Quotient.inductionOn x fun y => ⟨y.val, y.2, rfl⟩

def restrictFilling (p : K ⊆ L) (z : Chains k X n) : FillingClasses L z → FillingClasses K z :=
 Quotient.lift (fun x : {a // Fills L z a} => fillingClass (Fills.restrict x.2 p)) fun x y h =>
  (fillingClass_eq ..).2 (IsRelBoundary.mono ((fillingClass_eq ..).1
        (show fillingClass (K := L) (a := x.val) x.2 = fillingClass (K := L)
          (a := y.val) y.2 from Quotient.sound h)) (complementChains_antitone p))

lemma restrictFilling_trans (p : K⊆L) (q : L⊆M) (w : FillingClasses M z) : restrictFilling p z (restrictFilling q z w)=restrictFilling (p.trans q) z w := by obtain ⟨a,h,rfl⟩ := exists_fillingClass w; rfl
-- Action relative to anchor a.
private def differenceClass (h : Fills K z a) : FillingClasses K z → (localChains k K).H (n+1) :=
 Quotient.lift (fun x : {b // Fills K z b} => relClass (x.val-a) (Fills.diff_relCycle x.2 h)) fun x
   y p => by
   apply (relClass_eq ..).2
   have w : (complementChains k K).IsRelBoundary (x.val-y.val) :=
     (fillingClass_eq x.2 y.2).1 (show fillingClass (K := K) (z := z) (a := x.val) x.2 =
         fillingClass (K := K) (z := z) (a := y.val) y.2 from Quotient.sound p)
   exact (show x.val-a-(y.val-a) = x.val-y.val by abel).symm ▸ w

noncomputable def fillingEquiv (h : Fills K z a) : FillingClasses K z ≃ (localChains k K).H (n+1) :=
  Equiv.ofBijective (differenceClass h) (by
 constructor
 · intro x y e; obtain ⟨b, hb, rfl⟩ := exists_fillingClass x; obtain ⟨c, hc, rfl⟩ := exists_fillingClass y
   apply (fillingClass_eq ..).2; rw [show b-c = b-a-(c-a) by abel]; exact (relClass_eq (hb.diff_relCycle h) (hc.diff_relCycle h)).1 e
 intro x; obtain ⟨b, hb, rfl⟩ := exists_relClass x
 refine ⟨fillingClass (h.add_relCycle hb), (relClass_eq (Fills.diff_relCycle (h.add_relCycle hb) h)
       hb).2 ?_⟩
 rw [add_sub_cancel_right, sub_self]; exact IsRelBoundary.of_boundary IsBoundary.zero)

lemma fillingEquiv_restrict (hx : Fills L z a) (p : K ⊆ L) (x : FillingClasses L z) :
    fillingEquiv (hx.restrict p) (restrictFilling p z x) = (LocalHomology.restrictMap p).homologyMap
      (n+1) (fillingEquiv hx x) := by
  obtain ⟨b, hb, rfl⟩ := exists_fillingClass x; rfl

lemma restrictFilling_bijective (hx : Fills L z a) (p : K ⊆ L)
    (h : Bijective ((LocalHomology.restrictMap (k := k) p).homologyMap (n+1))) :
    Bijective (restrictFilling p z) := by
 rw [show restrictFilling p z = (fillingEquiv (hx.restrict p)).symm ∘
     ((LocalHomology.restrictMap p).homologyMap (n+1)) ∘ fillingEquiv hx from funext (fun x => by
     rw [Function.comp_apply, Function.comp_apply, ← fillingEquiv_restrict]; simp)]
 exact (fillingEquiv (hx.restrict p)).symm.bijective.comp (h.comp (fillingEquiv hx).bijective)

abbrev zero_fills_zero (K : Set X) : Fills (k := k) (n := n) K 0 0 :=
  fills_zero_iff.mpr (IsRelCycle.of_cycle IsCycle.zero)

def zeroFillingEquiv (K : Set X) :
    FillingClasses K (0 : Chains k X n) ≃ (localChains k K).H (n+1) :=
  fillingEquiv (zero_fills_zero K)

lemma zeroFillingEquiv_restrict (p : K ⊆ L) (x : FillingClasses L (0 : Chains k X n)) :
    zeroFillingEquiv K (restrictFilling p 0 x) = (LocalHomology.restrictMap p).homologyMap (n+1)
      (zeroFillingEquiv L x) :=
  fillingEquiv_restrict (zero_fills_zero _) p x

end

end OAI.AlgebraicTopology.SingularHomology.LocalHomology

/-! ## Neighborhoods, high compact patch condition, and gluing of primitive classes -/

namespace OAI.AlgebraicTopology.SingularHomology.LocalHomology

noncomputable section

open Function Metric Set Filter _root_.Topology TopologicalSpace ContinuousMap NatChainComplex
  NatChainComplex.Subcomplex Spheres
universe u v
variable {k : Type u} [CommRing k] {X : Type v} [TopologicalSpace X]
 {K L M : Set X} {n m : ℕ} {x : Chains k X n} {a b c : Chains k X (n+1)}

lemma supported_off_of_pointwise (h : ∀ x' ∈ K, SupportedOn ({x'}ᶜ) x) : SupportedOn Kᶜ x :=
 (supportedOn_iff ..).2 (fun z hz t hu => (((supportedOn_iff ..).1
         (h ((show Simplex X n from z) t) hu)) z hz t) (mem_singleton _))

lemma fills_of_pointwise (h : ∀ x' ∈ K, Fills {x'} x a) : Fills K x a :=
  supported_off_of_pointwise h

lemma exists_open_disjoint_support [T2Space X] (h : SupportedOn Kᶜ x) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ SupportedOn Vᶜ x := by
 let S : Finset (Simplex X n) := (x : (singular X).Ch k n).support
 let V := ⋃ z ∈ S, Set.range (z : Simplex X n)
 have A : IsClosed V :=
   (S.isCompact_biUnion (fun z _ => isCompact_range (show Simplex X n from z).continuous)).isClosed
 refine ⟨Vᶜ, A.isOpen_compl, fun t ht hQ => ?_, (supportedOn_iff ..).2
     (fun z u v e => e (show (show Simplex X n from z) v ∈ V from mem_iUnion₂.mpr
         ⟨z, u, mem_range_self _⟩))⟩
 obtain ⟨z, hz, w, e⟩ := mem_iUnion₂.mp hQ
 exact ((supportedOn_iff ..).1 h z hz w) (e.symm ▸ ht)

lemma exists_open_relBoundary [T2Space X] (h : (complementChains k K).IsRelBoundary x) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ (complementChains k V).IsRelBoundary x := by
 obtain ⟨a, p⟩ := relBoundary_iff_exists_filling.mp h; obtain ⟨V, H, W, M⟩ := exists_open_disjoint_support p; exact ⟨V, H, W, relBoundary_iff_exists_filling.mpr ⟨a, M⟩⟩

lemma relCycle_of_pointwise (h : ∀ x' ∈ K, (complementChains k {x'}).IsRelCycle x) :
    (complementChains k K).IsRelCycle x := by
 cases n with
 | zero => exact IsCycle.degree_zero _
 | succ n => exact ((complementChains k K).isRelCycle_iff x).mpr (supported_off_of_pointwise (fun y hy=> ((complementChains k {y}).isRelCycle_iff _).mp (h y hy)))

lemma fills_union (h : Fills K x a) (p : Fills L x a) : Fills (K∪L) x a :=
  fills_of_pointwise fun _ hy => (hy : _ ∨ _).elim
  (fun m => Fills.restrict h (singleton_subset_iff.mpr m)) (fun m => Fills.restrict p
      (singleton_subset_iff.mpr m))

lemma diff_relCycle_inter (h : Fills K x a) (p : Fills L x b) :
    (complementChains k (K∩L)).IsRelCycle (a-b) :=
  Fills.diff_relCycle (h.restrict inter_subset_left) (p.restrict inter_subset_right)

lemma glue_fillings (P : IsClosed K) (Q : IsClosed L) (h : Fills K x a) (p : Fills L x b)
 (w : (complementChains k (K∩L)).IsRelBoundary (a-b)) : ∃ c, Fills (K∪L) x c ∧
   (complementChains k K).IsRelBoundary (c-a) ∧ (complementChains k L).IsRelBoundary (c-b) := by
 let T := coverSubcomplex k Kᶜ Lᶜ; obtain ⟨d, H⟩ := relBoundary_iff_exists_filling.mp w; let y := (chain k X).d d-(a-b); change SupportedOn (K∩L)ᶜ y at H
 have l :=
   acyclicQuotient_cover (k := k) (A := Kᶜ) (B := Lᶜ)
     (by rw [P.isOpen_compl.interior_eq, Q.isOpen_compl.interior_eq])
 have V : T.IsRelCycle y := (T.isRelCycle_iff y).mpr (by
   rw [show (chain k X).d y = -((chain k X).d a-x)+((chain k X).d b-x) by dsimp only [y]; rw [map_sub, (chain k X).d_d, map_sub]; abel]
   exact (mem_coverSubcomplex_iff ..).mpr ⟨_, (subspaceChains k Kᶜ).S.neg_mem h, _, p, rfl⟩)
 rw [compl_inter] at H; obtain ⟨z, E, r⟩ := l.exists_preimage_mod H V; obtain ⟨i, hi, j, hj, bm⟩ := (mem_coverSubcomplex_iff ..).mp r
 let c := b-j
 have J : c-b= -j := by dsimp only [c]; abel
 have E : c-a= (chain k X).d (z-d)+i := by dsimp only [y] at bm; rw [eq_sub_of_add_eq bm,map_sub]; dsimp only [c]; abel
 have u : (complementChains k K).IsRelBoundary (c-a) := by rw [E]; exact IsRelBoundary.add (IsRelBoundary.of_boundary (IsBoundary.d _)) (IsRelBoundary.of_mem hi)
 have v : (complementChains k L).IsRelBoundary (c-b) := by rw [J]; exact IsRelBoundary.of_mem ((complementChains k L).S.neg_mem hj)
 exact ⟨c, fills_union (h.of_equiv u) (p.of_equiv v), u, v⟩

abbrev HasEuclideanLocalHomology (k : Type u) [CommRing k] (X : Type v) [TopologicalSpace X]
    (m : ℕ) :=
  ∀ x : X, HasSingleGenerator (localChains k {x}) (m+1)

def DetectedAtPoints (k : Type u) [CommRing k] (m : ℕ) (K : Set X) : Prop :=
  ∀ {n} (z : Chains k X n), m < n → (∀ x ∈ K, (complementChains k {x}).IsRelBoundary z)→
    (complementChains k K).IsRelBoundary z

lemma DetectedAtPoints.empty : DetectedAtPoints k m (∅ : Set X) :=
  fun x _ _ => IsRelBoundary.of_mem (show SupportedOn
      (∅ᶜ) x by rw [compl_empty]; exact supportedOn_univ _)

lemma HasBallLocalHomology.detectedAtPoints (w : HasBallLocalHomology k m K) :
    DetectedAtPoints k m K := by
 classical
 rcases K.eq_empty_or_nonempty with rfl|b; exact DetectedAtPoints.empty
 obtain ⟨x, hx⟩ := b; intro n z _ q
 have e :=
   relCycle_of_pointwise (fun x hx => show (complementChains k {x}).IsRelCycle
       z from IsBoundary.isCycle (q x hx))
 apply (relClass_eq_zero e).mp; apply (w.restrict_quasiIso x hx n).1; rw [restrictMap_class, map_zero]; exact (relClass_eq_zero ..).2 (q x hx)

lemma DetectedAtPoints.vanish (D : HasEuclideanLocalHomology k X m) (h : m+1 < n)
    (p : (complementChains k K).IsRelCycle x) (q : DetectedAtPoints k m K) :
    (complementChains k K).IsRelBoundary x :=
  q x (by omega) fun x' hx => (D x').exactAt_of_ne n (by omega) _
 (show (complementChains k {x'}).IsRelCycle x from p.mono (complementChains_antitone (singleton_subset_iff.mpr hx)))

lemma DetectedAtPoints.union (d : HasEuclideanLocalHomology k X m) (P : IsClosed K) (Q : IsClosed L)
 (h : DetectedAtPoints k m K) (p : DetectedAtPoints k m L) (w : DetectedAtPoints k m (K∩L)) :
   DetectedAtPoints k m (K∪L) := by
 intro n z H hq; obtain ⟨a, ha⟩ := relBoundary_iff_exists_filling.mp (h z H (fun x hx => hq x (Or.inl hx))); obtain ⟨b, hb⟩ := relBoundary_iff_exists_filling.mp (p z H (fun x hx => hq x (Or.inr hx)))
 obtain ⟨c, hc, _⟩ := glue_fillings P Q ha hb (w.vanish d (by omega) (diff_relCycle_inter ha hb)); exact relBoundary_iff_exists_filling.mpr ⟨c, hc⟩

end

end OAI.AlgebraicTopology.SingularHomology.LocalHomology

/-! ## Union induction from local chart stones -/

namespace OAI.AlgebraicTopology.SingularHomology.LocalHomology

noncomputable section

open Function Metric Set Filter _root_.Topology TopologicalSpace ContinuousMap NatChainComplex
  NatChainComplex.Subcomplex Spheres
universe u v
variable {k : Type u} [CommRing k] {X : Type v} [TopologicalSpace X] [T2Space X]
 {K L M : Set X} {n m : ℕ} {x : Chains k X n}

abbrev HasEuclideanCharts (X : Type v) [TopologicalSpace X] (m : ℕ) : Prop :=
  ∀ x : X, ∃ f : C(CoordSpace m, X), IsOpenEmbedding f ∧ x ∈ Set.range f

namespace Charts
variable {f : C(CoordSpace m, X)} (F : IsOpenEmbedding f)
include F
lemma hasBallLocalHomology_image {A : Set (CoordSpace m)} (p : Convex ℝ A) (e : IsCompact A)
    (a : A.Nonempty) :
    HasBallLocalHomology k m (f '' A) := by
 apply hasBallLocalHomology_of_chart F (e.image F.continuous) (image_subset_range _ _); rw [Set.preimage_image_eq _ F.injective]; exact hasBallLocalHomology_of_convex A p a e

omit F in
lemma euclideanLocalHomology (D : HasEuclideanCharts X m) : HasEuclideanLocalHomology k X m := by
 intro x; obtain ⟨f, F, y, rfl⟩ := D x
 have P : HasBallLocalHomology k m (f '' {y}) :=
   hasBallLocalHomology_image F (convex_singleton y) (isCompact_singleton) (singleton_nonempty _)
 rw [image_singleton] at P; exact P.singleGenerator

omit [T2Space X] in
lemma exists_closedBall_subset {x : X} (p : x ∈ Set.range f) {O : Set X} (u : O ∈ 𝓝 x) :
    ∃ (y : CoordSpace m) (r : ℝ), 0 < r ∧ f y = x ∧
    (f '' closedBall y r) ⊆ O := by
 obtain ⟨y, rfl⟩ := p
 obtain ⟨r, E, G⟩ :=
   Metric.nhds_basis_closedBall.mem_iff.mp (F.continuous.continuousAt.preimage_mem_nhds u)
 exact ⟨y, r, E, rfl, image_subset_iff.mpr G⟩

omit [T2Space X] in
lemma center_mem_interior {r : ℝ} {y : CoordSpace m} (e : 0 < r) :
    f y ∈ interior (f '' closedBall y r) :=
 (interior_maximal (image_mono ball_subset_closedBall) (F.isOpenMap _ isOpen_ball))
      (Set.mem_image_of_mem _ (mem_ball_self e))

-- Union induction with arbitrary family closed under intersections.
omit F in
theorem detectedAtPoints_biUnion {ι : Type*} {m : ℕ} (D : HasEuclideanLocalHomology k X m)
    (R : Set X→ Prop) (b : ∀ {K L}, R K → R L → R (K∩L))
 (o : ∀ {K}, R K→ IsCompact K) (r : ∀ {K}, R K→ DetectedAtPoints k m K) (s : Finset ι) : ∀ f :
   ι→ Set X, (∀ i ∈ s, R (f i)) → DetectedAtPoints k m (⋃ i ∈ s, f i) := by
 classical
 induction s using Finset.induction with
 | empty => simp only [Finset.notMem_empty, IsEmpty.forall_iff,iUnion_of_empty,iUnion_empty]; exact fun _ _ => DetectedAtPoints.empty
 | insert i s is ih =>
   intro f e; have I := e i (Finset.mem_insert_self ..); have J : ∀ j ∈ s, R (f j) := fun j l => e j (Finset.mem_insert_of_mem l)
   rw [Finset.set_biUnion_insert]
   intro n z W Q; exact DetectedAtPoints.union D (o I).isClosed (Finset.isCompact_biUnion _ (fun i p => o (J i p))).isClosed (r I) (ih f J) (by
       rw [inter_iUnion₂]; exact ih (fun j => f i∩f j) (fun j p => b I (J j p))) z W Q

lemma detectedAtPoints_of_cover (D : HasEuclideanLocalHomology k X m) (e : IsCompact K)
    (p : K ⊆ Set.range f) :
    DetectedAtPoints k m K := by
 intro i z k' h
 have W (x : K) :
     ∃ V : Set (CoordSpace _), x.val ∈ interior (f '' V) ∧ IsCompact V ∧ Convex ℝ V ∧
       (complementChains k (f '' V)).IsRelBoundary z := by
   obtain ⟨U, A, B, C⟩ := exists_open_relBoundary (h x x.2)
   obtain ⟨y, r, hr, yx, b⟩ := exists_closedBall_subset F (p x.2) (A.mem_nhds (B (mem_singleton _)))
   exact ⟨closedBall y r, yx ▸ center_mem_interior F hr, isCompact_closedBall _ _,
       convex_closedBall _ _, C.mono (complementChains_antitone b)⟩
 choose V H IC UX EX using W
 obtain ⟨S, VV⟩ :=
   e.elim_finite_subcover (fun x => interior (f '' V x)) (fun _ => isOpen_interior)
     (fun x p => mem_iUnion.mpr ⟨(⟨x, p⟩ : K), H _⟩)
 have U : K ⊆ ⋃ i ∈ S, f '' V i := fun x hx => by
   obtain ⟨i, hi, H⟩ := mem_iUnion₂.mp (VV hx); exact mem_iUnion₂.mpr ⟨i, hi, interior_subset H⟩
 let R (A : Set X) := ∃ V : Set _, A = f '' V ∧ IsCompact V ∧ Convex ℝ V
 refine IsRelBoundary.mono (?_ : (complementChains k (⋃ i ∈ S, f '' V i)).IsRelBoundary z)
   (complementChains_antitone U)
 refine detectedAtPoints_biUnion D R ?_ ?_ ?_ S (fun i => f '' V i)
   (fun i _ => ⟨V i, rfl, IC _, UX _⟩) z k' ?_
 · rintro K L ⟨A, rfl, C, x⟩ ⟨B, rfl, d, y⟩; exact ⟨A∩B, (image_inter F.injective).symm, C.inter d, x.inter y⟩
 · rintro K ⟨A, rfl, C, p⟩; exact C.image f.continuous
 · rintro K ⟨V,rfl,C,p⟩; rcases V.eq_empty_or_nonempty with rfl|V; exacts [by rw [image_empty]; exact DetectedAtPoints.empty,(hasBallLocalHomology_image F p C V).detectedAtPoints]
 intro x u; obtain ⟨i, hi, v⟩ := mem_iUnion₂.mp u; exact (EX i).mono (complementChains_antitone (singleton_subset_iff.mpr v))

end Charts
open Charts

lemma detectedAtPoints_compact (p : HasEuclideanCharts X m) (E : IsCompact K) :
    DetectedAtPoints k m K := by
 have D : HasEuclideanLocalHomology k X m := euclideanLocalHomology p
 choose f J H using fun x : K => p x
 let V (x : K) := f x '' closedBall (Classical.choose (H x)) 1
 obtain ⟨S, VV⟩ :=
   E.elim_finite_subcover (fun x => interior (V x)) (fun _ => isOpen_interior) (fun x hx => by
     let w : K := ⟨x, hx⟩; exact mem_iUnion.mpr ⟨w, (show (w : X) ∈ interior (V w) from (H w).choose_spec ▸ center_mem_interior (J w) zero_lt_one)⟩)
 let B (x : K) := K∩V x
 have C : K=⋃ x ∈ S, B x := by
   rw [show B = fun x => K∩V x from rfl, ← inter_iUnion₂]; apply (Set.inter_eq_self_of_subset_left ?_).symm
   intro x h; obtain ⟨i, hi, H⟩ := mem_iUnion₂.mp (VV h); exact mem_iUnion₂.mpr ⟨i, hi, interior_subset H⟩
 let Q (A : Set X) := IsCompact A ∧ ∃ f : C(CoordSpace m, X), IsOpenEmbedding f ∧ A ⊆ Set.range f
 suffices H : DetectedAtPoints k m (⋃ x ∈ S, B x) from congrArg (DetectedAtPoints k m) C ▸ (@H)
 intro n z N Z; refine detectedAtPoints_biUnion D Q ?_ (fun {_} v => v.1) ?_ S B (fun i p => ?_) z N Z
 · rintro K L ⟨v, f, J, H⟩ ⟨u, -⟩; exact ⟨v.inter u, f, J, inter_subset_left.trans H⟩
 · rintro K ⟨v, f, J, H⟩; exact detectedAtPoints_of_cover J D v H
 exact ⟨E.inter ((isCompact_closedBall ..).image (f i).continuous), f i, J _,
     inter_subset_right.trans (image_subset_range ..)⟩

end

end OAI.AlgebraicTopology.SingularHomology.LocalHomology

/-! Locus of comparing two elements is open by representative/support control. No assumption
about orientability. -/

namespace OAI.AlgebraicTopology.SingularHomology.LocalHomology

noncomputable section

open Function Metric Set Filter _root_.Topology TopologicalSpace ContinuousMap NatChainComplex
  NatChainComplex.Subcomplex Spheres GroupoidVanKampen
open scoped unitInterval
universe u v
variable {k : Type u} [CommRing k] {X : Type v} [TopologicalSpace X] [T2Space X]
 {K L M Ω U' : Set X} {n m : ℕ} {z : Chains k X n}
 {x : X} {P : HasEuclideanCharts X m}

abbrev atPoint (hx : x ∈ K) : FillingClasses K z → FillingClasses {x} z :=
  restrictFilling (singleton_subset_iff.mpr hx) _

omit [T2Space X] in
lemma atPoint_restrict {hx : x ∈ K} (p : K ⊆ L) (v : FillingClasses L z) :
    atPoint hx (restrictFilling p z v) = atPoint (p hx) v :=
  restrictFilling_trans ..

namespace HasBallLocalHomology
variable (s : HasBallLocalHomology k n K) (p : (chain k X).IsCycle z)
include s p

def fillingEquivOfBall : k ≃ FillingClasses K z := by
 have Q : ∃ x, Fills K z x :=
   relBoundary_iff_exists_filling.mp (s.singleGenerator.exactAt_of_ne n (by omega)
       ( (complementChains k K).proj.f z) (IsRelCycle.of_cycle p))
 exact ((fillingEquiv Q.choose_spec).trans
     (Nonempty.some s.singleGenerator.homology_equiv).toEquiv).symm

omit [T2Space X] in
lemma bijective_atPoint (h : x ∈ K) : Bijective (atPoint (z := z) h) := by
 obtain ⟨a, ha, r⟩ := exists_fillingClass (s.fillingEquivOfBall p 0); exact restrictFilling_bijective ha (singleton_subset_iff.mpr h) ((s.restrict_quasiIso x h) _)

end HasBallLocalHomology

lemma isOpen_agreement {p : Ω ⊆ K} {q : U' ⊆ L} (o : IsOpen Ω) (v : IsOpen U') (a : FillingClasses K z) (b : FillingClasses L z) : IsOpen {x | ∃ (u : x∈Ω) (w : x∈U'), atPoint (p u) a=atPoint (q w) b} := by
  obtain ⟨a, ha, rfl⟩ := exists_fillingClass a; obtain ⟨b, hb, rfl⟩ := exists_fillingClass b
  apply isOpen_iff_mem_nhds.mpr; rintro x ⟨u, w, e⟩
  obtain ⟨M, H, D, Z⟩ :=
    exists_open_relBoundary (show (complementChains k {x}).IsRelBoundary
        (a-b) from (fillingClass_eq (ha.restrict (singleton_subset_iff.mpr (p u)))
          (hb.restrict (singleton_subset_iff.mpr (q w)))).mp e)
  refine mem_of_superset (inter_mem (H.mem_nhds (D (mem_singleton _)))
      (inter_mem (o.mem_nhds u) (v.mem_nhds w))) ?_
  rintro x ⟨r, i, j⟩; exact ⟨i, j, (fillingClass_eq ..).mpr (Z.mono (complementChains_antitone (singleton_subset_iff.mpr r)))⟩

-- Choose *one* site per point.
namespace HasEuclideanCharts
variable (p : HasEuclideanCharts X m)

def chart (x : X) := (p x).choose

omit [T2Space X] in
lemma isOpenEmbedding_chart (x) : IsOpenEmbedding (chart p x) := (p x).choose_spec.1

def center (x) := ((p x).choose_spec.2).choose

omit [T2Space X] in
lemma chart_center (x : X) : chart p x (center p x) = x := ((p x).choose_spec.2).choose_spec

abbrev openImage (x) := chart p x '' ball (center p x) 1

abbrev closedImage (x) := chart p x '' closedBall (center p x) 1

omit [T2Space X] in
lemma mem_openImage (x) : x ∈ openImage p x :=
  ⟨center p x, mem_ball_self zero_lt_one, chart_center p x⟩

omit [T2Space X] in
lemma openImage_subset_closedImage (x : X) : openImage p x ⊆ closedImage p x :=
  image_mono ball_subset_closedBall

lemma ballLocalHomology_closedImage (x) : HasBallLocalHomology k m (closedImage p x) :=
  Charts.hasBallLocalHomology_image (p.isOpenEmbedding_chart _) (convex_closedBall ..)
    (isCompact_closedBall ..) ⟨_, mem_closedBall_self zero_le_one⟩

omit [T2Space X] in
lemma isOpen_openImage (x) : IsOpen (openImage p x) :=
  (isOpenEmbedding_chart p x).isOpenMap _ isOpen_ball

variable (z' : Chains k X m) (h : (chain k X).IsCycle z')

def fillingLocalSystem : LocalSystem (fun x => FillingClasses {x} z') k (openImage p) where
 isOpen := isOpen_openImage p
 isPathConnected x := (isPathConnected_ball (x := center p x) (by norm_num : (0 : ℝ) < 1)).image (p.isOpenEmbedding_chart x).continuous
 cover x := ⟨x, p.mem_openImage x⟩
 trivialization i x := ((p.ballLocalHomology_closedImage i).fillingEquivOfBall h).trans (Equiv.ofBijective _ ((p.ballLocalHomology_closedImage i).bijective_atPoint h (p.openImage_subset_closedImage i x.2)))
 isOpen_agreement i j a b := isOpen_agreement (p := openImage_subset_closedImage p i) (q := openImage_subset_closedImage p j) (isOpen_openImage p i) (isOpen_openImage p j) ((p.ballLocalHomology_closedImage i).fillingEquivOfBall h a) ((p.ballLocalHomology_closedImage j).fillingEquivOfBall h b)

end HasEuclideanCharts

namespace Gluing
-- Section patch from compact union.
variable (u : ∀ x : X, FillingClasses {x} z)

abbrev RepresentableOn (L : Set X) := ∃ a : FillingClasses L z, ∀ x (h : x ∈ L), u x = atPoint h a

omit [T2Space X] in
lemma RepresentableOn.restrict {u : ∀ x : X, FillingClasses {x} z} (e : RepresentableOn u L)
    (p : K ⊆ L) :
    RepresentableOn u K :=
  ⟨restrictFilling p _ e.choose, fun x h => (e.choose_spec x (p h)).trans
      (atPoint_restrict (hx := h) _ _).symm⟩

omit [T2Space X] in
lemma empty : RepresentableOn u ∅ := by
  let Q : Fills (∅:Set X) z 0 := supported_off_of_pointwise (by simp)
  exact ⟨fillingClass Q, fun _ h => False.elim h⟩

lemma union (A : IsCompact K) (B : IsCompact L) (p : DetectedAtPoints k n (K ∩ L))
    (a : RepresentableOn u K) (b : RepresentableOn u L) :
    RepresentableOn u (K∪L) := by
 obtain ⟨a, e⟩ := a; obtain ⟨b, w⟩ := b; obtain ⟨a, ha, rfl⟩ := exists_fillingClass a; obtain ⟨b, hb, rfl⟩ := exists_fillingClass b
 obtain ⟨c, hc, P, Q⟩ := glue_fillings A.isClosed B.isClosed ha hb (p _ (by omega) (fun x ⟨K, L⟩ =>
   (fillingClass_eq (ha.restrict (singleton_subset_iff.mpr K)) (hb.restrict (singleton_subset_iff.mpr L))).1 ((e x K).symm.trans (w x L))))
 refine ⟨fillingClass hc, fun x h => ?_⟩
 rcases h with h|h
 · rw [e x h]; exact (fillingClass_eq .. |>.2 (P.mono (complementChains_antitone (singleton_subset_iff.mpr h)))).symm
 rw [w x h]; exact (fillingClass_eq .. |>.2 (Q.mono (complementChains_antitone (singleton_subset_iff.mpr h)))).symm

variable (P' : HasEuclideanCharts X n)

lemma representableOn_univ [CompactSpace X] (h : ∀ x, RepresentableOn u
      (HasEuclideanCharts.openImage P' x)) :
    RepresentableOn u Set.univ := by
 classical
 choose f H R using fun x => P' x
 choose y s pos eq p using fun x => Charts.exists_closedBall_subset (H x) (R x) ((HasEuclideanCharts.isOpen_openImage P' x).mem_nhds (P'.mem_openImage x))
 let V x := f x '' closedBall (y x) (s x)
 obtain ⟨r, hr⟩ :=
   isCompact_univ.elim_finite_subcover (fun x => interior (V x)) (fun _ => isOpen_interior)
     (fun x _ => mem_iUnion.mpr ⟨x, (show x ∈ interior (V x) from mem_of_eq_of_mem (eq x).symm
           (Charts.center_mem_interior (H x) (pos x)))⟩)
 have W : ⋃ x ∈ r, V x = Set.univ :=
   eq_univ_of_univ_subset (Subset.trans hr (iUnion₂_mono (fun i _ => interior_subset)))
 suffices h' : ∀ t : Finset X, RepresentableOn u (⋃ x∈t,V x) by rw [←W]; exact h' _
 have R (x : X) : IsCompact (V x) := (isCompact_closedBall ..).image (f x).continuous
 intro t; induction t using Finset.induction with
 | empty => simp only [Finset.notMem_empty, iUnion_of_empty,iUnion_empty]; exact empty _
 | insert i t Q ih =>
    rw [Finset.set_biUnion_insert]; let o : IsCompact (⋃ x ∈ t, V x) := t.isCompact_biUnion (fun x _ => R x)
    exact union _ (R i) o (detectedAtPoints_compact P' ((R i).inter o)) ((h i).restrict (p i)) ih

end Gluing

lemma exists_global_class [SimplyConnectedSpace X] [CompactSpace X] (P : HasEuclideanCharts X n)
    (h : (chain k X).IsCycle z) (b : X) (w : FillingClasses {b} z) :
    ∃ a : FillingClasses Set.univ z, atPoint (Set.mem_univ b) a = w := by
 obtain ⟨s, e, F⟩ := (HasEuclideanCharts.fillingLocalSystem P z h).exists_section b w
 have Q : Gluing.RepresentableOn s Set.univ := Gluing.representableOn_univ s P (fun x => by
   obtain ⟨c, P'⟩ := F x
   refine ⟨restrictFilling (P.openImage_subset_closedImage _) _
       ((P.ballLocalHomology_closedImage x).fillingEquivOfBall h c), fun y hy => ?_⟩
   exact (P' ⟨y, hy⟩).trans (atPoint_restrict (hx := hy) _ _).symm)
 exact ⟨Q.choose, (Q.choose_spec b (Set.mem_univ b)).symm.trans e⟩

end

end OAI.AlgebraicTopology.SingularHomology.LocalHomology

/-! ## Homology in and near top degree -/

namespace OAI.AlgebraicTopology.SingularHomology.LocalHomology

noncomputable section

open Function Metric Set Filter _root_.Topology TopologicalSpace ContinuousMap NatChainComplex
  NatChainComplex.Subcomplex Spheres LinearMap
open scoped unitInterval
universe u v
variable {k : Type u} [CommRing k] {X : Type v} [TopologicalSpace X]
 {K : Set X} {x y : X} {n m : ℕ} {z : Chains k X n}

abbrev globalProjection (X : Type v) [TopologicalSpace X] :
    (chain k X).Hom (localChains k (Set.univ : Set X)) :=
  (complementChains k (Set.univ : Set X)).proj

lemma supported_off_univ_eq_zero {y : Chains k X n} (h : 0 < n)
    (e : y ∈ (complementChains k Set.univ).S) :
    y = 0 := by
 cases n with
 | zero => omega
 | succ n => exact (supportedOn_empty_iff y).mp (by simpa only [complementChains,compl_univ] using! e)

lemma boundary_of_relBoundary_univ (h : 0 < n) (e : (complementChains k Set.univ).IsRelBoundary z) :
    (chain k X).IsBoundary z := by
 obtain ⟨y, H⟩ := relBoundary_iff_exists_filling.mp e; exact ⟨y, sub_eq_zero.mp (supported_off_univ_eq_zero h H)⟩

lemma globalProjection_bijective (h : 1 < n) :
    Bijective ((globalProjection (k := k) X).homologyMap n) := by
 refine ⟨(globalProjection X).injective_iff.mpr (fun x _ E => boundary_of_relBoundary_univ
       (by omega) E), (globalProjection X).surjective_iff.mpr ?_⟩
 intro y hy; obtain ⟨z, rfl⟩ := (complementChains k (Set.univ : Set X)).repr y; change (complementChains k Set.univ).IsRelCycle z at hy
 refine ⟨z, ?_, by dsimp only [globalProjection]; rw [sub_self]; exact IsBoundary.zero⟩
 cases n with
 | zero => omega
 | succ n => exact (IsCycle.iff_d_eq_zero _).mpr (supported_off_univ_eq_zero (by omega) (((complementChains _ Set.univ).isRelCycle_iff _).mp hy))

variable [T2Space X] (P : HasEuclideanCharts X m) [CompactSpace X]
include P
lemma exactAt_above_dim (e : m+1 < n) : (chain k X).ExactAt n := by
 rw [(globalProjection (k := k) X).exactAt_iff (globalProjection_bijective (by omega : 1 < n)),
     exactAt_rel_iff]
 exact fun _ c => DetectedAtPoints.vanish (Charts.euclideanLocalHomology P) e c
   (detectedAtPoints_compact P isCompact_univ)

lemma relBoundary_univ {x : X} (hx : (complementChains k Set.univ).IsRelCycle z) (h : m < n)
    (p : (complementChains k {x}).IsRelBoundary z) [PreconnectedSpace X] :
    (complementChains k Set.univ).IsRelBoundary z := by
 let T := {x | (complementChains k {x}).IsRelBoundary z}
 have W : IsOpen T := by
   apply isOpen_iff_mem_nhds.mpr; intro x e; obtain ⟨V, v, l, w⟩ := exists_open_relBoundary (x := z) e; exact mem_of_superset (v.mem_nhds (l (mem_singleton _))) fun x c => w.mono (complementChains_antitone (singleton_subset_iff.mpr c))
 have C : IsClosed T := by
   apply isOpen_compl_iff.mp; apply isOpen_iff_mem_nhds.mpr; intro x e
   refine mem_of_superset ((P.isOpen_openImage x).mem_nhds (P.mem_openImage x)) (fun y s E => e ?_)
   apply IsRelBoundary.mono (?_ : (complementChains k (P.closedImage x)).IsRelBoundary z)
     (complementChains_antitone (singleton_subset_iff.mpr (P.openImage_subset_closedImage x
           (P.mem_openImage x))))
   let p := P.ballLocalHomology_closedImage x (k := k)
   have l := P.openImage_subset_closedImage x s
   have J : (complementChains k (P.closedImage x)).IsRelCycle z :=
     IsRelCycle.mono hx (complementChains_antitone (subset_univ _))
   apply (relClass_eq_zero J).mp; apply (p.restrict_quasiIso y l n).injective; rw [restrictMap_class, map_zero]; exact (relClass_eq_zero ..).mpr E
 have l := IsClopen.eq_univ (s := T) ⟨C, W⟩ ⟨x, p⟩
 exact detectedAtPoints_compact P isCompact_univ z h fun x _ => (show x ∈
     T from l.symm ▸ Set.mem_univ x)

variable [SimplyConnectedSpace X]

lemma exactAt_below_top (e : 0 < m) : (chain k X).ExactAt m := by
 intro z h
 let x := Classical.arbitrary X
 let L := (HasEuclideanCharts.ballLocalHomology_closedImage P x (k := k)).fillingEquivOfBall h 0
 obtain ⟨a, ha⟩ := exists_global_class P h x (atPoint (P.openImage_subset_closedImage x (P.mem_openImage x)) L); obtain ⟨b, B, rfl⟩ := exists_fillingClass a; exact boundary_of_relBoundary_univ e (relBoundary_iff_exists_filling.mpr ⟨b, B⟩)

theorem restrict_point_bijective (x : X) :
    Bijective ((LocalHomology.restrictMap (k := k) (subset_univ {x})).homologyMap (m+1)) := by
 refine ⟨(LocalHomology.restrictMap _).injective_iff.mpr ?_, fun e => ?_⟩
 · intro e E h; obtain ⟨z, rfl⟩ := (complementChains k Set.univ).repr e; exact relBoundary_univ P (x := x) E (by omega) h
 obtain ⟨a, h⟩ := exists_global_class P IsCycle.zero x ((zeroFillingEquiv (k := k) {x}).symm e)
 exact ⟨zeroFillingEquiv Set.univ a, (zeroFillingEquiv_restrict ..).symm.trans
     ((congrArg (zeroFillingEquiv (k := k) {x}) h).trans (Equiv.apply_symm_apply ..))⟩

lemma global_to_local_bijective (e : 0 < m) (x : X) :
    Bijective ((complementChains k {x}).proj.homologyMap (m+1)) := by
 have h :
     (complementChains k {x}).proj = (globalProjection (k := k) X).trans
       (LocalHomology.restrictMap (subset_univ {x})) :=
   Hom.ext _ _ fun _ _ => rfl
 rw [h, Hom.homologyMap_comp]; exact (restrict_point_bijective P x).comp (globalProjection_bijective (by omega))

theorem top_homology_equiv (e : 0 < m) : Nonempty (ReducedGroup k X (m+1) ≃ₗ[k] k) := by
 let x := Classical.arbitrary X; exact ((Charts.euclideanLocalHomology P (k := k) x).homology_equiv).map (fun L => (Hom.equiv _ (global_to_local_bijective P e x)).trans L)

end

end OAI.AlgebraicTopology.SingularHomology.LocalHomology

namespace OAI.AlgebraicTopology.SingularHomology.LocalHomology

noncomputable section

open Function Metric Set Filter _root_.Topology TopologicalSpace ContinuousMap NatChainComplex
  NatChainComplex.Subcomplex Spheres LinearMap Manifold OpenPartialHomeomorph
universe u
variable {k : Type u} [CommRing k] {X E H : Type*} [TopologicalSpace X] [TopologicalSpace H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
      [ChartedSpace H X]
    [FiniteDimensional ℝ E] {n m : ℕ}
include I
lemma euclideanCharts (e : Module.finrank ℝ E = m) : HasEuclideanCharts X m := by
 intro x
 let L : OpenPartialHomeomorph X E := {
    __ := extChartAt I x
    open_source := isOpen_extChartAt_source x
    open_target := isOpen_extChartAt_target x
    continuousOn_toFun := continuousOn_extChartAt x
    continuousOn_invFun := continuousOn_extChartAt_symm x }
 have hx : x ∈ L.source := mem_extChartAt_source _
 obtain ⟨r, hr, t⟩ := Metric.mem_nhds_iff.mp (L.open_target.mem_nhds (L.map_source hx))
 let B := L x
 let P : OpenPartialHomeomorph E X := (univBall B r).trans L.symm
 have G : P.source = Set.univ := eq_univ_of_forall (fun y =>
     ⟨by simp, t ((univBall_target B hr) ▸ ((univBall B r).map_source (by simp)))⟩)
 let l : CoordSpace m ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by rw [e]; simp [CoordSpace])
 have W : IsOpenEmbedding (P ∘ l) := (P.isOpenEmbedding G).comp l.toHomeomorph.isOpenEmbedding
 refine ⟨⟨P ∘ l, W.continuous⟩, W, 0, ?_⟩; change L.symm (univBall B r (l 0)) = x; rw [map_zero, univBall_apply_zero, L.left_inv hx]

end

end OAI.AlgebraicTopology.SingularHomology.LocalHomology

/-!
## Homology characterization

For χ=2, gives conditions on homology needed in the 4-manifold argument.
-/

namespace OAI.AlgebraicTopology.SingularHomology.HomologyFourSphere

noncomputable section

open Function Metric Set Filter _root_.Topology TopologicalSpace ContinuousMap NatChainComplex
  NatChainComplex.Subcomplex LocalHomology Spheres LinearMap
open scoped unitInterval
universe u
variable {X : Type u} [TopologicalSpace X]

structure HasSphereHomology (X : Type u) [TopologicalSpace X] : Prop where
  zero : Nonempty (homology ℤ X 0 ≃ₗ[ℤ] ℤ)
  four : Nonempty (homology ℤ X 4 ≃ₗ[ℤ] ℤ)
  subsingleton_of_ne : ∀ n, n ≠ 0 → n ≠ 4 → Subsingleton (homology ℤ X n)
  orientation (p : X) : Bijective (show homology ℤ X 4 → (localChains ℤ {p}).H 5 from (complementChains ℤ {p}).proj.homologyMap 5)

variable [T2Space X] [CompactSpace X] [SimplyConnectedSpace X]
variable (P : HasEuclideanCharts X 4) (e : SingularHomology.HasEulerChar ℚ X 2)
include P e
lemma second_rational_vanishes : (chain ℚ X).ExactAt 3 := by
  let l := chain ℚ X; have V : l.HasEulerChar (-1) := e
  have h₀ (n) (v : l.ExactAt n) : Module.finrank ℚ (l.H n)=0 := by let _ := exactAt_iff_subsingleton.mp v; exact Module.finrank_zero_of_subsingleton
  let _ := V.finite 3
  have a : ∀ i ≥ 6, l.ExactAt i := fun i h => exactAt_above_dim P (by omega)
  have b : Module.finrank ℚ (l.H 5) = 1 :=
    (Nonempty.some (top_homology_equiv (k := ℚ) P (by omega))).finrank_eq.trans
      (Module.finrank_self ℚ)
  have W : l.partialEulerChar 5 = -(Module.finrank ℚ (l.H 3) : ℤ)-1 := by
    repeat rw [partialEulerChar]
    rw [h₀ 0 Spheres.nonempty_exactAt_zero, h₀ 1 PathChains.reduced_zero_vanishes,
        h₀ 2 PathChains.first_vanishes, h₀ 4 (exactAt_below_top P (by omega)), b]
    push_cast; ring
  apply exactAt_iff_subsingleton.mpr; apply (Module.finrank_zero_iff (R := ℚ) (M := l.H 3)).mp; have q := HasEulerChar.unique V (HasEulerChar.of_vanishing (n := 5) a V.finite); rw [W] at q; omega

lemma integral_singleGenerator : (chain ℤ X).HasSingleGenerator 5 := by
 refine ⟨fun n h => ?_, top_homology_equiv P (by omega)⟩
 rcases lt_or_gt_of_ne h with l|l
 · interval_cases n
   · exact Spheres.nonempty_exactAt_zero
   · exact PathChains.reduced_zero_vanishes
   · exact PathChains.first_vanishes
   · exact (singular X).exactAt_int (second_rational_vanishes P e) (fun _ _ => exactAt_below_top P
         (by omega))
   exact exactAt_below_top P (by omega)
 exact exactAt_above_dim P l

theorem hasSphereHomology : HasSphereHomology X where
 zero := PathChains.homology_zero_equiv
 four := (integral_singleGenerator P e).homology_equiv
 orientation p := global_to_local_bijective P (by omega) p
 subsingleton_of_ne n h p := by
   cases n with
   | zero => contradiction
   | succ i => exact (exactAt_iff_subsingleton (n:=i+2)).mp ((integral_singleGenerator P e).exactAt_of_ne (i+2) (by omega))

end

end OAI.AlgebraicTopology.SingularHomology.HomologyFourSphere
