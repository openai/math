import OAI.Geometry.Skein.TangleMovie.Foam

/-!
Pairing with complementary dotted disks recovers the coefficients in the disk basis and identifies
the span of foams with the space of homogeneous polynomial maps.
-/

/-! ## Sphere gluing along a `CompatiblePair` -/

namespace OAI.Geometry.Skein.TangleMovie.Foam

noncomputable section
open scoped Matrix BigOperators Classical
open Lee Lee.Complexes Lee.Complexes.Matching

attribute [-simp] sign_of_ne

variable {A B C : Type} [Fintype A] [Finite B] [Fintype C] {M N : Matching A B}

local instance : Fintype (CompatiblePair M N Bool) :=
   @Fintype.ofFinite _ (Finite.of_injective (fun d => (d.source, d.target)) (fun _ _ t => CompatiblePair.ext_of_eq
                                  (Prod.mk.inj t).1 (Prod.mk.inj t).2))

def swapBoundary {X : Type} (d : CompatiblePair M N X) : CompatiblePair N M X :=
  ⟨d.target, d.source, d.left_eq.symm, d.right_eq.symm⟩

def swapEquiv (M N : Matching A B) : (M.pairSystem N).NaturalEquiv (N.pairSystem M) :=
   ⟨fun _ => ⟨swapBoundary, swapBoundary, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩

abbrev swapCoordinates (c : (M.pairSystem N).Coordinates C) := c.trans (swapEquiv M N)

/-- Δ of negative-blue offset incl time-bottom of each rectangle. Contribution at end because Δ
counts negatives on input+output not feet. -/
def cornerCharge (k : ℤ) : Charge := ⟨k, 0, 0, 0⟩

lemma phase_cornerCharge (k) : (cornerCharge k).phase = Complex.I ^ k := by simp [cornerCharge,Charge.phase,Charge.facetPhase]

/-- Sphere pairing on M → N. -/
def spherePairing (M N : Matching A B) (k : ℤ) : StateMatrix M N →ₗ[ℂ] StateMatrix N M →ₗ[ℂ] ℂ where
  toFun f := {
    toFun g :=
      Complex.I ^ k *
      ∑ d : CompatiblePair M N Bool, (boundaryTrace d.source.L)^2 * f d.target d.source * g d.source d.target
    map_add' _ _ := by simp only [Matrix.add_apply,mul_add,Finset.sum_add_distrib]
    map_smul' s _ := by
      simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  }
  map_add' f f' := by
    ext g; simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib,
      LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
  map_smul' s f := by
    ext g
    simp only [Matrix.smul_apply, LinearMap.smul_apply, LinearMap.coe_mk,
      AddHom.coe_mk, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

variable (c : (M.pairSystem N).Coordinates C)

lemma spherePairing_eq_sum (k : ℤ) (f : StateMatrix M N) (g : StateMatrix N M) :
    spherePairing M N k f g =
      Complex.I ^ k * (2 : ℂ) ^ Fintype.card A *
      ∑ x, DiskBasis.normalizedEntries c f x * DiskBasis.normalizedEntries
        (swapCoordinates c) g x := by
  have p :
      ∑ d : CompatiblePair M N Bool, (boundaryTrace d.source.L)^2 * f d.target d.source *
        g d.source d.target
    = ∑ x, ((2 : ℂ)^Fintype.card A * (DiskBasis.normalizedEntries c f x * DiskBasis.normalizedEntries (swapCoordinates c) g x)) := by
    symm; refine Fintype.sum_equiv (show _≃_ from (show Colors C ≃ CompatiblePair M N Bool from c.equiv Bool))
          _ _ ?_
    intro x
    dsimp; let d : CompatiblePair M N Bool := c.equiv Bool x
    symm
    change boundaryTrace d.source.L ^ 2 * f d.target d.source * g d.source d.target = _
    rw [show f d.target d.source = _ from (DiskBasis.boundaryFactor_mul_normalizedEntries c f
          x).symm]
    rw [show g d.source d.target = _ from (DiskBasis.boundaryFactor_mul_normalizedEntries
          (swapCoordinates c) g x).symm]
    change boundaryTrace d.source.L^2 * (boundaryFactor d.source.L * _) *
      (boundaryFactor d.target.L * _) = _
    rw [← d.left_eq]
    calc
      _ = (boundaryTrace d.source.L * boundaryFactor d.source.L)^2 *
          (DiskBasis.normalizedEntries c f x * DiskBasis.normalizedEntries (swapCoordinates c) g x) := by ring
      _ = _ := by rw [boundaryTrace_mul_boundaryFactor,pow_right_comm,_root_.sq,sqrtTwo_mul_self]
  unfold spherePairing; simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [p, ←Finset.mul_sum, mul_assoc]

lemma spherePairing_basisMatrix (k : ℤ) (f : StateMatrix M N) (a : Colors C) :
   spherePairing M N k f (DiskBasis.basisMatrix (swapCoordinates c) (Bool.not ∘ a)) =
      Complex.I^k * (2 : ℂ)^Fintype.card A * DiskBasis.coeff c a f := by
  rw [spherePairing_eq_sum c, DiskBasis.normalizedEntries_basisMatrix, DiskBasis.coeff_apply,
      coeff_apply]
  exact congrArg (_ * ·) (Finset.sum_congr rfl (fun _ _ => mul_comm _ _))

lemma spherePairing_basisMatrix_eq_zero_iff (k : ℤ) (f : StateMatrix M N) (a : Colors C) :
   spherePairing M N k f (DiskBasis.basisMatrix (swapCoordinates c) (Bool.not ∘ a)) = 0 ↔
   DiskBasis.coeff c a f = 0 := by
  rw [spherePairing_basisMatrix]
  simp [zpow_ne_zero]

omit [Finite B] in
lemma degree_complement (a : Colors C) :
   DiskBasis.degree (swapCoordinates c) (Bool.not ∘ a) =
   2 * Fintype.card A - DiskBasis.degree c a := by
  have t (i:Color) : dotDegree (!i)= - dotDegree i := by cases i <;> decide
  have h : degree (Bool.not ∘ a) = -degree a := by simp [degree,t]
  simp only [DiskBasis.degree, h];omega

namespace OpenFoam

variable {P Q R : Type}
variable [Fintype P] [Fintype Q] [Fintype R]
variable (F : OpenFoam M N P) (G : OpenFoam N M Q)

/-- Sphere compatibility. -/
abbrev CompatibleColors (x : Colors P) (y : Colors Q) : Prop :=
  G.boundaryColor y = swapBoundary (F.boundaryColor x)

lemma spherePairing_matrix (k : ℤ) :
    spherePairing M N k F.matrix G.matrix =
      Complex.I^k *
        (F.charge.phase * G.charge.phase *
         ∑ x, ∑ y, if F.CompatibleColors G x y then F.colorWeight x * G.colorWeight y else 0) := by
   have per (d : CompatiblePair M N Bool) :
       boundaryTrace d.source.L ^ 2 * F.matrix d.target d.source * G.matrix d.source d.target =
         F.charge.phase * G.charge.phase *
           ∑ x, ∑ y, if d = F.boundaryColor x ∧ G.boundaryColor y = swapBoundary d then F.colorWeight x * G.colorWeight y else 0 := by
     rw [F.matrix_entry d, show G.matrix d.source d.target = _ from G.matrix_entry (swapBoundary d)]
     rw [show (swapBoundary d).source.L = d.source.L from d.left_eq.symm]
     simp only [←mul_assoc]
     calc
       _ = F.charge.phase * G.charge.phase *
            ((∑ x, if F.boundaryColor x = d then F.colorWeight x else 0) *
             ∑ y, if G.boundaryColor y=swapBoundary d then G.colorWeight y else 0) := by field_simp
       _ = _ := by
         rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
         refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl fun y _ => ?_ )
         split_ifs <;> simp_all
   unfold spherePairing; simp only [LinearMap.coe_mk, AddHom.coe_mk]
   simp_rw [per]
   rw [←Finset.mul_sum, Finset.sum_comm]
   congr 2
   refine Finset.sum_congr rfl (fun x _ => ?_)
   rw [Finset.sum_comm]
   simp [ite_and, CompatibleColors]

/-- Gluing of Euler data along full boundary. -/
def glue (k : ℤ) (f : P→R) (g : Q→R) : ComponentData R :=
   F.pushforward f + G.pushforward g + ComponentData.ofCharge R (cornerCharge k)

omit [Fintype C] [Finite B] in
lemma closedDegree_glue (k : ℤ) (f : P→R) (g : Q→R) :
    (F.glue G k f g).closedDegree = F.degree + G.degree - 2 * Fintype.card A := by
  simp only [glue, ComponentData.closedDegree_add, ComponentData.closedDegree_ofCharge, ComponentData.closedDegree_pushforward, OpenFoam.degree]; ring

/-- Gluing computes the sphere pairing. -/
theorem eval_glue (k : ℤ) {f : P→R} {g : Q→R}
    (j : GluesColorings f g (F.CompatibleColors G)) :
    (F.glue G k f g).eval = spherePairing M N k F.matrix G.matrix := by
  rw [F.spherePairing_matrix]
  have h (z) : (F.glue G k f g).colorWeight z = F.colorWeight (z ∘ f) * G.colorWeight (z ∘ g) := by
    simp only [glue, ComponentData.colorWeight_add, ComponentData.colorWeight_pushforward,
        ComponentData.colorWeight_ofCharge, mul_one]
  rw [ComponentData.eval, j.sum_eq _ (fun x y => F.colorWeight x*G.colorWeight y) h]
  simp only [glue, ComponentData.charge_add, ComponentData.charge_pushforward, ComponentData.charge_ofCharge, Charge.phase_add, phase_cornerCharge];ring

end OpenFoam

end

end OAI.Geometry.Skein.TangleMovie.Foam

/-! Any red extension works (in the statement, extension is given by taking *any* charges on the
disks). -/

namespace OAI.Geometry.Skein.TangleMovie.Foam

noncomputable section
open scoped Matrix BigOperators Classical
open Lee Lee.Complexes Lee.Complexes.Matching

attribute [-simp] sign_of_ne

variable {A B C : Type} [Fintype A] [Finite B] [Fintype C] {M N : Matching A B}
variable (c : (M.pairSystem N).Coordinates C)

/-- Fill each component of the bare boundary with a disk. Place 0 or 1 dot on each (a). Include
the charge from the chosen red fillings and dot placements as usual. -/
def dottedDisks (s : Charge) (a : Colors C) : OpenFoam M N C where
  charge := s
  euler _ := 1
  dots x := dotCount (a x)
  boundary := c.equiv C id

variable (s : Charge) (a : Colors C)

omit [Fintype A] [Finite B] [Fintype C] in
@[simp] lemma boundaryColor_dottedDisks (x) :
   (dottedDisks c s a).boundaryColor x = c.equiv Bool x :=
   (ColoringSystem.NaturalEquiv.natural c x id).symm

omit [Fintype A] [Finite B] in
lemma hasGenus_dottedDisks : (dottedDisks c s a).HasGenus := by
   apply ((dottedDisks c s a).hasGenusAt_iff c).mp
   have i : (dottedDisks c s a).componentMap c = id := Equiv.symm_apply_apply _ _
   intro p
   refine ⟨0, ?_⟩
   simp_rw [i]
   norm_num [dottedDisks]

omit [Finite B] in
lemma degree_dottedDisks : (dottedDisks c s a).degree = DiskBasis.degree c a := by
   unfold OpenFoam.degree ComponentData.closedDegree dottedDisks DiskBasis.degree degree
   congr 1
   refine Finset.sum_congr rfl fun p _ => ?_
   rw [←dotDegree_eq]
   dsimp; ring

def diskFactor (_c : (M.pairSystem N).Coordinates C) (s : Charge) (a : Colors C) :=
  s.phase / sqrtTwo ^ Fintype.card A * ∏ i : C, (sqrtTwo / 2 ^ dotCount (a i))

omit [Finite B] in
@[simp] lemma diskFactor_ne_zero : diskFactor c s a ≠ 0 := by
  simp [diskFactor, Finset.prod_ne_zero_iff]

omit [Fintype A] [Finite B] in
lemma colorWeight_dottedDisks (x : Colors C) :
    (dottedDisks c s a).colorWeight x =
      (∏ i : C, (sqrtTwo / 2 ^ dotCount (a i))) * monomial a x := by
  rw [monomial, ←Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  change traceRoot (x i) ^ (1 : ℤ) * dotValue (x i) ^ dotCount (a i) = _
  rw [div_mul_eq_mul_div, sqrtTwo_mul_factor, zpow_one, dotValue, div_pow]
  ring

omit [Finite B] in
lemma matrix_dottedDisks :
    (dottedDisks c s a).matrix = diskFactor c s a • DiskBasis.basisMatrix c a := by
  let F := dottedDisks c s a
  apply DiskBasis.ext_normalizedEntries c (OpenFoam.matrix_mem_weighted _)
    ((supportedMaps M N).smul_mem _ (DiskBasis.basisMatrix_mem_weighted c a))
  rw [map_smul, DiskBasis.normalizedEntries_basisMatrix]
  ext x
  rw [DiskBasis.normalizedEntries_apply]
  let d : CompatiblePair M N Bool := c.equiv Bool x
  change F.matrix d.target d.source / boundaryFactor d.source.L = _
  have k : (∑ y, if F.boundaryColor y = d then F.colorWeight y else 0) = F.colorWeight x := by
    rw [Finset.sum_eq_single x]
    · rw [ite_eq_left (boundaryColor_dottedDisks ..)]
    · exact fun y _ u => ite_eq_right fun t => u ((c.equiv Bool).injective
          ((boundaryColor_dottedDisks c s a y).symm.trans t))
    simp
  rw [OpenFoam.matrix_entry, k, show F.colorWeight x = _ from colorWeight_dottedDisks c s a x]
  rw [Pi.smul_apply, smul_eq_mul, diskFactor, ←boundaryTrace_mul_boundaryFactor d.source.L]
  change s.phase / _ * _ / _ = _
  ring

/-- Disk reads off the complementary coefficient. -/
lemma spherePairing_dottedDisks_eq_zero_iff (k : ℤ) (f : StateMatrix M N) :
    spherePairing M N k f (dottedDisks (swapCoordinates c) s (Bool.not ∘ a)).matrix = 0 ↔
      DiskBasis.coeff c a f = 0 := by
  rw [matrix_dottedDisks, map_smul, smul_eq_mul, mul_eq_zero, or_iff_right
      (diskFactor_ne_zero _ _ _),
      spherePairing_basisMatrix_eq_zero_iff]

variable {P : Type} [Fintype P] (F : OpenFoam M N P)

omit [Fintype A] [Finite B] [Fintype P] [Fintype C] in

lemma gluesColorings_cap :
    GluesColorings id (F.componentMap c) (F.CompatibleColors
        (dottedDisks (swapCoordinates c) s a)) := by
  have h (x : Colors P) :
      F.CompatibleColors (dottedDisks (swapCoordinates c) s a) x (x ∘ F.componentMap c) := by
    rw [OpenFoam.CompatibleColors, boundaryColor_dottedDisks]
    change swapBoundary (c.equiv Bool _) = swapBoundary (F.boundaryColor x)
    rw [OpenFoam.boundaryColor_eq]
  exact {
    compatible := h
    injective := fun _ _ w => congrArg Prod.fst w
    exists_lift := fun x y t => by
      refine ⟨x, rfl, ((swapCoordinates c).equiv Bool).injective ?_⟩
      erw [←boundaryColor_dottedDisks _ s a (x ∘ F.componentMap c),
          ← boundaryColor_dottedDisks _ s a y]
      exact (show _ = _ from h x).trans t.symm }

omit [Fintype A] [Finite B] in
lemma hasClosedGenus_cap (h : F.HasGenus) (k : ℤ) :
    (F.glue (dottedDisks (swapCoordinates c) s a) k id (F.componentMap c)).HasClosedGenus := by
  intro p
  obtain ⟨g, x⟩ := h C c p
  refine ⟨g, ?_⟩
  change ((∑ i, if id i = p then F.euler i else 0)+
          (∑ i, if F.componentMap c i = p then (1 : ℤ) else 0)) + 0 = _
  rw [Finset.sum_eq_single p, ite_eq_left (show id p = p from rfl), x, sub_add_cancel, add_zero]
  · exact fun _ _ u => ite_eq_right u
  simp

/-- Polynomiality of the evaluations. -/
theorem OpenFoam.isPolynomialAt_matrix (h : F.HasGenus) : IsPolynomialAt F.degree F.matrix := by
  refine ⟨F.matrix_mem_weighted, ?_⟩
  intro C _ c a u
  have k := mt (spherePairing_dottedDisks_eq_zero_iff c 0 a 0 F.matrix).mp u
  have x :=
    ComponentData.isParameterDegree_of_eval_ne_zero (hasClosedGenus_cap c 0 (Bool.not ∘ a) F h 0)
    (by rwa [OpenFoam.eval_glue _ _ _ (gluesColorings_cap ..)])
  rwa [OpenFoam.closedDegree_glue, degree_dottedDisks, Foam.degree_complement,
      show F.degree+ (2 *Fintype.card A -DiskBasis.degree c a) - 2*Fintype.card A
        = F.degree-DiskBasis.degree c a by abel] at x

variable {q p : ℤ} {f : StateMatrix M N} {g : StateMatrix N M}

omit [Finite B] in

/-- Disk normal form with any available red choices. -/
theorem exists_disk_expansion (h : IsPolynomialAt q f) (s : Colors C→Charge) :
    ∃ x : Colors C→ℂ,
      (∀ a, x a ≠ 0 → IsParameterDegree (q-(dottedDisks c (s a) a).degree)) ∧
      (∑ a, x a • (dottedDisks c (s a) a).matrix) = f := by
  let x (a) := DiskBasis.coeff c a f / diskFactor c (s a) a
  refine ⟨x, fun a u => ?_, ?_⟩
  · rw [degree_dottedDisks]
    exact h.2 C c a (div_ne_zero_iff.mp u).1
  apply Eq.trans _ (DiskBasis.sum_coeff_smul c h.1)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [matrix_dottedDisks, smul_smul, show x a * diskFactor c (s a) a = _ from
     div_mul_cancel₀ _ (diskFactor_ne_zero _ _ _)]

/-- Homogeneous span of rectangular terms all viewed at degree q. -/
def foamSpan (M N : Matching A B) (q : ℤ) := Submodule.span ℂ
    ({ f : StateMatrix M N | ∃ (P:Type), ∃ (_h:Fintype P), ∃ F:OpenFoam M N P,
          F.HasGenus ∧ IsParameterDegree (q-F.degree) ∧ f = F.matrix})

theorem foamSpan_eq_polynomialSpace (M N : Matching A B) (q : ℤ) :
    foamSpan M N q = polynomialSpace M N q := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨P, h, F, k, w, rfl⟩
    change IsPolynomialAt q F.matrix
    simpa [add_sub_cancel] using (F.isPolynomialAt_matrix k).add_parameter_degree w
  intro f h
  obtain ⟨x, u, e⟩ :=
    exists_disk_expansion (Matching.orbitCoordinates M N) (show IsPolynomialAt q f from h) 0
  rw [←e]
  refine Submodule.sum_mem _ (fun a _ => ?_)
  by_cases k : x a = 0
  · simp [k]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, inferInstance, _, hasGenus_dottedDisks _ _ _, u a k, rfl⟩ : _ ∈ foamSpan M N q)

lemma mem_foamSpan_iff : f ∈ foamSpan M N q ↔ IsPolynomialAt q f := by
  rw [foamSpan_eq_polynomialSpace]; rfl

end

end OAI.Geometry.Skein.TangleMovie.Foam

/-! ## The preferred (all plus physical) coefficient at smooth ports -/

namespace OAI.Geometry.Skein.TangleMovie.Foam

noncomputable section
open scoped Matrix BigOperators Classical
open Lee Lee.Complexes Lee.Complexes.Matching

attribute [-simp] sign_of_ne

variable {A B : Type} [Fintype A] [Finite B]
variable {M N : Matching A B}

def negativeIndicator (p : Color) : ℤ := if p then 0 else 1

lemma phase_mul_traceRoots {P : Type} [Fintype P] (x : Colors P) (χ : P→ℤ) :
    (Complex.I ^ (∑ p, negativeIndicator (x p) * χ p)) * (∏ p, traceRoot (x p) ^ χ p) = 1 := by
  rw [ComponentData.zpow_sum _ Complex.I_ne_zero, ←Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun p _ => by
    cases x p
    · rw [zpow_mul, ←mul_zpow, show Complex.I ^ negativeIndicator false * traceRoot false = 1 by
         simp [negativeIndicator, traceRoot, Complex.I_mul_I]]
      simp
    simp [negativeIndicator, traceRoot]

def negativeCount (x : Colors A) := ∑ i : A, negativeIndicator (x i)

lemma phase_mul_boundaryTrace (x : Colors A) :
     Complex.I ^ negativeCount x * boundaryTrace x = 1 := by
  simpa [negativeCount, boundaryTrace] using phase_mul_traceRoots x (fun _ => 1)

lemma sign_mul_dotValues {P : Type} [Fintype P] (x : Colors P) (d : P→ℕ) :
    (-1 : ℂ) ^ (∑ p, negativeIndicator (x p) * (d p : ℤ)) * (∏ p, dotValue (x p) ^ d p) =
       (2 : ℂ)⁻¹ ^ (∑p, d p) := by
  rw [ComponentData.zpow_sum _ (by simp : (-1 : ℂ) ≠ 0), ←Finset.prod_mul_distrib,
      ←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun p _ => by
    rw [zpow_mul, zpow_natCast, ←mul_pow]
    congr 1
    cases x p <;> simp [negativeIndicator, dotValue]; ring

/-- Charge for a plain surface with orientations indicated by x, each component blue, no annular
seam decorations. -/
def blueCharge {P : Type} [Fintype P] (x : Colors P) (χ : P→ℤ) (d : P→ℕ) (left : Colors A) :
    Charge :=
   ⟨(∑ p, negativeIndicator (x p) * χ p) - negativeCount left,
      0, 0, (∑ p, negativeIndicator (x p) * (d p : ℤ))⟩

namespace OpenFoam
variable {P : Type} [Fintype P] (F : OpenFoam M N P)
variable (e : CompatiblePair M N Bool)

structure IsPreferredColoring (x : Colors P) : Prop where
  boundary_eq : F.boundaryColor x = e
  charge_eq : F.charge = blueCharge x F.euler F.dots e.source.L
  unique (y) : F.boundaryColor y = e → y = x

variable {x : Colors P}

omit [Finite B] in
theorem preferred_entry (t : F.IsPreferredColoring e x) :
    F.matrix e.target e.source = (2 : ℂ)⁻¹ ^ (∑p, F.dots p) := by
  rw [matrix_entry, Finset.sum_eq_single x]
  · rw [ite_eq_left t.boundary_eq, t.charge_eq]
    unfold ComponentData.colorWeight blueCharge Charge.phase Charge.facetPhase
    simp only [add_zero, zpow_zero, mul_one]
    rw [Finset.prod_mul_distrib, zpow_sub₀ Complex.I_ne_zero, div_mul_eq_mul_div,
       div_mul_eq_mul_div, div_mul_eq_mul_div, div_div, phase_mul_boundaryTrace, div_one, mul_mul_mul_comm, phase_mul_traceRoots, sign_mul_dotValues, one_mul]
  · exact fun _ _ k => ite_eq_right fun w => k (t.unique _ w)
  simp

end OpenFoam

namespace Preferred
variable (e : CompatiblePair M N Bool)

variable {C : Type} [Fintype C]

abbrev coloring (b : (M.pairSystem N).Coordinates C) : Colors C := (b.equiv Bool).symm e
/-- Fill blue circles with disks, orientations as required. -/
def disks (b : (M.pairSystem N).Coordinates C) (a : Colors C := fun _ => false) :=
  dottedDisks b (blueCharge (coloring e b) (fun _ => 1) (fun p => dotCount (a p)) e.source.L) a

variable (b : (M.pairSystem N).Coordinates C)

omit [Finite B] in
lemma isPreferredColoring_disks (a) : (disks e b a).IsPreferredColoring e (coloring e b) :=
  {boundary_eq := (boundaryColor_dottedDisks ..).trans (Equiv.apply_symm_apply ..)
   charge_eq := rfl
   unique := fun _ t => (Equiv.eq_symm_apply _).mpr ((boundaryColor_dottedDisks ..).symm.trans t)}

omit [Finite B] in
lemma entry_undottedDisks : (disks e b).matrix e.target e.source = 1 := by
  rw [OpenFoam.preferred_entry _ _ (isPreferredColoring_disks ..)]
  simp [disks, dottedDisks, dotCount]

end Preferred

section Projection

variable (M : Matching A B)

/-- Specialize at 4T=1 and project at colors x by idempotents. Using all strands — including
every free circle. -/
def projector (x : M.State) : StateMatrix M M := Matrix.of fun u w => if u = x ∧ w = x then 1 else 0

variable {M}

lemma projector_mul_apply (e : CompatiblePair M N Bool) (f : StateMatrix M N) (j : N.State)
    (i : M.State) :
   (projector N e.target * f * projector M e.source) j i = if j = e.target ∧ i =
     e.source then f j i else 0 := by
  simp only [Matrix.mul_apply, projector, Matrix.of_apply]
  rw [Finset.sum_eq_single e.source]
  · rw [Finset.sum_eq_single e.target]
    · by_cases a : j = e.target <;> by_cases r : i = e.source <;> simp [*]
    · intro _ _ w; simp [w]
    simp
  · intro _ _ w; simp [w]
  simp

end Projection

namespace Preferred
variable (e : CompatiblePair M N Bool) (f : StateMatrix M N) {C : Type} [Fintype C]
         (b : (M.pairSystem N).Coordinates C)

/-- Disk with idempotents. -/
abbrev matrixUnit :=
    projector N e.target * (disks e b).matrix * projector M e.source

def pairingCoeff :=
   spherePairing M N (2 * negativeCount e.source.L) f (matrixUnit (swapBoundary e)
       (swapCoordinates b))

theorem pairingCoeff_eq_entry : pairingCoeff e f b = f e.target e.source := by
  unfold pairingCoeff spherePairing
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single e]
  · rw [matrixUnit, projector_mul_apply]
    change _ * (_*if e.source = e.source ∧ e.target = e.target then _ else _) = _
    rw [ite_eq_left (by exact ⟨rfl, rfl⟩),
        show (disks (swapBoundary e) (swapCoordinates b)).matrix e.source e.target = 1 from entry_undottedDisks ..]
    rw [mul_one, ←mul_assoc, mul_comm (2 : ℤ) _, zpow_mul]
    rw [show (Complex.I^negativeCount e.source.L)^(2:ℤ) = (Complex.I^negativeCount e.source.L)^2 by rfl,
        ←mul_pow, phase_mul_boundaryTrace, one_pow, one_mul]
  · intro u _ ne
    rw [matrixUnit, projector_mul_apply, ite_eq_right
        (fun t => ne (CompatiblePair.ext_of_eq t.1 t.2)), mul_zero]
  simp

theorem projection_eq_smul :
    projector N e.target * f * projector M e.source = pairingCoeff e f b • matrixUnit e b := by
  ext j i
  rw [Matrix.smul_apply, matrixUnit, projector_mul_apply, projector_mul_apply, smul_eq_mul,
      pairingCoeff_eq_entry]
  split
  · rename_i t; rw [t.1, t.2, entry_undottedDisks, mul_one]
  rw [mul_zero]

theorem projection_eq_smul_iff (u : ℂ) :
    projector N e.target * f * projector M e.source = u • matrixUnit e b ↔
       pairingCoeff e f b = u := by
  constructor
  · intro h
    have i := congrFun (congrFun h e.target) e.source
    rwa [projector_mul_apply, ite_eq_left ⟨rfl, rfl⟩, Matrix.smul_apply, matrixUnit,
        projector_mul_apply,
        ite_eq_left ⟨rfl, rfl⟩, entry_undottedDisks, smul_eq_mul, mul_one, ←pairingCoeff_eq_entry e f b] at i
  exact fun h => h ▸ projection_eq_smul e f b

end Preferred

end

end OAI.Geometry.Skein.TangleMovie.Foam
