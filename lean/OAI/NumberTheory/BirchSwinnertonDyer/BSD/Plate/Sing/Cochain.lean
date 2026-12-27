module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Shape.CoOps

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-!
Space-facing cochain API: `Co X M`, `pull`, `coeff`, `cnst`, `cupWith`, `cup`, `one`.
`zeroNear` for support.
-/

open Topology Filter

section
variable (X : Type) [TopologicalSpace X] (M : Type) [AddCommGroup M]

/-- Ordinary cubical cochains. -/
abbrev Raw := (space X).raw M

/-- Cubical cochains modulo locally zero. -/
abbrev Co := (space X).co M

theorem Raw_GE : (Raw X M).GE 0 := Shape.raw_GE ..

theorem Co_GE : (Co X M).GE 0 := Shape.co_GE ..

/-- Projection modulo locally zero. -/
def q : (Raw X M).Hom (Co X M) := (space X).cq M

theorem q_surjective : Function.Surjective (q X M) := (space X).cq_surjective M

theorem q_linear (R : Type) [CommRing R] [Module R M] :
    (q X M).Linear R :=
  (space X).cq_linear M R

end

variable {X Y Z : Type} {n : ℕ}
variable {f : X → Y} {g : Y → Z}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R R' : Type} [CommRing R] [CommRing R']
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

@[elab_as_elim]
theorem Co_induction {P : Co X M → Prop} (a) (of_raw : ∀ b, P (q X M b)) : P a :=
  (q_surjective X M).forall.mpr of_raw a

theorem q_eq_zero {a : Raw X M} : q X M a = 0 ↔ ∀ x, Shape.rZeroNear x a :=
  Shape.cq_eq_zero

@[simp] theorem q_smul [Module R M] (r : R) (a : Raw X M) :
    q X M (r • a) = r • q X M a :=
  Shape.cq_smul ..

/-- Pullback of cochains. -/
def pull (hf : Continuous f) (M : Type) [AddCommGroup M] : (Co Y M).Hom (Co X M) :=
  Shape.cPull (space_cMap hf) M

@[simp] theorem pull_q (hf : Continuous f) (a : Raw Y M) :
    pull hf M (q Y M a) = q X M (Shape.rPull (space_map hf) M a) :=
  Shape.cPull_cq (space_cMap hf) a

/-- Coefficient change on cochains. -/
def coeff (X : Type) [TopologicalSpace X] (u : M →+ N) : (Co X M).Hom (Co X N) :=
  Shape.cCoeff (space X) u

@[simp] theorem coeff_q (u : M →+ N) (a : Raw X M) :
    coeff X u (q X M a) = q X N (Shape.rCoeff (space X) u a) :=
  Shape.cCoeff_cq u a

/-- Constant degree-zero cochains. -/
def cnst (X : Type) [TopologicalSpace X] (M : Type) [AddCommGroup M] : M →+ Co X M :=
  Shape.cCnst (space X) M

@[simp] theorem q_rCnst (X : Type) [TopologicalSpace X] (m : M) :
    q X M (Shape.rCnst (space X) M m) = cnst X M m :=
  Shape.cq_rCnst (space X) m

/-- Cup product with arbitrary biadditive coefficient pairing. -/
def cupWith (X : Type) [TopologicalSpace X] (p : M →+ N →+ L) :
    DG.Pair (Co X M) (Co X N) (Co X L) :=
  Shape.cCupWith (space X) p

@[simp] theorem cupWith_q (p : M →+ N →+ L) (a : Raw X M) (b : Raw X N) :
    cupWith X p (q X M a) (q X N b) = q X L (Shape.rCupWith (space X) p a b) :=
  Shape.cCupWith_cq p a b

/-! Functoriality, products, constants. -/

@[simp] theorem pull_id (X : Type) [TopologicalSpace X] (M : Type) [AddCommGroup M] :
    pull continuous_id M = (Co X M).id :=
  Shape.cPull_id (space X) M

theorem pull_pull (hf : Continuous f) (hg : Continuous g) (a : Co Z M) :
    pull hf M (pull hg M a) = pull (hg.comp hf) M a :=
  Shape.cPull_cPull (space_cMap hf) (space_cMap hg) a

theorem pull_comp (hg : Continuous g) (hf : Continuous f) (M : Type) [AddCommGroup M] :
    pull (hg.comp hf) M = (pull hf M).comp (pull hg M) :=
  Shape.cPull_comp (space_cMap hg) (space_cMap hf) M

theorem pull_congr {f' : X → Y} (hf : Continuous f) (hf' : Continuous f')
    (M : Type) [AddCommGroup M] (e : ∀ x, f x = f' x) :
    pull hf M = pull hf' M :=
  Shape.cPull_congr (space_cMap hf) (space_cMap hf') M e

theorem pull_linear (hf : Continuous f) (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (pull hf M).Linear R :=
  Shape.cPull_linear (space_cMap hf) M R

@[simp] theorem coeff_id (X : Type) [TopologicalSpace X] (M : Type) [AddCommGroup M] :
    coeff X (.id M) = (Co X M).id :=
  Shape.cCoeff_id (space X) M

theorem coeff_coeff (u : N →+ L) (v : M →+ N) (a : Co X M) :
    coeff X u (coeff X v a) = coeff X (u.comp v) a :=
  Shape.cCoeff_cCoeff u v a

@[simp] theorem coeff_zero (X : Type) [TopologicalSpace X] :
    coeff X (0 : M →+ N) = 0 :=
  Shape.cCoeff_zero (space X)

theorem coeff_add (X : Type) [TopologicalSpace X] (u v : M →+ N) :
    coeff X (u+v) = coeff X u + coeff X v :=
  Shape.cCoeff_add (space X) u v

theorem coeff_scale [Module R M] (r : R) (a : Co X M) :
    coeff X (AddMonoidHom.smul r) a = r • a :=
  Shape.cCoeff_scale r a

theorem coeff_semilinear [Module R M] [Module R' N] (X : Type) [TopologicalSpace X]
    (u : M →+ N) (σ : R →+* R')
    (h : ∀ (r : R) x, u (r • x) = σ r • u x) :
    (coeff X u).Semilinear σ :=
  Shape.cCoeff_semilinear (space X) u σ h

theorem coeff_linear (X : Type) [TopologicalSpace X] (u : M →+ N) (R : Type) [CommRing R]
    [Module R M] [Module R N] (h : ∀ (r : R) x, u (r • x) = r • u x) :
    (coeff X u).Linear R :=
  Shape.cCoeff_linear (space X) u R h

theorem pull_coeff (hf : Continuous f) (u : M →+ N) (a : Co Y M) :
    pull hf N (coeff Y u a) = coeff X u (pull hf M a) :=
  Shape.cPull_cCoeff (space_cMap hf) u a

@[simp] theorem pull_cnst (hf : Continuous f) (m : M) :
    pull hf M (cnst Y M m) = cnst X M m :=
  Shape.cPull_cCnst (space_cMap hf) m

@[simp] theorem coeff_cnst (X : Type) [TopologicalSpace X] (u : M →+ N) (m : M) :
    coeff X u (cnst X M m) = cnst X N (u m) :=
  Shape.cCoeff_cCnst (space X) u m

@[simp] theorem deg_cnst (X : Type) [TopologicalSpace X] (m : M) :
    (Co X M).Deg 0 (cnst X M m) :=
  Shape.deg_cCnst (space X) m

@[simp] theorem cycle_cnst (X : Type) [TopologicalSpace X] (m : M) :
    (Co X M).Cycle (cnst X M m) :=
  Shape.cycle_cCnst (space X) m

theorem pull_cupWith (hf : Continuous f) (p : M →+ N →+ L) (a : Co Y M) (b : Co Y N) :
    pull hf L (cupWith Y p a b) = cupWith X p (pull hf M a) (pull hf N b) :=
  Shape.cPull_cCupWith (space_cMap hf) p a b

theorem cupWith_cnst_left (p : M →+ N →+ L) (m : M) (b : Co X N) :
    cupWith X p (cnst X M m) b = coeff X (p m) b :=
  Shape.cCupWith_cCnst_left p m b

theorem cupWith_cnst_right (p : M →+ N →+ L) (a : Co X M) (t : N) :
    cupWith X p a (cnst X N t) = coeff X (p.flip t) a :=
  Shape.cCupWith_cCnst_right p a t

variable {M' N' L' : Type} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup L']

theorem coeff_cupWith (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L')
    (h : ∀ a b, w (p a b) = p' (u a) (v b))
    (a : Co X M) (b : Co X N) :
    coeff X w (cupWith X p a b) =
      cupWith X p' (coeff X u a) (coeff X v b) :=
  Shape.cCoeff_cCupWith p p' u v w h a b

theorem cupWith_assoc (p : M →+ N →+ M') (r : M' →+ L →+ L')
    (s : N →+ L →+ N') (t : M →+ N' →+ L')
    (h : ∀ a b c, r (p a b) c = t a (s b c))
    (a : Co X M) (b : Co X N) (c : Co X L) :
    cupWith X r (cupWith X p a b) c = cupWith X t a (cupWith X s b c) :=
  Shape.cCupWith_assoc p r s t h a b c

/-! Derived identities. -/

theorem cnst_smul [Module R M] (X : Type) [TopologicalSpace X] (r : R) (m : M) :
    cnst X M (r • m) = r • cnst X M m :=
  Shape.cCnst_smul (space X) r m

theorem cupWith_cnst (X : Type) [TopologicalSpace X] (p : M →+ N →+ L) (m : M) (t : N) :
    cupWith X p (cnst X M m) (cnst X N t) = cnst X L (p m t) :=
  Shape.cCupWith_cCnst (space X) p m t

theorem cupWith_bilinear (X : Type) [TopologicalSpace X] (p : M →+ N →+ L) (R : Type) [CommRing R]
    [Module R M] [Module R N] [Module R L]
    (hl : ∀ (r : R) a b, p (r • a) b = r • p a b)
    (hr : ∀ (r : R) a b, p a (r • b) = r • p a b) :
    (cupWith X p).Bilinear R :=
  Shape.cCupWith_bilinear (space X) p R hl hr

theorem pull_surjective (hf : Continuous f) (M : Type) [AddCommGroup M]
    (hi : Function.Injective f) :
    Function.Surjective (pull hf M) :=
  Shape.cPull_surjective (space_cMap hf) M hi

@[simp] theorem d_cnst (X : Type) [TopologicalSpace X] (m : M) :
    (Co X M).d (cnst X M m) = 0 :=
  cycle_cnst ..

/-! More on products. -/

/-- Cup in ring coefficients. -/
def cup (X : Type) [TopologicalSpace X] (R : Type) [CommRing R] :
    DG.Pair (Co X R) (Co X R) (Co X R) :=
  cupWith X .mul

def one (X : Type) [TopologicalSpace X] (R : Type) [CommRing R] : Co X R :=
  cnst X R 1

@[simp] theorem pull_one (hf : Continuous f) (R : Type) [CommRing R] :
    pull hf R (one Y R) = one X R :=
  pull_cnst ..

@[simp] theorem coeff_one (X : Type) [TopologicalSpace X] (u : R →+* R') :
    coeff X u.toAddMonoidHom (one X R) = one X R' := by simp [one]

@[simp] theorem deg_one (X : Type) [TopologicalSpace X] (R : Type) [CommRing R] :
    (Co X R).Deg 0 (one X R) :=
  deg_cnst ..

@[simp] theorem cycle_one (X : Type) [TopologicalSpace X] (R : Type) [CommRing R] :
    (Co X R).Cycle (one X R) :=
  cycle_cnst ..

@[simp] theorem d_one (X : Type) [TopologicalSpace X] (R : Type) [CommRing R] :
    (Co X R).d (one X R) = 0 :=
  cycle_one ..

theorem pull_cup (hf : Continuous f) (a b : Co Y R) :
    pull hf R (cup Y R a b) = cup X R (pull hf R a) (pull hf R b) :=
  pull_cupWith ..

theorem coeff_cup (u : R →+* R') (a b : Co X R) :
    coeff X u.toAddMonoidHom (cup X R a b) =
      cup X R' (coeff X u.toAddMonoidHom a) (coeff X u.toAddMonoidHom b) :=
  coeff_cupWith _ _ _ _ _ (map_mul u) _ _

theorem cup_assoc (a b c : Co X R) :
    cup X R (cup X R a b) c = cup X R a (cup X R b c) :=
  cupWith_assoc _ _ _ _ mul_assoc _ _ _

theorem cup_bilinear (X : Type) [TopologicalSpace X] (R : Type) [CommRing R] :
    (cup X R).Bilinear R :=
  cupWith_bilinear _ _ _ mul_assoc (fun r a b => mul_left_comm a r b)

@[simp] theorem cup_cnst_left (r : R) (a : Co X R) :
    cup X R (cnst X R r) a = r • a := by
  rw [cup,cupWith_cnst_left]
  exact coeff_scale ..

@[simp] theorem cup_cnst_right (a : Co X R) (r : R) :
    cup X R a (cnst X R r) = r • a := by
  have e : AddMonoidHom.mul.flip r = AddMonoidHom.mul r :=
    DFunLike.ext _ _ fun _ => mul_comm ..
  rw [cup,cupWith_cnst_right,e]
  exact coeff_scale ..

@[simp] theorem one_cup (a : Co X R) : cup X R (one X R) a = a := by simp [one]

@[simp] theorem cup_one (a : Co X R) : cup X R a (one X R) = a := by simp [one]

theorem cnst_eq_smul (X : Type) [TopologicalSpace X] (r : R) :
    cnst X R r = r • one X R := by
  rw [one,← cnst_smul,smul_eq_mul,mul_one]

section
variable (X Y)

/-- External cup. -/
def outerWith (p : M →+ N →+ L) :
    DG.Pair (Co X M) (Co Y N) (Co (X × Y) L) :=
  (cupWith _ p).comp (pull continuous_fst M) (pull continuous_snd N)

def outer (R : Type) [CommRing R] :
    DG.Pair (Co X R) (Co Y R) (Co (X × Y) R) :=
  outerWith X Y .mul

theorem outer_bilinear (R : Type) [CommRing R] :
    (outer X Y R).Bilinear R :=
  (cup_bilinear (X × Y) R).comp
    (pull_linear continuous_fst R R) (pull_linear continuous_snd R R)

end

theorem outerWith_eq (p : M →+ N →+ L) (a : Co X M) (b : Co Y N) :
    outerWith X Y p a b =
      cupWith _ p (pull continuous_fst M a) (pull continuous_snd N b) := rfl

theorem outer_eq (a : Co X R) (b : Co Y R) :
    outer X Y R a b =
      cup _ R (pull continuous_fst R a) (pull continuous_snd R b) := rfl

theorem pull_outerWith {k : Z → X × Y} (hk : Continuous k)
    (p : M →+ N →+ L) (a : Co X M) (b : Co Y N) :
    pull hk L (outerWith X Y p a b) =
      cupWith Z p (pull hk.fst M a) (pull hk.snd N b) := by
  rw [outerWith_eq,pull_cupWith,pull_pull,pull_pull]

theorem pull_outer {k : Z → X × Y} (hk : Continuous k)
    (a : Co X R) (b : Co Y R) :
    pull hk R (outer X Y R a b) =
      cup Z R (pull hk.fst R a) (pull hk.snd R b) :=
  pull_outerWith ..

theorem pull_prod_outerWith {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
    {j : X' → X} {k : Y' → Y} (hj : Continuous j) (hk : Continuous k)
    (p : M →+ N →+ L) (a : Co X M) (b : Co Y N) :
    pull (hj.prodMap hk) L (outerWith X Y p a b) =
      outerWith X' Y' p (pull hj M a) (pull hk N b) := by
  rw [pull_outerWith,outerWith_eq,pull_pull,pull_pull]

theorem pull_prod_outer {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
    {j : X' → X} {k : Y' → Y} (hj : Continuous j) (hk : Continuous k)
    (a : Co X R) (b : Co Y R) :
    pull (hj.prodMap hk) R (outer X Y R a b) =
      outer X' Y' R (pull hj R a) (pull hk R b) :=
  pull_prod_outerWith ..

theorem coeff_outer (u : R →+* R') (a : Co X R) (b : Co Y R) :
    coeff _ u.toAddMonoidHom (outer X Y R a b) =
      outer X Y R' (coeff X u.toAddMonoidHom a) (coeff Y u.toAddMonoidHom b) := by
  rw [outer_eq,outer_eq,coeff_cup,pull_coeff,pull_coeff]

@[simp] theorem cup_q (a b : Raw X R) :
    cup X R (q X R a) (q X R b) =
      q X R (Shape.rCupWith (space X) .mul a b) :=
  cupWith_q ..

/-! Support. -/

/-- Vanishing near a point. -/
def zeroNear (x : X) (a : Co X M) : Prop :=
  Shape.cZeroNear x a

variable {x : X}

@[simp] theorem zeroNear_q {a : Raw X M} :
    zeroNear x (q X M a) ↔ Shape.rZeroNear x a :=
  Shape.cZeroNear_cq

namespace zeroNear
variable {a b : Co X M}

@[simp] theorem zero : zeroNear x (0 : Co X M) :=
  Shape.cZeroNear.zero

theorem eventually (ha : zeroNear x a) : ∀ᶠ y in 𝓝 x, zeroNear y a :=
  Shape.cZeroNear.eventually ha

theorem add (ha : zeroNear x a) (hb : zeroNear x b) : zeroNear x (a+b) :=
  Shape.cZeroNear.add ha hb

theorem neg (ha : zeroNear x a) : zeroNear x (-a) :=
  Shape.cZeroNear.neg ha

theorem sub (ha : zeroNear x a) (hb : zeroNear x b) : zeroNear x (a-b) :=
  Shape.cZeroNear.sub ha hb

theorem d (ha : zeroNear x a) : zeroNear x ((Co X M).d a) :=
  Shape.cZeroNear.d ha

theorem part (ha : zeroNear x a) (i) : zeroNear x ((Co X M).part i a) :=
  Shape.cZeroNear.part ha i

theorem smul [Module R M] (ha : zeroNear x a) (r : R) : zeroNear x (r • a) :=
  Shape.cZeroNear.smul ha r

/-- Cochains vanishing near the point. -/
def subgroup (X : Type) [TopologicalSpace X] (M : Type) [AddCommGroup M] (x : X) : (Co X M).Sub where
  carrier := {a | zeroNear x a}
  zero_mem' := zero
  add_mem' := add
  neg_mem' := neg
  d_mem' _ := d
  part_mem' _ := part

instance [Module R M] : (subgroup X M x).Linear R := ⟨fun r _ h => smul h r⟩

theorem odd (ha : zeroNear x a) : zeroNear x ((Co X M).odd a) :=
  Shape.cZeroNear.odd ha

theorem par (ha : zeroNear x a) (i) : zeroNear x ((Co X M).par i a) :=
  Shape.cZeroNear.par ha i

end zeroNear

theorem isOpen_zeroNear (a : Co X M) : IsOpen {x | zeroNear x a} :=
  Shape.isOpen_cZeroNear a

theorem forall_zeroNear {a : Co X M} : (∀ x, zeroNear x a) ↔ a = 0 :=
  Shape.forall_cZeroNear

theorem zeroNear.pull (hf : Continuous f) {a : Co Y M} (ha : zeroNear (f x) a) :
    zeroNear x (pull hf M a) :=
  Shape.cZeroNear.pull (space_cMap hf) ha

theorem zeroNear.coeff {a : Co X M} (ha : zeroNear x a) (u : M →+ N) :
    zeroNear x (coeff X u a) :=
  Shape.cZeroNear.coeff ha u

theorem zeroNear.cupWith_left {a : Co X M} (ha : zeroNear x a)
    (p : M →+ N →+ L) (b) :
    zeroNear x (cupWith X p a b) :=
  Shape.cZeroNear.cupWith_left ha p b

theorem zeroNear.cupWith_right {a : Co X M} (ha : zeroNear x a)
    (p : N →+ M →+ L) (b) :
    zeroNear x (cupWith X p b a) :=
  Shape.cZeroNear.cupWith_right ha p b

theorem zeroNear_pull_sub {f' : X → Y} (hf : Continuous f) (hf' : Continuous f')
    (h : f =ᶠ[𝓝 x] f') (a : Co Y M) :
    zeroNear x (pull hf M a - pull hf' M a) :=
  Shape.cZeroNear_cPull_sub (space_cMap hf) (space_cMap hf') h a

theorem zeroNear.cup_left {a : Co X R} (ha : zeroNear x a) (b) :
    zeroNear x (cup X R a b) :=
  ha.cupWith_left _ _

theorem zeroNear.cup_right {a : Co X R} (ha : zeroNear x a) (b) :
    zeroNear x (cup X R b a) :=
  ha.cupWith_right _ _

theorem zeroNear_pull_of_inducing (hf : IsInducing f) (hx : Set.range f ∈ 𝓝 (f x))
    {a : Co Y M} :
    zeroNear x (pull hf.continuous M a) ↔ zeroNear (f x) a := by
  refine Shape.cZeroNear_cPull (space_cMap hf.continuous)
    ((Shape.space_reflects hf).cubeLiftAt _ (fun v hv => ?_))
  rw [← nhdsWithin_eq_nhds.mpr hx, ← hf.map_nhds_eq x]
  exact image_mem_map hv

theorem zeroNear_pull (hf : IsOpenEmbedding f) {a : Co Y M} :
    zeroNear x (pull hf.continuous M a) ↔ zeroNear (f x) a :=
  zeroNear_pull_of_inducing hf.isInducing (hf.isOpen_range.mem_nhds (Set.mem_range_self x))

theorem pull_eq_zero (hf : IsOpenEmbedding f) {a : Co Y M} :
    pull hf.continuous M a = 0 ↔ ∀ x, zeroNear (f x) a := by
  rw [← forall_zeroNear]
  exact forall_congr' fun _ => zeroNear_pull hf

/-- Restrict to a subspace. -/
abbrev res (v : Set X) (M : Type) [AddCommGroup M] : (Co X M).Hom (Co v M) :=
  pull continuous_subtype_val M

theorem res_surjective (v : Set X) (M : Type) [AddCommGroup M] :
    Function.Surjective (res v M) :=
  pull_surjective _ _ Subtype.val_injective

variable {v : Set X} {a : Co X M}

theorem res_eq_zero (hv : IsOpen v) :
    res v M a = 0 ↔ ∀ x ∈ v, zeroNear x a :=
  (pull_eq_zero hv.isOpenEmbedding_subtypeVal).trans Subtype.forall

theorem zeroNear_res (hv : IsOpen v) {x : v} :
    zeroNear x (res v M a) ↔ zeroNear (x : X) a :=
  zeroNear_pull hv.isOpenEmbedding_subtypeVal

theorem zeroNear_res_of_mem {x : v} (hv : v ∈ 𝓝 (x : X)) :
    zeroNear x (res v M a) ↔ zeroNear (x : X) a :=
  zeroNear_pull_of_inducing .subtypeVal (by simpa)

theorem zeroNear_iff : zeroNear x a ↔ ∃ v ∈ 𝓝 x, res v M a = 0 := by
  constructor
  · intro h
    exact ⟨_, (isOpen_zeroNear a).mem_nhds h,
      (res_eq_zero (isOpen_zeroNear a)).mpr fun _ e => e⟩
  · rintro ⟨v,hv,e⟩
    let t : v := ⟨x,mem_of_mem_nhds hv⟩
    exact (zeroNear_res_of_mem (x := t) hv).mp (by rw [e]; simp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
