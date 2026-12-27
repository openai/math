module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGFiber

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-! Relative cochains. -/

variable {A B C X Y Z : Type}
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {f : A → X} {g : B → Y} {h : C → Z}
variable {i : A → B} {x : X → Y} {j : B → C} {y : Y → Z}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R R' : Type} [CommRing R] [CommRing R']

/-- Cochains on X relative to A, using the fiber `d(x,y)=(dx,f*x-dy)`. -/
abbrev Rel (hf : Continuous f) (M : Type) [AddCommGroup M] :=
  (pull hf M).Fiber

instance (hf : Continuous f) [Module R M] : (Rel hf M).Linear R :=
  (pull_linear hf M R).fiber

theorem Rel_GE (hf : Continuous f) (M : Type) [AddCommGroup M] :
    (Rel hf M).GE 0 :=
  DG.Hom.Fiber.ge _ (Co_GE ..) ((Co_GE ..).mono (by decide))

abbrev relIn (hf : Continuous f) (M : Type) [AddCommGroup M] :
    (Co A M).Hom (Rel hf M) 1 :=
  (pull hf M).fiberIn

abbrev relOut (hf : Continuous f) (M : Type) [AddCommGroup M] :
    (Rel hf M).Hom (Co X M) :=
  (pull hf M).fiberFst

theorem relIn_linear (hf : Continuous f) (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (relIn hf M).Linear R :=
  (pull hf M).fiberIn_linear R

theorem relOut_linear (hf : Continuous f) (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (relOut hf M).Linear R :=
  (pull hf M).fiberFst_linear R

section
variable (hf : Continuous f) (hg : Continuous g)
variable (hi : Continuous i) (hx : Continuous x) (sq : ∀ t, x (f t) = g (i t))

include sq in
theorem pull_square (M : Type) [AddCommGroup M] (a : Co Y M) :
    pull hf M (pull hx M a) = pull hi M (pull hg M a) := by
  rw [pull_pull,pull_pull,pull_congr (hx.comp hf) (hg.comp hi) M sq]

/-- Pullback on relative cochains for a commuting square. -/
@[instance_reducible]
def relPull (M : Type) [AddCommGroup M] :
    (Rel hg M).Hom (Rel hf M) :=
  (pull hg M).fiberMap (pull hf M) (pull hx M) (pull hi M)
    (pull_square hf hg hi hx sq M)

theorem relPull_apply (M : Type) [AddCommGroup M] (a : Rel hg M) :
    relPull hf hg hi hx sq M a = (pull hx M a.1, pull hi M a.2) := rfl

@[simp] theorem relPull_id (M : Type) [AddCommGroup M] :
    relPull hf hf continuous_id continuous_id (fun _ => rfl) M = (Rel hf M).id := by
  refine DG.Hom.ext fun a => ?_
  simp [relPull_apply]

theorem relPull_relPull (hh : Continuous h)
    (hj : Continuous j) (hy : Continuous y) (sq' : ∀ t, y (g t) = h (j t))
    (a : Rel hh M) :
    relPull hf hg hi hx sq M (relPull hg hh hj hy sq' M a) =
      relPull hf hh (hj.comp hi) (hy.comp hx) (by intro; simp [sq,sq']) M a := by
  simp [relPull_apply,pull_pull]

theorem relPull_relIn (a : Co B M) :
    relPull hf hg hi hx sq M (relIn hg M a) = relIn hf M (pull hi M a) := by
  simp [relPull_apply]

theorem relOut_relPull (a : Rel hg M) :
    relOut hf M (relPull hf hg hi hx sq M a) = pull hx M (relOut hg M a) := rfl

theorem relPull_congr {i' : A → B} {x' : X → Y}
    (hi' : Continuous i') (hx' : Continuous x') (sq' : ∀ t, x' (f t) = g (i' t))
    (M : Type) [AddCommGroup M] (e : ∀ t, i t = i' t) (e' : ∀ z, x z = x' z) :
    relPull hf hg hi hx sq M = relPull hf hg hi' hx' sq' M := by
  cases funext e; cases funext e'; rfl

theorem relPull_linear (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (relPull hf hg hi hx sq M).Linear R :=
  DG.Hom.fiberMap_semilinear _ _ (pull_linear _ M R) (pull_linear _ M R) _

end

variable (hf : Continuous f)

@[instance_reducible]
def relCoeff (u : M →+ N) : (Rel hf M).Hom (Rel hf N) :=
  (pull hf M).fiberMap (pull hf N) (coeff X u) (coeff A u) (pull_coeff hf u)

theorem relCoeff_apply (u : M →+ N) (a : Rel hf M) :
    relCoeff hf u a = (coeff X u a.1, coeff A u a.2) := rfl

@[simp] theorem relCoeff_id (M : Type) [AddCommGroup M] :
    relCoeff hf (.id M) = (Rel hf M).id :=
  DG.Hom.ext fun _ => by simp [relCoeff_apply]

theorem relCoeff_relCoeff (u : N →+ L) (v : M →+ N) (a : Rel hf M) :
    relCoeff hf u (relCoeff hf v a) = relCoeff hf (u.comp v) a := by
  simp [relCoeff_apply,coeff_coeff]

@[simp] theorem relCoeff_zero :
    relCoeff hf (0 : M →+ N) = 0 :=
  DG.Hom.ext fun a => DG.Hom.Fiber.ext (by simp [relCoeff_apply]) (by simp [relCoeff_apply])

theorem relCoeff_add (u v : M →+ N) :
    relCoeff hf (u+v) = relCoeff hf u + relCoeff hf v :=
  DG.Hom.ext fun a => DG.Hom.Fiber.ext (by simp [relCoeff_apply,coeff_add])
    (by simp [relCoeff_apply,coeff_add])

theorem relCoeff_scale [Module R M] (r : R) (a : Rel hf M) :
    relCoeff hf (AddMonoidHom.smul r) a = r • a :=
  DG.Hom.Fiber.ext (coeff_scale ..) (coeff_scale ..)

theorem relCoeff_semilinear [Module R M] [Module R' N] (u : M →+ N) (σ : R →+* R')
    (h : ∀ (r : R) a, u (r • a) = σ r • u a) :
    (relCoeff hf u).Semilinear σ :=
  DG.Hom.fiberMap_semilinear _ _ (coeff_semilinear _ u σ h) (coeff_semilinear _ u σ h) _

theorem relCoeff_linear (u : M →+ N) (R : Type) [CommRing R] [Module R M] [Module R N]
    (h : ∀ (r : R) a, u (r • a) = r • u a) :
    (relCoeff hf u).Linear R :=
  relCoeff_semilinear hf u (.id R) h

theorem relPull_relCoeff (hg : Continuous g)
    (hi : Continuous i) (hx : Continuous x) (sq : ∀ t, x (f t) = g (i t))
    (u : M →+ N) (a : Rel hg M) :
    relPull hf hg hi hx sq N (relCoeff hg u a) =
      relCoeff hf u (relPull hf hg hi hx sq M a) := by
  simp [relPull_apply,relCoeff_apply,pull_coeff]

theorem relCoeff_relIn (u : M →+ N) (a : Co A M) :
    relCoeff hf u (relIn hf M a) = relIn hf N (coeff A u a) := by
  simp [relCoeff_apply]

theorem relOut_relCoeff (u : M →+ N) (a : Rel hf M) :
    relOut hf N (relCoeff hf u a) = coeff X u (relOut hf M a) := rfl

/-- Cup relative × absolute → relative. -/
def relCupWith (p : M →+ N →+ L) :
    DG.Pair (Rel hf M) (Co X N) (Rel hf L) :=
  .mk'
    (fun a b => (cupWith X p a.1 b, cupWith A p a.2 (pull hf N b)))
    (by intros; ext <;> simp)
    (by intros; ext <;> simp)
    (by
      intro k l a b ha hb
      obtain ⟨h₁,h₂⟩ := (DG.Hom.Fiber.deg_iff _).mp ha
      refine (DG.Hom.Fiber.deg_iff _).mpr ⟨(cupWith X p).deg h₁ hb, ?_⟩
      exact ((cupWith A p).deg h₂ ((pull hf N).deg₀ hb)).cast (by omega))
    (by
      intro a b
      ext
      · simp
      · simp [pull_cupWith,sub_eq_add_neg]
        abel)

theorem relCupWith_apply (p : M →+ N →+ L) (a : Rel hf M) (b : Co X N) :
    relCupWith hf p a b = (cupWith X p a.1 b, cupWith A p a.2 (pull hf N b)) := rfl

theorem relPull_relCupWith (hg : Continuous g)
    (hi : Continuous i) (hx : Continuous x) (sq : ∀ t, x (f t) = g (i t))
    (p : M →+ N →+ L) (a : Rel hg M) (b : Co Y N) :
    relPull hf hg hi hx sq L (relCupWith hg p a b) =
      relCupWith hf p (relPull hf hg hi hx sq M a) (pull hx N b) := by
  simp [relPull_apply,relCupWith_apply,pull_cupWith,pull_square hf hg hi hx sq]

theorem relCupWith_relIn (p : M →+ N →+ L) (a : Co A M) (b : Co X N) :
    relCupWith hf p (relIn hf M a) b = relIn hf L (cupWith A p a (pull hf N b)) := by
  simp [relCupWith_apply]

theorem relOut_relCupWith (p : M →+ N →+ L) (a : Rel hf M) (b : Co X N) :
    relOut hf L (relCupWith hf p a b) = cupWith X p (relOut hf M a) b := rfl

theorem relCupWith_cnst (p : M →+ N →+ L) (a : Rel hf M) (t : N) :
    relCupWith hf p a (cnst X N t) = relCoeff hf (p.flip t) a := by
  simp [relCupWith_apply,cupWith_cnst_right,relCoeff_apply]

variable {M' N' L' : Type} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup L']

theorem relCoeff_relCupWith (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L')
    (h : ∀ a b, w (p a b) = p' (u a) (v b))
    (a : Rel hf M) (b : Co X N) :
    relCoeff hf w (relCupWith hf p a b) =
      relCupWith hf p' (relCoeff hf u a) (coeff X v b) := by
  simp [relCoeff_apply,relCupWith_apply,pull_coeff,coeff_cupWith p p' u v w h]

theorem relCupWith_assoc (p : M →+ N →+ M') (r : M' →+ L →+ L')
    (s : N →+ L →+ N') (t : M →+ N' →+ L')
    (h : ∀ a b c, r (p a b) c = t a (s b c))
    (a : Rel hf M) (b : Co X N) (c : Co X L) :
    relCupWith hf r (relCupWith hf p a b) c =
      relCupWith hf t a (cupWith X s b c) := by
  simp [relCupWith_apply,pull_cupWith,cupWith_assoc p r s t h]

theorem relCupWith_bilinear (p : M →+ N →+ L) (R : Type) [CommRing R]
    [Module R M] [Module R N] [Module R L]
    (hl : ∀ (r : R) a b, p (r • a) b = r • p a b)
    (hr : ∀ (r : R) a b, p a (r • b) = r • p a b) :
    (relCupWith hf p).Bilinear R := by
  have h₁ := cupWith_bilinear X p R hl hr
  have h₂ := cupWith_bilinear A p R hl hr
  constructor
  · intro r a b
    exact DG.Hom.Fiber.ext (h₁.smul_left ..) (h₂.smul_left ..)
  · intro r a b
    ext <;> simp [relCupWith_apply,(pull_linear hf N R).map_smul,
      h₁.smul_right,h₂.smul_right]

/-- Cup relative × absolute → relative. -/
@[instance_reducible]
def relCup (R : Type) [CommRing R] :
    DG.Pair (Rel hf R) (Co X R) (Rel hf R) :=
  relCupWith hf .mul

theorem relCup_apply (a : Rel hf R) (b : Co X R) :
    relCup hf R a b = (cup X R a.1 b, cup A R a.2 (pull hf R b)) := rfl

theorem relPull_relCup (hg : Continuous g)
    (hi : Continuous i) (hx : Continuous x) (sq : ∀ t, x (f t) = g (i t))
    (a : Rel hg R) (b : Co Y R) :
    relPull hf hg hi hx sq R (relCup hg R a b) =
      relCup hf R (relPull hf hg hi hx sq R a) (pull hx R b) :=
  relPull_relCupWith ..

theorem relCup_relIn (a : Co A R) (b : Co X R) :
    relCup hf R (relIn hf R a) b = relIn hf R (cup A R a (pull hf R b)) :=
  relCupWith_relIn ..

theorem relOut_relCup (a : Rel hf R) (b : Co X R) :
    relOut hf R (relCup hf R a b) = cup X R (relOut hf R a) b := rfl

theorem relCoeff_relCup (u : R →+* R') (a : Rel hf R) (b : Co X R) :
    relCoeff hf u.toAddMonoidHom (relCup hf R a b) =
      relCup hf R' (relCoeff hf u.toAddMonoidHom a) (coeff X u.toAddMonoidHom b) :=
  relCoeff_relCupWith hf _ _ _ _ _ (map_mul u) _ _

theorem relCup_assoc (a : Rel hf R) (b c : Co X R) :
    relCup hf R (relCup hf R a b) c = relCup hf R a (cup X R b c) :=
  relCupWith_assoc hf _ _ _ _ mul_assoc _ _ _

theorem relCup_bilinear (R : Type) [CommRing R] :
    (relCup hf R).Bilinear R :=
  relCupWith_bilinear hf _ R mul_assoc (fun _ _ _ => mul_left_comm ..)

@[simp] theorem relCup_cnst (a : Rel hf R) (r : R) :
    relCup hf R a (cnst X R r) = r • a := by
  ext <;> simp [relCup_apply]

@[simp] theorem relCup_one (a : Rel hf R) :
    relCup hf R a (one X R) = a := by
  ext <;> simp [relCup_apply]

/-! External cup. -/

section
variable (Y' : Type) [TopologicalSpace Y']

/-- External cup: (X,A) × Y. -/
def relOuterWith (p : M →+ N →+ L) :
    DG.Pair (Rel hf M) (Co Y' N) (Rel (hf.prodMap (continuous_id (X := Y'))) L) :=
  (relCupWith _ p).comp
    (relPull _ hf continuous_fst continuous_fst (fun _ => rfl) M)
    (pull continuous_snd N)

@[instance_reducible]
def relOuter (R : Type) [CommRing R] :
    DG.Pair (Rel hf R) (Co Y' R) (Rel (hf.prodMap (continuous_id (X := Y'))) R) :=
  relOuterWith hf Y' .mul

theorem relOuterWith_bilinear (p : M →+ N →+ L) (R : Type) [CommRing R]
    [Module R M] [Module R N] [Module R L]
    (hl : ∀ (r : R) a b, p (r • a) b = r • p a b)
    (hr : ∀ (r : R) a b, p a (r • b) = r • p a b) :
    (relOuterWith hf Y' p).Bilinear R :=
  (relCupWith_bilinear _ p R hl hr).comp (relPull_linear _ _ _ _ _ _ R)
    (pull_linear _ _ R)

theorem relOuter_bilinear (R : Type) [CommRing R] :
    (relOuter hf Y' R).Bilinear R :=
  (relCup_bilinear _ R).comp (relPull_linear _ _ _ _ _ _ R) (pull_linear _ _ R)

end

theorem relOuterWith_eq (p : M →+ N →+ L) (a : Rel hf M) (b : Co Y N) :
    relOuterWith hf Y p a b =
      relCupWith _ p (relPull _ hf continuous_fst continuous_fst (fun _ => rfl) M a)
        (pull continuous_snd N b) := rfl

theorem relOuter_eq (a : Rel hf R) (b : Co Y R) :
    relOuter hf Y R a b =
      relCup _ R (relPull _ hf continuous_fst continuous_fst (fun _ => rfl) R a)
        (pull continuous_snd R b) := rfl

theorem relOuterWith_apply (p : M →+ N →+ L) (a : Rel hf M) (b : Co Y N) :
    relOuterWith hf Y p a b = (outerWith X Y p a.1 b, outerWith A Y p a.2 b) := by
  rw [relOuterWith_eq,relCupWith_apply,pull_pull]
  rfl

theorem relOuter_apply (a : Rel hf R) (b : Co Y R) :
    relOuter hf Y R a b = (outer X Y R a.1 b, outer A Y R a.2 b) :=
  relOuterWith_apply ..

theorem relOuterWith_relIn (p : M →+ N →+ L) (a : Co A M) (b : Co Y N) :
    relOuterWith hf Y p (relIn hf M a) b =
      relIn (hf.prodMap continuous_id) L (outerWith A Y p a b) := by
  simp [relOuterWith_apply]

theorem relOuter_relIn (a : Co A R) (b : Co Y R) :
    relOuter hf Y R (relIn hf R a) b =
      relIn (hf.prodMap continuous_id) R (outer A Y R a b) :=
  relOuterWith_relIn ..

theorem relOut_relOuterWith (p : M →+ N →+ L) (a : Rel hf M) (b : Co Y N) :
    relOut (hf.prodMap continuous_id) L (relOuterWith hf Y p a b) =
      outerWith X Y p (relOut hf M a) b := rfl

theorem relOut_relOuter (a : Rel hf R) (b : Co Y R) :
    relOut (hf.prodMap continuous_id) R (relOuter hf Y R a b) =
      outer X Y R (relOut hf R a) b := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
