module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.NullProof
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Harmonic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SheafifyModule

/-!
# Omega before sheafification
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.PreOmega

open CategoryTheory Opposite Sites

variable {k : Type} [Field k] [Points k] {R S T : CommAlgCat.{0} k}
  {d : Deco R} {d' : Deco S} {f : R ⟶ S}

def re {R : Type} [CommRing R] (c : Complexes R) : Reals R :=
  ⟨fun p => (c p).re, Complex.continuous_re.comp c.continuous⟩

def im {R : Type} [CommRing R] (c : Complexes R) : Reals R :=
  ⟨fun p => (c p).im, Complex.continuous_im.comp c.continuous⟩

def act (c : Complexes R) : Module.End (Reals R) (Expr d) :=
  (re c) • LinearMap.id + (im c) • Expr.i

lemma act_eq (c : Complexes R) (x : Expr d) : act c x = re c • x + im c • Expr.i x := rfl

def action (d : Deco R) : Complexes R →+* Module.End (Reals R) (Expr d) where
  toFun := act
  map_zero' := by
    rw [act, show re (R := R) 0 = 0 from rfl, show im (R := R) 0 = 0 from rfl]
    simp
  map_add' c c' := by
    unfold act
    rw [show re (c+c') = re c + re c' from rfl,
        show im (c+c') = im c + im c' from rfl, add_smul, add_smul]
    abel
  map_one' := by
    rw [act, show re (R := R) 1 = 1 from rfl, show im (R := R) 1 = 0 from rfl]
    rw [one_smul, zero_smul, add_zero]
    rfl
  map_mul' c c' := by
    apply LinearMap.ext
    intro x
    rw [Module.End.mul_apply]
    simp only [act_eq]
    simp only [map_add, map_smul, Expr.i_i, smul_add, smul_neg, ← mul_smul]
    rw [show re (c*c') = re c * re c' - im c * im c' by
          ext p; exact Complex.mul_re _ _,
        show im (c*c') = re c * im c' + im c * re c' by
          ext p; exact Complex.mul_im _ _]
    erw [sub_smul (re c * re c') (im c * im c') x, add_smul]
    abel

lemma map_action (hf : d.Hom d' f) (c : Complexes R) (x) :
    Expr.map hf (action d c x) =
      action d' (c.comp (spaceMap f.op)) (Expr.map hf x) := by
  change Expr.map hf (act c x) = _
  rw [act_eq, map_add, Expr.map_reals_smul, Expr.map_reals_smul, Expr.map_i]
  rfl

local instance : Module ℂ (Expr d) :=
  Module.compHom _ ((action d).comp (algebraMap ℂ (Complexes R)))

lemma smul_action (z : ℂ) (x : Expr d) :
    z • x = action d (.const _ z) x := rfl

local instance : IsScalarTower ℝ ℂ (Expr d) := by
  apply IsScalarTower.of_algebraMap_smul
  intro r x
  change re (R := R) (.const _ r) • x + (0 : Reals R) • Expr.i x = _
  rw [zero_smul, add_zero]
  exact algebraMap_smul (Reals R) r x

lemma null_action {x : Expr d} (h : Null d x) (c) : Null d (action d c x) :=
  (h.smul (re c)).add (h.rotate.smul (im c))

def ker (d : Deco R) : Submodule ℂ (Expr d) where
  carrier := {x | Null d x}
  zero_mem' := NullRel.zero _
  add_mem' := NullRel.add
  smul_mem' z _ h := null_action h (.const _ z)

def raw (d : Deco R) : ModuleCat.{1} ℂ :=
  ModuleCat.of ℂ (ULift (Expr d ⧸ ker d))

def send : Expr d →ₗ[ℂ] raw d :=
  ULift.moduleEquiv.symm.toLinearMap.comp (ker d).mkQ

lemma send_zero_iff (x : Expr d) : send x = 0 ↔ Null d x := by
  erw [send, LinearMap.comp_apply, LinearEquiv.coe_coe, EmbeddingLike.map_eq_zero_iff]
  exact Submodule.Quotient.mk_eq_zero _

lemma onto : Function.Surjective (send (d := d)) :=
  ULift.moduleEquiv.symm.surjective.comp (ker d).mkQ_surjective

def lift (F : Expr d →ₗ[ℂ] Expr d') (h : ∀ x, Null d x → Null d' (F x)) :
    raw d →ₗ[ℂ] raw d' :=
  ULift.moduleEquiv.symm.toLinearMap.comp (((ker d).mapQ (ker d') F h).comp
    ULift.moduleEquiv.toLinearMap)

def res (hf : d.Hom d' f) : raw d →ₗ[ℂ] raw d' :=
  lift
    { toFun := Expr.map hf
      map_add' := map_add _
      map_smul' := fun z x => map_action hf (.const _ z) x }
    (fun _ h => h.map hf)

lemma res_send (hf : d.Hom d' f) (x : Expr d) :
    res hf (send x) = send (Expr.map hf x) := rfl

def castAct (c : Complexes R) : Module.End ℂ (raw d) :=
  lift
    { toFun := fun x => action d c x
      map_add' := map_add _
      map_smul' := by
        intro z x
        simp only [RingHom.id_apply, smul_action, ← Module.End.mul_apply,
          ← map_mul, mul_comm c] }
    (fun _ h => null_action h c)

lemma castAct_send (c) (x : Expr d) :
    castAct c (send x) = send (action d c x) := rfl

def alge (d : Deco R) : Complexes R →ₐ[ℂ] Module.End ℂ (raw d) where
  toFun := castAct
  map_zero' := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := onto x
    simp [castAct_send]
  map_add' c c' := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := onto x
    simp [castAct_send]
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := onto x
    simp [castAct_send]
  map_mul' c c' := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := onto x
    simp [castAct_send]
  commutes' z := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := onto x
    change castAct (.const _ z) (send y) = z • send y
    rw [castAct_send, ← smul_action, map_smul]

variable (k)

def pre : (Deco.display k).Testᵒᵖ ⥤ ModuleCat.{1} ℂ where
  obj X := raw (Deco.obj X.unop)
  map f := ModuleCat.ofHom (res (Deco.arrow_hom f.unop))
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨y, rfl⟩ := onto x
    exact congrArg send (Expr.map_id y)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨y, rfl⟩ := onto x
    exact congrArg send (Expr.map_comp (Deco.arrow_hom f.unop) (Deco.arrow_hom g.unop) y)

def coeff : CAction (pre k) where
  act X := alge (Deco.obj X)
  natural {X Y} f c x := by
    obtain ⟨y, rfl⟩ := onto (d := Deco.obj Y) x
    exact congrArg send (map_action (Deco.arrow_hom f) c y)

variable {k}

def token (X : (Deco.display k).Test) : Expr (Deco.obj X) →ₗ[ℂ] VAt (pre k) X := send

lemma token_zero {X : (Deco.display k).Test} (x) :
    token X x = 0 ↔ Null _ x := send_zero_iff x

lemma token_res {X Y : (Deco.display k).Test} (f : Y ⟶ X) (x) :
    resm (pre k) f (token X x) = token Y (Expr.map (Deco.arrow_hom f) x) := rfl

lemma token_smul {X : (Deco.display k).Test} (x) (a : Reals X.base.unop) :
    token X (a • x) = (coeff k).act X (toComplex a) (token X x) := by
  change token X (a • x) = token X (a • x + (0 : Reals X.base.unop) • Expr.i x)
  rw [zero_smul, add_zero]

lemma token_rotate {X : (Deco.display k).Test} (x) :
    token X (Expr.i x) = Complex.I • token X x := by
  rw [← map_smul]
  change token X (Expr.i x) = token X
    ((0 : Reals X.base.unop) • x + (1 : Reals X.base.unop) • Expr.i x)
  rw [zero_smul, zero_add, one_smul]

variable (k)

def data (A : CAction (sheafify (Deco.display k).J (pre k))) : HarmonicData k where
  presheaf := sheafify (Deco.display k).J (pre k)
  coeff := A
  fromExpr X := ((ηm (pre k) X).comp (token X)).restrictScalars ℝ

theorem finish {A} (h : (coeff k).Compat A (toSheafify (Deco.display k).J (pre k))) : HaveOmega k := by
  refine ⟨data k A, sheafy_module _, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y f x
    exact resm_ηm f (token Y x)
  · intro X x a
    change ηm (pre k) X (token X (a • x)) = _
    rw [token_smul]
    exact h X (toComplex a) _
  · intro X x
    change ηm (pre k) X (token X (Expr.i x)) = _
    rw [token_rotate, map_smul]
    rfl
  · intro X x
    change ηm (pre k) X (token X x) = 0 ↔ _
    constructor
    · intro hx
      rw [← map_zero (ηm (pre k) X), ηm_eq_iff] at hx
      refine Null.locally (X := X) (hx.mono (fun Y f e => ?_))
      rw [token_res, map_zero] at e
      exact (token_zero _).mp e
    · intro hx
      rw [(token_zero _).mpr hx, map_zero]
  · intro X x
    refine (locally_ηm (F := pre k) (X := X) x).mono ?_
    rintro Y f ⟨y, hy⟩
    have surj : Function.Surjective (token Y) := onto
    obtain ⟨z, rfl⟩ := surj y
    exact ⟨z, hy⟩
