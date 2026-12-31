module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Analysis.Complex.Basic
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic

/-!
# Real analytic germs along thick families

Germs allow algebraic (including Poisson-algebraic) reasoning about identities on
unspecified but uniform domains. Quantitative estimates, when imposed, may be formulated
as conditions on `AGerm.rep` (or, equivalently, on any representative).

`AGerm.Rep` tracks representatives. E.g., if `hf : F.Rep f`, `hg : G.Rep g`,
then `hf.add hg : (F+G).Rep ...`.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open Filter Topology
open scoped FastNormed

/-- A thick (open-set generated along `E`) filter. -/
structure ADom (ι E : Type) [TopologicalSpace E] where
  filter : Filter (ι × E)
  thick {P : ι × E → Prop} : (∀ᶠ z in filter, P z) →
    ∀ᶠ z in filter, ∀ᶠ x in 𝓝 z.2, P (z.1, x)

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def ADom.Analytic (d : ADom ι E) (f : ι → E → F) : Prop :=
  ∀ᶠ z in d.filter, AnalyticAt ℝ (f z.1) z.2

/-- Real analytic germs along a thick filter. -/
structure AGerm (d : ADom ι E) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  germ : Germ d.filter F
  sound : ∃ f, germ = Germ.ofFun (Function.uncurry f) ∧ d.Analytic f

namespace AGerm
variable {d : ADom ι E} {a a' : AGerm d F} {b : AGerm d G}
  {f f' : ι → E → F} {g : ι → E → G}

/-- Germ of a function. -/
def ofFun (f : ι → E → F) (hf : d.Analytic f) : AGerm d F :=
  ⟨_, f, rfl, hf⟩

/-- Arbitrary representative. -/
def rep (a : AGerm d F) : ι → E → F :=
  a.sound.choose

def Rep (a : AGerm d F) (f : ι → E → F) : Prop :=
  a.germ = Germ.ofFun (Function.uncurry f)

theorem ofFun_rep (f : ι → E → F) (hf : d.Analytic f) : (ofFun f hf).Rep f := rfl

theorem rep_ok (a : AGerm d F) : a.Rep a.rep := a.sound.choose_spec.1

theorem analytic_rep (a : AGerm d F) : d.Analytic a.rep := a.sound.choose_spec.2

theorem Rep.germ (h : a.Rep f) : a.germ = Germ.ofFun (Function.uncurry f) := h

theorem germ_injective : Function.Injective (@germ ι E _ _ d F _ _) :=
  fun ⟨_, _⟩ ⟨_, _⟩ e ↦ by cases e; rfl

theorem Rep.iff (h : a.Rep f) (h' : a'.Rep f') :
    a = a' ↔ ∀ᶠ z in d.filter, f z.1 z.2 = f' z.1 z.2 := by
  rw [← germ_injective.eq_iff, h.germ, h'.germ]
  exact Germ.coe_eq

theorem Rep.eq (h : a.Rep f) (h' : a'.Rep f')
    (e : ∀ᶠ z in d.filter, f z.1 z.2 = f' z.1 z.2) : a = a' :=
  (h.iff h').2 e

/-- Equality via the same representative. -/
theorem Rep.eq' (h : a.Rep f) (h' : a'.Rep f) : a = a' :=
  h.eq h' (.of_forall fun _ => rfl)

theorem Rep.eventually (h : a.Rep f) (h' : a.Rep f') :
    ∀ᶠ z in d.filter, f z.1 z.2 = f' z.1 z.2 :=
  (h.iff h').1 rfl

theorem Rep.rep_eq (h : a.Rep f) :
    ∀ᶠ z in d.filter, a.rep z.1 z.2 = f z.1 z.2 :=
  a.rep_ok.eventually h

theorem Rep.rep_nhds (h : a.Rep f) :
    ∀ᶠ z in d.filter, a.rep z.1 =ᶠ[𝓝 z.2] f z.1 :=
  d.thick h.rep_eq

theorem Rep.congr (h : a.Rep f) (e : ∀ᶠ z in d.filter, f z.1 z.2 = f' z.1 z.2) :
    a.Rep f' :=
  h.germ.trans (Germ.coe_eq.mpr e)

theorem Rep.analytic (h : a.Rep f) : d.Analytic f := by
  filter_upwards [a.analytic_rep, h.rep_nhds] with z ha he
  exact ha.congr he

theorem ext (h : ∀ᶠ z in d.filter, a.rep z.1 z.2 = a'.rep z.1 z.2) : a = a' :=
  a.rep_ok.eq a'.rep_ok h

/-! ## Constructors and operations -/

/-- Parameter-dependent constant germ. -/
def const (c : ι → F) : AGerm d F :=
  ofFun (fun i _ ↦ c i) (.of_forall fun _ ↦ analyticAt_const)

theorem const_rep (c : ι → F) : (const c : AGerm d F).Rep (fun i _ ↦ c i) := rfl

def ident (d : ADom ι E) : AGerm d E :=
  ofFun (fun _ x ↦ x) (.of_forall fun _ ↦ analyticAt_id)

theorem ident_rep : (ident d).Rep (fun _ x ↦ x) := rfl

section
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Unary operation, with an analyticity obligation. -/
def op (a : AGerm d F) (φ : F → G) (h : d.Analytic (fun i x ↦ φ (a.rep i x))) :
    AGerm d G :=
  ⟨a.germ.map φ, _, by rw [a.rep_ok.germ]; rfl, h⟩

theorem Rep.op (ha : a.Rep f) (φ : F → G) {h} :
    (a.op φ h).Rep (fun i x ↦ φ (f i x)) := by
  change a.germ.map φ = _
  rw [ha.germ]
  rfl

/-- Binary operation, with an analyticity obligation. -/
def op₂ (a : AGerm d F) (b : AGerm d G) (φ : F → G → H)
    (h : d.Analytic (fun i x ↦ φ (a.rep i x) (b.rep i x))) : AGerm d H :=
  ⟨a.germ.map₂ φ b.germ, _, by rw [a.rep_ok.germ, b.rep_ok.germ]; rfl, h⟩

theorem Rep.op₂ (ha : a.Rep f) (hb : b.Rep g) (φ : F → G → H) {h} :
    (a.op₂ b φ h).Rep (fun i x ↦ φ (f i x) (g i x)) := by
  change a.germ.map₂ φ b.germ = _
  rw [ha.germ, hb.germ]
  rfl

end

def pair (a : AGerm d F) (b : AGerm d G) : AGerm d (F × G) :=
  a.op₂ b Prod.mk (a.analytic_rep.mp (b.analytic_rep.mono fun _ hb ha ↦ ha.prod hb))

theorem Rep.pair (ha : a.Rep f) (hb : b.Rep g) :
    (a.pair b).Rep (fun i x ↦ (f i x, g i x)) :=
  ha.op₂ hb Prod.mk

def app (p : AGerm d (F →L[ℝ] G)) (a : AGerm d F) : AGerm d G :=
  p.op₂ a (· <| ·) (by
    filter_upwards [a.analytic_rep, p.analytic_rep] with z ha hp
    exact ((ContinuousLinearMap.apply ℝ G).analyticAt_bilinear _).comp (ha.prod hp))

theorem Rep.app {p : AGerm d (F →L[ℝ] G)} {P} (hp : p.Rep P) (ha : a.Rep f) :
    (p.app a).Rep (fun i x ↦ P i x (f i x)) :=
  hp.op₂ ha _

/-- Apply a continuous linear map. -/
def map (a : AGerm d F) (L : F →L[ℝ] G) : AGerm d G :=
  (const (fun _ ↦ L)).app a

theorem Rep.map (ha : a.Rep f) (L : F →L[ℝ] G) :
    (a.map L).Rep (fun i x ↦ L (f i x)) :=
  (const_rep _).app ha

/-! ## Algebra -/

instance : Zero (AGerm d F) := ⟨const fun _ ↦ 0⟩

theorem zero_rep : (0 : AGerm d F).Rep (fun _ _ ↦ 0) := rfl

instance : Add (AGerm d F) :=
  ⟨fun a b ↦ a.op₂ b (· + ·) (by
    filter_upwards [a.analytic_rep, b.analytic_rep] with z ha hb
    exact ha.add hb)⟩

theorem Rep.add (ha : a.Rep f) (ha' : a'.Rep f') :
    (a + a').Rep (fun i x ↦ f i x + f' i x) :=
  ha.op₂ ha' _

instance : Sub (AGerm d F) :=
  ⟨fun a b ↦ a.op₂ b (· - ·) (by
    filter_upwards [a.analytic_rep, b.analytic_rep] with z ha hb
    exact ha.sub hb)⟩

theorem Rep.sub (ha : a.Rep f) (ha' : a'.Rep f') :
    (a - a').Rep (fun i x ↦ f i x - f' i x) :=
  ha.op₂ ha' _

instance : Neg (AGerm d F) :=
  ⟨fun a ↦ a.op (- ·) (a.analytic_rep.mono fun _ h ↦ h.neg)⟩

theorem Rep.neg (ha : a.Rep f) : (-a).Rep (fun i x ↦ -f i x) :=
  ha.op _

section
variable {S : Type} [NormedRing S] [Module S F] [IsBoundedSMul S F]
  [SMulCommClass ℝ S F]

instance : SMul S (AGerm d F) :=
  ⟨fun s a ↦ a.op (s • ·) (a.analytic_rep.mono fun _ h ↦ h.const_smul)⟩

theorem Rep.const_smul (ha : a.Rep f) (s : S) : (s • a).Rep (fun i x ↦ s • f i x) :=
  ha.op _
end

instance : SMul ℕ (AGerm d F) :=
  ⟨fun n a ↦ a.op (n • ·) (a.analytic_rep.mono fun z h ↦ by
    have hh : AnalyticAt ℝ (fun x ↦ (n : ℝ) • a.rep z.1 x) z.2 := h.const_smul
    simpa only [Nat.cast_smul_eq_nsmul] using hh)⟩

instance : SMul ℤ (AGerm d F) :=
  ⟨fun n a ↦ a.op (n • ·) (a.analytic_rep.mono fun z h ↦ by
    have hh : AnalyticAt ℝ (fun x ↦ (n : ℝ) • a.rep z.1 x) z.2 := h.const_smul
    simpa only [Int.cast_smul_eq_zsmul] using hh)⟩

instance : AddCommGroup (AGerm d F) :=
  germ_injective.addCommGroup germ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance {S : Type} [NormedRing S] [Module S F] [IsBoundedSMul S F] [SMulCommClass ℝ S F] :
    Module S (AGerm d F) :=
  Function.Injective.module S ⟨⟨germ, rfl⟩, fun _ _ ↦ rfl⟩ germ_injective (fun _ _ ↦ rfl)

section
variable {R : Type} [NormedCommRing R] [NormedAlgebra ℝ R]
  {u u' : AGerm d R} {r r' : ι → E → R}

instance : One (AGerm d R) := ⟨const fun _ ↦ 1⟩
instance : NatCast (AGerm d R) := ⟨fun n ↦ const fun _ ↦ n⟩
instance : IntCast (AGerm d R) := ⟨fun n ↦ const fun _ ↦ n⟩

theorem one_rep : (1 : AGerm d R).Rep (fun _ _ ↦ 1) := rfl

instance : Mul (AGerm d R) :=
  ⟨fun a b ↦ a.op₂ b (· * ·) (by
    filter_upwards [a.analytic_rep, b.analytic_rep] with z ha hb
    exact ha.mul hb)⟩

theorem Rep.mul (ha : u.Rep r) (ha' : u'.Rep r') :
    (u * u').Rep (fun i x ↦ r i x * r' i x) :=
  ha.op₂ ha' _

instance : Pow (AGerm d R) ℕ :=
  ⟨fun a n ↦ a.op (· ^ n) (a.analytic_rep.mono fun _ h ↦ h.pow n)⟩

theorem Rep.pow (hu : u.Rep r) (n : ℕ) : (u ^ n).Rep (fun i x ↦ r i x ^ n) :=
  hu.op _

instance : CommRing (AGerm d R) :=
  germ_injective.commRing germ rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

def constRingHom : (ι → R) →+* AGerm d R where
  toFun := const
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem constRingHom_apply (a : ι → R) : (constRingHom a : AGerm d R) = const a := rfl

-- `NormedField` to avoid overlap (`Algebra ℤ`, even if definitionally equal).
instance {S : Type} [NormedField S] [Algebra S R] [IsBoundedSMul S R]
    [SMulCommClass ℝ S R] : Algebra S (AGerm d R) where
  algebraMap := constRingHom.comp (algebraMap S (ι → R))
  commutes' _ _ := mul_comm ..
  smul_def' s a := (a.rep_ok.const_smul s).eq
    ((const_rep fun _ ↦ algebraMap S R s).mul a.rep_ok) (.of_forall fun _ ↦ Algebra.smul_def ..)

variable [Module R F] [IsBoundedSMul R F] [IsScalarTower ℝ R F]

instance : SMul (AGerm d R) (AGerm d F) :=
  ⟨fun a b ↦ a.op₂ b (· • ·) (by
    filter_upwards [a.analytic_rep, b.analytic_rep] with z ha hb
    exact ha.smul hb)⟩

theorem Rep.smul (hu : u.Rep r) (ha : a.Rep f) :
    (u • a).Rep (fun i x ↦ r i x • f i x) :=
  hu.op₂ ha _

instance : Module (AGerm d R) (AGerm d F) :=
  let i : AGerm d R →+* Germ d.filter R :=
    { toFun := germ
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  letI := Module.compHom (Germ d.filter F) i
  Function.Injective.module (AGerm d R) ⟨⟨germ, rfl⟩, fun _ _ ↦ rfl⟩ germ_injective (fun _ _ ↦ rfl)

instance : IsScalarTower ℝ (AGerm d R) (AGerm d F) where
  smul_assoc s a b :=
    ((a.rep_ok.const_smul s).smul b.rep_ok).eq ((a.rep_ok.smul b.rep_ok).const_smul s)
      (.of_forall fun _ ↦ smul_assoc ..)

end

/- Shortcut instances avoid typeclass search through `NormedCommRing` in the
most common cases. In particular useful so that e.g. `simp [mul_neg]`
doesn't get stuck inferring the instance projecting to `Real.normedAddCommGroup`. -/

instance : CommRing (AGerm d ℝ) := inferInstance
instance : Mul (AGerm d ℝ) := inferInstance
instance : One (AGerm d ℝ) := inferInstance
instance : NatCast (AGerm d ℝ) := inferInstance
instance : IntCast (AGerm d ℝ) := inferInstance
instance : Pow (AGerm d ℝ) ℕ := inferInstance
instance : Algebra ℚ (AGerm d ℝ) := inferInstance
instance : Algebra ℝ (AGerm d ℝ) := inferInstance

instance : CommRing (AGerm d ℂ) := inferInstance
instance : Mul (AGerm d ℂ) := inferInstance
instance : One (AGerm d ℂ) := inferInstance
instance : NatCast (AGerm d ℂ) := inferInstance
instance : IntCast (AGerm d ℂ) := inferInstance
instance : Pow (AGerm d ℂ) ℕ := inferInstance
instance : Algebra ℚ (AGerm d ℂ) := inferInstance
instance : Algebra ℝ (AGerm d ℂ) := inferInstance
instance : Algebra ℂ (AGerm d ℂ) := inferInstance

instance : SMul ℝ (AGerm d F) := inferInstance
instance : Module ℝ (AGerm d F) := inferInstance
instance : SMul (AGerm d ℝ) (AGerm d F) := inferInstance
instance : Module (AGerm d ℝ) (AGerm d F) := inferInstance

theorem sum_rep {J : Type*} {s : Finset J} {a : J → AGerm d F} {f : J → ι → E → F}
    (h : ∀ j ∈ s, (a j).Rep (f j)) :
    (∑ j ∈ s, a j).Rep (fun i x ↦ ∑ j ∈ s, f j i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_rep
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).add <|
      ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)

/-! ## Differentiation -/

def der [CompleteSpace F] (a : AGerm d F) : AGerm d (E →L[ℝ] F) :=
  ofFun (fun i ↦ fderiv ℝ (a.rep i)) (a.analytic_rep.mono fun _ h ↦ h.fderiv)

theorem Rep.der [CompleteSpace F] (h : a.Rep f) :
    a.der.Rep (fun i ↦ fderiv ℝ (f i)) :=
  (ofFun_rep ..).congr (h.rep_nhds.mono fun _ e ↦ e.fderiv_eq)

def dir [CompleteSpace F] (a : AGerm d F) (v : AGerm d E) : AGerm d F :=
  a.der.app v

theorem Rep.dir [CompleteSpace F] {v : AGerm d E} {w}
    (h : a.Rep f) (hv : v.Rep w) :
    (a.dir v).Rep (fun i x ↦ fderiv ℝ (f i) x (w i x)) :=
  h.der.app hv

/-! ## Substitution -/

variable {κ B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {d' : ADom κ B}

/-- A map into another domain (on the level of filters). -/
def Into (φ : AGerm d' E) (ρ : κ → ι) (d : ADom ι E) : Prop :=
  Tendsto (fun z ↦ (ρ z.1, φ.rep z.1 z.2)) d'.filter d.filter

variable {φ : AGerm d' E} {Φ : κ → B → E} {ρ : κ → ι}

theorem Rep.into_iff (h : φ.Rep Φ) :
    φ.Into ρ d ↔ Tendsto (fun z ↦ (ρ z.1, Φ z.1 z.2)) d'.filter d.filter :=
  tendsto_congr' (h.rep_eq.mono fun _ h ↦ congrArg _ h)

def pull (a : AGerm d F) (ρ : κ → ι) (φ : AGerm d' E) (h : φ.Into ρ d) : AGerm d' F :=
  ofFun (fun i x ↦ a.rep (ρ i) (φ.rep i x)) (by
    filter_upwards [φ.analytic_rep, Tendsto.eventually h a.analytic_rep] with z hφ ha
    exact ha.comp hφ)

theorem Rep.pull (ha : a.Rep f) (hφ : φ.Rep Φ) (h : φ.Into ρ d) :
    (a.pull ρ φ h).Rep (fun i x ↦ f (ρ i) (Φ i x)) := by
  apply (ofFun_rep ..).congr
  filter_upwards [hφ.rep_eq, Tendsto.eventually h ha.rep_eq] with z h1 h2
  exact h2.trans (congrArg _ h1)

def pullL (h : φ.Into ρ d) : AGerm d F →ₗ[ℝ] AGerm d' F where
  toFun a := a.pull ρ φ h
  map_add' a b :=
    ((a.rep_ok.add b.rep_ok).pull φ.rep_ok h).eq
      ((a.rep_ok.pull φ.rep_ok h).add (b.rep_ok.pull φ.rep_ok h)) (.of_forall fun _ ↦ rfl)
  map_smul' c a :=
    ((a.rep_ok.const_smul c).pull φ.rep_ok h).eq
      ((a.rep_ok.pull φ.rep_ok h).const_smul c) (.of_forall fun _ ↦ rfl)

def pullAlg {R : Type} [NormedCommRing R] [NormedAlgebra ℝ R] (h : φ.Into ρ d) :
    AGerm d R →ₐ[ℝ] AGerm d' R :=
  AlgHom.ofLinearMap (pullL h)
    ((one_rep.pull φ.rep_ok h).eq' one_rep)
    (fun a b ↦ ((a.rep_ok.mul b.rep_ok).pull φ.rep_ok h).eq
      ((a.rep_ok.pull φ.rep_ok h).mul (b.rep_ok.pull φ.rep_ok h)) (.of_forall fun _ ↦ rfl))

/-- Reindex without changing the point. -/
def reindex {d' : ADom κ E} (a : AGerm d F) (ρ : κ → ι)
    (h : Tendsto (fun z ↦ (ρ z.1, z.2)) d'.filter d.filter) : AGerm d' F :=
  a.pull ρ (ident _) (ident_rep.into_iff.mpr h)

theorem Rep.reindex {d' : ADom κ E} (ha : a.Rep f)
    (h : Tendsto (fun z ↦ (ρ z.1, z.2)) d'.filter d.filter) :
    (a.reindex ρ h).Rep (fun i x ↦ f (ρ i) x) :=
  ha.pull ident_rep _

end AGerm

/-! ## Linear maps and differential rules -/

variable {d : ADom ι E}

namespace AGerm

def derL [CompleteSpace F] : AGerm d F →ₗ[ℝ] AGerm d (E →L[ℝ] F) where
  toFun := der
  map_add' a b :=
    (a.rep_ok.add b.rep_ok).der.eq (a.rep_ok.der.add b.rep_ok.der) (by
      filter_upwards [a.analytic_rep, b.analytic_rep] with z ha hb
      exact fderiv_add ha.differentiableAt hb.differentiableAt)
  map_smul' s a :=
    (a.rep_ok.const_smul s).der.eq (a.rep_ok.der.const_smul s)
      (a.analytic_rep.mono fun _ h ↦ fderiv_const_smul h.differentiableAt _)

def appL : AGerm d (F →L[ℝ] G) →ₗ[ℝ] AGerm d F →ₗ[ℝ] AGerm d G :=
  LinearMap.mk₂ ℝ app
    (fun a b v ↦ ((a.rep_ok.add b.rep_ok).app v.rep_ok).eq
      ((a.rep_ok.app v.rep_ok).add (b.rep_ok.app v.rep_ok)) (.of_forall fun _ ↦ rfl))
    (fun s a v ↦ ((a.rep_ok.const_smul s).app v.rep_ok).eq
      ((a.rep_ok.app v.rep_ok).const_smul s) (.of_forall fun _ ↦ rfl))
    (fun a v w ↦ (a.rep_ok.app (v.rep_ok.add w.rep_ok)).eq
      ((a.rep_ok.app v.rep_ok).add (a.rep_ok.app w.rep_ok)) (.of_forall fun _ ↦ map_add ..))
    (fun s a v ↦ (a.rep_ok.app (v.rep_ok.const_smul s)).eq
      ((a.rep_ok.app v.rep_ok).const_smul s) (.of_forall fun _ ↦ map_smul ..))

def dirL [CompleteSpace F] : AGerm d F →ₗ[ℝ] AGerm d E →ₗ[ℝ] AGerm d F :=
  appL.comp derL

def mapL (L : F →L[ℝ] G) : AGerm d F →ₗ[ℝ] AGerm d G := appL (const (fun _ ↦ L))

theorem Rep.mapL {a : AGerm d F} {f} (h : a.Rep f) (L : F →L[ℝ] G) :
    (mapL L a).Rep (fun i x ↦ L (f i x)) :=
  h.map L

section
variable {R : Type} [NormedCommRing R] [NormedAlgebra ℝ R]

section Dir

variable [CompleteSpace F]

theorem add_dir (a b : AGerm d F) (v : AGerm d E) :
    (a + b).dir v = a.dir v + b.dir v := map_add (dirL.flip v) _ _

theorem neg_dir (a : AGerm d F) (v : AGerm d E) : (-a).dir v = -a.dir v :=
  map_neg (dirL.flip v) _

theorem sub_dir (a b : AGerm d F) (v : AGerm d E) :
    (a - b).dir v = a.dir v - b.dir v := map_sub (dirL.flip v) _ _

theorem dir_add (a : AGerm d F) (v w : AGerm d E) :
    a.dir (v + w) = a.dir v + a.dir w := map_add (dirL a) _ _

theorem dir_neg (a : AGerm d F) (v : AGerm d E) : a.dir (-v) = -a.dir v :=
  map_neg (dirL a) _

theorem dir_smul (a : AGerm d F) (v : AGerm d E) (c : AGerm d ℝ) :
    a.dir (c • v) = c • a.dir v :=
  (a.rep_ok.dir (c.rep_ok.smul v.rep_ok)).eq (c.rep_ok.smul (a.rep_ok.dir v.rep_ok))
    (.of_forall fun _ ↦ map_smul ..)

theorem const_dir (c : ι → F) (v : AGerm d E) : (const c).dir v = 0 :=
  ((const_rep c).dir v.rep_ok).eq zero_rep (.of_forall fun _ ↦ by rw [fderiv_fun_const]; rfl)

theorem zero_dir (v : AGerm d E) : (0 : AGerm d F).dir v = 0 :=
  const_dir (fun _ ↦ 0) v

theorem dir_zero (a : AGerm d F) : a.dir 0 = 0 :=
  map_zero (dirL a)

theorem mapL_dir [CompleteSpace G] (L : F →L[ℝ] G) (a : AGerm d F) (v : AGerm d E) :
    (mapL L a).dir v = mapL L (a.dir v) := by
  apply ((a.rep_ok.mapL L).dir v.rep_ok).eq ((a.rep_ok.dir v.rep_ok).mapL L)
  refine a.analytic_rep.mono fun z h ↦ ?_
  change fderiv ℝ (L ∘ a.rep z.1) z.2 _ = _
  rw [(L.hasFDerivAt.comp _ h.differentiableAt.hasFDerivAt).fderiv]
  rfl

theorem smul_dir (c : AGerm d ℝ) (a : AGerm d F) (v : AGerm d E) :
    (c • a).dir v = c • a.dir v + c.dir v • a := by
  apply ((c.rep_ok.smul a.rep_ok).dir v.rep_ok).eq
    ((c.rep_ok.smul (a.rep_ok.dir v.rep_ok)).add ((c.rep_ok.dir v.rep_ok).smul a.rep_ok))
  filter_upwards [a.analytic_rep, c.analytic_rep] with z ha hc
  change fderiv ℝ (c.rep z.1 • a.rep z.1) z.2 _ = _
  rw [fderiv_smul hc.differentiableAt ha.differentiableAt]
  rfl

end Dir

theorem mul_dir [CompleteSpace R] (a b : AGerm d R) (v : AGerm d E) :
    (a * b).dir v = a * b.dir v + b * a.dir v := by
  apply ((a.rep_ok.mul b.rep_ok).dir v.rep_ok).eq
    ((a.rep_ok.mul (b.rep_ok.dir v.rep_ok)).add (b.rep_ok.mul (a.rep_ok.dir v.rep_ok)))
  filter_upwards [a.analytic_rep, b.analytic_rep] with z ha hb
  change fderiv ℝ (a.rep z.1 * b.rep z.1) z.2 _ = _
  rw [fderiv_mul ha.differentiableAt hb.differentiableAt]
  rfl

theorem complex_smul_dir (c : ℂ) (a : AGerm d ℂ) (v : AGerm d E) :
    (c • a).dir v = c • a.dir v := by
  apply ((a.rep_ok.const_smul c).dir v.rep_ok).eq ((a.rep_ok.dir v.rep_ok).const_smul c)
  refine a.analytic_rep.mono fun z h ↦ ?_
  change fderiv ℝ (c • a.rep z.1) z.2 _ = _
  rw [fderiv_const_smul h.differentiableAt]
  rfl

end

/-! ## Complexification -/

section

def re : AGerm d ℂ →ₗ[ℝ] AGerm d ℝ := mapL Complex.reCLM
def im : AGerm d ℂ →ₗ[ℝ] AGerm d ℝ := mapL Complex.imCLM

variable {z : AGerm d ℂ} {f : ι → E → ℂ}

theorem Rep.re (h : z.Rep f) : (re z).Rep (fun i x ↦ (f i x).re) := h.mapL _
theorem Rep.im (h : z.Rep f) : (im z).Rep (fun i x ↦ (f i x).im) := h.mapL _

def ofReal : AGerm d ℝ →ₐ[ℝ] AGerm d ℂ :=
  AlgHom.ofLinearMap (mapL Complex.ofRealCLM)
    ((one_rep.mapL _).eq one_rep (.of_forall fun _ ↦ Complex.ofReal_one))
    (fun a b ↦ ((a.rep_ok.mul b.rep_ok).mapL _).eq
      ((a.rep_ok.mapL _).mul (b.rep_ok.mapL _)) (.of_forall fun _ ↦ Complex.ofReal_mul ..))

theorem Rep.ofReal {a : AGerm d ℝ} {f} (h : a.Rep f) :
    (ofReal a).Rep (fun i x ↦ f i x) := h.mapL _

end

instance : Algebra (AGerm d ℝ) (AGerm d ℂ) where
  algebraMap := ofReal.toRingHom
  commutes' _ _ := mul_comm ..
  smul_def' a z :=
    (a.rep_ok.smul z.rep_ok).eq (a.rep_ok.ofReal.mul z.rep_ok)
      (.of_forall fun _ ↦ Complex.real_smul ..)

theorem real_smul (a : AGerm d ℝ) (z : AGerm d ℂ) : a • z = ofReal a * z :=
  Algebra.smul_def ..

instance : SMulCommClass (AGerm d ℝ) ℂ (AGerm d ℂ) where
  smul_comm _ _ _ := by rw [real_smul, real_smul, mul_smul_comm]

instance : SMulCommClass ℂ (AGerm d ℝ) (AGerm d ℂ) :=
  .symm ..

instance : IsScalarTower ℝ ℂ (AGerm d ℂ) where
  smul_assoc r c z :=
    (z.rep_ok.const_smul (r • c)).eq ((z.rep_ok.const_smul c).const_smul r)
      (.of_forall fun _ ↦ smul_assoc ..)

theorem ofReal_dir (a : AGerm d ℝ) (v : AGerm d E) : (ofReal a).dir v = ofReal (a.dir v) :=
  mapL_dir _ a v

open Complex (I)

theorem re_ofReal (a : AGerm d ℝ) : re (ofReal a) = a :=
  a.rep_ok.ofReal.re.eq' a.rep_ok

theorem im_ofReal (a : AGerm d ℝ) : im (ofReal a) = 0 :=
  a.rep_ok.ofReal.im.eq' zero_rep

theorem ofReal_injective : Function.Injective (ofReal (d := d)) :=
  Function.LeftInverse.injective re_ofReal

theorem re_add_im (z : AGerm d ℂ) :
    ofReal (re z) + I • ofReal (im z) = z :=
  (z.rep_ok.re.ofReal.add (z.rep_ok.im.ofReal.const_smul _)).eq z.rep_ok
    (.of_forall fun _ ↦ by rw [smul_eq_mul, mul_comm, Complex.re_add_im])

theorem re_I_smul (z : AGerm d ℂ) : re (I • z) = -im z :=
  (z.rep_ok.const_smul I).re.eq z.rep_ok.im.neg (.of_forall fun _ ↦ by simp)

theorem im_I_smul (z : AGerm d ℂ) : im (I • z) = re z :=
  (z.rep_ok.const_smul I).im.eq z.rep_ok.re (.of_forall fun _ ↦ by simp)

@[elab_as_elim]
theorem complex_induction {P : AGerm d ℂ → Prop}
    (real : ∀ a, P (ofReal a))
    (add : ∀ x y, P x → P y → P (x + y))
    (imag : ∀ x, P x → P (I • x))
    (z : AGerm d ℂ) : P z := by
  rw [← re_add_im z]
  exact add _ _ (real _) (imag _ (real _))

end AGerm

/-! ## Conditional constructions

To separate definitions from analyticity proofs, it is sometimes convenient
to make germs without analyticity assumptions, returning zero on failure.
-/

open Classical in
def AGerm.safe (f : ι → E → F) : AGerm d F :=
  if h : d.Analytic f then ofFun f h else 0

theorem AGerm.safe_rep {f : ι → E → F} (h : d.Analytic f) : (safe (d := d) f).Rep f := by
  rw [safe, dite_eq_left h]
  exact ofFun_rep ..

end OAI.MathematicalPhysics.NewtonianGravity.Three
