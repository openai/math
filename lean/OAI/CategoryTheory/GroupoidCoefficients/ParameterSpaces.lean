import OAI.RepresentationTheory.Graded.Products

/-!
Groupoid diagrams of parameter spaces with reindexing, gauge action and a diagonal.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
open scoped TensorProduct

variable {P Q R : Type} [Group P] [Group Q] [Group R]
variable {S : DilationGroup P} {T : DilationGroup Q} {U : DilationGroup R}

/-- A graded point-space with a left gauge action. -/
structure ParameterSpace (S : DilationGroup P) where
  X : Type
  O : CoordinateRing X
  dilate : ℂˣ → X → X
  reg_dilate : IsRegular (puncturedLine.prod O) O (fun p => dilate p.1 p.2)
  dilate_one (x) : dilate 1 x = x
  dilate_mul (z t x) : dilate (z*t) x = dilate z (dilate t x)
  act : P → X → X
  reg_act : IsRegular (S.O.prod O) O (fun p => act p.1 p.2)
  act_one (x) : act 1 x = x
  act_mul (g h x) : act (g*h) x = act g (act h x)
  dilate_act (z g x) : dilate z (act g x) = act (S.dilate z g) (dilate z x)

namespace ParameterSpace
variable (X : ParameterSpace S)

/-- ℂˣ action on coordinates by precomposition. -/
def dilationAction : RationalRep puncturedLine X.O :=
  RationalRep.pull X.dilate X.reg_dilate X.dilate_one fun z t x => by rw [mul_comm,X.dilate_mul]

theorem ev_dilate (z : ℂˣ) (f : X.O) (x) :
    ev x (X.dilationAction z f) = ev (X.dilate z x) f := rfl

def ν (z : GradingTorus) := X.dilate (z.2 ^ 2)

theorem ν_one (x) : X.ν 1 x = x := by simp [ν, X.dilate_one]

theorem ν_mul (z t) (x) : X.ν (z*t) x = X.ν z (X.ν t x) := by
  simp [ν, mul_pow, X.dilate_mul]

theorem ν_minus (x) : X.ν minus x = x := by
  simp [ν, minus, X.dilate_one]

theorem ν_act (z g x) : X.ν z (X.act g x) = X.act (S.ν z g) (X.ν z x) := by
  rw [ν, X.dilate_act, Units.val_pow_eq_pow_val]; rfl

theorem reg_ν : IsRegular (torusCoords.prod X.O) X.O (fun p => X.ν p.1 p.2) := by
  have a : IsRegular torusCoords puncturedLine (fun z => z.2 ^ 2) := by
    simp only [pow_two]
    exact puncturedLine_regular.reg_mul.comp (IsRegular.snd.pair IsRegular.snd)
  exact X.reg_dilate.comp ((a.comp IsRegular.fst).pair IsRegular.snd)

private def grade : RationalRep torusCoords X.O :=
  RationalRep.pull X.ν X.reg_ν X.ν_one fun z t x => by rw [mul_comm,X.ν_mul]

def gra : AlgebraGrading X.O := AlgebraGrading.ofAct X.grade (acts_pull ..)

abbrev levels := X.gra.toGrading

theorem ev_scale (z : GradingTorus) (f : X.O) (x) :
    ev x (scale X.levels z f) = ev (X.ν z x) f := by
  change ev x (scale (install X.grade) z f) = _
  rw [scale_install]; rfl

theorem flip (f : X.O) : flipSign X.levels f = f :=
  ev_ext fun x => by rw [flipSign,X.ev_scale,X.ν_minus]

theorem of_wt {f : X.O} {n : ℤ} (h : f ∈ X.dilationAction.weightSpace n) :
    f ∈ X.levels.component (loopDegree n) := by
  refine mem_degree.mpr fun z => ev_ext fun x => ?_
  rw [ev_scale]
  simpa [ν, character, zpow_mul, ev_dilate] using! congrArg (ev x) (h (z.2^2))

theorem induction {motive : X.O → Prop} (f : X.O)
    (add : ∀ f g, motive f → motive g → motive (f+g))
    (loop : ∀ (n : ℤ) f, f ∈ X.levels.component (loopDegree n) → motive f) : motive f := by
  induction f using X.dilationAction.induction_wt with
  | add => exact add _ _ ‹_› ‹_›
  | wt n f h => exact loop _ _ (X.of_wt h)

theorem within : SupportedIn X.levels (fun i => ∃ n : ℤ, i = loopDegree n) := by
  intro i f hf hn
  by_contra bad
  apply hn
  rw [← X.levels.mem_component.mp hf]
  clear hf hn
  induction f using X.induction with
  | add => simp [*]
  | loop n f h => exact X.levels.proj_eq_zero_of_ne (fun e => bad ⟨n,e⟩) h

theorem proj_loop (n : ℤ) :
    X.levels.proj (loopDegree n) = X.dilationAction.weightProj n := by
  apply LinearMap.ext; intro f
  induction f using X.dilationAction.induction_wt with
  | add => simp [*]
  | wt m f h =>
    rw [RationalRep.weightProj_wt _ _ h]
    by_cases e : m = n
    · subst m; rw [ite_eq_left rfl, X.levels.mem_component.mp (X.of_wt h)]
    · rw [ite_eq_right e]
      exact X.levels.proj_eq_zero_of_ne (fun g => e (by simpa using congrArg Prod.snd g.symm))
        (X.of_wt h)

theorem mem_loop (n : ℤ) (f : X.O) :
    f ∈ X.levels.component (loopDegree n) ↔
      ∀ z : ℂˣ, ∀ x, ev (X.dilate z x) f = z.val ^ n * ev x f := by
  constructor
  · intro hf
    have hw := X.dilationAction.weightProj_mem n f
    rw [← X.proj_loop, X.levels.mem_component.mp hf] at hw
    intro z x
    simpa [ev_dilate] using congrArg (ev x) (hw z)
  · intro h
    exact X.of_wt (fun z => ev_ext fun x => by simp [ev_dilate, h z x])

theorem super : X.gra.Supercommutative := by
  intro i j f g hf hg
  by_cases h : f = 0
  · simp [h]
  obtain ⟨n, rfl⟩ := X.within hf h
  have e := scale_signElement hg (loopDegree n)
  rw [signElement_loop, RationalRep.one] at e
  rw [← smul_mul_assoc, ← e, mul_comm]

def dg : DGAlgebra ℂ X.O := X.gra.zeroDifferential

theorem d_dx (f : X.O) : X.dg.d f = 0 := rfl

/-- Action on coordinates by inverse precomposition. -/
def gauge : RationalRep S.O X.O :=
  RationalRep.pull (fun g x => X.act g⁻¹ x)
    (X.reg_act.comp ((S.regular.reg_inv.comp IsRegular.fst).pair IsRegular.snd))
    (by simp [X.act_one]) (by simp [X.act_mul])

theorem ev_gauge (g : P) (f : X.O) (x) :
    ev x (X.gauge g f) = ev (X.act g⁻¹ x) f := rfl

theorem compat : S.Compat X.levels X.gauge :=
  fun z g f => ev_ext fun x => by
    rw [X.ev_scale, X.ev_gauge, X.ev_gauge, X.ev_scale, X.ν_act, map_inv]

theorem acts : MultiplicativeAction X.gauge := acts_pull ..

theorem compatibleAction : S.EquivariantAlgebra X.dg X.gauge :=
  ⟨⟨X.compat, fun _ _ => by rw [d_dx, d_dx, map_zero]⟩, X.acts⟩

/-- Pullback-equivariance of point maps. -/
structure Map (Y : ParameterSpace T) (p : P →* Q) where
  toFun : X.X → Y.X
  reg : IsRegular X.O Y.O toFun
  dilate (z x) : toFun (X.dilate z x) = Y.dilate z (toFun x)
  act (g x) : toFun (X.act g x) = Y.act (p g) (toFun x)

variable {X} {Y : ParameterSpace T} {Z : ParameterSpace U}
  {p : P →* Q} {q : Q →* R}

instance : CoeFun (X.Map Y p) (fun _ => X.X → Y.X) := ⟨Map.toFun⟩

namespace Map

def pull (f : X.Map Y p) : Y.O →ₐ[ℂ] X.O := f.reg.pull

theorem ev_pull (f : X.Map Y p) (a : Y.O) (x) : ev x (f.pull a) = ev (f x) a := rfl

theorem ν (f : X.Map Y p) (z : GradingTorus) (x) :
    f (X.ν z x) = Y.ν z (f x) := f.dilate _ _

theorem dmap (f : X.Map Y p) : IsDGMap Y.dg X.dg f.pull := by
  refine ⟨graded_iff.mpr fun z a => ev_ext fun x => ?_, fun a => by rw [d_dx, d_dx, map_zero]⟩
  change ev x (f.pull (scale Y.levels z a)) = ev x (scale X.levels z (f.pull a))
  rw [Map.ev_pull, ev_scale, ev_scale, Map.ev_pull, f.ν]

theorem gauge_pull (f : X.Map Y p) (g : P) (a : Y.O) :
    f.pull (Y.gauge (p g) a) = X.gauge g (f.pull a) :=
  ev_ext fun x => by rw [Map.ev_pull,ev_gauge,ev_gauge,Map.ev_pull,f.act,map_inv]

theorem ext (f g : X.Map Y p) (h : ∀ x, f x = g x) : f = g := by
  have e := funext h
  cases f; cases g; congr

def id (X : ParameterSpace S) : X.Map X (.id _) :=
  ⟨_root_.id, IsRegular.id, fun _ _ => rfl, fun _ _ => rfl⟩

def comp (f : Y.Map Z q) (g : X.Map Y p) : X.Map Z (q.comp p) :=
  ⟨fun x => f (g x),f.reg.comp g.reg,by intros; rw [g.dilate,f.dilate],
    by intros; rw [g.act,f.act,MonoidHom.comp_apply]⟩

end Map

variable (X)

def scaling (z : ℂˣ) : X.Map X (S.dilate z) :=
  ⟨_, X.reg_dilate.comp ((IsRegular.const z).pair IsRegular.id),
    fun t x => by rw [← X.dilate_mul,mul_comm,X.dilate_mul], X.dilate_act z⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable {X}

variable (Y)

section path
variable {l r : P →* Q}

/-- Point-space of a path holonomy with endpoint gauges. -/
def path (hl : S.DilationMap T l) (hr : S.DilationMap T r) : ParameterSpace S where
  X := Q
  O := T.O
  dilate z := T.dilate z
  reg_dilate := T.reg_dilate.comp (((reg_line.mpr puncturedLine_val).comp IsRegular.fst).pair IsRegular.snd)
  dilate_one := T.dilate_one
  dilate_mul z t := T.dilate_mul z t
  act g x := r g * x * (l g)⁻¹
  reg_act := T.regular.reg_mul.comp
    ((T.regular.reg_mul.comp ((hr.reg.comp IsRegular.fst).pair IsRegular.snd)).pair
      (T.regular.reg_inv.comp (hl.reg.comp IsRegular.fst)))
  act_one := by simp
  act_mul := by simp [mul_assoc]
  dilate_act := by simp [hl.dilate,hr.dilate]

end path

variable (S) (E : Type)

def diagonal : P →* (E → P) := MonoidHom.pi fun _ => MonoidHom.id P

theorem diagonal_arrow :
    S.DilationMap (.pi fun _ : E => S) (diagonal E) :=
  .pi (fun _ => .id S)

def bouquetSpace : ParameterSpace S :=
  path (diagonal_arrow S E) (diagonal_arrow S E)

end ParameterSpace

end

end OAI.CategoryTheory.GroupoidCoefficients
