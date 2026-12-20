module
public import OAI.NumberTheory.BSD.AG.Curve.Theta
public import OAI.NumberTheory.BSD.AG.Curve.Around

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC (Geo)
open scoped Ring

/-- A space modeling the curve with its theta line;
no group structure assumed. -/
structure Model (E : Geo) where
  C : Space
  z : Val C
  x : Val C
  y : Val C
  spec : CoordSpec E C z x y
  o (R : LR) : C R
  z_o (R : LR) : z (o R) = 0
  theta : Line C
  thetaSpec : ThetaSpec theta z x y

/-- Specialize internal results to the public model. -/
@[implicit_reducible]
def publicModel [CoordAPI] [ThetaAPI] (E : Geo) : Model E where
  C := Curve E
  z := Z E
  x := X E
  y := Y E
  spec := CoordAPI.spec E
  o _ := 0
  z_o _ := CoordAPI.Z_zero E
  theta := θ E
  thetaSpec := ThetaAPI.spec E

namespace Model

variable {E : Geo} (m : Model E)
variable {S T U : Space} {R : LR} {A : Type} [CommRing A]

theorem coord (p : m.C R) : IsCoord E (m.z p) (m.x p) (m.y p) :=
  m.spec.coord p

attribute [simp] z_o

@[simp] theorem x_o (R : LR) : m.x (m.o R) = 1 :=
  ((m.coord _).of_zero (m.z_o R)).1

@[simp] theorem y_o (R : LR) : m.y (m.o R) = -1 :=
  ((m.coord _).of_zero (m.z_o R)).2

theorem z_zero (p : m.C R) : m.z p = 0 ↔ p = m.o R := by
  refine ⟨fun h => ?_, by rintro rfl; simp⟩
  obtain ⟨hx,hy⟩ := (m.coord p).of_zero h
  exact m.spec.inj (by simpa using h) (by simpa using hx) (by simpa using hy)

theorem eq_o (p : m.C R) (h : ¬Smooth E R) : p = m.o R :=
  (m.z_zero p).mp ((m.coord p).bad h)

theorem plot_o (A : Type) [CommRing A] :
    m.C.plot (fun R (_ : A →+* R) => m.o R) :=
  m.spec.plot_of_rescale 0 1 (-1) (by simp [Rescale.refl])

@[implicit_reducible] def zero (S : Space) : Hom S m.C where
  app {_} _ := m.o _
  plot _ := m.plot_o _

@[simp] theorem zero_apply (s : S R) : m.zero S s = m.o R := rfl

@[simp] theorem zero_comp (g : Hom S T) : (m.zero T).comp g = m.zero S := rfl

@[simp] theorem test_o : test (m.o R) = m.zero (Spec R) :=
  test_ext _ _ (test_id _)

@[simp] theorem map_o {T : LR} (f : R →+* T) :
    m.C.map (S := T) f (m.o R) = m.o T :=
  congrArg (fun g : Hom (Spec R) m.C => g (R := T) f) m.test_o

theorem plot_iff (p : Family m.C A) :
    m.C.plot p ↔ Around A (fun {B} _ f =>
      ∃ a b c : B, ∀ (R : LR) (i : B →+* R),
        Rescale (i a) (i b) (i c)
          (m.z (p.res f R i)) (m.x (p.res f R i)) (m.y (p.res f R i))) :=
  m.spec.plot p

theorem plot_around (p : Family m.C A) (hp : m.C.plot p) :
    Around A (fun {B} _ f =>
      Smooth E B ∨ p.res f = fun R _ => m.o R) := by
  refine ((m.plot_iff p).mp hp).trans ?_
  rintro B _ f ⟨a,b,c,h⟩
  refine Around.of_prime ?_
  intro P hP
  by_cases hu : (Smooth.denom E : B) ∉ P
  · exact ⟨_,hu,fun _ _ _ hg => Or.inl ((Smooth.iff_denom E _).mpr (by simpa using hg))⟩
  have hb : ¬Smooth E (Localization.AtPrime P) := by
    rw [Smooth.iff_denom, ← map_intCast (algebraMap B (Localization.AtPrime P)) _,
      IsLocalization.AtPrime.isUnit_to_map_iff _ P]
    exact hu
  have ha : algebraMap B (Localization.AtPrime P) a = 0 :=
    (h (.of (Localization.AtPrime P)) _).z_zero.mpr ((m.coord _).bad hb)
  obtain ⟨s,hs⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl _ _).mp ha
  refine ⟨s, s.prop, ?_⟩
  intro C _ g hg
  refine Or.inr ?_
  funext R i
  have ha' : g a = 0 := hg.mul_right_eq_zero.mp (by rw [← map_mul, hs, map_zero])
  exact (m.z_zero _).mp ((h R (i.comp g)).z_zero.mp (by simp [ha']))

theorem hom_around (p : Hom (Spec A) m.C) :
    Around A (fun {B} _ f =>
      Smooth E B ∨ p.comp (Spec.map f) = m.zero (Spec B)) :=
  (m.plot_around _ p.isPlot).mono (by
    intro B _ f
    apply Or.imp_right
    intro h
    exact Hom.ext _ _ (fun {R} i => congrFun (congrFun h R) i))

abbrev «over» (S : Space) := S.prod m.C

/-- Graph of a relative point. -/
@[implicit_reducible] def graph (f : Hom S m.C) : Hom S (m.over S) :=
  (Hom.id S).pair f

@[simp] theorem graph_apply (f : Hom S m.C) (s : S R) :
    m.graph f s = (s, f s) := rfl

@[simp] theorem fst_graph (f : Hom S m.C) :
    (Hom.fst S _).comp (m.graph f) = Hom.id S := rfl

@[simp] theorem snd_graph (f : Hom S m.C) :
    (Hom.snd S _).comp (m.graph f) = f := rfl

/-- Origin section of the relative curve. -/
@[implicit_reducible] def origin (S : Space) : Hom S (m.over S) :=
  m.graph (m.zero S)

@[simp] theorem origin_apply (s : S R) :
    m.origin S s = (s,m.o R) := rfl

@[simp] theorem fst_origin (S : Space) :
    (Hom.fst S _).comp (m.origin S) = Hom.id S := rfl

@[simp] theorem snd_origin (S : Space) :
    (Hom.snd S _).comp (m.origin S) = m.zero S := rfl

/-- Base change on relative curves. -/
@[implicit_reducible] def bc (g : Hom S T) :
    Hom (m.over S) (m.over T) :=
  g.prod (Hom.id _)

@[simp] theorem bc_apply (g : Hom S T) (p : m.over S R) :
    m.bc g p = (g p.1, p.2) := rfl

@[simp] theorem bc_id (S : Space) :
    m.bc (Hom.id S) = Hom.id _ := rfl

theorem bc_comp (f : Hom T U) (g : Hom S T) :
    m.bc (f.comp g) = (m.bc f).comp (m.bc g) := rfl

theorem cart_bc (g : Hom S T) :
    Cart (Hom.fst _ _) (m.bc g) g (Hom.fst _ _) where
  comm := rfl
  lifts u v h := by
    refine ⟨u.pair ((Hom.snd _ _).comp v), ⟨rfl, ?_⟩, ?_⟩
    · exact congrArg (fun a => a.pair ((Hom.snd _ _).comp v)) h
    · rintro w ⟨rfl,rfl⟩
      rfl

theorem bc_graph (f : Hom T m.C) (g : Hom S T) :
    (m.bc g).comp (m.graph (f.comp g)) = (m.graph f).comp g := rfl

theorem bc_origin (g : Hom S T) :
    (m.bc g).comp (m.origin S) = (m.origin T).comp g := rfl

section

variable (A : Type) [CommRing A] [Over A S]

theorem isOver_graph (f : Hom S m.C) : (m.graph f).IsOver A := fun _ => rfl

theorem isOver_origin : (m.origin S).IsOver A := fun _ => rfl

theorem isOver_bc [Over A T] {g : Hom S T} (h : g.IsOver A) : (m.bc g).IsOver A :=
  fun a => congrArg (Hom.fst S m.C).reg (h a)

end

/-- Relative-curve point over the identity of the test local ring. -/
@[implicit_reducible] def atPt (p : m.C R) : m.over (Spec R) R :=
  (.id _, p)

@[simp] theorem fst_atPt (p : m.C R) : (m.atPt p).1 = RingHom.id _ := rfl
@[simp] theorem snd_atPt (p : m.C R) : (m.atPt p).2 = p := rfl

theorem test_atPt (p : m.C R) : test (m.atPt p) = m.graph (test p) := by
  apply test_ext
  simp [atPt]

theorem bc_atPt (p : m.C R) (s : S R) :
    m.bc (test s) (m.atPt p) = (s,p) :=
  Prod.ext (test_id _) rfl

@[implicit_reducible] def totalPt (p : m.C R) : Point (m.over (Spec R)) :=
  ⟨R,m.atPt p⟩

@[simp] theorem totalPt_x (p : m.C R) : (m.totalPt p).x = m.atPt p := rfl

@[simp] theorem theta_zero (S : Space) : m.theta.pull (m.zero S) = 0 :=
  m.thetaSpec.of_nonunit _ (by intro R s; simp)

@[implicit_reducible] def thetaO (S : Space) : Line (m.over S) :=
  m.theta.pull (Hom.snd _ _)

@[simp] theorem thetaO_origin (S : Space) :
    (m.thetaO S).pull (m.origin S) = 0 := m.theta_zero S

@[simp] theorem thetaO_bc (g : Hom S T) :
    (m.thetaO T).pull (m.bc g) = m.thetaO S := rfl

theorem pull_z (g : Hom S m.C) :
    (m.theta.pull g).Section (g.val m.z) := by
  exact m.thetaSpec.section_z.pull g

@[implicit_reducible] def zO (S : Space) : Val (m.over S) :=
  (Hom.snd _ _).val m.z

@[simp] theorem zO_apply (p : m.over S R) : m.zO S p = m.z p.2 := rfl

theorem section_zO (S : Space) : (m.thetaO S).Section (m.zO S) :=
  m.pull_z (Hom.snd _ _)

@[simp] theorem zO_bc (g : Hom S T) :
    (m.bc g).val (m.zO T) = m.zO S := rfl

theorem pull_x (g : Hom S m.C) :
    ((2 : ℕ) • m.theta.pull g).Section (g.val m.x) := by
  rw [← Line.nsmul_pull]
  exact m.thetaSpec.section_x.pull g

@[implicit_reducible] def xO (S : Space) : Val (m.over S) :=
  (Hom.snd _ _).val m.x

@[simp] theorem xO_apply (p : m.over S R) : m.xO S p = m.x p.2 := rfl

theorem section_xO (S : Space) : ((2 : ℕ) • m.thetaO S).Section (m.xO S) :=
  m.pull_x (Hom.snd _ _)

@[simp] theorem xO_bc (g : Hom S T) :
    (m.bc g).val (m.xO T) = m.xO S := rfl

theorem pull_y (g : Hom S m.C) :
    ((3 : ℕ) • m.theta.pull g).Section (g.val m.y) := by
  rw [← Line.nsmul_pull]
  exact m.thetaSpec.section_y.pull g

@[implicit_reducible] def yO (S : Space) : Val (m.over S) :=
  (Hom.snd _ _).val m.y

@[simp] theorem yO_apply (p : m.over S R) : m.yO S p = m.y p.2 := rfl

theorem section_yO (S : Space) : ((3 : ℕ) • m.thetaO S).Section (m.yO S) :=
  m.pull_y (Hom.snd _ _)

@[simp] theorem yO_bc (g : Hom S T) :
    (m.bc g).val (m.yO T) = m.yO S := rfl

end Model

theorem around_bad [CoordAPI] [ThetaAPI] {E : Geo} {A : Type} [CommRing A]
    (p : Hom (Spec A) (Curve E)) :
    Around A (fun {B} _ f =>
      Smooth E B ∨ p.comp (Spec.map f) = 0) :=
  (publicModel E).hom_around p

end OAI.NumberTheory.BSD.AG.Curve
