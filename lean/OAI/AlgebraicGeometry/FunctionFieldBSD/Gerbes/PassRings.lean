module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Pass
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Rings

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence.EtSite.Pass

variable {X Y : Scheme.{0}}

structure Rings (P : Pass) (f : X ⟶ Y) : Prop where
  r0 : P.holds f.r0
  r1 : P.holds f.r1
  r2 : P.holds f.r2

lemma rings [EtIntegralBC.{1}] (P : Pass) (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f]
    (w : P.allowed f) (h : ∀ x : X.GeomPt, P.holds (x.mapO f)) :
    P.Rings f := by
  have h₁ : ∀ x : X.GeomPt, P.holds (x.mapG f) := P.gOver f (EtO.map f) w h
  have h₂ : ∀ x : X.GeomPt, P.holds (x.mapG2 f) :=
    P.gOver f (fun x => x.mapG f) w h₁
  exact ⟨
    P.joint f _ Y.prodR0 X.prodR0 (EtO.map f) (fun x => Scheme.eval_r0 x f) w h,
    P.joint f _ Y.prodR1 X.prodR1 (fun x => x.mapG f) (fun x => Scheme.eval_r1 x f) w h₁,
    P.joint f _ Y.prodR2 X.prodR2 (fun x => x.mapG2 f) (fun x => Scheme.eval_r2 x f) w h₂⟩

variable {A B : Type*} [CommRing A] [CommRing B] {n : ℕ} {g : A →+* B}

lemma lift_units : (lift n).holds g ↔
    ∀ b : Bˣ, b ^ n = 1 → ∃ a : Aˣ, a ^ n = 1 ∧ Units.map g.toMonoidHom a = b := by
  constructor
  · intro h b e
    obtain ⟨_,⟨a,rfl⟩,ea,ha⟩ := h b b.isUnit (congrArg Units.val e)
    exact ⟨a, Units.ext ea, Units.ext ha⟩
  · rintro h _ ⟨b,rfl⟩ e
    obtain ⟨a,ea,ha⟩ := h b (Units.ext e)
    exact ⟨a, a.isUnit, congrArg Units.val ea, congrArg Units.val ha⟩

lemma holds.units_surjective (h : (lift 0).holds g) :
    Function.Surjective (Units.map g.toMonoidHom) := by
  intro b
  obtain ⟨a,-,e⟩ := lift_units.mp h b (pow_zero b)
  exact ⟨a,e⟩

lemma detect_units : (detect n).holds g ↔
    ∀ a : Aˣ, a ^ n = 1 → Units.map g.toMonoidHom a = 1 → a = 1 := by
  constructor
  · exact fun h a e ha => Units.ext (h a a.isUnit (congrArg Units.val e) (congrArg Units.val ha))
  · rintro h _ ⟨a,rfl⟩ e ha
    exact congrArg Units.val (h a (Units.ext e) (Units.ext ha))

lemma holds.lift_root (h : (lift n).holds g) (r : ∀ a : Aˣ, ∃ z, z ^ n = a)
    {a : Aˣ} {b : Bˣ} (e : b ^ n = Units.map g.toMonoidHom a) :
    ∃ z : Aˣ, z ^ n = a ∧ Units.map g.toMonoidHom z = b := by
  obtain ⟨z,rfl⟩ := r a
  rw [map_pow] at e
  obtain ⟨v,hv,ev⟩ := lift_units.mp h (b / Units.map g.toMonoidHom z)
    (by rw [div_pow,e,div_self'])
  exact ⟨v*z, by rw [mul_pow,hv,one_mul], by rw [map_mul,ev,div_mul_cancel]⟩

lemma holds.units_ext (h : (detect n).holds g)
    {a b : Aˣ} (e : a ^ n = b ^ n)
    (m : Units.map g.toMonoidHom a = Units.map g.toMonoidHom b) : a = b :=
  div_eq_one.mp (detect_units.mp h (a/b) (by rw [div_pow,e,div_self'])
    (by rw [map_div,m,div_self']))

end OAI.NumberTheory.Transcendence.EtSite.Pass
