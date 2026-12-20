module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Probe
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Matches
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Interpolation

/-!
# Pair probes

The pair ring for x^2=wx. Used to interpolate the d map with a
depth parameter w. In our application w is a growing sequence of
monomials in the local uniformizer.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open Depth

namespace Depth.Pair

variable {A B : Type} [CommRing A] [CommRing B]
  {w : A} {v : B} {p : ℕ}

lemma ext (h : IsLeftRegular w) {x y : Pair w}
    (h₁ : start w x = start w y) (h₂ : stop w x = stop w y) : x = y := by
  rw [start_apply,start_apply] at h₁
  rw [stop_apply,stop_apply,h₁,add_right_inj] at h₂
  ext
  · exact h₁
  · exact h h₂

lemma stop_scaleMap (g : A →+* B) (a : B) (h : g w = v*a) (z : Pair w) :
    stop v (scaleMap g a h z) = g (stop w z) := by
  simp [scaleMap_apply,h,mul_assoc]

lemma stop_map (g : A →+* B) (h : g w = v) (z : Pair w) :
    stop v (map g h z) = g (stop w z) := by simp [h]

open Crystal
lemma good (g : GoodTest p A) (w : A) : GoodTest p (Pair w) :=
  ⟨g.wc.of_projective _, OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.regular_flat g.regular _⟩

lemma reduction_map {g : A →+* B} (h : Reduction p g) (e : g w = v) :
    Reduction p (map g e) := by
  constructor
  · intro y
    obtain ⟨x,hx⟩ := h.surjective y.re
    obtain ⟨x',hx'⟩ := h.surjective y.im
    exact ⟨⟨x,x'⟩,by ext; exact hx; exact hx'⟩
  intro x
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := h.eq_zero.mp (show g x.re = 0 from congrArg QuadraticAlgebra.re hx)
    obtain ⟨b,hb⟩ := h.eq_zero.mp (show g x.im = 0 from congrArg QuadraticAlgebra.im hx)
    exact ⟨⟨a,b⟩,by ext <;> simp [ha,hb]⟩
  · rintro ⟨x,rfl⟩
    rw [map_mul,map_natCast,← map_natCast (algebraMap B (Pair v)), h.kill,map_zero,zero_mul]

def deriv (d : Derivation ℤ A A) (c : A) (e : d w = w*c) :
    Derivation ℤ (Pair w) (Pair w) :=
  Derivation.mk' (AddMonoidHom.mk' (fun x : Pair w =>
    (⟨d x.re,c*x.im + d x.im⟩ : Pair w))
    (by intros; ext <;> simp; ring)).toIntLinearMap (by
      intro x y
      ext <;> simp [e]; ring)

lemma stop_deriv (d : Derivation ℤ A A) (c : A) (e : d w = w*c) (x : Pair w) :
    stop w (deriv d c e x) = d (stop w x) := by
  change d x.re + w*(c*x.im + d x.im) = d (x.re + w*x.im)
  simp [e]; ring

end Depth.Pair

namespace Crystal

variable {p : ℕ} {R k : Type} [CommRing R] [CommRing k] {π : R →+* k}

/-- A parameter w whose pair ring inherits the operators. -/
structure Tube (X : Probe p π) where
  w : X.T
  v : X.S
  red : X.ρ w = v
  reg : IsLeftRegular w
  rreg : IsLeftRegular v
  sig : X.σ w = w^p
  weight : X.T
  der : X.δ w = w*weight

namespace Tube

variable [Fact p.Prime] {X Y : Probe p π} (Z : Tube X) (V : Tube Y)

lemma sig' : X.σ Z.w = Z.w * Z.w^(p-1) := by
  rw [Z.sig, ← pow_succ', Nat.sub_add_cancel (Fact.out (p := p.Prime)).pos]

abbrev σ : Pair Z.w →+* Pair Z.w :=
  Pair.scaleMap _ _ Z.sig'

abbrev δ : Derivation ℤ (Pair Z.w) (Pair Z.w) :=
  Pair.deriv _ _ Z.der

abbrev ρ : Pair Z.w →+* Pair Z.v := Pair.map _ Z.red

lemma frob : FrobLift p Z.σ := by
  intro x
  rw [← (Pair.reduction_map X.reduction Z.red).eq_iff]
  apply Pair.ext Z.rreg
  · change X.ρ (X.σ (Pair.start _ x)) = X.ρ (Pair.start _ (x^p))
    rw [X.frob.π _ X.kill, map_pow,map_pow]
  · rw [Pair.stop_map, Pair.stop_map, σ, Pair.stop_scaleMap, X.frob.π _ X.kill,map_pow,map_pow]

lemma rel (x : Pair Z.w) : Z.δ (Z.σ x) = p*Z.σ (Z.δ x) := by
  apply Pair.ext Z.reg
  · rw [map_mul,map_natCast]
    exact X.rel x.re
  · unfold σ δ
    rw [map_mul,map_natCast, Pair.stop_deriv, Pair.stop_scaleMap, Pair.stop_scaleMap,
      Pair.stop_deriv, X.rel]

abbrev probe : Probe p π where
  T := Pair Z.w
  S := Pair Z.v
  s := (algebraMap _ _).comp X.s
  r := (algebraMap _ _).comp X.r
  ρ := Z.ρ
  σ := Z.σ
  δ := Z.δ
  good := Pair.good X.good _
  reduction := Pair.reduction_map X.reduction Z.red
  comm := by
    apply RingHom.ext
    intro x
    ext
    · exact DFunLike.congr_fun X.comm x
    · exact map_zero X.ρ
  frob := Z.frob
  rel := Z.rel

abbrev start : Z.probe.Map X where
  φ := Pair.start _
  ψ := Pair.start _
  s := rfl
  r := rfl
  ρ := rfl
  σ := rfl
  δ _ := rfl

abbrev stop : Z.probe.Map X where
  φ := Pair.stop _
  ψ := Pair.stop _
  s := by ext; simp [probe]
  r := by ext; simp [probe]
  ρ := RingHom.ext (Pair.stop_map _ Z.red)
  σ := RingHom.ext (Pair.stop_scaleMap _ _ Z.sig')
  δ := Pair.stop_deriv _ _ Z.der

abbrev base : X.Map Z.probe where
  φ := algebraMap _ _
  ψ := algebraMap _ _
  s := rfl
  r := rfl
  ρ := by ext <;> simp [probe,ρ]
  σ := by ext <;> simp [probe, σ, Pair.scaleMap_apply]
  δ x := by
    ext
    · rfl
    · change (0 : X.T) = Z.weight * 0 + X.δ 0
      simp


abbrev scale (g : X.Map Y) (a : Y.T) (e : g.φ Z.w = V.w*a) : Z.probe.Map V.probe where
  φ := Pair.scaleMap _ _ e
  ψ := Pair.scaleMap g.ψ (Y.ρ a) (by
    rw [← Z.red, ← RingHom.comp_apply, g.ρ, RingHom.comp_apply,e,map_mul,V.red])
  s := by
    ext x
    · exact DFunLike.congr_fun g.s _
    · simp [probe, Pair.scaleMap_apply]
  r := by
    ext x
    · exact DFunLike.congr_fun g.r _
    · simp [probe, Pair.scaleMap_apply]
  ρ := RingHom.ext fun x => Pair.ext V.rreg
    (DFunLike.congr_fun g.ρ x.re) (by
      simp only [probe,ρ,RingHom.comp_apply,Pair.stop_scaleMap,Pair.stop_map]
      exact DFunLike.congr_fun g.ρ _)
  σ := RingHom.ext fun x => Pair.ext V.reg
    (DFunLike.congr_fun g.σ x.re) (by
      simp only [probe,σ,RingHom.comp_apply,Pair.stop_scaleMap]
      exact DFunLike.congr_fun g.σ _)
  δ x := Pair.ext V.reg (g.δ x.re) (by
    calc
      _ = g.φ (Pair.stop Z.w (Z.δ x)) := Pair.stop_scaleMap _ _ e _
      _ = g.φ (X.δ (Pair.stop Z.w x)) := congrArg g.φ (Pair.stop_deriv _ _ Z.der x)
      _ = Y.δ (g.φ (Pair.stop Z.w x)) := g.δ _
      _ = _ := ((Pair.stop_deriv _ _ V.der _).trans
        (congrArg Y.δ (Pair.stop_scaleMap _ _ e _))).symm)

/-- The maps on the tube are characterized by endpoint compatibility. -/
lemma scale_exists (g : X.Map Y) (h : V.w ∣ g.φ Z.w) :
    ∃ d : Z.probe.Map V.probe,
      V.start.comp d = g.comp Z.start ∧ V.stop.comp d = g.comp Z.stop := by
  obtain ⟨a,e⟩ := h
  exact ⟨scale _ _ g _ e, Probe.Map.ext rfl, Probe.Map.ext (RingHom.ext (Pair.stop_scaleMap _ _ e))⟩

end Tube
end Crystal
end OAI.AlgebraicGeometry.FunctionFieldBSD
