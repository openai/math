module

public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Roots
public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.CycleClass
import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Laws
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Rescale

/-!
# Dictionary obligations for art:common

Guards for totalized definitions in statements, and roots normalization law.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false


variable {F : Type} [Field F] [NumberField F]

namespace Setting

variable [Cohomology] [FiniteDimensionality] {ℓ : ℕ} [Fact ℓ.Prime]

structure Guards (s : Setting F ℓ) : Prop where
  front (x : Piece F) : ∃ p : Front x.geo x.d, Function.Surjective (p.lift s.T)
  pt : (s.T.H (basePt (AlgClosure F))).Connected
  pb_sp (x y : Piece F) (V : QC (Box x.geo y.geo).left) (r : ℕ) :
    V.HasRank r → SP (PB _ V)
  aliases (x : Piece F) : SPD x.geo x.d
  integral (x : Piece F) :
    s.T.Integrates (s.T.integral x.geo x.d)
  unique (x : Piece F) {b} :
    s.T.Integrates b → b = s.T.integral x.geo x.d
  dots (x : Piece F) (p : Front x.geo x.d) : Finite p.Dots
  kun (x y : Piece F) : s.T.Pairing x.geo y.geo
  pb (x y : Piece F) (V : QC (Box x.geo y.geo).left) (r : ℕ) :
    0 < r → V.HasRank r → s.T.HasPower _ V r
  large (x : Piece F) : x.d < x.j → Subsingleton (x.rep ℓ)

end Setting

attribute [local instance] etaleCohomology

variable [Concrete] [FiniteDimensionality]

structure Dictionary (ζ : Normalization F) : Prop where
  guards (ℓ : ℕ) [Fact ℓ.Prime] : (ζ.setup ℓ).Guards
  cycles : ζ.setup.CycleLaw
  change (η : Normalization F) (ℓ : ℕ) [Fact ℓ.Prime] (a : ℤ_[ℓ]) :
    (ζ ℓ).Ratio (η ℓ) a →
    ∀ (x y : Piece F) (w : Wire x y) (z),
      η.rule.act ℓ w ((a : ℚ_[ℓ])⁻¹ ^ x.j • z) =
        (a : ℚ_[ℓ])⁻¹ ^ y.j • ζ.rule.act ℓ w z


variable [ProjectiveFacts F] [ProjectiveFacts (AlgClosure F)] [FrontAPI]

omit [Concrete] in
lemma Setting.guards {ℓ : ℕ} [Fact ℓ.Prime] (s : Setting F ℓ) (t : s.T.Numerical) :
    s.Guards where
  front x :=
    let ⟨p⟩ := FrontAPI.closed _ _ _ x.geo_spd
    ⟨p,t.surj x.geo_spd p⟩
  pt := t.point.1
  pb_sp x y _ _ := (x.geo_spd.box y.geo_spd).toSP.pb
  aliases x := x.geo_spd
  integral x := t.integrates x.geo_spd
  unique x _ h :=
    let ⟨p⟩ := FrontAPI.closed _ _ _ x.geo_spd
    h.eq_integral t.point.1 p (t.surj x.geo_spd p)
  dots _ := Front.finite_dots
  kun x y := t.pairing x.geo_spd y.geo_spd
  pb x y _ _ hr h := t.bundles.hasPower (x.geo_spd.box y.geo_spd).toSP h hr
  large x h :=
    haveI := t.zero x.geo_spd x.i (by have := x.eq; omega)
    (s.here x).injective.subsingleton

public lemma Dictionary.of_num [CycleAPI] [RAdic.WheelLaws]
    (t : ∀ (ζ : Normalization F) ℓ [Fact (Nat.Prime ℓ)], (ζ.setup ℓ).T.Numerical)
    (ζ : Normalization F) : Dictionary ζ where
  guards ℓ _ := (ζ.setup ℓ).guards (t ζ ℓ)
  cycles := ζ.setup.cycleLaw CycleAPI.resolution
    (fun ℓ _ => CycleAPI.ch (ζ.setup ℓ).T (RAdic.WheelLaws.laws _) (t ζ ℓ))
  change η ℓ _ a h x y w z := by
    let r : Rescale (RingHom.id _) (ζ.setup ℓ).T (η.setup ℓ).T :=
      { c := a
        ne := (h.unit.map (algebraMap _ _)).ne_zero
        f := fun _ => .of (GAlg.id _)
        square := fun _ _ _ _ _ => rfl
        pic := fun {X} _ => (h.change.pull X.hom).c }

    apply ((η.setup ℓ).here y).injective
    change (η.setup ℓ).here y ((η.setup ℓ).act w _) = _
    rw [Setting.here_act,map_smul,map_smul ((η.setup ℓ).here y)]
    change _ = (_ : ℚ_[ℓ]) • (ζ.setup ℓ).here y ((ζ.setup ℓ).act w z)
    rw [Setting.here_act]
    exact w.rescale (FrontAPI.closed _) (t ζ ℓ) (t η ℓ) r ((ζ.setup ℓ).here x z)

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry
