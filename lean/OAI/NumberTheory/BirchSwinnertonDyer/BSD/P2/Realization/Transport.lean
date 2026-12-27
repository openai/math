module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RealizationBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.SymUp


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped ENNReal

namespace BSD.P2.Realization
open Probe SharedCat
open Probe.Stone

variable (R : Realization)

@[instance_reducible] def symmUp : R.Γ →* R.B.up.Sym :=
  (Sym.upScaleHom _ _).comp R.symm

@[instance_reducible] def ρUp : R.Γ →* R.P.up.Relabel :=
  (Relabel.upScaleHom _ _).comp R.ρ

variable (g : R.Γ)

theorem symmUp_def : R.symmUp g = (R.symm g).up := rfl
theorem ρUp_def : R.ρUp g = (R.ρ g).up := rfl
theorem symmUp_relabel : (R.symmUp g).relabel = R.ρUp g := rfl

@[simp] theorem ρUp_scale : (R.ρUp g).scale = 1 := R.ρ_scale g

theorem symmUp_maps_q : (R.symmUp g).Maps R.q.up R.q.up :=
  (R.symm_maps_q g).up

theorem symmUp_maps_rect (D) :
    (R.symmUp g).Maps (R.rect D).up (R.rect (Box.reindex (g none) D)).up :=
  (R.symm_maps_rect g D).up

variable (M : Type) [AddCommGroup M]

@[instance_reducible]
def baseAction : Relabel.Action R.ρ (R.q.W M) where
  act g := (R.symm_maps_q g).iso M
  act_one := (Sym.action R.symm R.symm_maps_q M).act_one
  act_mul := (Sym.action R.symm R.symm_maps_q M).act_mul

@[instance_reducible]
def upAction : Relabel.Action R.ρUp (R.q.up.W M) where
  act g := (R.symmUp_maps_q g).iso M
  act_one := (Sym.action R.symmUp R.symmUp_maps_q M).act_one
  act_mul := (Sym.action R.symmUp R.symmUp_maps_q M).act_mul

theorem baseAction_act : (R.baseAction M).act g = (R.symm_maps_q g).iso M := rfl
theorem upAction_act : (R.upAction M).act g = (R.symmUp_maps_q g).iso M := rfl

theorem conj_intoUp :
    ((R.upAction M).act g).conj
      (Relabel.Iso.star _ _ (fun _ => (R.baseAction M).act g))
      (R.q.intoUp M) = R.q.intoUp M :=
  Sym.Maps.conj_intoStar _ _ (fun _ => R.symm_maps_q g) M

theorem part_transfer (X : (R.q.W M).Part) :
    ((R.upAction M).act g).part (R.q.transfer X) =
      R.q.transfer (((R.baseAction M).act g).part X) :=
  (R.symm_maps_q g).part_transfer X

variable {M} {N : Type} [AddCommGroup N]

@[simp]
theorem baseAction_cls {U} (x : R.B.L U M) :
    ((R.baseAction M).act g).app (R.q.cls x) =
      R.q.cls ((R.symm g).act x) := (R.symm_maps_q g).iso_cls x

@[simp]
theorem upAction_cls {U} (x : R.B.up.L U M) :
    ((R.upAction M).act g).app (R.q.up.cls x) =
      R.q.up.cls ((R.symmUp g).act x) := (R.symmUp_maps_q g).iso_cls x

@[simp]
theorem baseAction_push (φ : M →+ N) :
    ((R.baseAction M).act g).conj ((R.baseAction N).act g)
      (R.q.push φ) = R.q.push φ :=
  (R.symm_maps_q g).conj_push φ

@[simp]
theorem upAction_push (φ : M →+ N) :
    ((R.upAction M).act g).conj ((R.upAction N).act g)
      (R.q.up.push φ) = R.q.up.push φ :=
  (R.symmUp_maps_q g).conj_push φ

/-- Fields guaranteed free of the distinguished axes `T`. -/
inductive Free (T : Set ℝ) : R.B.Privacy → Prop
  | rect (D : R.Rect) (h : ∀ i ∈ T, D i = R.ref) : Free T (R.rect D)
  | jet (D : R.Rect) (i : ℝ) (h : ∀ k ∈ T, D k = R.ref) (hi : i ∉ T)
      (p tag a x t) : Free T (R.jet D i p tag a x t)
  | inf {S S'} : Free T S → Free T S' → Free T (S ⊓ S')

/-- Extension of a subgroup on the reference rectangle to all free
fields. Only properties of this extension used downstream are
specified. -/
structure ExtensionOn (Free : R.B.Privacy → Prop)
    (H E : Subobject (R.q.up.W M)) : Prop where
  inf_base : E ⊓ ((R.rect Box.base).up.group R.q.up M) = H
  scale {S : R.B.Privacy} : Free S → ∀ {v}, S.Width R.q v →
    esize (E ⊓ S.up.group R.q.up M) = ENNReal.ofReal v * esize H
  mono {N : Type} [AddCommGroup N] (φ : M →+ N) :
    Mono (H.arrow ≫ R.q.up.push φ) → Mono (E.arrow ≫ R.q.up.push φ)
  project_inf {S S'} : Free S → Free S' →
    (E ⊔ S.up.group R.q.up M) ⊓ (E ⊔ S'.up.group R.q.up M) =
      E ⊔ (S.up.group R.q.up M ⊓ S'.up.group R.q.up M)

abbrev Extension (T : Set ℝ) := R.ExtensionOn (M := M) (R.Free T)

/-- Invariance under permutations fixing `T` pointwise. -/
def InvariantOver (T : Set ℝ) (H : Subobject (R.q.up.W M)) : Prop :=
  ∀ g : R.Γ, (∀ i ∈ T, g none i = i) → ((R.upAction M).act g).sub H = H

/-- Stability under strict masks, testing tightening along `v`. -/
def MaskStable (i : ℝ) (H : Subobject (R.q.up.W (ZMod 2))) (v : Place ℚ) : Prop :=
  let F (t : ℝ) :=
    (R.rect (Box.single i (R.ref - t • Pole.atBase v))).up
  ∀ ⦃t t' : ℝ⦄, 0 < t → t < t' → t' < R.b →
    ∀ ⦃U⦄ (x y : R.B.up.L U (ZMod 2)), (F t').read x → H.part (R.q.up.cls y) →
      (H ⊔ (F t).group R.q.up (ZMod 2)).part (R.q.up.cls (x * y))

class Transport : Prop where
  extend {T : Set ℝ} (hT : T.Countable) {M : Type} [AddCommGroup M] [Finite M]
      (H : Subobject (R.q.up.W M))
      (hle : H ≤ (R.rect Box.base).up.group R.q.up M)
      (hinv : R.InvariantOver T H) :
    ∃ E, R.Extension T H E
  visibility (i : ℝ) (H : Subobject (R.q.up.W (ZMod 2)))
      (hle : H ≤ (R.rect Box.base).up.group R.q.up (ZMod 2))
      (hinv : R.InvariantOver ∅ H)
      {v₀ v₁ v₂ : Place ℚ} (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂)
      (hs₀ : R.MaskStable i H v₀) (hs₁ : R.MaskStable i H v₁) (hs₂ : R.MaskStable i H v₂) :
    ∃ (D : R.B.up.Privacy) (r : ℝ),
      R.q.up ≤ D ∧ D ≤ (R.rect Box.base).up ∧
      D.group R.q.up (ZMod 2) = H ∧ D.Width R.q.up r ∧
      ∀ {M : Type} [AddCommGroup M] (X : (R.q.W M).Part),
        ENNReal.ofReal (1-r) * h X ⊥ ≤
          h (R.q.transfer X) (D.group R.q.up M).part

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
