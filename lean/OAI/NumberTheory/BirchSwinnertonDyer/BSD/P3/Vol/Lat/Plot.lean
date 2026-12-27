module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.LogDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Rings
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite

/-!
# Two-parameter plots on the arithmetic rings

A budget consists of a size parameter v and a scale T. In addition to
ordinary tameness at the total budget u (size times scale), we ask for
the efficient archimedean bound: a scaled weight bound of zero. For
a basic (scale 1) budget this is redundant, so we recover the
original tameness.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

attribute [-simp] End.one_def End.mul_def

namespace Lat

variable {P : Probe.{u}} [P.Saturated]
variable {I J : Type} {b b' : Budget I} {X Y Z : I → Lat P}
variable {f g : ∀ i, X i ⟶ Y i}

/-- Scaled tameness: tame denominators at total budget, scaled
weight zero at infinity. -/
structure ScaledTame (b : Budget I) (f : ∀ i, X i ⟶ Y i) : Prop where
  weight : ScaledWeight b.v b.T (fun _ ↦ 0) (fun i ↦ (f i).arch)
  denom : DenomTame b.u f

namespace ScaledTame

theorem tame (hf : ScaledTame b f) : Tame b.u f := by
  refine ⟨hf.weight.rescale b.v_lin.poly ?_ ?_, hf.denom⟩
  · refine (Poly.const _ 1).of_le' fun i ↦ ?_
    rw [abs_of_pos (by positivity), scale_zero]
    exact div_le_self zero_le_one (one_le_scale _)
  · simpa using b.scale_lin.poly

@[simp] theorem basic_iff {u : I → ℝ} :
    ScaledTame (Budget.basic u) f ↔ Tame u f := by
  constructor
  · intro hf
    apply hf.tame.mono
    exact ((Poly.const u 1).add (Poly.refl u).abs).congr fun i ↦ (Budget.basic_u _ i).symm
  · intro hf
    exact ⟨hf.weight, hf.denom.mono (Budget.basic u).v_lin.poly⟩

theorem reindex (hf : ScaledTame b f) (r : J → I) :
    ScaledTame (b.comp r) (fun j ↦ f (r j)) :=
  ⟨hf.weight.reindex r, hf.denom.reindex r⟩

theorem of_surjective {r : J → I} (hr : Function.Surjective r)
    (hf : ScaledTame (b.comp r) (fun j ↦ f (r j))) : ScaledTame b f :=
  ⟨.of_surjective hr hf.weight, .of_surjective hr hf.denom⟩

theorem mono (hf : ScaledTame b f) (h : b.Le b') : ScaledTame b' f :=
  ⟨hf.weight.rescale h.rel h.scaleRatio' h.scaleRatio, hf.denom.mono h.size⟩

theorem congr (hf : ScaledTame b f) (h : ∀ i, f i = g i) : ScaledTame b g := funext h ▸ hf

theorem of_seq
    (hf : ∀ r : ℕ → I, ScaledTame (b.comp r) (fun n ↦ f (r n))) : ScaledTame b f :=
  ⟨.of_seq (fun r ↦ (hf r).weight), .of_seq (fun r ↦ (hf r).denom)⟩

theorem cases (p : I → Prop)
    (h₁ : ScaledTame (b.comp (fun i : Subtype p ↦ i)) (fun i ↦ f i))
    (h₂ : ScaledTame (b.comp (fun i : {i // ¬p i} ↦ i)) (fun i ↦ f i)) :
    ScaledTame b f :=
  ⟨.cases p h₁.weight h₂.weight, .cases p h₁.denom h₂.denom⟩

theorem ite (p : I → Prop) [DecidablePred p] (hf : ScaledTame b f) (hg : ScaledTame b g) :
    ScaledTame b (fun i ↦ if p i then f i else g i) :=
  cases p
    ((hf.reindex Subtype.val).congr fun i ↦ (_root_.ite_eq_left i.property).symm)
    ((hg.reindex Subtype.val).congr fun i ↦ (_root_.ite_eq_right i.property).symm)

theorem of_integral (hw : ScaledWeight b.v b.T (fun _ ↦ 0) (fun i ↦ (f i).arch))
    (hf : ∀ i, (f i).Integral) : ScaledTame b f :=
  ⟨hw, .of_integral hf⟩

theorem zero : ScaledTame b (fun i ↦ (0 : X i ⟶ Y i)) := ⟨.zero, .zero⟩
theorem id : ScaledTame b (fun i ↦ 𝟙 (X i)) := ⟨.id, .id⟩

theorem bit {f : ∀ i, X i ⟶ X i} (hf : ∀ i, f i = 0 ∨ f i = 𝟙 _) : ScaledTame b f :=
  cases (fun i ↦ f i = 0) (zero.congr fun i ↦ i.property.symm)
    (id.congr fun i ↦ ((hf i).resolve_left i.property).symm)

theorem neg (hf : ScaledTame b f) : ScaledTame b (fun i ↦ -f i) :=
  ⟨hf.weight.neg, hf.denom.neg⟩

theorem add (hf : ScaledTame b f) (hg : ScaledTame b g) :
    ScaledTame b (fun i ↦ f i + g i) :=
  ⟨hf.weight.add hg.weight, hf.denom.add hg.denom⟩

theorem sub (hf : ScaledTame b f) (hg : ScaledTame b g) :
    ScaledTame b (fun i ↦ f i - g i) :=
  ⟨hf.weight.sub hg.weight, hf.denom.sub hg.denom⟩

theorem comp {g : ∀ i, Y i ⟶ Z i} (hf : ScaledTame b f) (hg : ScaledTame b g) :
    ScaledTame b (fun i ↦ f i ≫ g i) :=
  ⟨by simpa using hf.weight.comp hg.weight, hf.denom.comp hg.denom⟩

theorem smul (hf : ScaledTame b f) (q : ℚ) : ScaledTame b (fun i ↦ q • f i) := by
  refine ⟨?_, (hf.tame.smul q).denom⟩
  simpa [Rat.cast_smul_eq_qsmul] using hf.weight.smul_moderate
    (a := fun _ ↦ (q : ℝ)) (.const _ _)

theorem of_le {X' Y' : I → Lat P} {g : ∀ i, X' i ⟶ Y' i} (hf : ScaledTame b f)
    (hc : ∀ i t, ocost (g i).arch t ≤ ocost (f i).arch t)
    (hd : ∀ (m : ℕ), 0 < m → ∀ i, (m • g i).denom ≤ (m • f i).denom) : ScaledTame b g :=
  ⟨hf.weight.of_ocost_le hc, hf.denom.of_denom_le hd⟩

theorem sum {κ : I → Type} [∀ i, Fintype (κ i)] {f : ∀ i, κ i → (X i ⟶ Y i)}
    (hc : ScaledModerate b.v b.T (fun i ↦ Fintype.card (κ i)))
    (hf : ScaledTame (b.comp (fun k : Σ i, κ i ↦ k.1)) (fun k ↦ f k.1 k.2)) :
    ScaledTame b (fun i ↦ ∑ j, f i j) := by
  refine ⟨?_, .sum f (b.moderate hc) hf.denom⟩
  simp only [sum_arch]
  apply ScaledWeight.sum_scaled hc
  exact hf.weight

theorem chain {n : I → ℕ} {X : ∀ i, Fin (n i + 1) → Lat P}
    {f : ∀ i (j : Fin (n i)), X i (src j) ⟶ X i (tgt j)}
    (hn : Poly b.v (fun i ↦ n i))
    (hf : ScaledTame (b.comp (fun k : Σ i, Fin (n i) ↦ k.1)) (fun k ↦ f k.1 k.2)) :
    ScaledTame b (fun i ↦ BSD.chain (f i)) :=
  ⟨chain_weight_zero hn hf.weight, .chain (hn.mono b.v_lin.poly) hf.denom⟩

end ScaledTame

/-! ### Plots -/

section

variable {R : Type*} [Ring R] {W : Lat P}

/-- Efficient plot pulled back along a lattice action. -/
def plotOf (ρ : R →+* End W) : Plot R where
  Tame b x := ScaledTame b (fun i ↦ (ρ (x i)).coeHom)
  bit hx := ScaledTame.bit fun i ↦ (hx i).imp (by simp +contextual) (by simp +contextual)
  sub hx hy := by simpa using hx.sub hy
  mul hx hy := by simpa using hy.comp hx
  reindex r le hx := (hx.reindex r).mono le
  sum x hc hx := by
    simp only [map_sum, End.coeHom_sum]
    apply ScaledTame.sum hc
    exact hx
  prod {I} {b} {n} x hn hx := by
    simp only [End.coeHom_map_prod_ofFn]
    apply ScaledTame.chain (X := fun _ _ ↦ W) hn
    exact hx.reindex (fun k : Σ i, Fin (n i) ↦ ⟨k.1, k.2.rev⟩)

theorem plotOf_tame_iff {ρ : R →+* End W} {x : I → R} :
    (plotOf ρ).Tame b x ↔ ScaledTame b (fun i ↦ (ρ (x i)).coeHom) := Iff.rfl

theorem plotOf_tame_basic_iff {ρ : R →+* End W} {x : I → R} {u : I → ℝ} :
    (plotOf ρ).Tame (Budget.basic u) x ↔ Tame u (fun i ↦ (ρ (x i)).coeHom) :=
  ScaledTame.basic_iff

end

variable (W : Lat P) {u : I → ℝ}

/-- Efficient plot on the tame rational endomorphism ring. -/
def plot : Plot W.Λ := plotOf W.act

/-- Efficient plot on the tame integral endomorphism ring. -/
def plotA : Plot W.A := plotOf W.actA

theorem plot_tame_iff {x : I → W.Λ} :
    W.plot.Tame b x ↔ ScaledTame b (fun i ↦ (W.act (x i)).coeHom) := Iff.rfl

theorem plot_tame_basic_iff {x : I → W.Λ} :
    W.plot.Tame (Budget.basic u) x ↔ Tame u (fun i ↦ (W.act (x i)).coeHom) :=
  ScaledTame.basic_iff

theorem plotA_tame_iff {x : I → W.A} :
    W.plotA.Tame b x ↔ ScaledTame b (fun i ↦ (W.actA (x i)).coeHom) := Iff.rfl

theorem plotA_tame_basic_iff {x : I → W.A} :
    W.plotA.Tame (Budget.basic u) x ↔ Tame u (fun i ↦ (W.actA (x i)).coeHom) :=
  ScaledTame.basic_iff

theorem plot_tame_toΛ_iff {x : I → W.A} :
    W.plot.Tame b (fun i ↦ W.toΛ (x i)) ↔ W.plotA.Tame b x := Iff.rfl

theorem plotA_tame_iff_weight {x : I → W.A} :
    W.plotA.Tame b x ↔ ScaledWeight b.v b.T (fun _ ↦ 0) (fun i ↦ (W.actArchA (x i)).coeHom) := by
  rw [plotA_tame_iff]
  exact ⟨ScaledTame.weight, fun h ↦ .of_integral h fun i ↦ W.integral_actA _⟩

theorem plot_tame_const (u : I → ℝ) (a : W.Λ) : W.plot.Tame (Budget.basic u) (fun _ ↦ a) :=
  (W.plot_tame_basic_iff).2 ((W.isTame_act a).const u)

theorem plotA_tame_const (u : I → ℝ) (a : W.A) : W.plotA.Tame (Budget.basic u) (fun _ ↦ a) :=
  (W.plotA_tame_basic_iff).2 ((W.isTame_actA a).const u)

theorem plot_tame_smul {x : I → W.Λ} (hx : W.plot.Tame b x) (q : ℚ) :
    W.plot.Tame b (fun i ↦ q • x i) := by
  rw [plot_tame_iff] at hx ⊢
  simpa [act_smul] using hx.smul q

theorem plot_tame_algebraMap (b : Budget I) (q : ℚ) :
    W.plot.Tame b (fun _ ↦ algebraMap ℚ _ q) := by
  rw [plot_tame_iff]
  simp only [act_algebraMap, End.coeHom_algebraMap]
  exact ScaledTame.id.smul q

end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
