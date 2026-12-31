module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShadow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Standard smooth functions at points with shadow

If `f` is a standard function, `shadowZ A B f` lifts it at all points having
shadows where `f` is smooth. The lift is holomorphic there in the zoom sense.

Here we generalize some facts about shadows to normed `RepsCart` spaces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section

noncomputable section

open Filter Topology Ultra
open scoped ContDiff

variable [Zoom]
variable {A B R S : Type} [Reps A R] [Reps B S]
variable [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup S] [NormedSpace ℝ S]
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [RepsCart A R]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [RepsCart B S]
variable {a : A} {x : R} {u : Hy R}

private theorem tendsto_coord_iff (hu : Reads a u) :
    Tendsto @u uf (𝓝 x) ↔
      Shadows (Cart.coord a) (RepsCart.coord (A:=A) x) := by
  have : FiniteDimensional ℝ R := RepsCart.finiteDimensional (A:=A)
  let L := (RepsCart.coord (A:=A) (R:=R)).toContinuousLinearEquiv
  have hl : Reads (Cart.coord a) (L u) := RepsCart.reads_iff.mp hu
  change _ ↔ Shadows _ (L x)
  rw [hl.shadows_iff]
  constructor
  · exact (L.continuous.tendsto _).comp
  · intro h
    simpa only [Function.comp_def, L.symm_apply_apply] using (L.symm.continuous.tendsto _).comp h

theorem shadows_coord_iff :
    Shadows a x ↔ Shadows (Cart.coord a) (RepsCart.coord (A:=A) x) :=
  ⟨fun h => (tendsto_coord_iff (.rep a)).mp (h (.rep a)),
    fun h _ hu => (tendsto_coord_iff hu).mpr h⟩

theorem RepsCart.shadowReps : ShadowReps A R where
  of_tendsto hu h := shadows_coord_iff.mpr ((tendsto_coord_iff hu).mp h)

theorem RepsCart.shadowPrice : ShadowPrice A R where
  price h := Cart.price_iff.mpr (shadows_coord_iff.mp h).price
  of_high h := by
    rw [shadows_coord_iff, map_zero]
    exact Shadows.pi fun i => (Cart.high_iff.mp h i).shadows

theorem Shadows.on_disc {b : A} (h : Shadows a x) (hb : b ∈ disc 0 a) : Shadows b x := by
  rw [shadows_coord_iff] at h ⊢
  change High 0 (b - a) at hb
  have e : Shadows (Cart.coord (b - a)) 0 :=
    Shadows.pi fun i => (Cart.high_iff.mp hb i).shadows
  rw [map_sub] at e
  simpa using e.add h

/-- All points with ordinary shadow belonging to `s`. -/
@[expose] def shadowsIn (A : Type) {R : Type} [Reps A R] [TopologicalSpace R]
    (s : Set R) : Set A :=
  {a | ∃ x ∈ s, Shadows a x}

theorem shadowsIn_disc {s : Set R} (h : a ∈ shadowsIn A s) :
    disc 0 a ⊆ shadowsIn A s := fun _ hb =>
  let ⟨x,hx,e⟩ := h
  ⟨x,hx,e.on_disc hb⟩

omit [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [RepsCart A R] in
theorem rateZ_standard {f : R → S} {s : Set R}
    (hf : ∀ x ∈ s, ContDiffAt ℝ ∞ f x) : RateZ f (shadowsIn A s) 0 0 := by
  intro a ha v hv n
  obtain ⟨x,hx,h⟩ := ha
  have hn : (n : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top n)
  constructor
  · exact h hv |>.eventually (((hf x hx).of_le hn.le).eventually hn.ne)
  · simp only [mul_zero, sub_zero, stepR_zero]
    apply thin.of_bound
    rw [bound_one_iff]
    have t := (((hf x hx).continuousAt_iteratedFDeriv hn.le).tendsto.comp (h hv)).norm.abs
    exact ⟨_, t.eventually (ge_mem_nhds (lt_add_one _))⟩

variable [TransferTheory]

theorem models_shadowZ_standard {f : R → S} {s : Set R}
    (hf : ∀ x ∈ s, ContDiffAt ℝ ∞ f x) :
    ModelsOn (shadowZ A B f) f (shadowsIn A s) :=
  (rateZ_standard hf).tame.models_shadowZ

theorem Shadows.reads_shadowZ {f : R → S}
    (ha : Shadows a x) (hf : ContDiffAt ℝ ∞ f x) (hu : Reads a u) :
    Reads (shadowZ A B f a) (f u) :=
  models_shadowZ_standard (s := {x}) (by rintro _ rfl; exact hf)
    (show a ∈ _ from ⟨x,rfl,ha⟩) hu

theorem Shadows.shadowZ_map {f : R → S} (ha : Shadows a x) (hf : ContDiffAt ℝ ∞ f x) :
    Shadows (shadowZ A B f a) (f x) := by
  have : ShadowReps B S := RepsCart.shadowReps
  exact (ha.reads_shadowZ hf (.rep _)).shadows
    (hf.continuousAt.tendsto.comp ha.rep_tendsto)

theorem hol_shadowZ_standard [ArcTheory] {f : R → S} {s : Set R}
    (hf : ∀ x ∈ s, ContDiffAt ℝ ∞ f x) :
    Hol (shadowZ A B f) (shadowsIn A s) := by
  have : ShadowPrice A R := RepsCart.shadowPrice
  intro g hg hs
  have hp : ∀ t ∈ delta, Price 0 (g t) := by
    intro t ht
    obtain ⟨_,_,e⟩ := hs ht
    exact e.price
  exact ((rateZ_standard hf).mono (shadowsIn_disc (hs zero_mem_delta))).hol_shadowZ hg
    (fun _ ht => hg.high_sub hp ht zero_mem_delta)

theorem Shadows.hol_shadowZ_disc {f : R → S} (ha : Shadows a x) (hf : ContDiffAt ℝ ∞ f x) :
    Hol (shadowZ A B f) (disc 0 a) :=
  ((rateZ_standard (f:=f) (s:={x}) (by rintro _ rfl; exact hf)).mono
    (shadowsIn_disc ⟨x, rfl, ha⟩)).hol_shadowZ

theorem Shadows.price_shadowZ {f : R → S} (ha : Shadows a x) (hf : ContDiffAt ℝ ∞ f x) :
    Price 0 (shadowZ A B f a) := by
  have : ShadowPrice B S := RepsCart.shadowPrice
  exact (ha.shadowZ_map hf).price

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
