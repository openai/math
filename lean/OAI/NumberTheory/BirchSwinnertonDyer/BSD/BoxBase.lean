module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Controlled
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Grading.StretchedSum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Bpi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Limits
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.Sigma
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.ProductRank


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open Filter Topology

namespace Lat

variable {P : Probe.{u}}

variable {I : Type*} {u v : I → ℝ} {J : I → Type} {G : Grading u J}

/-- A family of boxable sequences. -/
structure GoodBox (G : Grading u J) (X : ∀ i, J i → Lat P) : Prop where
  controlled : Controlled G.cost (fun p ↦ X p.1 p.2)
  decay : G.Decays (fun p ↦ ENNReal.ofReal (X p.1 p.2).dim)

/-- A single boxable sequence. -/
def HasBox {A : Type} (X : A → Lat P) : Prop :=
  ∃ G : Grading (fun _ : Unit ↦ 0) (fun _ ↦ A), GoodBox G (fun _ ↦ X)

namespace GoodBox

variable {X : ∀ i, J i → Lat P}

theorem reindex (hx : GoodBox G X) {K : Type*} (r : K → I) :
    GoodBox (G.reindex r) (fun k ↦ X (r k)) :=
  let s : (Σ k, J (r k)) → Sigma J := fun p ↦ ⟨r p.1,p.2⟩
  ⟨hx.controlled.reindex s, hx.decay.reindex s⟩

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Grading.cost_nonneg (G : Grading u J) (p) :
    0 ≤ G.cost p := add_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Grading.cost_base (G : Grading u J) :
    Poly G.cost (fun p ↦ u p.1) :=
  (Poly.refl _).of_le' fun _ ↦ le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Grading.cost_deg (G : Grading u J) :
    Poly G.cost (fun p ↦ G.deg p.1 p.2) :=
  (Poly.refl _).of_le' fun _ ↦ by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact le_add_of_nonneg_left (abs_nonneg _)

theorem mono (hx : GoodBox G X) (hu : Poly v u) :
    GoodBox (G.mono hu) X :=
  let H := G.mono hu
  ⟨hx.controlled.mono ((H.cost_base.trans (hu.comp Sigma.fst)).abs.add H.cost_deg),
    hx.decay.mono (hu.comp Sigma.fst)⟩

theorem single (hx : GoodBox G X) (i : I) : HasBox (X i) :=
  ⟨_, (hx.reindex (fun _ : Unit ↦ i)).mono (Poly.const (fun _ ↦ 0) _)⟩

theorem inject (hx : GoodBox G X) {K : I → Type} (f : ∀ i, K i → J i)
    (hf : ∀ i, Function.Injective (f i)) :
    GoodBox (G.inject f hf) (fun i k ↦ X i (f i k)) :=
  let s : Sigma K → Sigma J := fun p ↦ ⟨p.1,f p.1 p.2⟩
  ⟨hx.controlled.reindex s, hx.decay.reindex s⟩

theorem subtype (hx : GoodBox G X) (p : ∀ i, J i → Prop) :
    GoodBox (G.subtype p) (fun i j ↦ X i j) :=
  hx.inject _ _

end GoodBox

section

variable {A : Type} {X : A → Lat P}

theorem HasBox.countable (hx : HasBox X) : Countable A :=
  hx.choose.countable ()

theorem HasBox.sum_ndim (hx : HasBox X) :
    ∑' j, ENNReal.ofReal (X j).dim ≠ ∞ :=
  hx.choose_spec.decay.tsum_ne_top () fun _ ↦ ENNReal.ofReal_ne_top

theorem HasBox.sum_dim (hx : HasBox X) :
    Summable (fun j ↦ (X j).dim) :=
  (ENNReal.summable_toReal hx.sum_ndim).congr
    (fun _ ↦ ENNReal.toReal_ofReal (dim_nonneg _))

theorem HasBox.isControlled (hx : HasBox X) (j : A) : (X j).IsControlled :=
  hx.choose_spec.controlled.single ⟨(),j⟩

theorem HasBox.inject (hx : HasBox X) {B : Type} (f : B → A) (hf : Function.Injective f) :
    HasBox (fun b ↦ X (f b)) :=
  ⟨_, hx.choose_spec.inject (fun _ ↦ f) (fun _ ↦ hf)⟩

namespace BoxData

variable (X)

abbrev archs : A → Ban ℝ P := fun j ↦ (X j).arch

abbrev discs : A → P.RAb := fun j ↦ (X j).disc

abbrev arch : Ban ℝ P := Ban.bpi (archs X)

abbrev disc : P.RAb := ∐ discs X

abbrev π (j : A) : (arch X).obj ⟶ (X j).arch.obj := (Ban.bπ (archs X) j).hom

def incl : disc X ⟶ (arch X).obj :=
  Sigma.desc fun j ↦ (X j).incl ≫ (Ban.bι (archs X) j).hom

theorem finite [P.Saturated] (hx : HasBox X) : (arch X).Finite := by
  have := hx.countable
  exact Ban.finite_bpi_iff.mpr ⟨fun j ↦ (X j).finite, hx.sum_dim⟩

@[reassoc] theorem ι_incl (j : A) :
    Sigma.ι (discs X) j ≫ incl X = (X j).incl ≫ (Ban.bι (archs X) j).hom :=
  _root_.CategoryTheory.Limits.Sigma.ι_comp_desc _ j

@[reassoc] theorem incl_π [DecidableEq A] (j : A) :
    incl X ≫ π X j = Sigma.π (discs X) j ≫ (X j).incl := by
  apply Sigma.hom_ext
  intro i
  rw [ι_incl_assoc, π, ← Ban.comp_hom]
  by_cases h : i = j
  · subst i
    rw [Ban.bι_bπ_self,Ban.id_hom, Category.comp_id,Sigma.ι_π_eq_id_assoc]
  · rw [Ban.bι_bπ_ne _ h,Ban.zero_hom,comp_zero,Sigma.ι_π_of_ne_assoc _ h,zero_comp]

instance : Mono (incl X) := by
  classical
  exact sigma_desc_mono (discs X) _ (π X) (fun j ↦ (X j).incl) (incl_π X)

/-- Coordinatewise lattice condition. -/
def H : (arch X).obj.Part := ⨅ j, (X j).L.preimage (π X j)

theorem H_iff {U : P.C} (x : (arch X).obj U) :
    H X x ↔ ∀ j, (X j).L (x.val j) := by
  rw [H, Part.iInf_apply]
  rfl

theorem le_H : Part.image ⊤ (incl X) ≤ H X := by
  classical
  rw [Part.image_le_iff_le_preimage]
  intro U y _
  apply (H_iff X _).mpr
  intro j
  change (X j).L (π X j (incl X y))
  rw [← comp_apply, incl_π, comp_apply]
  exact incl_mem _

theorem H_le_preimage (j : A) :
    H X ≤ (X j).L.preimage (π X j) :=
  iInf_le _ j

theorem ext {U : P.C} {x y : (arch X).obj U} (e : ∀ j, π X j x = π X j y) :
    x = y :=
  Subtype.ext (funext e)

theorem H_ball_le (r : ℝ) (j : A) :
    H X ⊓ (arch X).ball r ≤
      ((X j).L ⊓ (X j).arch.ball r).preimage (π X j) :=
  fun _ _ hx ↦ ⟨H_le_preimage X j hx.1, hx.2 j⟩

variable [P.Saturated] [Countable A]

theorem image_eq_H (hs : ∀ r, ∑' j, (X j).dcost r ≠ ∞) :
    Part.image ⊤ (incl X) = H X := by
  classical
  have hb (r : ℝ) : H X ⊓ (arch X).ball r ≤ Part.image ⊤ (incl X) :=
    le_sigma_image (discs X) (incl X) (π X) (ext X) (fun j ↦ (X j).incl)
      (incl_π X) _ (fun j ↦ (X j).L ⊓ (X j).arch.ball r)
      (fun _ ↦ inf_le_left) (H_ball_le X r) (hs r)
  refine le_antisymm (le_H X) fun U x hx ↦ Part.of_loc _ (((arch X).gauge.loc x).mono ?_)
  rintro V g ⟨r, _, h⟩
  exact hb r ⟨(H X).res g hx,h⟩

theorem dcost_H (r : ℝ) : (arch X).dcost (H X) r = ∑' j, (X j).dcost r := by
  let A' := H X ⊓ (arch X).ball r
  let B (j : A) := (X j).L ⊓ (X j).arch.ball r
  let f : (arch X).obj ⟶ RAb.pi (fun j ↦ (X j).arch.obj) :=
    Bounded.incl (Ban.bballs (archs X))
  have im : A'.image f = Part.pi B := by
    apply le_antisymm
    · rw [Part.image_le_iff_le_preimage]
      intro U x hx
      exact (Part.pi_apply ..).mpr fun j ↦ H_ball_le X r j hx
    · intro U y hy
      rw [Part.pi_apply] at hy
      let x : (arch X).obj U := ⟨y,Bounded.mem_part _ (fun j ↦ (hy j).2)⟩
      have hx : A' x := ⟨(H_iff ..).mpr fun j ↦ (hy j).1, fun j ↦ (hy j).2⟩
      exact Part.mem_image f hx
  have inj : Part.preimage ⊥ f = ⊥ := by
    apply le_bot_iff.mp
    intro U x hx
    exact Subtype.ext hx
  change h A' ⊥ = ∑' j, h (B j) ⊥
  rw [← h_pi, Part.pi_bot, ← im, h_image, inj]

theorem H_approx (r : ℝ) :
    (⨅ j, ((X j).L + (X j).arch.ball r).preimage (π X j)) ≤ H X + (arch X).ball r := by
  intro U x hx
  rw [Part.iInf_apply] at hx
  refine (Part.add_apply ..).mpr ((Loc.all (fun j ↦ (Part.add_apply ..).mp (hx j))).mono ?_)
  intro V g hg
  choose y z hy hz he using hg
  let c : (arch X).obj V := ⟨z, Bounded.mem_part _ hz⟩
  refine ⟨_ - c, c, (H_iff ..).mpr (fun j ↦ ?_), hz, sub_add_cancel ..⟩
  change (X j).L ((X j).arch.obj.res g (π X j x) - z j)
  rw [← he, add_sub_cancel_right]
  exact hy j

theorem ccost_H (r : ℝ) : (arch X).ccost (H X) r ≤ ∑' j, (X j).ccost r :=
  (h_anti_right _ (H_approx X r)).trans ((h_iInf_le ..).trans (ENNReal.tsum_le_tsum fun j ↦
    h_preimage_le ⊤ ((X j).L + (X j).arch.ball r) (π X j)))

end BoxData
end
end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
