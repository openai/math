module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Excellent.Sampling
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Panel

/-! # Sampling shapes -/

@[expose] public section

noncomputable section

/-! ## Unrestricted sampling of rectangles -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped ENNReal

open Filter Topology Pad

namespace QuadShot

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]

theorem continuous_vol (A : Chart P) (w : Widths) (c d : Cost P) :
    Continuous (fun t : ℝ => A.vol w (c - t • d)) := by
  obtain ⟨n,hc,hd⟩ := ((eventually_supported c).and (eventually_supported d)).exists
  simp_rw [A.vol_display w (hc.sub (hd.smul _))]
  apply continuous_finsetProd
  intro i _
  simp only [Chart.factor,Chart.wide,map_sub,map_smul,smul_eq_mul]
  exact ((continuous_const.add (continuous_const.sub (continuous_id.mul continuous_const))).max
    continuous_const).div_const _

variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P] {A : Chart P} {w : Widths}
variable {R : Type} [CommRing R] {B : Budget R (Cost P)}
variable {E : Point} [Module E.R R] [B.toSpectrum.Resonates E] [B.FiniteLength E] {I : Band}

/-- Track arbitrary samples on rays. For the lower bound, a ray just
inside the original one is contained in all sufficiently fine gathers. -/
theorem snap (hx : Excellent A w B E) (hi : I.Pos) (a c : Cost P) :
    B.toSpectrum.Tracks E I (B.ray I (a+c)) (B.layer.sample a c) := by
  have h := (B.measured E).shadows_ray hx.radial.closed hi a c
  refine ⟨h.tidy,h.sample,h.part,?_,h.upper⟩
  rw [tendsto_order]
  refine ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le (E.loss_nonneg ..),
    fun ε hε => ?_⟩
  let d := c⁺
  have hd : 0 ≤ d := posPart_nonneg _
  let f := fun t : ℝ => A.vol w (a+c-t • d) * I.mass 0
  have hf : Continuous f := (continuous_vol ..).mul continuous_const
  obtain ⟨δ,hvol,hδ⟩ := (((hf.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually
      (Ioi_mem_nhds (show f 0 - ε < f 0 from sub_lt_self _ hε)) |>.and self_mem_nhdsWithin).exists
  change 0 < δ at hδ
  change f 0 - ε < f δ at hvol
  have he : c - δ • d ≤ d := (sub_le_self _ (smul_nonneg hδ.le hd)).trans (le_posPart c)
  have hg := B.layer.le_gather_sample hi (s := a) hd he hδ
  rw [sub_add_cancel,← add_sub_assoc] at hg
  refine hg.mono fun _ ht => (h.tidy.loss_mono le_rfl ht).trans_lt ?_
  have hw : B.ray I (a+c-δ • d) ≤ B.ray I (a+c) :=
    B.ray_mono le_rfl (sub_le_self _ (smul_nonneg hδ.le hd))
  have heq : E.dime (B.ray I (a+c)) = E.loss (B.ray I (a+c)) (B.ray I (a+c-δ • d)) +
      E.dime (B.ray I (a+c-δ • d)) :=
    h.tidy.dime_eq (B.ray_tidy E hi _) hw
  change E.loss (B.ray I (a+c)) (B.ray I (a+c-δ • d)) < ε
  rw [← add_lt_add_iff_right (E.dime (B.ray I (a+c-δ • d))), ← heq,
    hx.dime_ray hi, hx.dime_ray hi, ← sub_lt_iff_lt_add']
  simpa [f] using hvol

end QuadShot
end OAI.NumberTheory.Langlands.BlochKato.TP

/-! ## Sampling shapes -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable {D : Desk} {S : Type} [AddCommGroup S] [Lattice S] [Module ℝ S]
  [IsOrderedAddMonoid S] [PosSMulMono ℝ S]

structure Scene (F : Shape D.B S) : Prop where
  reg : F.Regular
  compact (I c s) : D.E.Compact (F.level I c s : Set D.R)

variable {F : Shape D.B S} {I : Band}

/-- sample intercept: cone aperature c, background slope a. -/
def shot (a c : D.U) (J : Band) := J.lo • (c - a)

namespace Scene

theorem layer (h : Scene F) : h.reg.layer.Measured D.E where
  stone := D.stone
  compact _ _ := h.compact ..
  finite hi _ := (D.B.wire_tidy D.E hi _).finite_of_le (h.reg.le_wire ..)

variable (h : Scene F)
include h

theorem cone_layer {s : S} (hs : 0 ≤ s) (I c) :
    F.cone I c s = h.reg.layer.ray I (c,-s) := by
  rw [Shape.cone,h.reg.to_layer]
  unfold Layer.ray
  apply le_antisymm <;>
    refine Layer.family_mono _ le_rfl fun r hr => ?_ <;>
    rw [posPart_of_nonneg (smul_nonneg (I.lo_nonneg.trans hr.1) hs),← smul_neg] <;>
    exact le_rfl

theorem panel_layer {s : S} (hs : 0 ≤ s) (I a c) :
    panel F I a c s = h.reg.layer.ribbon I (a,0) (c,-s) := by
  rw [panel,h.reg.to_layer,posPart_of_nonneg hs]
  unfold Layer.ribbon
  simp

theorem shadows (hi : I.Pos) {s : S} (hs : 0 ≤ s) (a c) :
    D.B.toSpectrum.Shadows D.E I (F.cone I c s)
      (fun J => panel F J a (shot a c J) (J.lo • s)) := by
  rw [h.cone_layer hs]
  have he : (fun J => panel F J a (shot a c J) (J.lo • s)) =
      h.reg.layer.sample (a,0) (c-a,-s) := by
    funext J
    rw [h.panel_layer (smul_nonneg J.lo_nonneg hs),← smul_neg]
    rfl
  rw [he]
  have := h.layer.shadows_ray h.reg.layer_closed hi (a,0) (c-a,-s)
  rwa [show (a,(0:S)) + (c-a,-s) = (c,-s) from Prod.ext (add_sub_cancel ..) (zero_add _)] at this

end Scene

variable (D)
abbrev Pics := Band → AddSubgroup D.R

/-- Track on all positive bands. -/
def Trail (X Y : D.Pics) : Prop := ∀ ⦃I : Band⦄, I.Pos → D.B.toSpectrum.Tracks D.E I (X I) Y

theorem trail_ray (a c : D.U) :
    D.Trail (fun I => D.B.ray I c) (fun J => D.B.ribbon J a (shot a c J)) := by
  intro I hi
  have := QuadShot.snap D.exc hi a (c-a)
  rwa [add_sub_cancel] at this

variable {D} {X X' Y Y' : D.Pics}

theorem Trail.meet (h : D.Trail X Y) (g : D.Trail X' Y') :
    D.Trail (fun I => X I ⊓ X' I) (fun I => Y I ⊓ Y' I) :=
  fun _ hi => (h hi).inf (g hi)

theorem Trail.le (h : D.Trail X Y) (g : D.Trail X' Y') (hI : I.Pos)
    (p : ∀ J : Band, J.Pos → Y J ≤ Y' J) :
    X I ≤ X' I :=
  (h hI).le (g hI) fun _ hj => p _ (hI.mono hj)

theorem trail_bot (D : Desk) : D.Trail (fun _ => ⊥) (fun _ => ⊥) :=
  fun _ _ => Spectrum.Tracks.bot _ D.stone _

open Filter in
theorem Trail.scene (g : D.Trail X Y) (h : Scene F) (hi : I.Pos)
    {a c} {s : S} (hs : 0 ≤ s)
    (p : ∀ J : Band, J.Pos → Y J ≤ panel F J a (shot a c J) (J.lo • s)) :
    X I ≤ F.cone I c s := by
  have t := g hi
  have k := h.shadows hi hs a c
  apply t.tidy.of_loss_le k.tidy
  rw [← add_zero (0:ℝ)]
  refine ge_of_tendsto (t.lower.add k.upper) (Eventually.of_forall fun r => ?_)
  have hr := Band.Tree.tidy_gather (r.every k.sample)
  exact (t.tidy.triangle (t.tidy_gather r) _).trans (add_le_add le_rfl
    (hr.loss_mono (Band.Tree.gather_mono (r.every (fun J hj => p J (hi.mono hj)))) le_rfl))

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
