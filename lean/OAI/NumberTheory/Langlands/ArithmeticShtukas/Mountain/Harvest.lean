module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Windfall
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo.Furnace
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Smoke
import OAI.NumberTheory.Langlands.Clime
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Narrow

/-!
# Harvest

Preparing charges for vertical motion. Taking aperture small after mask
lets us satisfy requests and have quick signal on a nearby charge.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Sweep Iris Clearance Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)
    {X Y : Dial}

@[expose] def Harvest (t : TariffCard) (u : Parcel (Worth.Mask S) X Y)
    (b : Bid) (x : X.C.Obj → ℝ) (y : Y.C.Obj → ℝ) : Prop :=
  ∀ (q : ℚ) (δ : ℝ), 0 < δ → ∀ k, ∃ τ w ξ,
    τ.label = q ∧
    τ.Wants S t b w ξ ∧
    τ.label + t.bar * τ.a ≤ w ∧
    (τ.a : ℝ) ≤ δ ∧ (w : ℝ) - q ≤ δ ∧ ξ ≤ δ ∧
    Windfall u x y δ k τ q w

variable {S} {t : TariffCard} {b : Bid}
    {u : Parcel (Worth.Mask S) X Y}

theorem harvest {x x' : X.C.Obj → ℂ} {y y' : Y.C.Obj → ℂ}
    (bg : b.Good) (h : Coin S u x y) (h' : Coin S u x' y')
    (f : ℂ →L[ℝ] ℝ) {m : Meter}
    (pair : ∀ τ, τ.Priced S → Wet.Pair u m (b.threshold t) 0 τ)
    (solar : Solar u S.summerGrid {τ | τ.Priced S} m) :
    Harvest S t u b (f ∘ (x-x')) (f ∘ (y-y')) := by
  intro q δ hd k
  have eros := (bg.eventually_erosion_lt S.clock.totalDim hd).filter_mono
    (show 𝓝[>] (0:ℝ) ≤ _ from nhdsWithin_le_nhds)
  obtain ⟨η,hξ,hη⟩ := (eros.and (Ioc_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨V,hv,n⟩ := Latitude.narrow_neighborhood S hη.1 1
  have tends : Tendsto (fun τ => (τ.a : ℝ)) (S.headwind q) (𝓝 0) := by
    have c : Continuous (fun a : ℚ => (a : ℝ)) := by fun_prop
    simpa [Function.comp_def] using (c.tendsto 0).comp
      ((S.tends_headwind q).mono_right nhdsWithin_le_nhds)
  have d : Tendsto (fun τ => (b.threshold t : ℝ) * τ.a) (S.headwind q) (𝓝 0) := by
    simpa using tends.const_mul (b.threshold t : ℝ)
  have g := windfall S.packedSpace h h' f pair solar q hd k
  obtain ⟨τ,g,l,s,ha,hw⟩ := (g.and ((S.headwind_label q).and ((S.headwind_sold q hv).and
    ((tends.eventually (ge_mem_nhds hd)).and (d.eventually (ge_mem_nhds hd)))))).exists
  refine ⟨τ,_,_,l,⟨s.1,le_rfl,η,hη,fun _ h _ j => n _ (s.2 h) _ (s.2 j),rfl⟩,
    ?_,ha,?_,hξ.le,g⟩
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (b.bar_lt t).le s.1.1.1.le)
  · simpa [l] using hw

open Supply PIT Emission Stereo Cache Probe

theorem Thermo.Afloat.harvest
    {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {A : Theme I} {U : UFrame I} {c : Crew K A} {m : A.Records}
    {t : Twin} {o : Thermo t}
    {g : Bids (Worth.Mask S) c U m} {r : Meter} {k : Knapsack}
    [MintLaw] [DG.RoofLaw] [PricingAPI] [BurnLaw]
    (h : o.Afloat S c U m g r) (rad : Radiant c.years U m t.fy)
    (ok : r.OK) (fit : k.Sound)
    (dim : o.d = S.clock.totalDim) (exp : r.g ≤ S.summerGrid.g)
    (bg : b.Good)
    {x y x' y'} (a : Coin S (o.pack k c U m g) x y)
    (a' : Coin S (o.pack k c U m g) x' y') (f : ℂ →L[ℝ] ℝ) :
    Harvest S o.card (o.pack k c U m g) b (f ∘ (x-x')) (f ∘ (y-y')) :=
  Mountain.harvest bg a a' f (fun _ p =>
    (h.blazing rad ok fit p).pair (b.bar_lt o.card).le)
    (h.kiln rad ok dim exp (Set.Subset.refl _) k fit)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
