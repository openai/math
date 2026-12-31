module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Z.Roadmap
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.RibbonConstruction

/-!
# Gathering spectrum

Single-leg spectral march, spectrum on the release slices,
and through two legs to checkpoint.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LayerGeneration.Z

open Set Filter VortexLayer Phys
open scoped ContDiff Topology FastVector

open Spec

/-!
## Spectral march

1. Run the localized graph theorem under an input weight. Use ribbons to
   furnish the pair of initial spectral proxies.
2. The output proxy has spectral control globally and discrepancy control
   (through values) locally. Recover derivatives on the discrepancy
   using the actual solution's very crude high derivative estimates. We
   spent the step factor in the sup estimate but can afford it.
3. This lets us read off ribbon control on the true field (in a
   lower-cap weight), and a strong mixed jet estimate.

-/

section
variable {p : TierBudgets} {w v : Weight} {q : ℕ} {M d B : ℝ} {x : R3}
    {F : Bool → R3 → GS}

/-- Fill separately at one side and the secant; reconstruct second side. -/
lemma fill_pair (hr : Ribbon.Budget p q) (hw : Regular p w)
    (hd : d ∈ Ioc (0:ℝ) B) (hm : 0 ≤ M)
    (hf : ∀ i : Eye,
      RibbonOn w q d (i.see p F) (box x B 12) (M / p.tierBudget 173000)) :
    ∃ f : Bool → R3 → GS,
      (∀ b, EqOn (f b) (F b) (box x B 3)) ∧
        ((Vert w d q).pair p.factor).Bounds (Function.uncurry f) M := by
  obtain ⟨a, ea, -, ha⟩ := hr.fill hw hd (hf (.side false))
  obtain ⟨u, eu, -, hu⟩ := hr.fill hw hd (hf .sec)
  refine ⟨fun b => if b then a + p.factor⁻¹ • u else a, ?_, Gauge.pair_iff.mpr ⟨?_, ?_⟩⟩
  · intro b y hy
    cases b
    · exact ea hy
    · change a y + p.factor⁻¹ • u y = F true y
      rw [ea hy, eu hy]
      change F false y + p.factor⁻¹ • step p (fun b => F b y) = _
      rw [← step_diff, add_sub_cancel]
  · intro b
    cases b
    · exact ha.mono (by payfund [hm])
    · exact (ha.add (hu.csmul p.factor⁻¹)).mono
        (by rw [abs_of_pos (by payfund [])]; payfund [hm])
  · simpa [Function.uncurry, smul_inv_smul₀ (p.pos _).ne'] using
      (hu.mono (B := M) (by payfund [hm]))

lemma proxy {A} (h : ((Vert w d q).pair p.factor).Bounds (Function.uncurry F) A)
    (hl : ∀ b, Low w (F b) ∧ ContDiff ℝ ∞ (F b)) (i : Eye) (y : R3) :
    DJetAt q d (i.see p F) y ((10*w.size)^q * A) ∧
      Ribbon w q d (i.see p F) y A := by
  have hh : (Vert w d q).Bounds (i.see p F) A ∧ Low w (i.see p F) ∧
      ContDiff ℝ ∞ (i.see p F) := by
    cases i with
    | side b => exact ⟨h.face b, hl b⟩
    | sec =>
      exact ⟨h.delta, ((hl true).1.sub (hl false).1).smul _,
        ((hl true).2.sub (hl false).2).const_smul p.factor⟩
  have hs := hh.2.2.of_le (show (q : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  exact ⟨hh.1.dJet hh.2.1 hs y, Ribbon.of_vert hh.1
    (fun X => hs.comp (contDiff_put.comp (contDiff_const.prodMk contDiff_id)))⟩

/-- Transfer to true field by lowering the cap and interpolating. -/
lemma hear_proxy (cost : Stair p (2*q)) (interp : dInterpCost q ≤ p.tierBudget 0)
    (fac : (q.factorial : ℝ) ≤ p.tierBudget 0)
    (hm : p.tierBudget 176500 ≤ M) (hM : M ≤ p.V)
    (hd : d ∈ Ioc (0:ℝ) B)
    (hw : Regular p w) (cap : w.cap ∈ capRange p)
    (disc : Discount w v 1) (vc : v.cap ≤ w.cap / 1000)
    (band : ((Vert w d (2*q)).pair p.factor).Bounds (Function.uncurry F) (M^2))
    (low : ∀ b, Low w (F b) ∧ ContDiff ℝ ∞ (F b))
    {G : Bool → R3 → GS}
    (he : ∀ b, ∀ y ∈ box x B 2, ‖G b y - F b y‖ ≤ Real.exp (-w.cap/4))
    (i : Eye)
    (crude : DJetOn (2*q) d (i.see p G) (box x B 2) (p.bond 131000)) :
    Ribbon v q d (i.see p G) x (M^5) ∧ DJetAt q d (i.see p G) x (M^5) := by
  have close : ∀ y ∈ box x B 2,
      ‖(i.see p G - i.see p F) y‖ ≤ Real.exp (-w.cap/5) := by
    intro y hy
    have hy' := i.norm_see p (fun b => he b y hy)
    rw [Eye.see_sub] at hy'
    rw [Pi.sub_apply, Eye.see_apply, Eye.see_apply]
    exact hy'.trans (by payfund [cap_lo cap])
  have dj (y) : DJetAt (2*q) d (i.see p F) y (M^3) :=
    (proxy band low i y).1.weaken (by
      payfund [hm, cost.hike 171100 (x := 10*w.size)
        (by payfund [w.size_pos]) (by payfund [w.size_pos, hw.size])])
  have err : DJetOn q d (i.see p G - i.see p F) (box x B 1) (Real.exp (-w.cap/20)) :=
    (((crude.sub (fun y _ => dj y)).interp hd.1 hd.2 close).subset
      (box_mono (by norm_num))).weaken (by
        payfund [cap_lo cap, hm, hM, one_le_dInterpCost q, interp])
  rw [← sub_add_cancel (i.see p G) (i.see p F)]
  constructor
  · have re : Ribbon v q d (i.see p G - i.see p F) x 1 :=
      Ribbon.tiny hd.1 (fun _ hX => err _ (disc_box B hX))
        (by payfund [lin% vc, cap_lo cap, fac])
    exact (re.add (((proxy band low i x).2.discount disc le_rfl).order (by omega))).mono
      (by payfund [hm])
  · exact ((err _ (by simp)).add ((dj x).order (by omega))).weaken
      (by payfund [hm, cap_lo cap])

end

public theorem marchTheory [AdmissionTheory] [Graph.Law] : MarchTheory where
  march k q hq hq' := by
    obtain ⟨C, law⟩ := Graph.Law.spectrum 2 (2*q) (by omega)
    filter_upwards [AdmissionTheory.admitLeg k C, stair C, Ribbon.budget (2*q), stair (2*q),
      pennies (dInterpCost q), pennies q.factorial] with p link st rules cost interp fac
    rintro d rfl hd j l c u s f g play x hx w v hw cap disc vc init i t ht
    have patch := link d rfl hd play _ hx w.cap cap
    have allow : Allows w (d.p.tierBudget 152000 ^ C) :=
      hw.allows.mono (by payfund [st.pow 152000])
    have size : w.size ^ C ≤ l.M := by
      payfund [st.hike 171000 w.size_pos.le hw.size, play.ok.large]
    obtain ⟨F, eq, band⟩ := fill_pair rules hw (play.ok.vertical_bounds hd play.ok.left)
      (by payfund [play.ok.large]) (F := hist d.p g u l.a) init
    obtain ⟨G, bandG, low, close⟩ :=
      law patch.ok patch.euler rfl allow size patch.good patch.actual (f := F) band
        (fun b y hy => by
          change ‖hist d.p g u l.a b y - F b y‖ ≤ _
          rw [eq b hy, sub_self, norm_zero]
          exact (Real.exp_pos _).le) t ht
    have hM : l.M ≤ d.p.V := by payfund [play.ok.receipt hd ht]
    have hd' := play.ok.vertical_bounds hd ht
    refine hear_proxy cost interp fac play.ok.large hM hd' hw cap disc vc bandG low close i ?_
    -- Very crude high derivatives.
    refine DJetOn.of_jet ((((play.access.jet (play.works.gs _ ht) i).order hq').subset
      (j.shift hd hx (by norm_num))).weaken ?_) ?_
    · payfund [play.access.cost.1, play.access.cost.2]
    · rw [abs_of_pos hd'.1]
      payfund [hd'.1, hd'.2, j.width_bounds d]

/-!
## Horizontal information from the port

At release we read the disk gauge of the values, before recovering
longitude derivatives. This is where the U and T disks and quiet tests
are carried through the insertion and the winding.
-/

namespace Gathering

open Rigging Purify Metric Z.Part

lemma offset (x : R3) (X : R2) :
    Mark.xy.embed (X + -hor x) = put X (x 2) - x := by
  change (X 0 + -x 0) • unitVec 0 + (X 1 + -x 1) • unitVec 1 = put X (x 2) - x
  ext i; fin_cases i <;> simp [sub_eq_add_neg]

lemma in_cube (x : R3) : MapsTo (· + -hor x) (disc x) (cube2 2) := by
  intro X hx
  have h : ‖X + -hor x‖ ≤ 2 := by
    simpa [dist_eq_norm, sub_eq_add_neg] using (mem_closedBall.mp hx).trans (by norm_num : (1:ℝ) ≤ 2)
  exact ⟨(PiLp.norm_apply_le _ _).trans h, (PiLp.norm_apply_le _ _).trans h⟩

/-- Fix the tape, secant parameter, release spectrum and
sufficient funding for the two legs. -/
structure Context (d : Rigging) (k : ℕ) (Λ : Carriers) (s : Scan) (D : Design)
    (v : Phys.Tape) (u₀ : ℝ → R3 → R3) (u : ℝ) : Prop where
  rules : Ribbon.Budget d.p (level 60 k)
  fast : March d k (level 30 k)
  early : March d k (level 15 k)
  ok : d.OK
  pal : Palette d.p Λ
  scan : s.OK d.p d.plan Λ k D
  tape : v.Early d s k u₀
  abs : |u| ≤ 0.80
  signal (i : Eye) : ReleaseGauge d.p d.port Λ.base (i.port d v u) (fastCost d)

variable {d k Λ s D v u₀ u}
    (h : Context d k Λ s D v u₀ u)
    {silent : Bool} (f : Fees d.p Λ silent)
    {x : R3}

lemma price {a : Finset ℝ}
    (ha : ∀ z ∈ a, z ∈ Λ.base ∧ (silent = true → z = 0)) :
    ReleasePrice d.p a f.release where
  cap := f.release_reg.cap
  allows := f.release_reg.allows
  cost z hz := f.release_cost z (ha z hz).1 (ha z hz).2

lemma close (X : disc x) : dist (hor x) (X:R2) ≤ 4000 :=
  (dist_comm ..).le.trans ((mem_closedBall.mp X.2).trans (by norm_num))

section
variable (hd : d.OK)
include hd

lemma disc_lit {j : Part} (hx : x ∈ j.hearth d 0.15)
    (X : disc x) : put X (x 2) ∈ j.lit d :=
  j.shift hd hx (by norm_num) (disc_box _ X.2)

/-- Spectrum pullback on horizontal disks: just a translation. -/
lemma bind_disk {w : Weight} {g : R3 → GS} {A}
    (hx : x ∈ T.hearth d 0.15)
    (h : DiskSpectrum w (d.bind x) g A) :
    DiskSpectrum w x (g ∘ d.bind) A := by
  let r := hor (d.bind x) - hor x
  have maps : MapsTo (· + r) (disc x) (disc (d.bind x)) := by
    intro y hy
    simp only [disc, mem_closedBall, dist_eq_norm] at hy ⊢
    rwa [show y + r - hor (d.bind x) = y - hor x by dsimp [r]; abel]
  refine (Counting.shift h r (@maps)).congr (fun X => ?_)
  dsimp only [Function.comp_apply]
  rw [(T.rigid hd hd.insertion.maps hx (close X)).1]
  congr 1
  exact coord_ext (by simp [r]; abel) (by simp)

end

include h

lemma params : ∀ b, |d.p.pair u b| ≤ 0.85 := (access_head _ k h.abs).pair

/-- Read gauge verdict on the unit disk (exit map takes this
to a horizontal disk by translation). -/
lemma wound (hx : x ∈ U.trail d silent 0.15 4000)
    (i : Eye) (b) :
    BoundOn f.release (disc x)
      (fun X => (i.port d v u).get b (d.wind (put X (x 2)))) (fastCost d) := by
  have dom := U.lit_chart h.ok (U.sub (by norm_num) hx.1)
  have localFee : Bound f.release .xy (d.wind x) ((i.port d v u).get b) (fastCost d) := by
    apply h.signal i _ (h.ok.wind_inside dom)
    cases silent
    · exact .inl (price f fun _ hz => ⟨hz, nofun⟩)
    · exact .inr ⟨wind_quiet h.ok hx.1 (hx.2 rfl), price f fun z hz => by
        obtain rfl := Finset.mem_singleton.mp hz
        exact ⟨h.pal.zero_mem, fun _ => rfl⟩⟩
  exact (Counting.shift localFee _ (fun _ hz => in_cube x hz)).congr fun X => by
    simp only [Purify.plot, offset, (U.rigid h.ok h.ok.exit.maps hx.1 (close X)).1]

/-- To transfer to fast U, use a bounded matrix constant along the disk. -/
lemma releaseU (hx : x ∈ U.trail d silent 0.15 4000) (i : Eye) :
    DiskSpectrum f.release x (i.state d.p v.fastU u release) (d.p.T ^ (0.00002:ℝ)) := by
  have both := (wound h f hx i false).prod (wound h f hx i true)
  refine ((both.map (stow d.q⁻¹ (tilt d.wind d.Q⁻¹ x))).mono ?_).congr fun X => ?_
  · unfold fastCost
    have dom := U.lit_chart h.ok (U.sub (by norm_num) hx.1)
    payfund [norm_stow_le d.q⁻¹ (tilt d.wind d.Q⁻¹ x), h.ok.tilt_wind d.Q⁻¹ dom,
      h.ok.q, h.ok.pitch]
  · dsimp only
    rw [release_read h.ok h.tape (params h) (disc_lit h.ok hx.1 X),
      (U.rigid h.ok h.ok.exit.maps hx.1 (close X)).2]
    rfl

/-- To also go into T, use a similar frame change on the bind. -/
lemma disk (j : Part) (hx : x ∈ j.trail d silent 0.15 4000) (i : Eye) :
    DiskSpectrum f.release x (i.state d.p (j.swift v) u release) (d.p.T ^ (0.00003:ℝ)) := by
  cases j
  · exact (releaseU h f hx i).mono (by payfund [])
  · have hb : d.bind x ∈ U.trail d silent 0.15 4000 := by
      refine ⟨?_, fun b => bind_quiet h.ok hx.1 (hx.2 b)⟩
      change 0.15 ≤ d.n.U.hot _
      rw [h.ok.insertion.bind _ (T.lit_chart h.ok (T.sub (by norm_num) hx.1))]
      norm_num
    have onDisc := bind_disk h.ok hx.1 (releaseU h f hb i)
    change DiskSpectrum _ x (i.state d.p v.fastT u release) _
    refine ((onDisc.map (turn 1 (tilt d.bind d.Q⁻¹ x))).mono ?_).congr fun X => ?_
    · payfund [norm_turn_le 1 (tilt d.bind d.Q⁻¹ x), h.ok.tilt_bind d.Q⁻¹ x,
        h.ok.q, h.ok.pitch]
    · dsimp only [Function.comp_apply]
      rw [fast_bind h.ok h.tape (left_mem_Icc.mpr h.ok.rg) (params h) (disc_lit h.ok hx.1 X),
        (T.rigid h.ok h.ok.insertion.maps hx.1 (close X)).2]

/-!
## Propagation through two legs

Having read the horizontal spectrum on each disk from the port:

1. use limited vertical derivatives at release and recover ribbon;
2. propagate on Fast;
3. transfer *at the turning time*, when both plots are flat and
   frame change is particularly clear; and
4. propagate to checkpoint.

In particular we get the early jets in preparation for cooling,
and fast jets as needed for the trace theorem.

-/

variable {j : Part}

lemma depth_ok (j : Part) :
    0 < depth d release ∧ depth d release ≤ j.width d :=
  (fast_ok h.ok j).vertical_bounds h.ok (fast_ok h.ok j).left

lemma columns (hx : x ∈ j.lit d) (i : Eye) :
    Column (2 * level 60 k) (depth d release)
      (i.state d.p (j.swift v) u release) x (d.p.T ^ (0.00003:ℝ)) := by
  rw [show 2 * level 60 k = level 120 k by unfold level; omega]
  exact ((access_head _ k h.abs).along i (quick h.tape j).vertical _ hx).weaken
    (by unfold fastCost; payfund [])

lemma launch (hx : x ∈ j.trail d silent 0.22 3900) (i : Eye) :
    Ribbon f.fast (level 60 k) (depth d release)
      (i.state d.p (j.swift v) u release) x ((fastLeg d).M / d.p.tierBudget 173000) := by
  obtain ⟨pos, le⟩ := depth_ok h j
  have move : box x (depth d release) 12 ⊆ j.trail d silent 0.15 4000 :=
    (box_mono_left pos le).trans (j.trail_box h.ok hx (by norm_num))
  exact (h.rules.recover f.release_reg f.fast_reg f.to_fast pos
    (fun _ hy => disk h f j (move hy) i)
    (fun _ hy => columns h (j.sub (by norm_num) (move hy).1) i)).mono
    (by dsimp [fastLeg]; payfund [])

lemma fast (hx : x ∈ j.trail d silent 0.30 3800) (i : Eye)
    {t} (ht : t ∈ Icc release d.g) :
    Ribbon f.early (level 30 k) (depth d t) (i.state d.p (j.swift v) u t) x ((fastLeg d).M^5) ∧
    DJetAt (level 30 k) (depth d t) (i.state d.p (j.swift v) u t) x ((fastLeg d).M^5) := by
  refine h.fast (playFast h.ok h.scan h.tape h.abs j) _ (j.sub (by norm_num) hx.1)
    _ _ f.fast_reg ?_ f.to_early ?_ ?_ i _ ht
  · rw [f.fast_cap]; constructor <;> payfund []
  · rw [f.early_cap, f.fast_cap]; payfund []
  · rw [show 2 * level 30 k = level 60 k by unfold level; omega]
    exact fun _ _ hy => launch h f (j.trail_box h.ok hx (by norm_num) hy) _

lemma span (f₀ : Fees d.p Λ false) : Area.Span d u v :=
  fun _ ht i _ hx => ((fast h f₀ (j := .U) ⟨Part.U.sub (by norm_num) hx, nofun⟩ i ht).2.order
    (by unfold level; omega)).weaken (by dsimp [fastLeg]; payfund [])

lemma changeover (hx : x ∈ j.trail d silent 0.30 3800) (i : Eye) :
    Ribbon f.early (level 30 k) (depth d d.g)
      (i.state d.p (j.plot v) u d.g) x ((earlyLeg d).M / d.p.tierBudget 173000) := by
  have m := (fast h f hx i (right_mem_Icc.mpr h.ok.rg)).1
  refine (((m.map (turn (aspect d) 0)).csmul (gain d)).mono ?_).congr_box
    (B := j.width d) (show _ < 2 by norm_num) ?_
  · dsimp only [earlyLeg, fastLeg, gain]
    have price := norm_turn_le (aspect d) 0
    rw [norm_zero, add_zero] at price
    payfund [price, h.ok.pitch, h.ok.q, h.ok.r_at_g,
      show aspect d = d.Q / d.R d.g ^ 3 from rfl]
  · intro y hy
    exact change_frame h.ok h.tape (params h) j (j.shift h.ok hx.1 (by norm_num) hy) i

lemma early (hx : x ∈ j.trail d silent 0.40 3700) (i : Eye)
    {t} (ht : t ∈ Icc d.g d.b) :
    Ribbon f.after (level 15 k) (depth d t) (i.state d.p (j.plot v) u t) x (d.p.E^500) ∧
    DJetAt (level 15 k) (depth d t) (i.state d.p (j.plot v) u t) x (d.p.E^500) := by
  rw [show d.p.E^500 = (earlyLeg d).M^5 from pow_mul d.p.E 100 5]
  refine h.early (playEarly h.ok h.scan h.tape h.abs j) _ (j.sub (by norm_num) hx.1)
    _ _ f.early_reg ?_ f.to_after ?_ ?_ i _ ht
  · rw [f.early_cap]; constructor <;> payfund []
  · rw [f.after_cap, f.early_cap]; payfund []
  · rw [show 2 * level 15 k = level 30 k by unfold level; omega]
    exact fun _ _ hy => changeover h f (j.trail_box h.ok hx (by norm_num) hy) _

lemma checkpoint (f₀ : Fees d.p Λ false) : Checkpoint d k Λ v u where
  jets _ i _ ht _ hx := (early h f₀ ⟨hx, nofun⟩ i ht).2
  spectrum _ f' i _ hx hq :=
    (early h f' (j := .T) ⟨hx, hq⟩ i (right_mem_Icc.mpr h.ok.gb)).1

end Gathering

public theorem gatherTheory [MarchTheory] : GatherTheory where
  gather k := by
    filter_upwards [
      Ribbon.budget (level 60 k),
      MarchTheory.march k (level 30 k) (by unfold level; omega) (by unfold level crudeOrder; omega),
      MarchTheory.march k (level 15 k) (by unfold level; omega) (by unfold level crudeOrder; omega)]
      with p rules fast early
    rintro d rfl hd Λ D s v u₀ f g u pal hs hv hu verdict
    have h : Gathering.Context d k Λ s D v u₀ u := by
      refine ⟨rules, fast d rfl hd, early d rfl hd, hd, pal, hs, hv, hu, ?_⟩
      have params : ∀ b, |d.p.pair u b| ≤ 0.85 := (access_head d.p k hu).pair
      rintro (⟨b⟩|_)
      · exact (verdict.base _ ((params b).trans (by norm_num))).spectrum
      · exact (verdict.shot _ (params false)).spectrum
    obtain ⟨f₀⟩ := Ribbon.fees pal false
    exact ⟨Gathering.span h f₀, Gathering.checkpoint h f₀⟩

end VorticityPreparation.LayerGeneration.Z

end

end OAI.MathematicalPhysics.NavierStokes
