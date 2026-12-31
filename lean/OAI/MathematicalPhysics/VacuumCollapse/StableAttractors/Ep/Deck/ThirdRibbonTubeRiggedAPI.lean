module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck.ThirdRibbonTubeStakes
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonScaleGeomAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonPrederiv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Ixt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight

-- end internal

/-!
# Stakes.rigged: applying scaled geometry to a ride

A `Stamp` on an expression combines three estimates used to assemble
the scaled geometry inputs:

* the high (all-orders) estimate at slow cost,
* a finite-order estimate at spatial cost `fee`, the tiny prederivative
  cost used in `ScaleGeom.Reserve`,
* transverse compactness (order two or zero depending on the column).

We obtain high + finite-order (`Polish`) in a box; interpolate to
get all-orders estimates on the prederivatives.

Off the tail we assemble estimates directly (`Late.flew`).
In the tail we use comoving coordinates. The columns of the unfolded
sheet have two kinds of depth gains: a strong one (exponent .8)
for lateral motion, paying for the transverse weights; a weaker
one (`liftGain`) for the decaying remainders. We compute the metric H
and scaled embedding columns V by factoring through the comoving
model metric and the comoving chart columns. See
`Early.h_factor` / `Early.v_factor` and `Early.shifted`:
`sweep` and `windup` are the two versions of the sheet Jacobian,
reweighted for these factorizations; only a few entries can survive
at the deep end.

Then `Early.h_gain` gives decay through jets of selected H entries
(also compact bounds with two transverse derivatives).
`Early.v_error` gives V to leading order: the columns used in the
comparison frame. The initial-section comparison in ScaleGeom
now applies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck

set_option autoImplicit false

noncomputable section

open Ribbon Set Filter Function Topology

-- begin internal

section
open scoped Dominance EvRW Price
open scoped Accelerate

lemma rig_pen : rig ≤ pen := by norm_num [rig, pen]
lemma eight : (8 : ℕ∞) ≤ 120 := by decide

variable [Epoch] {n : ℕ} {D : Reed n} {A : ℋ Rail}
  {σ : ℋ (X n → Seed)} {x y : ℋ (X 4)}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev tab (D : Reed n) (A : ℋ Rail) (x : ℋ (X 4)) : ℋ (X n) :=
  Price D A (x 3) (rig / 2)

abbrev toll (A : ℋ Rail) : ℋ ℝ :=
  ScaleGeom.fee A.c.s

abbrev Tall (D : Reed n) (A : ℋ Rail) (x : ℋ (X 4))
    (f : ℋ (X n → X 4 → E)) (s : ℋ ℝ) :=
  K.g.Sym ⊤ (uncurry f) (D.p, x)
    (Sum.elim (tab D A x) (slowness D A x)) s Mask.simple.left

/-- Mixed estimates in the parameters and tube coordinates. Through order
eight we charge spatial derivatives at the gentle `fee` price rather than
the full (anisotropic) slow cost. -/
structure Polish (D : Reed n) (A : ℋ Rail) (x : ℋ (X 4)) (f : ℋ (X n → X 4 → E))
    (s : ℋ ℝ) : Prop where
  high : Tall D A x f s
  low : K.g.Sym 8 (uncurry f) (D.p, x)
    (Sum.elim (tab D A x) (fun _ => toll A)) s Mask.simple.left

omit [Epoch] in
lemma Weaker.split {b b' : ℋ (X n)} {c c' : ℋ (X 4)}
    (hb : Weaker b b') (hc : Weaker c c') :
    ∀ i, K.g.Dom (Sum.elim b c i) (Sum.elim b' c' i)
  | .inl i => hb i
  | .inr i => hc i

/-! ## Passing to Reserve -/
namespace Ready
variable [Ladder] (h : Ready D A)
include h

lemma toll_one : K.g.Dom (1 : ℋ ℝ) (toll A) := by
  unfold toll ScaleGeom.fee
  dominance only [h.goodSpan.pos.mono (·.2.2.1)]

lemma discount (x : ℋ (X 4)) : Weaker (tab D A x) ((D.test A).cheap.w (x 3)) := by
  intro i
  change K.g.Dom (salt ^ (rig / 2) * D.pc (x 3 + A.c.center) i)
    (D.pc (x 3 + A.c.center) i / D.R ^ (0.5 : ℝ))
  unfold rig salt
  dominance only [h.cap.mono (·.2), h.R_pos]

lemma at_box (hx : On A x) (hy : K.g.Box (slowness D A x) (y - x) 1) :
    Box A y ∧ Fleck y x := by
  have hr := h.reach_box (On_box hx)
  have hu : K.g.Dom (y - x) D.R⁻¹ := Gauge.Dom.pi fun i => by
    have hh : K.g.Dom (slowness D A x i * (y - x) i) 1 := hy i
    dominance only [hh, h.slow hr i, h.coupon]
  have hw : K.g.Dom (y - x) (A.c.s.width ^ 2) := by
    unfold Span.width
    dominance only [hu, h.goodSpan.pos.mono (·.2.2.1), h.R_pos, h.goodSpan.sep3]
  exact ⟨h.box_close hx hw, Fleck.of_not_lo (by
    dominance only [hw, Fleck.zero_iff.mp h.width])⟩

lemma slow_ceiling (ht : Rail.Reach A (x 3)) :
    ∃ a : ℝ, ∀ i : Fin 4, K.g.Dom (slowness D A x i) (toll A * K.val ^ a) := by
  obtain ⟨a, ha⟩ := h.goodSpan.ℓ_inv
  have he : K.g.Dom D.R (toll A * K.val ^ a) := by
    dominance only [h.ℓ_budget, ha, h.toll_one]
  refine ⟨a, fun i => ?_⟩
  cases i using tx_cases with
  | zero | last => exact he
  | tx i => dominance only [h.pay_tx ht i, ha, h.ℓ_pos, h.toll_one, h.coupon]

lemma slow_near (he : Fleck y x) (i : Fin 4) :
    K.g.Dom (slowness D A y i) (slowness D A x i) := by
  cases i using tx_cases with
  | zero | last => exact Gauge.Dom.refl (a := D.R)
  | tx i =>
    have dt : ordinary.Dom (x 3 - y 3) 1 := by dominance only [(he.coord 3).symm.ev one_pos]
    have ti : K.g.Dom (A.c.s.ti (x 3) i) (A.c.s.ti (y 3) i) := h.test.ti_near dt i
    have pos (t : ℋ ℝ) : Ev (0 < A.c.s.ti t i) := by evt []; exact A.c.s.ti_pos t i
    simp only [slowness, Span.slow, Span.cap, ixt_tx]
    dominance +defeq only [ti, h.ℓ_pos, h.R_pos, pos (x 3), pos (y 3)]

/-- Interpolation: from polish nearby, get the all-orders high
estimate for the function and also for up to four spatial derivatives
of it charged at just `fee` each. -/
lemma reserve {k : ℕ} {f : ℋ (X n → X 4 → E)} (hk : k ≤ 4) (hx : On A x)
    (hf : ∀ y : ℋ (X 4), Box A y → Polish D A y f 1) :
    ScaleGeom.Reserve (D.test A) D.p x k f 1 := by
  intro w hw
  have hr := h.reach_box (On_box hx)
  have hp {y : ℋ (X 4)} (he : Fleck y x) :
      Weaker (tab D A y) ((D.test A).cheap.w (x 3)) :=
    (weaker le_rfl (h.cost_near (he.coord 3))).trans (h.discount x)
  have hv :=
    Gauge.reserve_left (s := 1) (p := D.p) (d := (D.test A).cheap.w (x 3))
      (f := uncurry f) (m := Mask.simple) (k := 8)
      (fun i => by dominance only [h.slow hr i, h.coupon])
      (h.slow_ceiling hr)
      (fun y hy =>
        let ⟨hb, he⟩ := h.at_box hx hy
        (hf y hb).high.cost ((hp he).split (h.slow_near he)))
      (fun y hy =>
        let ⟨hb, he⟩ := h.at_box hx hy
        (hf y hb).low.cost ((hp he).split (.refl _)))
      w (fun u hu => by
        have hm := List.Nodup.length_le_card (show u.Nodup from hu)
        rw [Fintype.card_fin] at hm
        have := h.valid.count
        exact_mod_cast (by omega : u.length + w.length ≤ 8))
  simp only [List.map_const', List.prod_replicate] at hv
  apply hv.congr
  have uc := (hf x (On_box hx)).high.uc w.length le_top
  evt [uc]
  filter_upwards [uc.ev_nat] with z hz
  exact pds_right (g := uncurry f) w hz

end Ready

/-! ## Getting polish from Glide and Coated -/

namespace Ready
variable [Ladder] (h : Ready D A) {e : ℝ} {s : ℋ ℝ} {f : ℋ (X n → X 4 → E)}
include h

lemma toll_two : K.g.Dom (A.c.s.r⁻¹ * A.c.s.r⁻¹) (toll A) := by
  unfold toll ScaleGeom.fee
  dominance only [h.goodSpan.sep1, h.goodSpan.sep2, h.goodSpan.pos.mono (·.2.1),
    h.r_pos, h.coin]

lemma toll_r : K.g.Dom A.c.s.r⁻¹ (toll A) := by dominance only [h.toll_two, h.coin]

omit [Ladder] h in
lemma tab_weaker (he : rig ≤ e) : Weaker (here D A x e).pc (tab D A x) :=
  weaker (le_trans (by norm_num [rig]) he) (.refl _)

/-- Getting a Jacobian column. The high tier has enough decay to pay
for this derivative directly. For low, use its value bound and let
the extra cost per derivative absorb the loss. -/
lemma stroke (ht : Rail.Reach A (x 3)) (he : rig ≤ e)
    (hh : K.g.Drift ⊤ (uncurry f) (D.p, x)
      (Sum.elim (here D A x e).pc (fun _ => D.R)) (s * D.R⁻¹) Mask.simple.left)
    (hl : K.g.Sym 120 (uncurry f) (D.p, x)
      (Sum.elim (here D A x e).pc (fun _ => A.c.s.r⁻¹)) s Mask.simple.left)
    (j : Fin 4) :
    Polish D A x (fun q => pd j (f q)) s := by
  have hs := (hh.pd_fiber j (l := ⊤) le_top).mono
    (show K.g.Dom (s * D.R⁻¹ * D.R) s by dominance only [h.R_pos])
  have htab := tab_weaker (D := D) (A := A) (x := x) he
  refine ⟨hs.cost (htab.split (h.slow ht)), ?_⟩
  refine ((hl.pd_fiber j (by decide)).drift.reprice (htab.split fun _ => h.toll_r) ?_).sym hs.val
  have hg : Gap D.R (here D A x e).pc (tab D A x) :=
    h.gap (le_trans (by norm_num [rig]) he) (.refl _)
  rintro (i | _)
  · simp only [Sum.elim_inl]
    dominance only [hg i, h.R_r, h.r_pos, h.coupon]
  · simp only [Sum.elim_inr]
    dominance only [h.toll_two]

lemma stroke_fast (ht : Rail.Reach A (x 3)) (he : rig ≤ e)
    (hf : (here D A x e).Fast D.R f) (j : Fin 4) :
    Polish D A x (fun q => pd j (f q)) 1 :=
  h.stroke ht he (hf.glide.mono (by simp only [one_mul]; exact .refl)) hf.low j

lemma stroke_glide (ht : Rail.Reach A (x 3))
    (hf : (here D A x).Glide D.R f s) (j : Fin 4) :
    Polish D A x (fun q => pd j (f q)) s :=
  h.stroke ht rig_pen hf.glide hf.low j

lemma polish_solid (ht : Rail.Reach A (x 3)) (hf : (here D A x).Solid f s) :
    Polish D A x f s := by
  have hp := tab_weaker (D := D) (A := A) (x := x) rig_pen
  exact ⟨hf.high.cost (hp.split (h.slow ht)),
    (hf.low.lower eight).cost (hp.split fun _ => h.toll_r)⟩

lemma polish_coated {g : ℋ (X n → X 4 → X 4)} {c : ℋ (X 4)}
    (he : rig ≤ e)
    (hf : D.Coated A (x 3) (g D.p x) c f s)
    (hg : (here D A x e).Fast D.R g)
    (hh : K.g.Fits ⊤ (uncurry g) (D.p, x)
      (Sum.elim (here D A x e).pc (slowness D A x)) c Mask.simple.left) :
    Polish D A x (fun q z => f q (g q z)) s := by
  have hu : Weaker (D.high A (x 3)).pc (tab D A x) :=
    weaker (show rig / 2 ≤ 0.001 by norm_num [rig]) (.refl _)
  have hv := tab_weaker (D := D) (A := A) (x := x) he
  constructor
  · exact ((hf [] (by decide)).1.cost (hu.split (.refl _))).fiber
      (f := uncurry f) (g := uncurry g)
      (hh.cost_left (hv.split (.refl _)))
  · -- Spend prepaid derivatives to get spatial cost one.
    have lo := Gauge.sym_low_unit (k := 8) fun w hw => (hf w (hw.trans (by decide))).1
    exact (lo.cost (hu.split (.refl _))).fiber
      (f := uncurry f) (g := uncurry g)
      ((hg.path.low.lower eight).cost_left (hv.split fun _ => h.toll_r))

end Ready

/-! ## Stamp: include transverse derivatives -/

section
omit [Epoch]

def twig (x : X 4) (v : X 2) : X 4 := ixt (x 0) v (x 3)

lemma twig_x (x : X 4) : twig x (xx x) = x := ixt_xx x

lemma twig_axes (x : X 4) : AxisMap (some ∘ tx) (twig x) where
  smooth _ _ := (contDiff_ixt contDiff_const contDiff_id contDiff_const).contDiffAt
  axis_eq _ _ := pd_ixt_tx ..

lemma twig_cont (x : X 4) : Tendsto (twig x) (𝓝 (xx x)) (𝓝 x) := by
  have h := ((twig_axes x).smooth (xx x) trivial).continuousAt
  simpa only [ContinuousAt, twig_x] using h

lemma twig_reg {f : ℋ (X 4 → E)} (hf : UCAt ⊤ f x) :
    UCAt ⊤ (f ∘ twig x) (xx x) := by
  intro k hk
  have hu := hf k hk
  evt [hu]
  exact CAt.chain (g := f) (by rw [twig_x]; exact hu) (((twig_axes x).smooth _ trivial).lower hk)

end

/-- Polish and compact transverse control through order `j`. -/
structure Stamp (D : Reed n) (A : ℋ Rail) (x : ℋ (X 4)) (j : ℕ∞)
    (f : ℋ (X n → X 4 → E)) (s : ℋ ℝ) : Prop extends Polish D A x f s where
  compact : ordinary.Sym j (fun v => f D.p (twig x v)) (xx x) 1 s

variable {f g : ℋ (X n → X 4 → E)} {s t : ℋ ℝ} {j : ℕ∞}

lemma Polish.congr (hf : Polish D A x f s)
    (he : Ev (uncurry g =ᶠ[𝓝 (D.p, x)] uncurry f)) :
    Polish D A x g s :=
  ⟨hf.high.congr he, hf.low.congr he⟩

lemma Polish.reg (hf : Polish D A x f s) : UCAt ⊤ (f D.p) x :=
  slice_uc hf.high.uc

lemma Polish.stamp_zero (hf : Polish D A x f s) (hv : ordinary.Dom (f D.p x) s) :
    Stamp D A x 0 f s := by
  refine ⟨hf, (Gauge.Drift.build0 ((twig_reg hf.reg).lower le_top)).sym ?_⟩
  simpa only [comp_apply, twig_x]

lemma Stamp.transverse (hf : Stamp D A x j f s) (w : List (Fin 2)) (hw : w.length ≤ j) :
    ordinary.Dom (pds (w.map tx) (f D.p) x) s := by
  have he : Ev (pds w (fun v => f D.p (twig x v)) (xx x) = pds (w.map tx) (f D.p) x) := by
    have h := hf.reg w.length le_top
    evt [h]
    rw [(twig_axes x).pds_eq w (by simpa only [twig_x])]
    simp [twig_x]
  have hu := hf.compact.bound w hw trivial
  simp only [Pi.one_def, List.prod_map_one, mul_one] at hu
  dominance only [hu, he]

lemma Stamp.val (hf : Stamp D A x j f s) : ordinary.Dom (f D.p x) s :=
  hf.transverse [] (by simp)

namespace Stamp

lemma lower (hf : Stamp D A x j f s) {k : ℕ∞} (hk : k ≤ j) :
    Stamp D A x k f s :=
  ⟨hf.toPolish, hf.compact.lower hk⟩

lemma mono (hf : Stamp D A x j f s) (hs : ordinary.Dom s t) :
    Stamp D A x j f t :=
  ⟨⟨hf.high.mono (by dominance only [hs]), hf.low.mono (by dominance only [hs])⟩,
    hf.compact.mono hs⟩

lemma congr (hf : Stamp D A x j f s)
    (he : Ev (uncurry g =ᶠ[𝓝 (D.p, x)] uncurry f)) :
    Stamp D A x j g s :=
  ⟨hf.toPolish.congr he, hf.compact.congr (by
    evt [he]
    exact he.comp_tendsto (tendsto_const_nhds.prodMk_nhds (twig_cont _)))⟩

lemma const (e : E) : Stamp D A x j (fun _ _ => e) 1 :=
  ⟨⟨.const (by dominance), .const (by dominance)⟩, .const (by dominance)⟩

lemma zero : Stamp D A x j (fun _ _ => (0 : E)) s :=
  ⟨⟨.zero, .zero⟩, .zero⟩

lemma add (hf : Stamp D A x j f s) (hg : Stamp D A x j g s) :
    Stamp D A x j (fun q z => f q z + g q z) s :=
  ⟨⟨hf.high.add hg.high, hf.low.add hg.low⟩, hf.compact.add hg.compact⟩

lemma eval {g : ℋ (X n → X 4 → E →L[ℝ] F)}
    (hg : Stamp D A x j g s) (hf : Stamp D A x j f t) :
    Stamp D A x j (fun q z => g q z (f q z)) (s * t) :=
  ⟨⟨hg.high.eval hf.high, hg.low.eval hf.low⟩, hg.compact.eval hf.compact⟩

lemma clm (hf : Stamp D A x j f s) (L : E →L[ℝ] F) :
    Stamp D A x j (fun q z => L (f q z)) s :=
  ⟨⟨hf.high.clm L, hf.low.clm L⟩, hf.compact.clm L⟩

variable {I : Type} [Fintype I]

lemma pi {f : ℋ (X n → X 4 → I → E)}
    (hf : ∀ i : I, Stamp D A x j (fun q z => f q z i) s) :
    Stamp D A x j f s :=
  ⟨⟨.pi (fun i => (hf i).high), .pi (fun i => (hf i).low)⟩, .pi (fun i => (hf i).compact)⟩

lemma apply {f : ℋ (X n → X 4 → I → E)} (hf : Stamp D A x j f s) (i : I) :
    Stamp D A x j (fun q z => f q z i) s :=
  hf.clm (ContinuousLinearMap.proj i)

lemma sum {f : ℋ (X n → X 4 → I → E)}
    (hf : ∀ i : I, Stamp D A x j (fun q z => f q z i) s) :
    Stamp D A x j (fun q z => ∑ i, f q z i) s := by
  simpa using (pi hf).clm (∑ i : I, (ContinuousLinearMap.proj i : (I → E) →L[ℝ] E))

variable {u v : ℋ (X n → X 4 → ℝ)}

lemma mul (hu : Stamp D A x j u s) (hv : Stamp D A x j v t) :
    Stamp D A x j (fun q z => u q z * v q z) (s * t) :=
  ⟨⟨hu.high.mul hv.high, hu.low.mul hv.low⟩, hu.compact.mul hv.compact⟩

lemma mul_left (hu : Stamp D A x j u 1) (hv : Stamp D A x j v t) :
    Stamp D A x j (fun q z => u q z * v q z) t := by
  simpa only [one_mul] using hu.mul hv

lemma mul_right (hu : Stamp D A x j u s) (hv : Stamp D A x j v 1) :
    Stamp D A x j (fun q z => u q z * v q z) s := by
  simpa only [mul_one] using hu.mul hv

variable {M N : ℋ (X n → X 4 → Mat 4)}

lemma entry (h : Stamp D A x j M s) (i k : Fin 4) :
    Stamp D A x j (fun q z => M q z i k) s := (h.apply i).apply k

lemma mm (hM : Stamp D A x j M s) (hN : Stamp D A x j N t) :
    Stamp D A x j (fun q z => (M q z).mm (N q z)) (s * t) :=
  .pi fun i => .pi fun k => .sum fun a => (hM.entry i a).mul (hN.entry a k)

end Stamp

/-! ## Ambient fields -/

namespace Ride
variable (h : Ride D A σ)
include h

lemma region (hx : Box A x) : Early D A σ x ∨ Late D A σ x :=
  Look.region ⟨h, h.berth hx⟩

variable [Ladder] [Steering]

/-- Pick a host chart. Off the tail, the chart is the identity.
Deep down use the comoving chart and the unfolded sheet map `front`. -/
lemma charts (hx : Box A x) :
    ∃ (g C : ℋ (X n → X 4 → X 4)) (c : ℋ (X 4)) (e : ℝ),
      rig ≤ e ∧
      D.Gear A (x 3) (g D.p x) c C ∧
      Ev (∀ᶠ z : X n × X 4 in 𝓝 (D.p, x), emb D A σ z.1 z.2 = C z.1 (g z.1 z.2)) ∧
      (here D A x e).Fast D.R g ∧
      K.g.Fits ⊤ (uncurry g) (D.p, x)
        (Sum.elim (here D A x e).pc (slowness D A x)) c Mask.simple.left := by
  rcases h.region hx with he | hl
  · exact ⟨front D A σ, _, _, pen, rig_pen, he.gear.toGear,
      he.unfold_germ, he.fast, he.fits⟩
  · exact ⟨emb D A σ, _, _, rig, le_rfl, hl.gear, Ev.all (Eventually.of_forall (fun _ => rfl)),
      h.fast hx,
      (h.fast hx).path.high.cost_left ((Weaker.refl _).split (h.slow (h.reach_box hx)))⟩

/-- Transfer estimates for ambient field derivatives through that chart. -/
lemma topcoat {k : ℕ∞} (hx : Box A x)
    (hf : ∀ t y c C, D.Gear A t y c C → D.Layer A t y c C f k)
    (w : List (Fin 4)) (hw : w.length ≤ 6) :
    Polish D A x (fun q z => pds w (f q) (emb D A σ q z)) 1 := by
  obtain ⟨_, _, _, _, he, hg, hm, ha, hh⟩ := h.charts hx
  refine (h.polish_coated he ((hf _ _ _ _ hg).high w hw) ha hh).congr ?_
  evt [hm]
  filter_upwards [hm] with z hz
  simp only [uncurry, hz]

lemma ambient {k : ℕ∞} {m : ℕ} (hx : On A x)
    (hf : ∀ t y c C, D.Gear A t y c C → D.Layer A t y c C f k)
    (hk : m ≤ k) (hm : m ≤ 6) :
    ScaleGeom.AmbientAt (D.test A) D.p (tape D A σ) x m f := by
  obtain ⟨g, C, _, _, _, hg, he, _⟩ := h.charts (On_box hx)
  have hh := hf _ _ _ _ hg
  have eqn : Ev ((tape D A σ D.p).emb x = C D.p (g D.p x)) := by
    evt [he]; exact he.self_of_nhds
  constructor
  · evrw [eqn]
    exact hh.uc
  · evrw [eqn]
    exact hh.low.lower hk
  · intro w hw
    exact h.reserve (by decide) hx (fun _ hy => h.topcoat hy hf w (hw.trans hm))

end Ride

/-! ## Compact estimates transversely -/

section
open StableAttractors.Extensions
omit [Epoch]

lemma stroke_line {f : X 4 → E} {x : X 4} (hf : DifferentiableAt ℝ f x) (i : Fin 4) :
    HasDerivAt (fun r : ℝ => f (x + r • axis (X 4) i)) (pd i f x) 0 :=
  hf.along_line _

lemma same_stroke {f g : X 4 → E} {x y : X 4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g y) (i : Fin 4)
    (he : ∀ r : ℝ, f (x + r • axis (X 4) i) - f x = g (y + r • axis (X 4) i) - g y) :
    pd i f x = pd i g y :=
  ((stroke_line hf i).sub_const (f x)).unique <|
    ((stroke_line hg i).sub_const (g y)).congr_of_eventuallyEq (Eventually.of_forall he)

variable {f₀ : ℋ (X 4 → E)}

/-- If the increment along an axis doesn't change with transverse
position (as with affine functions), the whole column is constant on
the transverse germ: free compact transverse jets. -/
lemma flat_column (hf : ordinary.Drift 1 f₀ x 1 s) (i : Fin 4)
    (he : Ev (∀ (v : X 2) (r : ℝ),
      f₀ (twig x v + r • axis (X 4) i) - f₀ (twig x v) =
        f₀ (x + r • axis (X 4) i) - f₀ x)) :
    ordinary.Sym ⊤ (pd i f₀ ∘ twig x) (xx x) 1 s := by
  have hb : ordinary.Dom (pd i f₀ x) s := by
    simpa only [Pi.one_apply, mul_one] using hf.p1 le_rfl i
  refine (Gauge.Sym.const hb).congr ?_
  have hu := hf.uc 1 le_rfl
  evt [he, hu]
  filter_upwards [(twig_cont x).eventually hu.ev_nat] with v hv
  exact same_stroke (hv.diff le_rfl) (hu.diff le_rfl) i (he v)

/-- If we control the transverse columns on the transverse
restriction, also control the map itself there, except for the value. -/
lemma twig_drift (hf : UCAt ⊤ f₀ x)
    (h : ∀ i, ordinary.Sym 2 (pd (tx i) f₀ ∘ twig x) (xx x) 1 1) :
    ordinary.Drift 2 (f₀ ∘ twig x) (xx x) 1 1 := by
  have h' (i) : ordinary.Sym 2 (pd i (f₀ ∘ twig x)) (xx x) 1 1 := by
    refine (h i).congr ?_
    have hu := hf 1 le_top
    evt [hu]
    filter_upwards [(twig_cont x).eventually hu.ev_nat] with v hv
    dsimp only [comp_def]
    rw [pd_chain _ (hv.diff le_rfl) (((twig_axes x).smooth _ trivial).diff le_top),
      (twig_axes x).axis_eq]
    rfl
  refine Gauge.Drift.of_pd_succ (k := 1) ((twig_reg hf).lower le_top) (fun i => ?_)
  simpa only [Pi.one_apply, mul_one] using (h' i).lower (show (1 : ℕ∞) ≤ 2 by decide)

lemma twig_comp {I : Type} [Fintype I] [Axes E I] {a : ℋ (E → F)}
    (hf : ordinary.Drift j (f₀ ∘ twig x) (xx x) 1 1)
    (ha : ordinary.Sym j a (f₀ x) 1 s) :
    ordinary.Sym j (fun v => a (f₀ (twig x v))) (xx x) 1 s :=
  Gauge.Sym.comp (g := a) (by simpa only [comp_apply, twig_x]) hf.fits_one

/-- Transverse column estimates through composition: one
extra compact derivative on the outside map. -/
lemma twig_pd_comp {I : Type} [Fintype I] [Axes E I] {a : ℋ (E → F)}
    (hf : UCAt ⊤ f₀ x) (hd : ordinary.Drift 2 (f₀ ∘ twig x) (xx x) 1 1)
    (ha : ordinary.Sym 3 a (f₀ x) 1 1)
    (i : Fin 4) (hi : ordinary.Sym 2 (pd i f₀ ∘ twig x) (xx x) 1 s) :
    ordinary.Sym 2 (pd i (a ∘ f₀) ∘ twig x) (xx x) 1 s := by
  have hb := twig_comp hd (ha.drift.fderiv_one (by decide))
  refine ((hb.eval hi).mono (by simp only [one_mul]; exact .refl)).congr ?_
  have hu := hf 1 le_top
  have hv := ha.uc 1 (by decide)
  evt [hu, hv]
  filter_upwards [(twig_cont x).eventually hu.ev_nat,
    (twig_cont x).eventually (hu.continuousAt.eventually hv.ev_nat)] with v huv hvv
  exact pd_chain _ (hvv.diff le_rfl) (huv.diff le_rfl)

end

namespace Late

abbrev sheetIn (D : Reed n) (A : ℋ Rail) (σ : ℋ (X n → Seed)) : ℋ (X 4 → Port × Extra) :=
  fun z => (tag A σ D.p z, sailcloth σ D.p z)

variable [Ladder] (h : Late D A σ x)
include h

lemma sheet_column (i : Fin 4) (hi : i ≠ 0) :
    ordinary.Sym ⊤ (pd i (sheetIn D A σ) ∘ twig x) (xx x) 1 1 := by
  refine flat_column h.roof_path.compact.drift_one i ?_
  evt []
  intro v r
  apply Prod.ext
  · rfl
  have hx (a b : X 4) : xx (a + b) = xx a + xx b := rfl
  simp [sailcloth, hx, hi.symm, twig, ixt_zero, dotProduct_add]

variable [Steering]

/-- Late: good compact jets for embedding columns (except
label-direction column). Work through the roof inside the ride.
That's why the roof needs a couple of extra compact derivatives. -/
lemma column_compact (i : Fin 4) (hi : i ≠ 0) :
    ordinary.Sym 2 (pd i (emb D A σ D.p) ∘ twig x) (xx x) 1 1 := by
  let r : ℋ (Port × Extra → X 4) :=
    fun y => roof (D.plot A D.p) y.1.1 y.1.2 y.2
  have hc : ordinary.Sym 3 r (sheetIn D A σ x) 1 1 :=
    (h.sample.roof_solid h.extra).compact
  have hu : UCAt ⊤ (sheetIn D A σ) x := (slice_uc h.roof_path.high.uc :)
  refine (twig_pd_comp hu (twig_drift hu fun j =>
    (h.sheet_column _ (tx_ne_zero j)).lower le_top) hc i
    ((h.sheet_column i hi).lower le_top)).congr ?_
  evt []
  have : emb D A σ D.p = r ∘ sheetIn D A σ := funext fun _ => (roof_eq ..).symm
  rw [this]

end Late

/-! ## Weight bookkeeping -/

def weightD (a : Rail) (x : X 4) (e : ℝ) := a.c.s.d (x 3) ^ e

section
omit [Epoch]
variable (a : Rail) (z : X 4)

lemma wd_add (e f : ℝ) : weightD a z (e + f) = weightD a z e * weightD a z f :=
  Real.rpow_add (Real.exp_pos _) ..

lemma wd_zero : weightD a z 0 = 1 := Real.rpow_zero _

lemma wd_H (e f : ℝ) :
    weightD a z e * weightD a z f / a.c.s.d (z 3) = weightD a z (f + (e - 1)) := by
  rw [← wd_add, show f + (e - 1) = e + f - 1 by ring]
  unfold weightD Span.d
  rw [Real.rpow_sub (Real.exp_pos _), Real.rpow_one]

lemma wd_V (u e : ℝ) :
    u / weightD a z e = weightD a z (-e) * u := by
  unfold weightD Span.d
  rw [Real.rpow_neg (Real.exp_pos _).le, div_eq_inv_mul]

lemma det_weighted (l r : X 4) (P : Mat 4) :
    Mat.det (fun i k => weightD a z (r k + l i) * P i k) =
      weightD a z ((∑ k, r k) + ∑ i, l i) * P.det := by
  have sum (g : X 4) : weightD a z (∑ i, g i) = ∏ i, weightD a z (g i) :=
    Real.rpow_sum_of_pos (Real.exp_pos _) ..
  simp only [wd_add, sum, mul_assoc, Mat.det]
  rw [← Matrix.det_mul_column, ← Matrix.det_mul_row]
  rfl

end

lemma Ready.stamp_weight [Ladder] (h : Ready D A) (e : ℝ) :
    Stamp D A x j (fun _ z => weightD A z e) (weightD A x e) := by
  have aux {c : ℋ (X 4)} {k : ℕ∞} (hc : K.g.Dom (1 : ℋ ℝ) (c 3)) :
      K.g.Sym k (fun z : X n × X 4 => weightD A z.2 e) (D.p, x)
        (Sum.elim (tab D A x) c) (weightD A x e) Mask.simple.left := by
    let L : ℝ →L[ℝ] ℝ := (e * rates.κ) • ContinuousLinearMap.id ℝ ℝ
    have eqn [Cur] (z : X 4) : weightD A z e = Real.exp (L (z 3)) := by
      unfold weightD Span.d
      rw [h.κ_eq, ← Real.exp_mul]
      congr 1
      change _ = e * rates.κ * z 3
      ring
    simp only [eqn]
    refine Gauge.Drift.exp ?_ .refl
    exact (Gauge.Drift.coord_self (Sum.inr 3) (by simpa)).clm L
  exact ⟨⟨aux h.coupon, aux h.toll_one⟩, Gauge.Sym.const (a := weightD A x e) .refl⟩

lemma Stamp.wzero (hf : Stamp D A x j f 1) : Stamp D A x j f (weightD A x 0) := by
  simpa only [wd_zero]

abbrev gainD (A : ℋ Rail) (x : ℋ (X 4)) : ℋ ℝ := weightD A x liftGain

namespace Ready
variable (h : Ready D A) (ht : Rail.Reach A (x 3))
include h ht

lemma mul_weight [Ladder] {f : ℋ (X n → X 4 → ℝ)} {e : ℝ}
    (hf : Stamp D A x j f (weightD A x e)) (d : ℝ) {r : ℝ} (hr : r ≤ d + e) :
    Stamp D A x j (fun q z => weightD A z d * f q z) (weightD A x r) :=
  ((h.stamp_weight d).mul hf).mono (by
    simp_rw [← wd_add]
    exact h.charge ht hr)

omit ht in
lemma lift_bd : 0 < liftGain ∧ liftGain ≤ 0.03 := by
  change 0 < 0.3 * rates.α 0 ∧ 0.3 * rates.α 0 ≤ 0.03
  price only [h.good.α_range 0]

lemma gain_cost : ordinary.Dom (gainD A x) 1 :=
  h.power ht h.lift_bd.1.le

end Ready

/-! ## Outputs and late estimates -/

def qExp : X 4 := ixt 0 (fun i => 0.5 - rates.α i) 0
def vExp : X 4 := ixt 0 rates.α 0

abbrev Gh (D : Reed n) (A : ℋ Rail) (σ : ℋ (X n → Seed)) : ℋ (X n → X 4 → Mat 4) :=
  fun q => ScaleGeom.gOf (tape D A σ q)

abbrev Vh (D : Reed n) (A : ℋ Rail) (σ : ℋ (X n → Seed)) : ℋ (X n → X 4 → Mat 4) :=
  fun q => ScaleGeom.vOf A.c.s (tape D A σ q)

abbrev Hh (D : Reed n) (A : ℋ Rail) (σ : ℋ (X n → Seed)) : ℋ (X n → X 4 → Mat 4) :=
  fun q => ScaleGeom.hOf A.c.s (tape D A σ q)

lemma Ready.H_weight (h : Ready D A) [Cur] (q : X n) (z : X 4) :
    Hh D A σ q z = fun i k =>
      weightD A z (qExp k + (qExp i - 1)) *
        (Gh D A σ q z).pull (jac (emb D A σ q) z) i k := by
  have e (i) : ixt 1 (A.c.s.ti (z 3)) 1 i = weightD A z (qExp i) := by
    cases i using tx_cases <;>
      simp [qExp, weightD, ixt_zero, ixt_last, ixt_tx, Span.ti, h.α_eq]
  funext i k
  unfold Hh ScaleGeom.hOf ScaleGeom.H
  dsimp only
  rw [e, e, wd_H]
  rfl

lemma Ready.V_weight (h : Ready D A) [Cur] (q : X n) (z : X 4) (i k) :
    Vh D A σ q z i k = weightD A z (-vExp k) * jac (emb D A σ q) z i k := by
  have e : ScaleGeom.columnWeight A.c.s z k = weightD A z (vExp k) := by
    cases k using tx_cases <;>
      simp [ScaleGeom.columnWeight, vExp, weightD, ixt_zero, ixt_last, ixt_tx, h.α_eq]
  unfold Vh ScaleGeom.vOf ScaleGeom.V
  rw [e, wd_V]
  rfl

omit [Epoch] in
lemma pull_expand (M P : Mat 4) (i k) :
    M.pull P i k = ∑ a, ∑ b, P a i * (M a b * P b k) := by
  simp_rw [← Finset.mul_sum]
  rfl

/-- Common bounds needed inside and outside the tail. -/
structure Flew (D : Reed n) (A : ℋ Rail) (σ : ℋ (X n → Seed)) (x : ℋ (X 4)) : Prop where
  h : Stamp D A x 0 (Hh D A σ) 1
  v : Stamp D A x 0 (Vh D A σ) 1
  det : ordinary.Dom (1 : ℋ ℝ) (Hh D A σ D.p x).det
  tt : Stamp D A x 2 (fun q z => Hh D A σ q z 3 3) (gainD A x)
  tA (i : Fin 2) : Stamp D A x 2 (fun q z => Hh D A σ q z 3 (tx i)) (gainD A x)

namespace Late
variable (h : Late D A σ x) (hx : Box A x)
include h

lemma weight_cmp (e f : ℝ) : ordinary.Dom (weightD A x e) (weightD A x f) := by
  have ht := h.room.reach
  unfold weightD
  dominance +defeq only [h.depth ht, h.depth_lo h.time_bd, Ready.d_pos A (x 3)]

lemma weight_unit (e : ℝ) : ordinary.Dom (1 : ℋ ℝ) (weightD A x e) := by
  simpa only [wd_zero] using h.weight_cmp 0 e

variable [Ladder]

lemma weight_stamp (e : ℝ) : Stamp D A x j (fun _ z => weightD A z e) 1 :=
  (h.stamp_weight e).mono (by simpa only [wd_zero] using h.weight_cmp e 0)

variable [Steering]
include hx

lemma column_stamp (i : Fin 4) (hj : j ≤ 2) (hz : i = 0 → j = 0) :
    Stamp D A x j (fun q => pd i (emb D A σ q)) 1 := by
  have hf := h.toRide.fast hx
  have hp := h.stroke_fast h.room.reach le_rfl hf i
  by_cases hi : i = 0
  · rw [hz hi]
    apply hp.stamp_zero
    have := hf.wind.p1 le_rfl i
    simp only [Pi.one_apply, mul_one] at this
    exact this
  · exact ⟨hp, (h.column_compact i hi).lower hj⟩

lemma metric_stamp : Stamp D A x 2 (Gh D A σ) 1 := by
  have hp := h.toRide.topcoat hx (fun _ _ _ _ g => g.metric) [] (by decide)
  have hu : UCAt ⊤ (emb D A σ D.p) x := slice_uc (h.toRide.fast hx).high.uc
  exact ⟨hp, twig_comp (twig_drift hu (fun i => h.column_compact _ (tx_ne_zero i)))
    (h.gear.metric.low.lower (by decide))⟩

lemma h_stamp (i k : Fin 4) (hj : j ≤ 2) (hi : i = 0 → j = 0) (hk : k = 0 → j = 0) :
    Stamp D A x j (fun q z => Hh D A σ q z i k) 1 := by
  have eqn [Cur] := h.H_weight (σ := σ)
  have gi := h.column_stamp hx i hj hi
  have gk := h.column_stamp hx k hj hk
  have hg := (h.metric_stamp hx).lower hj
  simp only [eqn, pull_expand]
  exact (h.weight_stamp _).mul_left (.sum fun a => .sum fun b =>
    (gi.apply a).mul_left ((hg.entry a b).mul_left (gk.apply b)))

lemma flew : Flew D A σ x where
  h := .pi fun i => .pi fun k => h.h_stamp hx i k (by decide) (fun _ => rfl) (fun _ => rfl)
  v := .pi fun i => .pi fun k => by
    have eqn [Cur] := h.V_weight (σ := σ)
    simp only [eqn]
    exact (h.weight_stamp _).mul_left ((h.column_stamp hx k (by decide) (fun _ => rfl)).apply i)
  tt := (h.h_stamp hx 3 3 le_rfl (by simp) (by simp)).mono (h.weight_unit _)
  tA i := (h.h_stamp hx 3 (tx i) le_rfl (by simp)
    (fun he => (tx_ne_zero i he).elim)).mono (h.weight_unit _)
  det := by
    have eqn [Cur] := h.H_weight (σ := σ)
    have hg : ordinary.Dom (1 : ℋ ℝ) (Gh D A σ D.p x).det := h.gear.compact.1
    simp only [eqn, det_weighted _ _ (fun i => qExp i - 1) qExp, Mat.det_pull]
    dominance only [h.weight_unit ((∑ i, qExp i) + ∑ i, (qExp i - 1)), hg, h.det]

end Late

/-! ## Columns of the unfolded sheet -/

lemma Look.xx_stamp [Ladder] (h : Look D A σ x) :
    Stamp D A x j (fun _ => xx) 1 := by
  have hg := h.xx_glide h.berth
  refine ⟨h.polish_solid h.room.reach hg.toSolid, ?_⟩
  simp only [twig, xx_ixt]
  exact Gauge.Drift.id.sym hg.compact.val

lemma Ready.flat_stroke [Ladder] (h : Ready D A) (ht : Rail.Reach A (x 3))
    (hf : (here D A x).Glide D.R f s) (i : Fin 4)
    (he : Ev (∀ (v : X 2) (r : ℝ),
      f D.p (twig x v + r • StableAttractors.axis (X 4) i) - f D.p (twig x v) =
        f D.p (x + r • StableAttractors.axis (X 4) i) - f D.p x)) :
    Stamp D A x j (fun q => pd i (f q)) s :=
  ⟨h.stroke_glide ht hf i, (flat_column hf.compact.drift i he).lower le_top⟩

/-- Jacobian of the unfolded sheet `front` (before reweighting). -/
abbrev spars (D : Reed n) (A : ℋ Rail) (σ : ℋ (X n → Seed)) : ℋ (X n → X 4 → Mat 4) :=
  fun q => jac (front D A σ q)

omit [Epoch] in
lemma tx_ne {i : Fin 4} (hi : i = 0 ∨ i = 3) (l : Fin 2) : tx l ≠ i := by
  rcases hi with rfl | rfl
  · exact tx_ne_zero _
  · exact tx_ne_last _

namespace Early
variable [Ladder] [Steering] (h : Early D A σ x)
include h

lemma front_diff :
    Ev (∀ᶠ z : X n × X 4 in 𝓝 (D.p, x),
      DifferentiableAt ℝ (front D A σ z.1) z.2) :=
  slice_diff h.fast.high.uc

lemma spars_time (i : Fin 4) :
    Ev (∀ᶠ z : X n × X 4 in 𝓝 (D.p, x),
      spars D A σ z.1 z.2 0 i = if 3 = i then 1 else 0) :=
  h.front_diff.mono fun hu => hu.mono fun _ hd =>
    time_column hd (Eventually.of_forall (front_clock D A σ _)) i

/-- Strong decay in the screen × longitudinal block. -/
lemma lateral_stroke (i : Fin 4) (hi : i = 0 ∨ i = 3) (l : Fin 2) :
    Stamp D A x j (fun q z => spars D A σ q z l.succ.succ i)
      (weightD A x 0.8) := by
  have he := h.front_diff
  have hs := slice_diff h.lateral.high.uc
  refine ((h.flat_stroke h.room.reach h.lateral i
    (Ev.all (fun _ _ => rfl))).apply l).congr ?_
  evt [he, hs]
  filter_upwards [he, hs] with z hf hd
  simp only [uncurry]
  change pd i (front D A σ z.1) _ _ = _
  rw [← pd_apply i hf, ← pd_apply i hd]
  refine same_stroke (differentiableAt_pi.mp hf _) (differentiableAt_pi.mp hd _) i ?_
  simp [leeway, tx_ne hi]

lemma spars_strut (i : Fin 2) :
    Ev (∀ᶠ z : X n × X 4 in 𝓝 (D.p, x), pd (tx i) (front D A σ z.1) z.2 =
      strut (ping D A σ z.1 z.2) (StableAttractors.axis (X 2) i)) :=
  h.front_diff.mono fun hf => hf.mono fun _ hd => strut_column hd _

lemma spars_transverse (i l : Fin 2) :
    Ev (∀ᶠ z : X n × X 4 in 𝓝 (D.p, x),
      spars D A σ z.1 z.2 l.succ.succ (tx i) = if l = i then 1 else 0) := by
  have he := h.spars_strut i
  evt [he]
  filter_upwards [he] with z hz
  change pd (tx i) (front D A σ z.1) _ _ = _
  rw [hz, strut_apply]
  simp [X.cons]

lemma strut_stamp :
    Stamp D A x j (fun q z => strut (ping D A σ q z)) 1 := by
  refine ⟨h.polish_solid h.room.reach h.struts.toSolid, ?_⟩
  exact Gauge.Sym.const h.struts.compact.val

lemma spars_screen (i : Fin 2) :
    Stamp D A x j (fun q => pd (tx i) (front D A σ q)) 1 := by
  have hi := (h.strut_stamp (j := j)).eval (.const (StableAttractors.axis (X 2) i))
  simp only [one_mul] at hi
  exact hi.congr (h.spars_strut i)

lemma sheet_cross : ordinary.Drift 2 (front D A σ D.p ∘ twig x) (xx x) 1 1 :=
  twig_drift (slice_uc h.fast.high.uc) (fun i => (h.spars_screen i).compact)

lemma ping_vel :
    Stamp D A x j (fun q => pd 3 (ping D A σ q)) (gainD A x) := by
  have he := slice_diff h.motion.high.uc
  have hp := slice_diff h.phase.high.uc
  refine (h.flat_stroke h.room.reach h.motion 3 (Ev.all (fun _ _ => rfl))).congr ?_
  evt [he, hp]
  filter_upwards [he, hp] with z hj hf
  exact same_stroke hf hj 3 (by simp [jog])

omit [Ladder] in
lemma pin_ok :
    ordinary.Dom (1 : ℋ ℝ) ((ping D A σ D.p x).2 0) :=
  h.sample.compact

lemma push_stamp {v : ℋ (X n → X 4 → Wind)} (hv : Stamp D A x j v s)
    (g : Wind → E) (hg : ∀ {w : Wind}, w.2 0 ≠ 0 → ∀ᶠ y in 𝓝 w, CAt ⊤ g y) :
    Stamp D A x j (fun q z => fderiv ℝ g (ping D A σ q z) (v q z)) s := by
  have hs := h.phase.toSolid.smooth (fderiv ℝ g) (by
    intro w hw
    have hc : ContinuousAt (fun w : Wind => w.2 0) w := by fun_prop
    have hn : w.2 0 ≠ 0 := cv_ne (hw.post hc) h.pin_ok
    filter_upwards [hg hn] with z hz
    exact hz.fderiv_right (by simp))
  have hm : Stamp D A x j (fun q z => fderiv ℝ g (ping D A σ q z)) 1 :=
    ⟨h.polish_solid h.room.reach hs, Gauge.Sym.const hs.compact.val⟩
  simpa only [one_mul] using hm.eval hv

/-- Capture small derivatives of ping (`i` longitudinal) as
small entries also in the null row of the Jacobian. Differentiate
the affine-in-transverse formula for that component. -/
lemma spars_null (i : Fin 4) (hi : i = 0 ∨ i = 3)
    (hp : Stamp D A x j (fun q => pd i (ping D A σ q)) s) :
    Stamp D A x j (fun q z => spars D A σ q z 1 i) s := by
  have hb := ((h.push_stamp hp strut strut_smooth).eval h.xx_stamp).apply 1
  simp only [mul_one] at hb
  let L : Wind →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)
  refine ((hp.clm L).add hb).congr ?_
  have hu := h.front_diff
  have hv := slice_diff h.phase.high.uc
  have hc := h.phase.high.uc.continuous
  have hn : Ev ((ping D A σ D.p x).2 0 ≠ 0) := by dominance only [h.pin_ok]
  evt [hu, hv, hc, hn]
  filter_upwards [hu, hv, hc.eventually (strut_smooth hn)] with z hf hd hs
  simp only [uncurry]
  -- The pointwise identity: differentiate along a line at r, where xx is constant.
  let r := z.2
  let P := ping D A σ z.1
  let R : (X 2 →L[ℝ] X 4) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.apply ℝ (X 4) (xx r))
  let J : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  refine (J.hasFDerivAt.comp_hasDerivAt 0 (stroke_line hf i)).unique ?_
  change DifferentiableAt ℝ P r at hd
  change CAt ⊤ strut (P r) at hs
  have dg := stroke_line hd i
  have ds := (hs.diff le_top).hasFDerivAt.comp_hasDerivAt_of_eq 0 dg (by simp)
  refine ((L.hasFDerivAt.comp_hasDerivAt _ dg).add
    (R.hasFDerivAt.comp_hasDerivAt _ ds)).congr_of_eventuallyEq ?_
  refine Eventually.of_forall fun t => ?_
  let y := r + t • StableAttractors.axis (X 4) i
  change X.cons (y 3) (P y).1 1 + strut (P y) (xx y) 1 =
    L (P y) + R (strut (P y))
  have ex : xx y = xx r := by
    ext l
    simp [xx, y, tx_ne hi]
  rw [ex]
  rfl

end Early

/-! ## The two scaled change-of-chart matrices

For H and V respectively:

* `sweep` reweights by the parabolic scales.
* `windup` reweights by the physical column scales.
-/

def qCom : X 4 := X.cons 0 (X.cons 0 (fun i => 0.5 - rates.α i))
def vCom : X 4 := X.cons 0 (X.cons 1 rates.α)

def marker : Fin 4 → Fin 4 := ixt 1 (fun i => i.succ.succ) 0

def sweep (D : Reed n) (A : ℋ Rail) (σ : ℋ (X n → Seed)) :
    ℋ (X n → X 4 → Mat 4) :=
  fun q z i k => weightD A z (qExp k - qCom i) * spars D A σ q z i k

def windup (D : Reed n) (A : ℋ Rail) (σ : ℋ (X n → Seed)) :
    ℋ (X n → X 4 → Mat 4) :=
  fun q z i k => weightD A z (vCom i - vExp k) * spars D A σ q z i k

def target : Mat 4 := fun i k => if k ≠ 0 ∧ i = marker k then 1 else 0

/-- At row `i` and column `k`: `sweep` bounded and decays
except possibly on a permutation matrix, `windup` agrees with that
matrix (zeroth column omitted) up to decay. All with transverse jets. -/
structure Shift (D : Reed n) (A : ℋ Rail) (σ : ℋ (X n → Seed)) (x : ℋ (X 4))
    (i k : Fin 4) : Prop where
  base : Stamp D A x 2 (fun q z => sweep D A σ q z i k) 1
  side : i ≠ marker k → Stamp D A x 2 (fun q z => sweep D A σ q z i k) (gainD A x)
  error : Stamp D A x 2 (fun q z => windup D A σ q z i k - target i k) (gainD A x)

omit [Epoch] in
lemma com_cases {motive : Fin 4 → Prop} (i : Fin 4)
    (time : motive 0) (null : motive 1)
    (screen : ∀ j : Fin 2, motive j.succ.succ) : motive i :=
  Fin.cases time (fun i => Fin.cases null screen i) i

namespace Shift

lemma exact_column {i k : Fin 4}
    (he : Ev (∀ᶠ z : X n × X 4 in 𝓝 (D.p, x), spars D A σ z.1 z.2 i k = target i k)) :
    Shift D A σ x i k := by
  have rwts (a : Rail) (z : X 4) :
      weightD a z (qExp k - qCom i) * target i k = target i k ∧
      weightD a z (vCom i - vExp k) * target i k = target i k := by
    unfold target
    split
    · rename_i h
      rcases h with ⟨hk, rfl⟩
      cases k using tx_cases with
      | zero => contradiction
      | _ =>
        simp [qExp, qCom, vCom, vExp, marker, ixt_tx, ixt_last, X.cons, wd_zero]
    · simp
  have hc : Ev (∀ᶠ z : X n × X 4 in 𝓝 (D.p, x), sweep D A σ z.1 z.2 i k = target i k) := by
    evt [he]
    filter_upwards [he] with z hz
    rw [sweep, hz, (rwts A z.2).1]
  constructor
  · exact (Stamp.const (target i k)).congr hc
  · intro h
    refine Stamp.zero.congr ?_
    have : target i k = 0 := by simp [target, h]
    rw [this] at hc
    exact hc
  · refine Stamp.zero.congr ?_
    evt [he]
    filter_upwards [he] with z hz
    simp only [uncurry, windup, hz, (rwts A z.2).2, sub_self]

end Shift

namespace Early
variable [Ladder] (h : Early D A σ x)
include h

lemma off (i k : Fin 4) {e : ℝ}
    (hp : Stamp D A x 2 (fun q z => spars D A σ q z i k) (weightD A x e))
    (hs : liftGain ≤ qExp k - qCom i + e)
    (hw : liftGain ≤ vCom i - vExp k + e)
    (hz : target i k = 0) :
    Shift D A σ x i k := by
  have hs' := h.mul_weight h.room.reach hp _ hs
  exact ⟨hs'.mono (h.gain_cost h.room.reach), fun _ => hs',
    by simp only [hz, sub_zero]; exact h.mul_weight h.room.reach hp _ hw⟩

variable [Steering]

/-- Sparsity proposition for the two scaled Jacobians.
Row cases:
* time row is exact;
* screen rows use the screen identity and lateral gain;
* in null row the reweighting kills screen entries; `ping_vel`
  and `spars_null` kill the time column. In column zero
  we only need decay on the `windup` side (there via the weight). -/
lemma shifted (i k : Fin 4) : Shift D A σ x i k := by
  have hr := h.lift_bd
  cases i using com_cases with
  | time =>
    apply Shift.exact_column
    have he : target 0 k = if 3 = k then 1 else 0 := by
      fin_cases k <;> rfl
    rw [he]
    exact h.spars_time _
  | screen i =>
    cases k using tx_cases with
    | tx k =>
      apply Shift.exact_column
      have he : target i.succ.succ (tx k) = if i = k then 1 else 0 := by
        fin_cases i <;> fin_cases k <;> rfl
      rw [he]
      exact h.spars_transverse k i
    | zero | last =>
      have ha := h.range i
      refine h.off _ _ (h.lateral_stroke _ (by simp) i) ?_ ?_ ?_
      · change liftGain ≤ 0 - (0.5 - rates.α i) + 0.8
        price only [hr, ha]
      · change liftGain ≤ rates.α i - 0 + 0.8
        price only [hr, ha]
      · rfl
  | null =>
    cases k using tx_cases with
    | tx k =>
      have ha := h.range k
      refine h.off _ _ ((h.spars_screen k).apply 1).wzero ?_ ?_ ?_
      · rw [qExp, ixt_tx]
        change liftGain ≤ 0.5 - rates.α k - 0 + 0
        price only [hr, ha]
      · rw [vExp, ixt_tx]
        change liftGain ≤ 1 - rates.α k + 0
        price only [hr, ha]
      · fin_cases k <;> rfl
    | last =>
      refine h.off _ _ (h.spars_null 3 (.inr rfl) h.ping_vel) ?_ ?_ rfl
      · change liftGain ≤ 0 - 0 + liftGain
        simp
      · change liftGain ≤ 1 - 0 + liftGain
        linarith only
    | zero =>
      have hc := h.spars_null 0 (.inl rfl) (h.flat_stroke (j := 2) h.room.reach h.phase 0
        (Ev.all (fun _ _ => rfl)))
      constructor
      · simp only [sweep, show qExp 0 = qCom 1 from rfl, sub_self, wd_zero, one_mul]
        exact hc
      · exact fun he => (he rfl).elim
      · simp only [show target 1 0 = 0 from rfl, sub_zero]
        exact h.mul_weight h.room.reach hc.wzero (1 - 0) (by price only [hr])

end Early

/-! ## Estimates via the two factorizations -/

namespace Early
abbrev model (D : Reed n) (A : ℋ Rail) (σ : ℋ (X n → Seed)) :
    ℋ (X n → X 4 → Mat 4) :=
  fun q z => A.model (D.L q) (front D A σ q z)

abbrev columns (D : Reed n) (A : ℋ Rail) (σ : ℋ (X n → Seed)) :
    ℋ (X n → X 4 → Mat 4) :=
  fun q z => A.columns (D.L q) (front D A σ q z)

variable [Ladder] [Steering] (h : Early D A σ x)
include h

lemma h_factor :
    Ev (∀ᶠ z : X n × X 4 in 𝓝 (D.p, x),
      Hh D A σ z.1 z.2 = (model D A σ z.1 z.2).pull (sweep D A σ z.1 z.2)) := by
  have hj := h.jac_eq
  have he := h.unfold_germ
  evt [hj, he]
  filter_upwards [hj, he] with ⟨q, z⟩ hj he
  have w (i) : A.q (z 3) i = weightD A z (qCom i) := by
    cases i using com_cases <;>
      simp [qCom, Rail.q, weightD, X.cons, Span.ti, h.α_eq]
  have e (a b) : model D A σ q z a b =
      weightD A z (qCom b + (qCom a - 1)) *
        (Gh D A σ q z).pull (jac (refold D A q) (front D A σ q z)) a b := by
    have g : Gh D A σ q z =
        (D.base A q).metric (refold D A q (front D A σ q z)) :=
      congrArg (D.base A q).metric he
    simp only [model, Rail.model, front_clock, w, g]
    rw [wd_H]
    rfl
  rw [h.H_weight, hj, Mat.pull_mm]
  funext i k
  rw [pull_expand, pull_expand (model _ _ _ _ _)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [e, show qExp k + (qExp i - 1) =
    (qExp i - qCom a) + ((qCom b + (qCom a - 1)) + (qExp k - qCom b)) by ring,
    wd_add, wd_add _ _ _ (qExp k - qCom b)]
  unfold sweep spars
  ac_rfl

lemma v_factor :
    Ev (∀ᶠ z : X n × X 4 in 𝓝 (D.p, x),
      Vh D A σ z.1 z.2 = (columns D A σ z.1 z.2).mm (windup D A σ z.1 z.2)) := by
  have hj := h.jac_eq
  evt [hj]
  filter_upwards [hj] with ⟨q, z⟩ hj
  have w (i) : A.columnScale (z 3) i = weightD A z (vCom i) := by
    cases i using com_cases with
    | time => exact (wd_zero _ _).symm
    | null => rfl
    | screen i => fin_cases i <;> rfl
  funext i k
  rw [h.V_weight, hj]
  change _ * (∑ b, _) = ∑ b, _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [columns, Rail.columns, windup, spars, front_clock, w, refold]
  rw [wd_V, show -vExp k = -vCom b + (vCom b - vExp k) by ring, wd_add]
  ac_rfl

lemma coat (hf : D.Coating A (x 3) (front D A σ D.p x) f s) :
    Stamp D A x 2 (fun q z => f q (front D A σ q z)) s :=
  ⟨h.polish_coated rig_pen hf.high h.fast h.fits,
    twig_comp h.sheet_cross (hf.low.lower (by decide))⟩

lemma model_stamp : Stamp D A x 2 (model D A σ) 1 :=
  h.coat h.gear.model

lemma h_stamp : Stamp D A x 2 (Hh D A σ) 1 := by
  have S : Stamp D A x 2 (sweep D A σ) 1 :=
    .pi fun i => .pi fun k => (h.shifted i k).base
  have St : Stamp D A x 2 (fun q z => (sweep D A σ q z).tp) 1 :=
    .pi fun i => .pi fun k => S.entry k i
  have hp := St.mm (h.model_stamp.mm S)
  simp only [one_mul] at hp
  exact hp.congr h.h_factor

/-- Fading slots transfer: for a pair such that the permutation
would pick a fading slot of the model, get decay here too. -/
lemma h_gain (i k : Fin 4) (he : Reed.Fading (marker i) (marker k)) :
    Stamp D A x 2 (fun q z => Hh D A σ q z i k) (gainD A x) := by
  refine Stamp.congr (f := fun q z =>
    (model D A σ q z).pull (sweep D A σ q z) i k) ?_
    (h.h_factor.mono fun h' => h'.mono fun _ hy => congrArg (fun m : Mat 4 => m i k) hy)
  simp_rw [pull_expand]
  refine Stamp.sum fun a => Stamp.sum fun b => ?_
  have hm := h.model_stamp.entry a b
  by_cases ha : a = marker i
  · refine (h.shifted a i).base.mul_left ?_
    by_cases hb : b = marker k
    · subst a b
      exact (h.coat (h.gear.model_slot he)).mul_right (h.shifted _ _).base
    · exact hm.mul_left ((h.shifted _ _).side hb)
  · exact ((h.shifted a i).side ha).mul_right (hm.mul_left (h.shifted _ _).base)

lemma columns_stamp : Stamp D A x 2 (columns D A σ) 1 :=
  h.coat h.gear.columns

lemma windup_error :
    Stamp D A x 2 (fun q z => windup D A σ q z - target) (gainD A x) :=
  .pi fun i => .pi fun k => (h.shifted i k).error

lemma v_stamp : Stamp D A x 2 (Vh D A σ) 1 := by
  have hw := (h.windup_error.mono (h.gain_cost h.room.reach)).add (.const target)
  simp only [sub_add_cancel] at hw
  have hp := h.columns_stamp.mm hw
  simp only [one_mul] at hp
  exact hp.congr h.v_factor

end Early

/-- Expected embedding columns at the initial section (zero for the
label-direction column). -/
def reference (D : Reed n) (A : ℋ Rail) : ℋ (X n → X 4 → Mat 4) :=
  fun q z => (A.crossSection (D.L q) (z 3)).mm target

lemma ref_slot [Cur] (q : X n) (z : X 4) (k : Fin 4) :
    (reference D A q z).tp k =
      if k = 0 then 0 else (A.crossSection (D.L q) (z 3)).tp (marker k) := by
  funext i
  change (∑ b, A.crossSection (D.L q) (z 3) i b * target b k) = _
  by_cases hk : k = 0 <;> simp [target, hk]

namespace Early
variable [Ladder] [Steering] (h : Early D A σ x)
include h

/-- Columns comparison, via windup error and the host chart's
own columns comparison. -/
lemma v_error :
    Stamp D A x 2 (fun q z => Vh D A σ q z - reference D A q z) (gainD A x) := by
  have left := h.columns_stamp.mm h.windup_error
  have right := (h.coat h.gear.columns_model).mm (.const target)
  simp only [one_mul] at left
  simp only [front_clock, mul_one] at right
  refine (left.add right).congr ?_
  exact h.v_factor.mono fun h' => h'.mono fun _ hy => by
    simp only [uncurry, hy, reference, Mat.mm_sub, Mat.sub_mm]
    exact (sub_add_sub_cancel _ _ _).symm

omit [Ladder] [Steering] h in
lemma sweep_det [Cur] (q : X n) (z : X 4) :
    (sweep D A σ q z).det = (spars D A σ q z).det := by
  have eu : ∑ i, qCom i = ∑ i, qExp i := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    change _ + 0 + _ + _ = _ + _ + _ + 0
    rw [add_zero, add_zero]
    rfl
  unfold sweep
  simp only [sub_eq_add_neg, det_weighted _ _ (fun i => -qCom i) qExp,
    Finset.sum_neg_distrib, eu, add_neg_cancel, wd_zero, one_mul]

lemma flew : Flew D A σ x where
  h := h.h_stamp.lower (by decide)
  v := h.v_stamp.lower (by decide)
  det := by
    have hg := h.h_factor
    have he : Ev ((Hh D A σ D.p x).det = (model D A σ D.p x).det *
        (jac (front D A σ D.p) x).det ^ 2) := by
      evt [hg]
      have hh := hg.self_of_nhds
      dsimp only at hh
      rw [hh, Mat.det_pull, sweep_det]
    have hm : ordinary.Dom (1 : ℋ ℝ) (model D A σ D.p x).det := h.gear.model_det
    dominance only [he, hm, h.det]
  tt := h.h_gain _ _ ⟨by decide, .inl rfl⟩
  tA i := h.h_gain _ _ (by fin_cases i <;> unfold Reed.Fading <;> decide)

end Early

/-! ## Passing to the scaled geometry inputs -/

variable [Ladder] [Steering]

lemma Ride.flew (h : Ride D A σ) (hx : Box A x) : Flew D A σ x :=
  (h.region hx).elim (·.flew) (·.flew hx)

namespace Stakes
variable (h : Stakes D A σ)
include h

lemma point (hx : On A x) :
    ScaleGeom.Point (D.test A) D.p (tape D A σ) x := by
  have hf := h.flew (On_box hx)
  have hc := h.ambient hx (fun _ _ _ _ g => g.clock) (m := 1) (by decide) (by decide)
  obtain ⟨g, C, _, _, _, hg, he, _⟩ := h.charts (On_box hx)
  have eqn : Ev ((tape D A σ D.p).emb x = C D.p (g D.p x)) := by
    evt [he]; exact he.self_of_nhds
  refine {
    metric := h.ambient hx (fun _ _ _ _ g => g.metric) (by decide) (by decide)
    clock := hc
    settings := h.ambient hx (fun _ _ _ _ g => g.settings) (by decide) (by decide)
    regular := ?_
    g_det := ?_
    timelike := ?_
    emb := (h.fast (On_box hx)).high.uc
    back := h.back x hx
    leftInv := h.left x hx
    rightInv := h.right x hx
    h_compact := hf.h.val
    h_det := hf.det
    v_compact := hf.v.val
    v_time := ?_
    h_high := h.reserve (by decide) hx (fun _ hy => (h.flew hy).h.toPolish)
    v_high := h.reserve (by decide) hx (fun _ hy => (h.flew hy).v.toPolish)
    frame := Ev.all (Eventually.of_forall fun _ => rfl)
  }
  · have hr := hg.regular
    evt [hr, eqn]
    rw [eqn]; exact hr
  · unfold ScaleGeom.gOf ScaleGeom.G
    evrw [eqn]
    exact hg.compact.1
  · dsimp only
    unfold ScaleGeom.gOf ScaleGeom.G
    evrw [eqn]
    exact hg.compact.2
  · let v : ℋ (X 4) := pd 3 (emb D A σ D.p) x
    change ordinary.Dom (1 : ℋ ℝ) ‖(Vh D A σ D.p x).tp 3‖
    have ev [Cur] : (Vh D A σ D.p x).tp 3 = v := ScaleGeom.vOf_t ..
    simp only [ev]
    apply (h.look hx).forward_ok.2.trans
    have hd := hc.low.val.bilinear (show ordinary.Dom v ‖v‖ by dominance) (dotCLM _)
    simp only [one_mul] at hd
    exact hd

section
omit [Steering]

/-- Power saving implies fades (even with a cost R). -/
lemma fades (hf : ∀ x : ℋ (X 4), On A x → Early D A σ x →
      Tall D A x f (gainD A x * D.R)) :
    (D.test A).Fades D.p f := by
  intro x hx ht m
  have hx' := h.on_test hx
  have hu : K.Negl (A.c.s.d (x 3)) := by
    have he : Ev (A.c.s.d (x 3) = A.c.s.d A.c.s.lo) := ht.mono (fun hz => congrArg _ hz)
    dominance only [he, h.goodSpan.lo_deep]
  have he : Frost A (x 3) := by
    unfold Frost
    dominance only [hu]
  have hp := hf x hx' ((h.look hx').winter he)
  have hg : K.g.Dom (gainD A x * D.R) (K.val ^ (-(m : ℤ))) := by
    unfold gainD weightD
    dominance +defeq only [hu, h.lift_bd.1, Ready.d_pos A (x 3), h.cost]
  refine (hp.mono hg).cost (Weaker.split ?_ (.refl _))
  intro i
  change K.g.Dom (salt ^ (rig / 2) * D.pc (x 3 + A.c.center) i) (D.pc (x 3 + A.c.center) i)
  unfold rig salt
  dominance +defeq only

lemma fades' (hf : ∀ x : ℋ (X 4), On A x → Early D A σ x →
      Tall D A x f (gainD A x)) :
    (D.test A).Fades D.p f :=
  h.fades fun x hx he => (hf x hx he).mono (by dominance only [h.coupon])

end

omit h in
lemma v_gap (he : Early D A σ x) (i : Fin 4) :
    Tall D A x (fun q z => (Vh D A σ q z).tp i - (reference D A q z).tp i) (gainD A x) :=
  Gauge.Sym.pi fun k => (he.v_error.entry k i).high

omit h in
lemma first_col (he : Early D A σ x) :
    Tall D A x (fun q z => (Vh D A σ q z).tp 0) (gainD A x) := by
  have hr [Cur] := ref_slot (D := D) (A := A)
  simpa only [hr, ↓reduceIte, sub_zero] using v_gap he 0

/-- Also ∂u V fades because V agrees with our reference (which doesn't
depend on u), modulo an error fading through jets. -/
lemma dv : (D.test A).Fades D.p (fun q => pd 0 (Vh D A σ q)) := by
  refine h.fades (fun x hx he => ?_)
  refine (he.v_error.high.pd_fiber 0 le_top).congr ?_
  have hf := slice_diff he.v_error.high.uc
  have hg := slice_diff he.v_stamp.high.uc
  evt [hf, hg]
  filter_upwards [hf, hg] with z hf hg
  exact same_stroke hg hf 0 (by simp [reference])

lemma geometry : ScaleGeom.Ready (D.test A) D.p (tape D A σ) where
  valid := h.test
  future := by
    obtain ⟨c, hc⟩ := h.pilot.hi.exists_cv
    exact ⟨c + 1, hc.eventually (ge_mem_nhds (lt_add_one c))⟩
  point _ hx := h.point (h.on_test hx)
  axis := by
    refine ⟨liftGain, h.lift_bd.1, fun z hz => ?_⟩
    have hx := h.on_test hz
    have hf := h.flew (On_box hx)
    exact ⟨h.aligned z hx, fun i k => (hf.tA k).transverse [i] (by simp),
      fun i k => hf.tt.transverse [i, k] (by simp)⟩
  faded := {
    v_u := h.fades' fun _ _ he => first_col he
    dv := h.dv
    tt := h.fades' fun _ _ he => he.flew.tt.high
    tA i := h.fades' fun _ _ he => (he.flew.tA i).high
    uu := h.fades' fun _ _ he => (he.h_gain 0 0 ⟨by decide, .inl rfl⟩).high
    uA i := h.fades' fun _ _ he => (he.h_gain 0 (tx i)
      (by fin_cases i <;> unfold Reed.Fading <;> decide)).high
  }

lemma approx_col (i : Fin 4) :
    (D.test A).Fades D.p (fun q z => (reference D A q z).tp i - (Vh D A σ q z).tp i) :=
  h.fades' fun _ _ he => by
    have hg := (v_gap he i).neg
    simp only [uncurry, neg_sub] at hg
    exact hg

end Stakes

end

-- end internal

/-- Apply the scaled geometry to a ride. -/
public theorem Stakes.rigged [Epoch] [Ladder] [Steering] {n : ℕ}
    {D : Reed n} {A : ℋ Rail} {σ : ℋ (X n → Ribbon.Seed)}
    (h : Stakes D A σ) :
    Rigged D A σ := /-impl-/ by
  refine ⟨h.geometry, ?_⟩
  have ha := h.geometry.approx (W := reference D A)
    (G := fun q => ScaleGeom.gOf (tape D A σ q))
    (by simp only [sub_self]; exact fun _ _ _ _ => Gauge.Sym.zero)
    (fun i _ => h.approx_col i)
  have he [Cur] := ref_slot (D := D) (A := A)
  simp only [he] at ha
  exact ha

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck
