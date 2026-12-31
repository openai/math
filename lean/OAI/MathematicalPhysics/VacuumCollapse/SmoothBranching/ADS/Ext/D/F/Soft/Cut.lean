module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Soft.Score
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Case
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Transport of the soft step

Return from the pocket soft calculation to Cartesian tensor fields
(ADS demit). We show that a good linear operation on the pocket
strip induces the desired Cartesian operation. Taper at the lower
end, short-length gain and upper-tail causality / price improvement
are all encoded in a few properties `Seed`. Use the gain to absorb the
small transformation costs.

For a pocket operator the field is effectively only defined on our
strip. However, the support conditions give a good extension to the
whole band. Then use tensor descent (`Case`).

The pocket operator will come later, as will verification of the
linearized equation itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Soft

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

open scoped XPay

open Ultra Set Filter
open Raw (PriceOn)
open scoped ComplexConjugate

-- We keep common section assumptions rather than pruning in each lemma.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Forecast] [Zoom]

variable [ArcTheory] [ElemTheory] [PouchTheory]
variable {p : Frame} [Live p] {u v : K4} {r q : ℝ}

/-! ## Separation from geometry fees -/

theorem room (p : Frame) [Live p] : 1e12*geo p.y ≤ gain p := by
  norm_num
  unfold gain Frame.len Frame.tang
  cases p.act <;> dsimp only <;> xpay p.y.pos []

theorem floor_room (p : Frame) [Live p] : 1e12*geo p.y ≤ p.dfee := by norm_num; xpay p.y.pos []

theorem geo_dfee (p : Frame) [Live p] : 1e3*geo p.y ≤ p.dfee := by norm_num; xpay p.y.pos []

theorem shallow (h : u ∈ zone p) : High (2*geo p.y) (u 2) :=
  (zone_price h).high (by xpay p.y.pos [p.len_bounds])

theorem regular (p : Frame) [Live p] : p.b.Regular (geo p.y) := (valid p).regular

theorem zone_domain (h : u ∈ zone p) : u ∈ Pouch.domain p.b :=
  Case.of_high (regular p) (shallow h)

theorem tile_geo (hr : p.f*10 ≤ r) : tile p r u ⊆ disc (1e3*geo p.y) u := by
  intro v hv
  refine high_pi_iff.mpr fun i => (hv i).mono ?_
  apply (geo_dfee p).trans
  dsimp only
  split
  · exact (dfee_wfee p).trans ((wfee_coarse p).trans hr)
  · exact dfee_tang p

theorem tile_perch (h : u ∈ perch p) (hr : p.f*10 ≤ r) :
    tile p r u ⊆ perch p :=
  fun _ hv => ⟨zone_tile h.1 hr hv, fun e => h.2
    (p.workX_perturb e (((tile_iff.mp hv).1.mono ((wfee_coarse p).trans hr)).sub_symm))⟩

/-! ## Encoding -/

variable {f g : MF} {α : Type} {U : Set K4}

abbrev inDen (p : Frame) (f : MF) : MF :=
  fun u => Case.den.fwd p.b u (f (p.b.pocketChart u))

theorem price_inDen (h : Price q f) : PriceOn (zone p) (q - 1e4*geo p.y) (inDen p f) :=
  fun _ hu => Case.den.price_fwd (regular p) (zone_domain hu) (h _)

theorem Fits.perch_cart (h : Fits p f) (hu : u ∈ perch p) :
    f (p.b.pocketChart u) = 0 :=
  by_contra fun n => hu.2 (Door.level_chart (regular p) (zone_band hu.1) ▸
    show p.workX (p.b.level (p.b.pocketChart u)) from h.supp n)

theorem Fits.perch_in (h : Fits p f) (hu : u ∈ perch p) : inDen p f u = 0 := by
  rw [inDen, h.perch_cart hu, map_zero]

theorem Fits.top_in (h : Fits p f) (a : Top p U)
    (e : ∀ u ∈ U, Price q (f (p.b.pocketChart u))) :
    PriceOn (U ∪ perch p) (q - 1e4*geo p.y) (inDen p f) := by
  rintro u (m|m)
  · exact Case.den.price_fwd (regular p) (zone_domain (a.zone m)) (e u m)
  · rw [h.perch_in m]; exact .zero

theorem Fits.wide_cart (h : Fits p f) (hu : u ∈ zone p) :
    Hol (f ∘ p.b.pocketChart) (tile p (cap p) u) := by
  by_cases e : p.workX (u 2)
  · exact h.wide u e hu.1
  exact (Hol.const 0).congr fun _ m =>
    (h.perch_cart (tile_perch ⟨hu, e⟩ (coarse_cap p) m)).symm

theorem Fits.hol_cart (h : Fits p f) (hu : u ∈ zone p) :
    HolAt f (p.b.pocketChart u) := by
  obtain ⟨g, hg, l⟩ := Stitch.thread (regular p)
    (show 6*geo p.y ≤ cap p + 3*geo p.y by unfold cap; xpay p.y.pos [])
    ((shallow hu).mono (by linarith only [p.geo_pos]))
  rw [add_sub_cancel_right] at l
  refine ⟨_, ((h.wide_cart hu).comp hg (fun _ m => disc_tile p (l _ m).2.2)).congr ?_⟩
  exact fun _ m => congrArg f (l _ m).2.1

theorem Fits.symm_in (h : Fits p f) (u) : (inDen p f u).IsSymm :=
  Case.den.fwd_symm _ _ (h.symm _)

private theorem lifts_chart (p : Frame) [Live p] : LiftsOn p.b.pocketChart (zone p) :=
  (Pouch.rates (regular p)).chart.lifts.mono (fun _ h => zone_domain h)

theorem Fits.thin (h : Fits p f) : Thin p (inDen p f) where
  lifts := Case.den.lifts_fwd (regular p) .id (fun _ hu => zone_domain hu)
    ((lifts_chart p).post h.lifts)
  wide _ hu := Case.den.hol_fwd (regular p) (zone_domain hu) .id
    (fun _ m => tile_geo (coarse_cap p) m) (h.wide_cart hu)
  bound := let ⟨_, b⟩ := h.bounded; ⟨_, price_inDen b⟩

theorem joint_inDen {R} [Reps α R] {f : α → MF}
    (h : Lifts (Function.uncurry f)) :
    LiftsOn (Function.uncurry (inDen p ∘ f)) (univ ×ˢ zone p) :=
  Case.den.lifts_fwd (regular p) LiftsOn.id.snd (fun _ m => zone_domain m.2)
    ((LiftsOn.id.fst.pair ((lifts_chart p).comp LiftsOn.id.snd (fun _ m => m.2))).post h)

theorem uniform_inDen {V : Set α} {f : α → MF}
    (h : ∀ t ∈ V, Fits p (f t)) (b : ∃ q, ∀ t ∈ V, Price q (f t)) :
    Uniform p V (inDen p ∘ f) :=
  ⟨fun t m => (h t m).thin, let ⟨_, e⟩ := b; ⟨_, fun t m => price_inDen (e t m)⟩⟩

def readsCart (p : Frame) (f : K → MF) := fun t => f t ∘ p.b.pocketChart

theorem flows_inDen {u} {f : K → MF} (a : Trip p u r)
    (h : Flows p u r (readsCart p f)) : Flows p u r (inDen p ∘ f) :=
  fun v k => (Case.den.hol_fwd (regular p) (zone_domain a.start) k.arc.hol
    (fun _ m => (k.high₀ a m).mono (geo_dfee p)) (h v k).hol).arc .id fun _ m => m

theorem Sends.flows {u} {f : K → MF} (h : Sends p u r f)
    (g : ∀ t ∈ delta, Fits p (f t)) (a : Probe p u r) :
    Flows p u r (readsCart p f) := by
  intro v k
  rcases k.radial with ⟨x, m, e⟩|e
  · by_cases w : p.workX x
    · rw [uIcc_of_ge (work_bar a.work).le] at m
      exact h _ k.arc k.near (.inl ⟨x, w, m.1, e⟩)
    · refine (Arc.const 0).congr fun t n => ((g t n).perch_cart ⟨k.zone a.trip n, ?_⟩).symm
      rwa [e t n]
  · exact h _ k.arc k.near (.inr e)

/-! ## Decoding -/

/-- Input to the transport result: pocket operation. -/
structure Seed (p : Frame) (C : MF → MF) : Prop where
  grade : Grade p (gain p) C
  shape {f : MF} : Thin p f → ∀ u ∈ zone p,
    (C f u).IsSymm ∧ tt (C f u) = C f u
  taper {f : MF} : Thin p f → ∀ u ∈ zone p,
    u 2 ≤ -p.neg (u 3) → C f u = 0

/-- Extend by zero from the strip. Includes encoding. -/
def cut (p : Frame) (C : MF → MF) (f : MF) : MF :=
  (zone p).indicator (C (inDen p f))

/-- Induced operation on Cartesian fields. -/
def port (p : Frame) (C : MF → MF) (f : MF) : MF :=
  Case.cov.cart p.b (cut p C f)

variable {C : MF → MF}

theorem cut_in (hu : u ∈ zone p) :
    cut p C f u = C (inDen p f) u := indicator_of_mem hu _

theorem cut_out (hu : u ∉ zone p) : cut p C f u = 0 := indicator_of_notMem hu _

theorem Move.neg {d} (m : Move p d) : Move p (-d) := by
  obtain ⟨a, t, h, b⟩ := m
  exact ⟨by simp [a], -t, Geo.Spring.turn_neg h, by simp [b]⟩

namespace Seed

open Geo Rotate

variable (s : Seed p C)
include s

theorem taper_cut (a : Fits p f) (h : u 2 ≤ -p.neg (u 3)) :
    cut p C f u = 0 := by
  by_cases m : u ∈ zone p
  · rw [cut_in m]
    exact s.taper a.thin _ m h
  exact cut_out m

theorem shape_cut (a : Fits p f) (u) :
    (cut p C f u).IsSymm ∧ tt (cut p C f u) = cut p C f u := by
  by_cases m : u ∈ zone p
  · rw [cut_in m]
    exact s.shape a.thin _ m
  rw [cut_out m]
  exact ⟨rfl, Matrix.ext fun _ _ => by simp [tt]⟩

theorem supp_cut (a : Fits p f) (n : cut p C f u ≠ 0) :
    u ∈ zone p ∧ p.workX (u 2) := by
  have m : u ∈ zone p := by_contra fun e => n (cut_out e)
  refine ⟨m, by_contra fun w => n ?_⟩
  rw [cut_in m]
  refine zero_of_price fun q => ?_
  rw [← sub_add_cancel q (gain p)]
  exact s.grade.price a.thin (perch_tail p)
    (fun _ hu => by rw [a.perch_in hu]; exact .zero) _ ⟨m, w⟩

theorem supp (a : Fits p f) {X} (n : port p C f X ≠ 0) :
    X ∈ p.work ∧ ∃ u ∈ zone p, p.b.pocketChart u = X := by
  obtain ⟨u, hu, rfl, v⟩ := Case.cov.cart_supp (regular p) n
  obtain ⟨m, w⟩ := s.supp_cut a v
  refine ⟨?_, _, m, rfl⟩
  change p.workX (p.b.level _)
  rwa [Door.level_chart (regular p) hu]

theorem move_cut {d} (a : Fits p f) (b : Fits p g) (m : Move p d)
    (e : ∀ u ∈ zone p, inDen p f u = inDen p g (u+d)) (u) :
    cut p C f u = cut p C g (u+d) := by
  by_cases h : u ∈ zone p
  · rw [cut_in h, cut_in (m.zone h)]
    exact s.grade.move a.thin b.thin m e _ h
  have k : u+d ∉ zone p := fun k => h (by simpa using m.neg.zone k)
  rw [cut_out h, cut_out k]

variable [StaffTheory]

/-- Deck consistency. -/
theorem deck_cut (a : Fits p f) (hu : u ∈ p.b.pocketBand) (hv : v ∈ p.b.pocketBand)
    (e : p.b.pocketChart u = p.b.pocketChart v) :
    cut p C f u = cut p C f v := by
  have r := regular p
  have b := (Peer.of_chart r hu hv e).symm
  have m : Move p (v-u) := ⟨sub_eq_zero.mpr b.depth, _, b.turn,
    (mul_div_cancel₀ _ r.a.pos.ne').symm⟩
  rw [show v = u+(v-u) by abel]
  apply s.move_cut a a m
  intro w hw
  have h := zone_band hw
  have k := zone_band (m.zone hw)
  have d : p.b.pocketChart (w+(v-u)) = p.b.pocketChart w := by
    have lin : p.b.pocket (w+(v-u)) - p.b.pocket w = p.b.pocket v - p.b.pocket u := by
      funext i
      fin_cases i <;> simp [Ann.pocket, Ann.atDepth] <;> ring
    exact (r.chart_eq (q := p.b.pocket _) (r := p.b.pocket _) k h).mpr
      (lin.symm ▸ (r.chart_eq (q := p.b.pocket _) (r := p.b.pocket _) hv hu).mp e.symm)
  rw [inDen, inDen, Case.den.fwd_deck r k h d, d]

theorem fwd (a : Fits p f) (hu : u ∈ p.b.pocketBand) :
    Case.cov.fwd p.b u (port p C f (p.b.pocketChart u)) = cut p C f u :=
  Case.cov.fwd_cart (regular p) hu fun _ hv => s.deck_cut a hv hu

theorem pull (a : Fits p f) (hu : u ∈ zone p) :
    Pouch.pull p.b (port p C f) u = C (inDen p f) u :=
  (s.fwd a (zone_band hu)).trans (cut_in hu)

theorem at_zone (a : Fits p f) (hu : u ∈ zone p) :
    port p C f (p.b.pocketChart u) = Case.cov.back p.b u (C (inDen p f) u) := by
  rw [← cut_in (C := C) hu, ← s.fwd a (zone_band hu), Case.cov.back_fwd (regular p) (zone_band hu)]

/-! ### Equation-independent properties -/

theorem symm (a : Fits p f) (X) : (port p C f X).IsSymm := by
  by_cases e : port p C f X = 0
  · rw [e]; rfl
  obtain ⟨u, hu, rfl⟩ := (s.supp a e).2
  rw [s.at_zone a hu]
  exact Case.cov.back_symm _ _ (s.shape a.thin _ hu).1

theorem slice_port (a : Fits p f) : slice p (port p C f) := by
  intro u h
  have e : Pouch.pull p.b (port p C f) u = _ :=
    s.fwd a ((valid p).halo_band (p.workX_halo h))
  rw [e]
  exact (s.shape_cut a u).2

theorem taper_port (a : Fits p f) (h : p.workX (u 2)) (k : u 2 ≤ -p.neg (u 3)) :
    port p C f (p.b.pocketChart u) = 0 := by
  have hv := (valid p).halo_band (p.workX_halo h)
  apply Case.cov.fwd_injective (regular p) hv
  rw [s.fwd a hv, s.taper_cut a k, map_zero]

private theorem price_tail (a : Fits p f) (t : Tail p U)
    (b : PriceOn U (q - 1e4*geo p.y) (inDen p f)) (hu : u ∈ U) :
    Price q (port p C f (p.b.pocketChart u)) := by
  rw [s.at_zone a (t.sub hu)]
  exact (Case.cov.price_back (regular p) (zone_domain (t.sub hu))
    (s.grade.price a.thin t b _ hu)).mono (by linarith only [room p, p.geo_pos])

theorem price (a : Fits p f) (b : Price q f) : Price q (port p C f) := by
  intro X
  by_cases e : port p C f X = 0
  · rw [e]; exact .zero
  obtain ⟨u, hu, rfl⟩ := (s.supp a e).2
  exact s.price_tail a (zone_tail p) (price_inDen b) hu

theorem flows_port {u} {f : K → MF} (a : Trip p u r)
    (h : ∀ t ∈ delta, Fits p (f t)) (b : ∃ q, ∀ t ∈ delta, Price q (f t))
    (e : Flows p u r (readsCart p f)) :
    Flows p u r (readsCart p (port p C ∘ f)) := by
  intro v k
  have z := s.grade.flow a (uniform_inDen h b) (flows_inDen a e) v k
  exact ((Case.cov.hol_back (regular p) (zone_domain a.start) k.arc.hol
    (fun _ m => (k.high₀ a m).mono (geo_dfee p)) z.hol).arc .id
      (fun _ m => m)).congr fun _ m => (s.at_zone (h _ m) (k.zone a m)).symm

theorem wide_port (a : Fits p f) (hu : u ∈ zone p) :
    Hol (port p C f ∘ p.b.pocketChart) (tile p (cap p) u) :=
  (Case.cov.hol_back (regular p) (zone_domain hu) .id (fun _ m => tile_geo (coarse_cap p) m)
    ((s.grade.thin a.thin).wide _ hu)).congr fun _ m => (s.at_zone a (tile_zone hu m)).symm

theorem pair_port (a : Fits p f) (b : Fits p g)
    (e : ∀ X i j, conj (f X i j) = g X i j)
    (X) : (port p C f X).map conj = port p C g X := by
  by_cases h : ∃ u ∈ zone p, p.b.pocketChart u = X
  · obtain ⟨u, hu, rfl⟩ := h
    rw [s.at_zone a hu, s.at_zone b hu, ← Case.cov.back_conj]
    refine congrArg _ (Matrix.ext (s.grade.pair a.thin b.thin ?_ _ hu))
    intro v _ i j
    show ((inDen p f v).map conj) i j = _
    have g' (Y) : (f Y).map conj = g Y := Matrix.ext (e Y)
    rw [inDen, inDen, ← Case.den.fwd_conj, g']
  rw [show port p C f X = 0 from by_contra fun n => h (s.supp a n).2,
    show port p C g X = 0 from by_contra fun n => h (s.supp b n).2]
  simp

theorem lin_port {h : MF} (a : Fits p f) (b : Fits p g) (k : Fits p h)
    (x y : KC) (e : h = x • f + y • g) :
    port p C h = x • port p C f + y • port p C g := by
  funext X
  simp only [Pi.add_apply, Pi.smul_apply]
  by_cases hu : ∃ u ∈ zone p, p.b.pocketChart u = X
  · obtain ⟨u, hu, rfl⟩ := hu
    rw [s.at_zone k hu, s.at_zone a hu, s.at_zone b hu, ← map_smul, ← map_smul, ← map_add]
    refine congrArg _ (s.grade.lin k.thin a.thin b.thin x y ?_ hu)
    intro u _
    simp [inDen, e]
  rw [show port p C f X = 0 from by_contra fun n => hu (s.supp a n).2,
    show port p C g X = 0 from by_contra fun n => hu (s.supp b n).2,
    show port p C h X = 0 from by_contra fun n => hu (s.supp k n).2]
  simp

omit s in
private theorem sum_fits (a : Fits p f) (b : Fits p g) : Fits p (f + g) where
  symm X := (a.symm X).add (b.symm X)
  supp := (Function.support_add ..).trans (union_subset a.supp b.supp)
  bounded := by
    obtain ⟨u, k⟩ := a.bounded
    obtain ⟨v, l⟩ := b.bounded
    exact ⟨min u v, (k.mono (min_le_left ..)).add (l.mono (min_le_right ..))⟩
  lifts := a.lifts.add b.lifts
  wide u w h := (a.wide u w h).add (b.wide u w h)

omit s in
private theorem smul_fits (a : Fits p f) (x : KC) : Fits p (x • f) where
  symm X := (a.symm X).smul x
  supp X h := a.supp fun k => h (by rw [Pi.smul_apply, k, smul_zero])
  bounded := by
    obtain ⟨u, k⟩ := a.bounded
    obtain ⟨v, l⟩ := exists_price x
    exact ⟨v+u, fun X => l.smul (k X)⟩
  lifts := (LiftsOn.const x).smul a.lifts
  wide u w h := (Hol.const x).smul' (a.wide u w h)

open Geo.Spring

omit s in
private theorem move_slide (p : Frame) [Live p] (t z : K) :
    Move p ![t, z, 0, 0] :=
  ⟨rfl, 0, turn_zero, (mul_zero _).symm⟩

theorem turn_wheel (a : Fits p f) (b : Fits p g) (t z)
    (e : f = (wheel p.b t z).pull g) :
    port p C f = (wheel p.b t z).pull (port p C g) := by
  funext X
  unfold Iso.pull
  by_cases hu : ∃ u ∈ zone p, p.b.pocketChart u = X
  · obtain ⟨u, hu, rfl⟩ := hu
    let m := move_slide p t z
    have v : slide t z u ∈ p.b.pocketBand := zone_band (m.zone hu)
    have r := regular p
    apply Case.cov.fwd_injective r (zone_band hu)
    rw [← slide_chart r (zone_band hu), ← Case.cov.fwd_slide r (zone_band hu),
      s.fwd a (zone_band hu), s.fwd b v]
    refine s.move_cut a b m (fun w hw => ?_) _
    show inDen p f w = inDen p g (slide t z w)
    rw [e, inDen, inDen, Case.den.fwd_slide r (zone_band hw), slide_chart r (zone_band hw)]
    rfl
  have y : port p C g ((wheel p.b t z).pos X) = 0 := by
    by_contra n
    obtain ⟨v, hv, h⟩ := (s.supp b n).2
    refine hu ⟨slide (-t) (-z) v, (move_slide p ..).zone hv, ?_⟩
    rw [slide_chart (regular p) (zone_band hv), h, ← wheel_symm, Iso.pos_symm_pos]
  rw [show port p C f X = 0 from by_contra fun n => hu (s.supp a n).2, y]
  simp [Iso.unmat]

/-! ### Lifting through the edges -/

theorem lifts_cut {R} [Reps α R] {f : α → MF}
    (a : ∀ t, Fits p (f t)) (b : ∃ q, Price q f) (l : Lifts (Function.uncurry f)) :
    Lifts (Function.uncurry (cut p C ∘ f)) := by
  have r : LiftsOn (Function.uncurry (cut p C ∘ f)) (univ ×ˢ zone p) :=
    (s.grade.joint (uniform_inDen (fun t _ => a t)
      (let ⟨_, g⟩ := b; ⟨_, fun t _ => g t⟩)) (joint_inDen l)).congr
        (fun _ m => (cut_in m.2).symm)
  have xy := LiftsOn.id (U := (univ : Set (α × K4)))
  have x := xy.snd.apply 2
  have y := xy.snd.apply 3
  have lower := (y.post (p.base_uniform (valid p)).lifts).neg
  have lower' := (y.post (p.neg_uniform (valid p)).lifts).neg
  refine LiftsOn.glue₂ ((DetectOn.lt lower x).and (.lt x (.const (bar p))))
    ((DetectOn.lt x lower').or (.lt (.const (2*p.width)) x)) ?_ ?_ ?_
  · rintro ⟨t, u⟩ -
    have e : p.neg (u 3) < p.base (u 3) :=
      mul_lt_mul_of_pos_right (by norm_num) (p.floor_pos (valid p) _)
    have d : 2*p.width < bar p := mul_lt_mul_of_pos_right (by norm_num) p.width_pos
    refine or_iff_not_imp_right.mpr (fun h => ?_)
    obtain ⟨e₁, e₂⟩ := not_or.mp h
    exact ⟨(neg_lt_neg e).trans_le (le_of_not_gt e₁), (le_of_not_gt e₂).trans_lt d⟩
  · exact r.mono fun _ m => ⟨trivial, zone_iff.mpr
      ⟨.of_le (neg_le.mp m.2.1.le), .of_le m.2.2.le⟩⟩
  · refine (LiftsOn.const 0).congr fun z m => Eq.symm ?_
    cases m.2 with
    | inl h => exact s.taper_cut (a _) h.le
    | inr h =>
      exact by_contra fun n => h.not_ge
        ((p.workX_iff.mp (s.supp_cut (a _) n).2).2.two_mul p.width_pos.le)

variable [Locate]

theorem joint {R} [Reps α R] {f : α → MF}
    (a : ∀ t, Fits p (f t)) (b : ∃ q, Price q f) (l : Lifts (Function.uncurry f)) :
    Lifts (Function.uncurry (port p C ∘ f)) := by
  apply Case.cov.lifts_of_fwd (regular p)
  · rintro ⟨t, X⟩ n
    obtain ⟨u, hu, rfl⟩ := (s.supp (a _) n).2
    dsimp only
    rw [Door.level_chart (regular p) (zone_band hu)]
    exact shallow hu
  · exact ((s.lifts_cut a b l).mono (subset_univ _)).congr
      fun _ m => (s.fwd (a _) (Case.band (regular p) m.2)).symm

theorem fits_port (a : Fits p f) : Fits p (port p C f) where
  symm := s.symm a
  supp _ n := (s.supp a n).1
  bounded := let ⟨_, b⟩ := a.bounded; ⟨_, s.price a b⟩
  lifts :=
    ((LiftsOn.const (0 : K)).pair LiftsOn.id).post
      (s.joint (f := fun _ => f) (fun _ => a) (let ⟨_, b⟩ := a.bounded; ⟨_, fun _ => b⟩)
        (LiftsOn.id.snd.post a.lifts))
  wide _ w k := s.wide_port a (zone_of_work w k)

/-! ### Width -/

variable [Arcs α] {f : α → MF} {U : Set α}

private def point (p : Frame) (f : α → MF) (z : α × K4) :=
  f z.1 (p.b.pocketChart z.2)

private theorem hol_port {w : ℝ} (hr : p.f*10 ≤ r) (hw : r ≤ w - 3*geo p.y)
    (a : ∀ t, Fits p (f t)) (b : ∃ q, Price q f)
    (h : ∀ u : K4, p.workX (u 2) → p.wake (u 2) (u 3) →
      Hol (point p f) (U ×ˢ tile p r u))
    (X) : Hol (Function.uncurry (port p C ∘ f)) (U ×ˢ disc w X) := by
  have in_width u (hu : u ∈ zone p) : Hol (point p f) (U ×ˢ tile p r u) := by
    by_cases v : p.workX (u 2)
    · exact h u v hu.1
    · exact (Hol.const 0).congr fun _ m =>
        ((a _).perch_cart (tile_perch ⟨hu, v⟩ hr m.2)).symm
  have out_width u (hu : u ∈ zone p) :
      Hol (point p (port p C ∘ f)) (U ×ˢ tile p r u) := by
    intro z j m
    have flows : Flows p (fun _ => u) r (readsCart p (fun t => f (z t).1)) :=
      flow_width hr (fun v hv _ i n =>
        (in_width v hv).arc (j.fst.pair i) (fun _ l => ⟨(m l).1, n l⟩)) hu
    exact s.flows_port (trip_const hu hr) (fun _ _ => a _)
      (let ⟨_, b⟩ := b; ⟨_, fun _ _ => b _⟩) flows _ (track_tile j.snd (fun _ l => (m l).2))
  by_cases e : ∃ Y ∈ disc w X, ∃ u ∈ zone p, p.b.pocketChart u = Y
  · obtain ⟨Y, m, u, hu, rfl⟩ := e
    rw [← disc_eq m]
    refine Stitch.through (regular p) (by
      have d : 3*geo p.y ≤ p.f*10 := by xpay p.y.pos []
      linarith only [hr, hw, d])
      ((shallow hu).mono (by linarith only [p.geo_pos]))
      ((out_width u hu).mono (fun _ k => ⟨k.1, disc_subset_box (fun _ => ?_) k.2.1⟩))
    split
    · exact hw
    · exact (p.tang_bounds.2).trans (le_trans (by xpay p.y.pos []) (hr.trans hw))
  · exact (Hol.const 0).congr fun _ k => Eq.symm <| by_contra fun n =>
      e ⟨_, k.2, (s.supp (a _) n).2⟩

/-- Transport. It remains only to check the linearized equation. -/
theorem works_port {Λ : KC}
    (eqn : ∀ f u, Fits p f → p.workX (u 2) → -(p.neg (u 3) / 2) ≤ u 2 →
      test p (Raw.L Λ (venue p) (port p C f) + f) u = 0) :
    Works p Λ (port p C) where
  fits := s.fits_port
  slice := s.slice_port
  eqn := eqn _ _
  taper := s.taper_port
  add a b := by
    simpa only [one_smul] using s.lin_port a b (sum_fits a b) 1 1 (by rw [one_smul, one_smul])
  smul a x := by
    simpa only [zero_smul, add_zero] using
      s.lin_port a a (smul_fits a x) x 0 (by rw [zero_smul, add_zero])
  turn a b m := by
    obtain ⟨t, z, e⟩ := exists_wheel (regular p) (m 0) (m 1)
    rw [Sky.turn, e]
    exact s.turn_wheel a b t z
  pair a b e X i j := Matrix.ext_iff.mpr (s.pair_port a b e X) i j
  price := s.price
  price_top a t b _ m := s.price_tail a t.tail (a.top_in t b) (.inl m)
  arc a k h b := s.flows_port k.trip a b (h.flows a k) _ k.track
  joint := s.joint
  width a b l h := by
    refine ⟨s.joint a b l, fun ⟨k, X⟩ => ?_⟩
    rw [disc_prod]
    exact s.hol_port (by xpay p.y.pos []) (by xpay p.y.pos []) a b (h k) X

end Seed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Soft
