module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rally.Foyer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.RangePalette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Heel.RangeUntwist

/-!
# Sweep-face lanes

* `face`: cover by permitted lanes, one for the ordinary
  pose and one (when used) for downwind.
* Using sweep contacts. We pass along bright segments of
  the ruling; security of the lane pocket is needed along
  these. In particular, when using the downwind pocket a
  march ending there must have started in the roost.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rally

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc DSL Room Room.Zones Wax Heel Stave Silo
open Zinc (Iron)

open Room.CapStage

/-! ## Using contacts on a segment -/

variable [Zoom]

section
open Zinc (marching)

private abbrev march (d) (f : K → Half K) (v l s t) :=
  marching d v (f v).win.pos l s t

variable (d : Bool) (f : K → Half K) (v : K) (l : Launch K) (s t : K)

private theorem at_zero :
    atTime (march d f v l s t) 0 = point f v l s :=
  Prod.ext rfl (marching.run_zero d v ..)

private theorem at_end :
    atTime (march d f v l s t) (march d f v l s t).length = point f v l t :=
  Prod.ext rfl (marching.run_length d v ..)

-- Reversals when testing Low of a derivative don't require
-- separately verifying existence.

private theorem reverse {g : K → K} {s v} (h : Low 0 (difZ g s v)) :
    Low 0 (difZ g s (-v)) := by
  by_cases e : ∃ a, HasDifZ g s v a
  · have n := (hasDifZ_of_exists e).dir_smul (-1)
    rw [neg_one_smul, neg_one_smul] at n
    rw [n.difZ]
    exact h.neg
  have e' : ¬ ∃ a, HasDifZ g s (-v) a := by
    rintro ⟨a, ha⟩
    exact e ⟨-a, by simpa using ha.dir_smul (-1)⟩
  rw [difZ, dite_eq_right e] at h
  rwa [difZ, dite_eq_right e']

private theorem flip (D : Pin → K)
    (h : Low 0 (difZ (D ∘ atTime (march d f v l s t)) 0 1)) :
    Low 0 (difZ (D ∘ point f v l) s 1) := by
  have eq : difZ (D ∘ atTime (march d f v l s t)) 0 1 =
      difZ (D ∘ point f v l) s (if s < t then 1 else -1) := by
    refine difZ_congr_line (.of_forall fun r => ?_)
    simp only [march, atTime, marching, Function.comp_apply, point, site]
    split <;> simp [sub_eq_add_neg]
  rw [eq] at h
  split at h
  · exact h
  · simpa using reverse h

end

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [PiecerAll] [Iron]

section
variable {c : Coupon} {a : Take} {d e : Bool}
variable (scope : a.Scope c d)

include scope

private theorem through {v l s t} {U : Set Pin}
    (path : ∀ r ∈ Set.uIcc s t, point (a.half e) v l r ∈ U ∧ Bright ((a.half e v).light (l, r))) :
    let w := march d (a.half e) v l s t
    ∀ r ∈ w.span, (Iron.get c (a.tag e)).flag w.day (atTime w r) ∧ atTime w r ∈ U := by
  intro w r hr
  obtain ⟨i, hi, eq⟩ := Zinc.marching.run_between hr
  rw [show atTime w r = point (a.half e) v l i from Prod.ext rfl eq]
  exact ⟨(scope.hop e v).flag (.inl (path i hi).2.pos), (path i hi).1⟩

variable [Loom] [Facia]
variable {μ : K} {i : Seal}

private theorem piercing {L} (g : Contact i c μ L (a.tag e))
    (h : hard i a.role) : Pierced (a.half e) L := by
  intro v l
  refine ⟨1, one_pos, ?_⟩
  intro s t ne leg mid thin
  have step := scope.march leg.first.pos leg.last.pos leg.gate ne
  have p := g.pierces _ h step rfl (through scope mid)
  rw [at_zero, at_end] at p
  refine ⟨flip _ _ _ _ _ _ _ (p thin).1, fun ht _ => ?_⟩
  have len : High L.T |t-s| := (p thin).2 ht
  exact len.of_abs_le (by rw [abs_abs, abs_sub_comm])

private theorem shelter {P u} (panel : i.panel = some P) (lev : u ∈ levels)
    (safe : Secure (a.half e) ((c.face μ P).pocket u))
    (g : Contact i c μ (lane i c μ P u) (a.tag e)) :
    Secure (a.half e) (lane i c μ P u).pocket := by
  by_cases hi : i = .roost
  swap
  · simpa [lane, hi] using safe
  subst i
  cases panel
  intro v l s t leg last
  by_cases ne : s = t
  · exact ne ▸ last
  refine ⟨safe leg last.1, ?_⟩

  have p := g.back _ rfl (scope.march leg.first.pos leg.last.pos leg.gate ne) rfl
  rw [at_zero, at_end] at p
  refine p (through scope (fun r hr => ?_)) last
  have mid := leg.through scope.clean safe last.1 r hr
  exact ⟨⟨capped.mono mid.1.1 lev.2, mid.1.2⟩, mid.2⟩

private theorem toll {P u} (panel : i.panel = some P) (lev : u ∈ levels)
    (safe : Secure (a.half e) ((c.face μ P).pocket u))
    (g : Contact i c μ (lane i c μ P u) (a.tag e)) :
    Tollgate c μ i (lane i c μ P u) a d e (hard i a.role) where
  fare flag mem :=
    ⟨g.choose _ _ flag mem, g.into _ _ flag mem, fun h => g.from_box _ _ h flag mem⟩
  secure := shelter scope panel lev safe g
  pierced := piercing scope g

end

/-! ## Face criteria -/

variable [Loom] [Facia]
variable {c : Coupon} {μ : K} {u : ℝ}

variable {P : Panel}

/-- The seal used for ordinary probes. -/
def basic : Panel → Seal
  | .wide => .wide
  | .upper => .upper
  | .lower => .lower

private theorem lane_cover [Press] [Head] [Harmony]
    (lev : u ∈ levels) (shine : c.Shines μ P)
    (i : Seal) (panel : i.panel = some P)
    (earn : i.earned c μ)
    (range : RangePermit i c μ P u)
    (seat : ∀ x ∈ (lane i c μ P u).pocket, Seated c x)
    (nom : ∀ d, On (lane i c μ P u).probes (Function.uncurry (c.day d).nom)) :
    Covered c μ (.face P u) (lane i c μ P u).probes := by
  have pick r : (VenueLane.face P u).chooses r.rank → wants i r := by
    cases i <;> cases panel <;> simp only [VenueLane.chooses] <;> cases r <;> decide
  exact Permit.covered (i := i) {
    ok := range.ok
    fine := range.fine _
    seat := seat _
    nom := nom
    earned := earn
    grid := rfl
    crop := by cases i <;> cases panel <;> rfl
    charge := range.charge _
    gate := by
      intro a d scope _ choose e
      have use : Wallet.used P a.role.rank := by
        rintro rfl
        simpa [VenueLane.chooses] using choose
      refine ⟨_, toll scope panel lev ?_ (range.contact _ (scope.valid_tag _) (pick a.role choose))⟩
      exact fun ⦃_ _ _ _⦄ leg => shine.pocket d _ use u lev (leg.sways scope) }

variable [AxK.Theory]

omit [PiecerAll] [Iron] in
/-- With ordinary poses, nominal motion is available directly. -/
private theorem nom_disc [Press] (w : Wallet.Sealed c)
    (lev : u ∈ levels) (h : (basic P).earned c μ)
    {x} (p : x ∈ (c.face μ P).pocket u) :
    Seated c x ∧
    ∀ d, Hol (Function.uncurry (c.day d).nom) (disc (c.face μ P).frame.T x) := by
  have zone : x.2 ∈ Wallet.zone c.y x.1 P 10 := capped.mono p.1 lev.2
  by_cases low : P = .lower
  · subst P
    have belt : belt 0.385 x.2 := capped.mono p.2.1 (by norm_num)
    have hh : hood (K.real Grain.p) 0.625 x.2 := capped.mono (p.2.2 rfl) (by norm_num)
    exact ⟨.inr (cap_axis belt hh), fun d => (show c.Lower from h).warm d _ belt hh _⟩
  have hw : x.2 ∈ Wallet.zone c.y x.1 .wide 10 := by
    cases P with
    | wide => exact zone
    | upper => exact (w.shore _).nest (by constructor <;> norm_num) zone
    | lower => contradiction
  have hi := ((w.shore _).wide hw).1
  have upper : c.Upper μ := by cases P <;> first | contradiction | exact h
  refine ⟨.inl (le_trans (by norm_num) hi), fun d =>
    (upper.extra d _ (le_trans (by norm_num) hi) _).mono (disc_anti ?_)⟩
  cases P with
  | wide => exact le_rfl
  | upper => exact le_max_left ..
  | lower => contradiction

variable [ArcTheory]

/-- For the breezy lane, pay by decomposing into wider motions
in angle and clock only. -/
private theorem roost_nom (b : Budget c μ) (h : c.Upper μ)
    (g : RangePermit .roost c μ .wide u) (d) :
    On (lane .roost c μ .wide u).probes (Function.uncurry (c.day d).nom) := by
  intro a ha
  let x := a 0
  have belt : belt 0.385 x.2 := (g.charge x ha.2.1).1
  have r := abs_le.mp (thin_shell belt)
  change -0.5 ≤ radius x.2 - 3 ∧ radius x.2 - 3 ≤ 0.5 at r
  obtain ⟨band, region⟩ := g.roost x ha.2.1
  let F := c.face μ .wide
  obtain ⟨φ, θ, X, aφ, aθ, aX, specs⟩ := untwist (F := F.frame) (b := F.breeze)
    (b.spin.price.mono b.sp) b.spin.pos.ne' b.credit.current.palm_spec.1.le
    (x := x) (by
      have pr : Price 0 (4 : K) := by simpa only [map_ofNat] using Price.real 4
      refine pr.of_abs_le (le_trans (abs_le.mpr ⟨?_, ?_⟩) (le_abs_self _)) <;> linarith only [r])
    (low_cyl (by linarith only [r]) (band.trans (by norm_num)))
    ha.1 (fun _ ht => (ha.2.2 _ ht).1)
  let path t := (X t, (a t).1, μ * θ t, φ t)
  have arc : Arc path := aX.pair (ha.1.fst.pair (((Arc.const _).mul aθ).pair aφ))
  have sharp := h.sharp d x.1 x.2
    ⟨le_trans (by norm_num) region.1, region.2.trans (by norm_num)⟩
  have maps : Set.MapsTo path delta
      (disc (feeSpace c.dw) x.2 ×ˢ disc (feeAngle c.dw) (x.1, 0, 0)) := by
    intro t ht
    obtain ⟨-, hf, hg, hx, -⟩ := specs t ht
    refine ⟨hx.mono (le_max_left ..),
      High.pair ((ha.2.2 _ ht).1.1.mono b.palm) ?_⟩
    simpa [path] using! (hg.mono b.palm).pair (hf.mono b.palm)
  refine (sharp arc maps).congr fun t ht => ?_
  simp only [path, Function.uncurry, mul_div_cancel_left₀ _ b.slow]
  rw [(specs t ht).1]

variable [Press] [Head] [Harmony]

/-- Motion coverage in a sweep venue. -/
theorem face (b : Budget c μ) (w : Wallet.Sealed c)
    (lev : u ∈ levels) (h : (basic P).earned c μ)
    (shine : c.Shines μ P)
    (range : ∀ i : Seal, i.earned c μ → i.panel = some P → RangePermit i c μ P u) :
    Covered c μ (.face P u) ((c.face μ P).probes u) := by
  unfold Zones.Face.probes
  apply Covered.union
  · -- ordinary lane
    have panel : (basic P).panel = some P := by cases P <;> rfl
    have pocket : (lane (basic P) c μ P u).pocket = (c.face μ P).pocket u := by
      cases P <;> rfl
    have probes : (lane (basic P) c μ P u).probes = (c.face μ P).baseProbes u := by
      cases P <;> rfl
    rw [← probes]
    refine lane_cover lev shine _ panel h (range _ h panel) ?_ ?_
    · rw [pocket]
      exact fun _ p => (nom_disc w lev h p).1
    rw [probes]
    intro d a ha
    exact (nom_disc w lev h ha.2.1).2 d ha.1 (fun _ ht => (ha.2.2 _ ht).1.1)
  · -- breeze; having such a probe implies we're at the wide face on a pair
    intro a ha
    have roost := ha.2.1.2
    have wide : P = .wide := roost.1
    subst P
    have earn : Seal.roost.earned c μ := ⟨h, roost.2.1⟩
    have r := range .roost earn rfl
    exact lane_cover lev shine .roost rfl earn r
      (fun _ p => (nom_disc w lev h p.1).1)
      (roost_nom b h r) a ha

variable [Keel] [Aperture] [Vista] [Bell] [Rider]
variable [Range] [Wax.Ramp]
variable [AlmanacTables] [Desk] [Calendar]

/-- On the ensemble. -/
theorem faces {p : Province} {g : Ensemble}
    (hp : p.OK) (hg : g.OK p)
    (b : Budget g.coupon Calendar.slow) (w : Wallet.Sealed g.coupon)
    {z} (paid : (VenueLane.face P u).paid g.coupon Calendar.slow z) :
    Covered g.coupon Calendar.slow (.face P u)
      ((VenueLane.face P u).probes g.coupon Calendar.slow z) := by
  obtain ⟨h, lev⟩ : (basic P).earned g.coupon Calendar.slow ∧ u ∈ levels := by
    cases P <;> exact paid
  refine face b w lev h ?_ (fun i e q => Wax.Ramp.face hp hg i e _ q _ lev)
  cases P with
  | wide => exact (Range.high hp hg h).wide
  | upper => exact (Range.high hp hg h).hi
  | lower => exact (Range.low hp hg h).lo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rally
