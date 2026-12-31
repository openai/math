module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Screen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Hall and chokes

Geometry of the region used in a positive step (D9). We need two
distinct earlier boundaries:

* the first includes the Star reserves at the earliest date;
* the second excludes old meetings.

The extraction of the effective equations will use the second boundary
for all equations; between these two boundaries we only need the
fresh-ray equations. For linear estimates we use a larger region
(`hall`), with a fixed earlier boundary.

Our hypotheses and estimates include endpoints (in particular of the
calendar bands). The shields are for working with estimates at a family
of successively slightly narrower apertures. In contrast, `kerf` is a
particular cutoff which changes only in a *thin* zone about the choke,
so its commutator is localized there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Place

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

abbrev last (b : Book) : ℝ := Rung.steps b.page + 1
def usher (b : Book) (t : ℝ) : ℝ := (1 + t / last b) * 1e-32
def curb (b : Book) (t : ℝ) : K := K.real (usher b t) * b.δ^2
def lintel (b : Book) (t : ℝ) : ℝ := 601 + 2 * (t / last b)

variable (a : Atlas b)

def rail (r : ℝ) : Set (KV 4) :=
  {X | Fuzzy (b.ann.level X) (a.depth (K.real r))}

def hall (t : ℝ) : Set (KV 4) :=
  block b (curb b t) (a.depth (-1)) (lintel b t)

def row (t r : ℝ) : Set (KV 4) := hall a t ∩ rail a r

abbrev span (j : ℕ) (t : ℝ) : Set (KV 4) := row a t (j-0.39)
abbrev belt (j : ℕ) (t : ℝ) : Set (KV 4) := row a t (j-0.18)

/-- Wage and calendar geometry for step j. -/
structure Shift (j : ℕ) : Prop extends Shelter a where
  pos : 0 < j
  bound : j ≤ Rung.steps b.page

abbrev hours (b : Book) := Set.Icc (0 : ℝ) (last b)

abbrev breadth (b : Book) := Shelter.radius b

def Broad (D : Set (KV 4)) (r : ℝ) := ∀ X ∈ D, disc r X ⊆ D

omit [Request] [Design] [Forecast] in
theorem Broad.inter {D E : Set (KV 4)} {r} (h : Broad D r) (k : Broad E r) :
    Broad (D ∩ E) r :=
  fun X i _ s => ⟨h X i.1 s, k X i.2 s⟩

section
variable (b)

theorem last_pos : 0 < last b := by unfold last; positivity

theorem lintel_mono : StrictMono (lintel b) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left
    ((div_lt_div_iff_of_pos_right (last_pos b)).mpr h) zero_lt_two) _

theorem lintel_min {t} (h : 0 ≤ t) : 601 ≤ lintel b t :=
  le_add_of_nonneg_right (mul_nonneg zero_le_two (div_nonneg h (last_pos b).le))

theorem lintel_max {t} (h : t ≤ last b) : lintel b t ≤ 603 := by
  apply ((lintel_mono b).monotone h).trans
  rw [lintel,div_self (last_pos b).ne']; norm_num

theorem usher_mono : StrictMono (usher b) :=
  fun _ _ h => mul_lt_mul_of_pos_right
    (add_lt_add_right ((div_lt_div_iff_of_pos_right (last_pos b)).mpr h) _) (by norm_num)

theorem usher_pos {t} (h : 0 ≤ t) : 0 < usher b t :=
  LT.lt.trans_le (by norm_num [usher]) ((usher_mono b).monotone h)

theorem usher_max {t} (h : t ≤ last b) : usher b t ≤ 2e-32 := by
  apply ((usher_mono b).monotone h).trans
  rw [usher,div_self (last_pos b).ne']; norm_num

theorem curb_mono : StrictMono (curb b) :=
  fun _ _ h => mul_lt_mul_of_pos_right
    (K.real_strictMono (usher_mono b h))
    (pow_pos (mon_pos _) _)

theorem curb_mark {t} (h : 0 ≤ t) : Mark b (curb b t) :=
  near_mark b _ (usher_pos b h)

theorem curb_gap {s t} (h : 0 ≤ s) (l : s < t) : Gap b (curb b s) (curb b t) :=
  near_gap b (usher_pos b h) (usher_mono b l)

theorem curb_min {t} (h : 0 ≤ t) : floor b ≤ curb b t := by
  rw [floor_near]
  simpa only [curb, usher, zero_div, add_zero, one_mul] using (curb_mono b).monotone h

end

namespace Shift
variable {a} {j : ℕ} {s t q r : ℝ} (S : Shift a j)
include S

theorem dawn : (1 : ℝ) ≤ j := by exact_mod_cast S.pos
theorem dusk : (j : ℝ)+1 ≤ last b :=
  add_le_add_left (Nat.cast_le.mpr S.bound) _

theorem time_left : 0 ≤ (j : ℝ) := zero_le_one.trans S.dawn

theorem time (h : j ≤ t) (h' : t ≤ j+1) : t ∈ hours b :=
  ⟨S.time_left.trans h, h'.trans S.dusk⟩

theorem plenty : (j : ℝ) + 1 < dayMax b := by
  have : (j : ℝ) ≤ Rung.steps b.page := Nat.cast_le.mpr S.bound
  unfold dayMax
  linarith only [this]

theorem rail_anti : Antitone (rail a) :=
  fun _ _ l _ h => h.trans_right (S.depth_anti.antitone (K.real_strictMono.monotone l))

theorem rail_edge (l : -0.4 ≤ r) {X} (h : X ∈ rail a r) : edge a X := by
  have H := S.rail_anti l h
  simpa only [edge, rail, Set.mem_ofPred_eq, map_neg, real_scientific] using H

omit S in
theorem hall_fund (h : 0 ≤ t) : hall a t ⊆ fund a := by
  intro X hx
  refine ⟨hx.1.trans_left (curb_min b h), hx.2.1,
    hx.2.2.mono b.yr.nextScale.Δ_pos.le ?_⟩
  rw [←map_ofNat K.real 550]
  exact K.real_strictMono.monotone ((by norm_num : (550:ℝ) ≤ 601).trans (lintel_min b h))

omit S in
theorem hall_anti : Antitone (hall a) :=
  fun _ _ l => block_mono ((curb_mono b).monotone l) le_rfl ((lintel_mono b).monotone l)

theorem row_block (hr : -1 ≤ r) :
    row a t r = block b (curb b t) (a.depth (K.real r)) (lintel b t) := by
  ext
  constructor
  · exact fun x => ⟨x.1.1, x.2, x.1.2.2⟩
  · intro x
    have h : a.depth (K.real r) ≤ a.depth (-1) :=
      S.depth_anti.antitone (by simpa only [map_neg,map_one] using K.real_strictMono.monotone hr)
    exact ⟨⟨x.1,x.2.1.trans_right h,x.2.2⟩,x.2.1⟩

theorem row_mono (hs : s ≤ t) (hq : q ≤ r) : row a t r ⊆ row a s q :=
  Set.inter_subset_inter (hall_anti hs) (S.rail_anti hq)

theorem rail_wide (hr : r < dayMax b) : Broad (rail a r) (breadth b) :=
  fun _ x _ => S.upper_width (S.floor_day hr).right.cost.low x

theorem hall_wide (ht : 0 ≤ t) : Broad (hall a t) (breadth b) :=
  fun _ x => S.block_width (curb_mark b ht) S.edge_fund.right x

theorem row_wide (ht : 0 ≤ t) (hr : r < dayMax b) : Broad (row a t r) (breadth b) :=
  (S.hall_wide ht).inter (S.rail_wide hr)

theorem hall_mark (ht : 0 ≤ t) {X} (x : X ∈ hall a t) : Mark b (b.ann.level X) :=
  S.fund_mark (hall_fund ht x)

theorem shade [Geo.PostTheory] [ElemTheory] (hf : Frames b)
    (hs : 0 ≤ s) (ht : s < t)
    (hq : -1 ≤ q) (hr : q < r) (hp : r < dayMax b) :
    ∃ f, Lid b f ∧ (∀ X ∈ row a t r, f X = 1) ∧ (∀ X, f X ≠ 0 → X ∈ row a s q) := by
  rw [S.row_block hq, S.row_block (hq.trans hr.le)]
  exact S.exists_lid (lintel_mono b ht) hf (curb_gap b hs ht) (S.day_gap hp hr)

end Shift

/-! ## Kerf -/

/-- Center level. -/
def notch (j : ℕ) := a.depth (K.real j)

/-- Region where kerf may cut through the material. -/
def Thin (j : ℕ) (X : KV 4) : Prop :=
  Price (b.py (j+0.2)) (a.cartDay X - j)

/-- One in the earlier part, zero after the choke. -/
def kerf (j : ℕ) : KV 4 → K :=
  radial b (notch a j) (notch a j + mon (2*b.d + b.blank))

namespace Shift

variable {a} {j : ℕ} (S : Shift a j)

include S

theorem notch_mark : Mark b (notch a j) :=
  (S.floor_day ((lt_add_one _).trans S.plenty)).right

theorem py_toll :
    0 < b.py (j+0.2) ∧ b.py (j+0.2) ≤ b.blank := by
  obtain ⟨l,r⟩ := Book.py_range (f_pos b)
    (S.time (t := j+0.2) (by linarith only) (by linarith only))
  constructor
  · refine LT.lt.trans_le ?_ l
    eprice [b.yr.pos]
  · refine r.trans ?_
    eprice [b.yr.pos]

theorem kerf_lid [ElemTheory] : Lid b (kerf a j) :=
  S.lid_radial (small_cost b) le_rfl S.notch_mark.cost.price
    (S.notch_mark.cost.price.add ((ExactPrice.mon _).price.mono
      (le_add_of_nonneg_right (blank_pos b).le)))
    (lt_add_of_pos_right _ (mon_pos _))
    (by rw [add_sub_cancel_left]; exact (ExactPrice.mon _).low)

theorem depth_spread (x y : K) (q : ℝ) :
    Price (2*b.d + q) (a.depth x - a.depth y) ↔ Price q (x-y) := by
  let d := a.stretch * b.δ^2
  have e k ℓ : a.depth k - a.depth ℓ = d * (ℓ-k) := by
    unfold Atlas.depth FieldData.depth
    rw [←sub_mul, sub_sub_sub_cancel_left,mul_comm]
  have pd : ExactPrice (2*b.d) d := by
    -- use unit day gap
    have e' := (S.day_gap S.plenty (t' := j) (lt_add_one _)).cost
    simpa only [e, map_add, map_one, add_sub_cancel_left, mul_one] using e'
  rw [e]
  refine ⟨fun h => Price.sub_symm ?_, fun h => pd.price.mul h.sub_symm⟩
  simpa only [neg_add_cancel_left, inv_mul_cancel_left₀ pd.ne_zero] using pd.low.inv.mul h

theorem thin {X} :
    Thin a j X ↔ Price (2*b.d + b.py (j+0.2)) (b.ann.level X - notch a j) := by
  have : _ := S.depth_spread (date a (b.ann.level X)) (K.real j) (b.py (j+0.2))
  rw [S.depth_date] at this
  refine Iff.trans ?_ this.symm
  rw [map_natCast]
  rfl

variable {X : KV 4}

theorem on_notch (h : Thin a j X) :
    Fuzzy (b.ann.level X) (notch a j) ∧ Fuzzy (notch a j) (b.ann.level X) :=
  let d := (S.thin.mp h).high (lt_add_of_pos_right _ S.py_toll.1)
  let m := S.notch_mark.cost.low
  ⟨(Fuzzy.refl _).perturb m d, (Fuzzy.refl _).perturb_right m d⟩

private theorem level_move {Y} (y : Y ∈ disc (cid b) X) :
    Price (2*b.d + b.py (j+0.2)) (b.ann.level X - b.ann.level Y) :=
  ((Door.high_level S.regular (disc_anti S.cid_room y)).price.mono
    (add_le_add_right S.py_toll.2 _)).sub_symm

theorem slim : Broad {X | Thin a j X} (cid b) :=
  fun _ x _ y => S.thin.mpr ((S.level_move y).sub_symm.sub_trans (S.thin.mp x))

theorem aside (h : ¬ Thin a j X) :
    ((∀ Y ∈ disc (cid b) X, kerf a j Y = 0) ∧ Fuzzy (b.ann.level X) (notch a j)) ∨
    ((∀ Y ∈ disc (cid b) X, kerf a j Y = 1) ∧ Fuzzy (notch a j) (b.ann.level X)) := by
  let m := mon (2*b.d + b.blank)
  have w : Price (2*b.d + b.py (j+0.2)) m :=
    (ExactPrice.mon _).price.mono (add_le_add_right S.py_toll.2 _)
  have l : notch a j < notch a j + m := lt_add_of_pos_right _ (mon_pos _)
  rcases le_or_gt (b.ann.level X) (notch a j) with d | d
  · left; refine ⟨fun Y y => ?_, .of_le d⟩
    have k : b.ann.level Y ≤ notch a j := by
      by_contra! g
      exact h (S.thin.mpr ((Fuzzy.of_le (sub_le_sub_right g.le _)).price
        (sub_nonneg.mpr d) (S.level_move y).sub_symm).sub_symm)
    exact screen.low l (by linarith only [k,l])
  right; refine ⟨fun Y y => ?_, .of_le d.le⟩
  have k : notch a j + m ≤ b.ann.level Y := by
    by_contra! g
    apply h; apply S.thin.mpr
    refine (Fuzzy.of_le ?_).price (sub_nonneg.mpr d.le) ((S.level_move y).add w)
    linarith only [g]
  exact screen.high l (by linarith only [k,l])

theorem off_one (h : kerf a j X ≠ 1) : X ∈ rail a j := by
  by_cases k : Thin a j X
  · exact (S.on_notch k).1
  rcases S.aside k with w|w
  · exact w.2
  · exact False.elim (h (w.1 X mem_disc_self))

theorem off_zero (h : kerf a j X ≠ 0) :
    Fuzzy (notch a j) (b.ann.level X) := by
  by_cases k : Thin a j X
  · exact (S.on_notch k).2
  rcases S.aside k with w|w
  · exact False.elim (h (w.1 X mem_disc_self))
  · exact w.2

theorem fade {r : ℝ} (h : j < r) (hr : r < dayMax b) (x : X ∈ rail a r) :
    kerf a j X = 0 ∧ ¬ Thin a j X :=
  let e := S.day_gap hr h
  ⟨not_not.mp fun g => e.disjoint (S.off_zero g) x,
    fun g => e.disjoint (S.on_notch g).2 x⟩

theorem curb_notch {t} (ht : 0 ≤ t) : Gap b (curb b t) (notch a j) :=
  S.near_day (usher_pos b ht) ((lt_add_one _).trans S.plenty)

theorem choke {t} (ht : t ∈ hours b) (h : Age.Choke a j X) : X ∈ row a t j := by
  rw [S.row_block ((by norm_num : (-1 : ℝ) ≤ 0).trans S.time_left)]
  have n := S.on_notch h.1
  have w := Age.α_range (S.time (t := j+0.1) (by linarith only) (by linarith only))
  exact ⟨n.2.trans_left (S.curb_notch ht.1).lt.le,n.1,Dial.Admit.mono
    h.2 b.yr.nextScale.Δ_pos.le (K.real_strictMono.monotone
      ((lintel_max b ht.2).trans ((by norm_num : (603:ℝ) ≤ 660).trans w.1)))⟩

theorem breadth_cid : breadth b ≤ cid b :=
  le_trans (add_le_add_left (le_add_of_nonneg_right (blank_pos b).le) _) S.cid_room

theorem choke_wide : Broad {X | Age.Choke a j X} (cid b) := by
  intro X x Y y
  have w := S.hall_mark S.time_left (S.choke (t := j)
    (S.time le_rfl (le_add_of_nonneg_right zero_le_one)) x).1
  exact ⟨S.slim _ x.1 y, S.admit_of_near w.earn.price x.2 (disc_anti S.breadth_cid y)⟩

end Shift

/-! ## Cloth -/

abbrev wrap (j : ℕ) := row a j (j-0.45)
abbrev awning (j : ℕ) := row a (j+0.01) (j-0.43)

/-- A canonical truncation for use in the predictor. -/
def cloth (j : ℕ) : KV 4 → K :=
  Classical.epsilon fun f => Lid b f ∧
    (∀ X ∈ awning a j, f X = 1) ∧ (∀ X, f X ≠ 0 → X ∈ wrap a j)

def tassel (j : ℕ) : KV 4 → K :=
  1 - radial b (a.depth (K.real (j-0.21))) (a.depth (K.real (j-0.23)))

/-- Geometric setup and clocks at a step. -/
structure Outfit (j : ℕ) : Prop extends Shift a j where
  frames : Frames b
  cloth_lid : Lid b (cloth a j)
  cloth_one {X} : X ∈ awning a j → cloth a j X = 1
  cloth_supp {X} : cloth a j X ≠ 0 → X ∈ wrap a j
  tassel_lid : Lid b (tassel a j)
  tassel_one {X} : X ∈ rail a (j-0.21) → tassel a j X = 1
  tassel_supp {X} : tassel a j X ≠ 0 → X ∈ rail a (j-0.23)

theorem Shift.outfit [Geo.PostTheory] [ElemTheory] {a : Atlas b} {j : ℕ}
    (S : Shift a j) (hf : Frames b) : Outfit a j := by
  obtain ⟨l,o,z⟩ := Classical.epsilon_spec (S.shade hf S.time_left
    (show (j : ℝ) < j+0.01 by linarith only)
    (show -1 ≤ (j:ℝ)-0.45 by linarith only [S.time_left])
    (show _ < (j:ℝ)-0.43 by linarith only) (by linarith only [S.plenty]))
  have g := S.day_gap (show (j : ℝ)-0.21 < dayMax b by linarith only [S.plenty])
    (show (j : ℝ)-0.23 < _ by linarith only)
  refine ⟨S,hf,l,fun {_} => o _,fun {_} => z _,Lid.one.sub (S.radial_gap g),?_,?_⟩
  · intro X x
    rw [tassel,Pi.sub_apply,g.radial_zero x,sub_zero,Pi.one_apply]
  · intro X x
    by_contra h
    exact x (by rw [tassel,Pi.sub_apply,Pi.one_apply,g.radial_one (.of_le
      (le_of_not_ge fun i => h (Fuzzy.of_le i))),sub_self])

/-! ## Interior

There are two rounds of the posterior comparison estimate: the first
gives a coarse bound (essentially quadratic), the second the strong
bound needed in the aperture problem. Each round may use the open
region obtained by a union of halls: any one point in a *row* has
a neighborhood that may be screened off within the region, useful when
localizing nonlinear estimates. The linear ray bounds in such a region
obtain simply by using the ones in each hall.
-/

def hour (j : ℕ) (fine : Bool) : ℝ :=
  if fine then j + 0.7 else j + 0.3

def atrium (j : ℕ) (fine : Bool) : Set (KV 4) :=
  {X | ∃ t ∈ hours b, hour j fine < t ∧ X ∈ hall a t}

abbrev lobby (j : ℕ) (fine : Bool) :=
  atrium a j fine ∩ rail a (j-0.39)

abbrev desk (j : ℕ) (fine : Bool) :=
  atrium a j fine ∩ rail a (j-0.18)

abbrev coreTime (j : ℕ) : ℝ := j + 0.05

namespace Shift
variable {a} {j : ℕ} (S : Shift a j) {fine : Bool}

omit [Request] [Design] [Forecast] [Zoom] in
theorem core_hour : coreTime j ≤ hour j fine := by
  cases fine <;> simp [coreTime,hour] <;> norm_num

theorem atrium_hall : atrium a j fine ⊆ hall a (hour j fine) :=
  fun _ ⟨_,_,l,x⟩ => hall_anti l.le x

theorem atrium_core : atrium a j fine ⊆ hall a (coreTime j) :=
  Set.Subset.trans atrium_hall (hall_anti core_hour)

theorem lobby_core : lobby a j fine ⊆ span a j (coreTime j) :=
  Set.inter_subset_inter_left _ atrium_core

theorem desk_core : desk a j fine ⊆ belt a j (coreTime j) :=
  Set.inter_subset_inter_left _ atrium_core

theorem late : atrium a j fine ⊆ atrium a j false := by
  rintro X ⟨t,w,l,x⟩
  exact ⟨t,w,lt_of_le_of_lt (by cases fine <;> simp [hour]; norm_num) l,x⟩

include S

theorem core_hours : coreTime j ∈ hours b :=
  S.time (by unfold coreTime; linarith only) (by unfold coreTime; linarith only)

theorem hour_pos : 0 ≤ hour j fine :=
  S.core_hours.1.trans core_hour

theorem core_wide : Broad (span a j (coreTime j)) (breadth b) :=
  S.row_wide S.core_hours.1 (by linarith only [S.plenty])

theorem belt_wide : Broad (belt a j (coreTime j)) (breadth b) :=
  S.row_wide S.core_hours.1 (by linarith only [S.plenty])

theorem desk_lobby : desk a j fine ⊆ lobby a j fine :=
  Set.inter_subset_inter_right _ (S.rail_anti (by linarith only))

theorem belt_span {t} : belt a j t ⊆ span a j t :=
  Set.inter_subset_inter_right _ (S.rail_anti (by linarith only))

theorem core_awning : span a j (coreTime j) ⊆ awning a j :=
  S.row_mono (by unfold coreTime; linarith only) (by linarith only)

theorem hall_atrium : hall a (j+1) ⊆ atrium a j fine :=
  fun _ x => ⟨_, S.time (by linarith only) le_rfl,
    by cases fine <;> simp [hour] <;> norm_num, x⟩

theorem atrium_wide : Broad (atrium a j fine) (breadth b) := by
  rintro X ⟨t,w,l,x⟩ Y y
  exact ⟨t,w,l,S.hall_wide w.1 X x y⟩

theorem lobby_wide : Broad (lobby a j fine) (breadth b) :=
  S.atrium_wide.inter (S.rail_wide (by linarith only [S.plenty]))

theorem desk_wide : Broad (desk a j fine) (breadth b) :=
  S.atrium_wide.inter (S.rail_wide (by linarith only [S.plenty]))

theorem draw_shade [Geo.PostTheory] [ElemTheory] (hf : Frames b)
    {t} (l : hour j fine < t) :
    ∃ f, Lid b f ∧ (∀ X ∈ span a j t, f X=1) ∧
      (∀ X, f X ≠ 0 → X ∈ atrium a j fine) := by
  obtain ⟨s,k,h⟩ := exists_between (lt_min l
    (show hour j fine < j+1 by cases fine <;> simp [hour] <;> norm_num))
  have g := S.hour_pos.trans k.le
  obtain ⟨f,a,c,z⟩ := S.shade hf g (lt_of_lt_of_le h (min_le_left ..)) le_rfl
    (show -1 < (j:ℝ)-0.39 by linarith only [S.dawn])
    (by linarith only [S.plenty])
  exact ⟨f,a,c, fun X x =>
    ⟨s, ⟨g,h.le.trans ((min_le_right ..).trans S.dusk)⟩,k,(z X x).1⟩⟩

end Shift

namespace Shift

variable {a} {j : ℕ} (S : Shift a j) {X : KV 4}

include S

theorem hall_lit {t} (ht : 0 ≤ t) (hx : X ∈ hall a t) :
    ∃ p, b.Shutter p ∧ b.ann.pocketChart p = X := by
  refine S.admit_shutter (hx.2.2.mono b.yr.nextScale.Δ_pos.le ?_)
    (hx.1.trans_left ((shutter_gap b).lt.le.trans (curb_min b ht)))
    (S.hall_mark ht hx).cost.price
  rw [←map_ofNat K.real 600]
  exact K.real_strictMono.monotone ((by norm_num : (600:ℝ) ≤ 601).trans (lintel_min b ht))

theorem wrap_vault (hx : X ∈ wrap a j) :
    (∃ p, b.Shutter p ∧ b.ann.pocketChart p = X) ∧
      ¬ max (a.cartDay X - 0.45) 0 ≺ₖ 1 := by
  refine ⟨S.hall_lit S.time_left hx.1, fun h => ?_⟩
  have hi : (0.5:K) < a.cartDay X := by
    rw [←real_scientific]
    exact (S.after ((j:ℝ)-0.45) (by linarith only [S.plenty]) (b.ann.level X)).mp
      hx.2 _ (by linarith only [S.dawn])
  have lo := klittle_base_iff.mp (klittle_iff.mpr (.inr h)) 0.01 (by norm_num)
  rw [abs_one, mul_one, real_scientific, abs_of_nonneg (le_max_right ..)] at lo
  linarith only [hi,(le_max_left _ _).trans lo]

theorem awning_wrap : awning a j ⊆ wrap a j :=
  S.row_mono (by linarith only) (by linarith only)

theorem wrap_fund : wrap a j ⊆ fund a :=
  Set.inter_subset_left.trans (hall_fund S.time_left)

theorem next_desk : wrap a (j+1) ⊆ desk a j true := by
  rw [wrap,row,Nat.cast_add,Nat.cast_one]
  exact Set.inter_subset_inter S.hall_atrium (S.rail_anti (by linarith only))

theorem next_fade (h : X ∈ wrap a (j+1)) :
    kerf a j X = 0 ∧ ¬ Thin a j X := by
  rw [wrap,Nat.cast_add,Nat.cast_one] at h
  exact S.fade (r := j + 1 - 0.45) (by linarith only) (by linarith only [S.plenty]) h.2

theorem tassel_region {t} : belt a j t ⊆ rail a (j-0.21) :=
  Set.inter_subset_right.trans (S.rail_anti (by linarith only))

theorem fine_short : hall a (hour j true) ⊆ atrium a j false := by
  intro X h
  exact ⟨_, S.time (by simp [hour]; norm_num) (by simp [hour]; norm_num),
    by simp [hour]; norm_num, h⟩

omit S in
theorem atrium_halls {fine} {P : KV 4 → Prop}
    (h : ∀ t ∈ hours b, coreTime j ≤ t → hall a t ⊆ atrium a j fine → ∀ X ∈ hall a t, P X) :
    ∀ X ∈ atrium a j fine, P X :=
  fun X ⟨t,w,k,x⟩ => h t w (core_hour.trans k.le) (fun _ y => ⟨_,w,k,y⟩) X x

end Shift

namespace Outfit

variable {a} {j : ℕ} (S : Outfit a j)
include S

theorem tassel_belt {t X} (h : X ∈ belt a j t) :
    tassel a j X = 1 :=
  S.tassel_one (S.tassel_region h)

theorem span_filter [Geo.PostTheory] [ElemTheory] :
    ∃ f, Lid b f ∧ (∀ X ∈ span a j (coreTime j), f X = 1) ∧
      (∀ X, f X ≠ 0 → X ∈ awning a j) := by
  exact S.shade S.frames (by linarith only [S.time_left])
    (by unfold coreTime; linarith only)
    (by linarith only [S.time_left]) (by linarith only)
    (by linarith only [S.plenty])

theorem fine_filter [Geo.PostTheory] [ElemTheory] :
    ∃ f, Lid b f ∧ (∀ X ∈ lobby a j true, f X = 1) ∧
      (∀ X, f X ≠ 0 → X ∈ atrium a j false) := by
  obtain ⟨f,l,h,z⟩ := S.draw_shade S.frames
    (show hour j false < hour j true by simp [hour]; norm_num)
  exact ⟨f,l,fun X x => h X ⟨Shift.atrium_hall x.1,x.2⟩,z⟩

end Outfit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step
