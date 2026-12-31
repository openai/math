module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastFinale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastProduce
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Lighting the relay

The sharp-weather proof: using the actors' one-by-one and
paired verifications to produce the treaty.

## Quiet sentry

We begin by checking that the charge-width neighborhood of
a silent point also misses relay packets (except possibly
the glider packet). Forbidden center angles are detected by
even the earlier slip; we might order a packet from a later
slip. Cf. `Dial.Admit`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Theater

set_option autoImplicit false

noncomputable section

section

open ZoomCalc Stage Silo
open T.Glide

section
variable [Zoom]

private def Center (b : Ann K) (x : K4) : Prop :=
  ∃ q : K4, b.Wide (q 2) ∧ b.chart q = x ∧ ∃ i, |q 3 - b.center i| ≤ b.door/4

private theorem admits_center {d : D.Dial K} {b : Ann K} {x : K4}
    {t : K} (pos : 0 < b.a) (slot : t*d.Δ ≤ b.a*b.door/4) (step : 0 ≤ d.Δ)
    (h : Center b x) :
    d.Admit b t x := by
  obtain ⟨q, hq, rfl, i, hi⟩ := h
  refine ⟨q, hq, rfl, .inr ⟨i, 0, by simp [Turn], fun r hr => ?_⟩⟩
  rw [add_zero, ← mul_sub, abs_mul, abs_of_pos pos]
  refine (mul_le_mul_of_nonneg_left hi pos.le).trans ?_
  rw [← mul_div_assoc, D.Dial.edge]
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg ?_ step)
  · linarith only [slot]
  · exact ((map_zero K.real).symm.trans_lt (K.real_strictMono hr)).le

end

section
variable [Request] [Design] [Forecast] [Block]
variable [Zoom] [Desk] [Calendar]

/-- Quiet and conditioning of the annulus in the persistent environment. -/
public structure House (p : Province) : Prop where
  d : Calendar.Stamp Calendar.dw p.hall.d
  small : p.hall.d ≤ 1
  quiet : 1000 * p.hall.d ^ s 603 ≤ p.hall.ann.a * p.hall.ann.quiet
  regular : p.hall.ann.Regular (Calendar.dw * s 610)

variable {p : Province}

private theorem House.thin (h : House p) :
    p.hall.d ^ s 630 ≤ p.hall.d ^ s 612 ∧ p.hall.d ^ s 612 ≤ p.hall.d ^ s 603 := by
  constructor <;>
  · refine pow_le_pow_of_le_one h.d.pos.le h.small ?_
    exact (Nat.cast_le (α := ℝ)).mp (by eprice [])

private theorem House.step (h : House p) {y : Slip}
    (jump : Calendar.dw * s 630 < y.dialPrices.Δ) :
    (1e9 : K) * y.dial.Δ ≤ p.hall.ann.a * p.hall.ann.door / 4 := by
  have pd : Price 0 (1e9 : K) := by
    rw [show (1e9 : K) = 1000000000 by norm_num]
    exact .ofNat _
  have hi : High (Calendar.dw * s 630) (1e9 * y.dial.Δ) := by
    change High _ (1e9 * mon y.dialPrices.Δ)
    simpa only [zero_add] using pd.mul_high ((Price.mon _).high jump)
  have a := h.d.pow (s 630)
  have lt := (le_abs_self _).trans_lt (hi.abs_lt a.low)
  rw [abs_of_pos a.pos] at lt
  refine lt.le.trans ((h.thin.1.trans h.thin.2).trans ?_)
  have m := (h.d.pow (s 603)).pos
  have w := mul_lt_mul_of_pos_left h.regular.quiet_lt_door h.regular.a.pos
  linarith only [h.quiet, m, w]

/-- In the charge neighborhood, level stays low and the transformed
point cannot lie on a center sector. -/
private theorem House.angle (h : House p) {y : Slip} {x z : K4}
    (jump : Calendar.dw * s 630 < y.dialPrices.Δ)
    (hx : |p.hall.level x| ≤ p.hall.d ^ s 630 / 100)
    (ha : ¬ y.dial.Admit p.hall.ann 1e9 x)
    (hz : High (y.dialPrices.Δ + Calendar.dw * s 610) (z - x))
    (v : Passport.Sky) :
    p.hall.level ((Passport.wind v).pos z) ≤ 2 * p.hall.d ^ s 612 ∧
    ¬ Center p.hall.ann ((Passport.wind v).pos z) := by
  rw [Passport.wind, Rotate.Iso.pos_az_eq]
  constructor
  · rw [Hall.level, Ann.level, h.regular.pitch_time, h.regular.pitch_rot]
    change p.hall.ann.level z ≤ _
    have m := (D.Door.high_level h.regular hz).mono jump.le
    have q := h.d.pow (s 630)
    have r := (le_abs_self _).trans_lt (m.abs_lt q.low)
    rw [abs_of_pos q.pos] at r
    rw [Hall.level] at hx
    linarith only [r, (le_abs_self _).trans hx, h.thin.1, q.pos]
  · intro bad
    have step : Calendar.Stamp y.dialPrices.Δ y.dial.Δ := Calendar.Tag.mon _
    have hy := admits_center h.regular.a.pos (h.step jump) step.pos.le bad
    have hy₀ := (D.Dial.admit_shift h.regular _ _).mp hy
    apply ha
    refine hy₀.perturb h.regular (le_trans ?_ jump.le) step.pos.le step.low hz.sub_symm ?_
    · eprice [Calendar.dw_nonneg]
    refine D.Door.tube h.regular (hx.trans ?_)
    linarith only [h.thin.1, h.thin.2, h.quiet, (h.d.pow (s 630)).pos]

private theorem jump {y : Slip} (a : Capital y) :
    Calendar.dw * s 630 < y.dialPrices.Δ := by
  have m : y.year.η < y.dialPrices.Δ := by eprice [y.pos, a.Δ]
  refine lt_trans ?_ m
  exact lt_of_le_of_lt (by eprice [Calendar.dw_nonneg]) a.η

private theorem leap {y z : Slip} {w r k t}
    (a : Capital y) (b : Capital z) (hw : 0 ≤ w)
    (link : y = z ∨ 10 ^ 100 * y.dialPrices.Δ < z.dialPrices.Δ)
    (m : Means z w k r t) :
    y.dialPrices.Δ + Calendar.dw * s 610 ≤ 1000*t.charge := by
  have pos : 0 ≤ y.dialPrices.Δ := le_trans (by eprice [Calendar.dw_nonneg]) (jump a).le
  have le : y.dialPrices.Δ ≤ z.dialPrices.Δ :=
    link.elim (fun eq => by rw [eq]) (fun h => by linarith only [pos, h])
  eprice [Calendar.dw_nonneg, hw, b.tailored.finer_pos, m.charge, le, pos]

variable [Aperture] [Vista] [Bell] [AlmanacTables] [Rider]

private theorem quiet_angle [Cash] {g : Ensemble}
    (hp : p.OK) (house : House p) (hg : g.OK p)
    {t d k r}
    (fees : Fees t (g.day d).i (g.day d).b.slip (g.day d).w k r)
    {x z : K4} (hx : Silent g.y.b x) (hz : High (1000*t.charge) (z - x))
    (v : Passport.Sky) :
    p.hall.level ((Passport.wind v).pos z) ≤ 2 * p.hall.d ^ s 612 ∧
    ¬ Center p.hall.ann ((Passport.wind v).pos z) := by
  unfold Silent at hx
  rw [hg.y.hall] at hx
  have a := (Cash.audit hp (s := _) hg.y).capital
  have b := Cash.audit hp (s := _) (hg.day d)
  refine house.angle (jump a) hx.1 hx.2 (hz.mono ?_) v
  refine leap a b.capital (hg.day d).nonneg ?_ (b.means fees)
  cases d
  · exact .inl rfl
  · by_cases e : g.pair
    · exact .inr (Cash.move hp hg e).Δ
    · exact .inl (by rw [hg.solo (by simpa using e)]; rfl)

end

/-! ## Where the pair tests are needed -/

open Spark Stave

section
variable [Zoom]

private theorem one : Bright (1 : K) :=
  ⟨1, one_pos, (map_one K.real).le⟩

public theorem positive {x : K} (h : Bright x) : 0 < x :=
  let ⟨_, hr, hx⟩ := h
  ((map_zero K.real).symm.trans_lt (K.real_strictMono hr)).trans_le hx

end

section
variable [Request] [Design] [Forecast] [Block] [PiecerAll] [Zoom]
variable {p : Province} {a b : Take}

/-- Spatial constraints on a cell in use. -/
public structure Seatbelt (p : Province) (a : Take) : Prop where
  hall : a.b.hall = p.hall
  haze {e v c} :
    Bright ((a.half e v).light c) ∨ Bright ((a.half e v).mark a.short c) →
      Bright ((a.half e v).haze a.short c)
  places {e v c} : Bright ((a.half e v).haze a.short c) → a.Places ((a.half e v).win.pos c)

private theorem Seatbelt.of {t} (hh : a.b.hall = p.hall) (solo : a.Solo t)
    (year : a.RoleAt t) :
    Seatbelt p a := by
  refine ⟨hh, ?_, year.places _ _ _⟩
  intro e v c lit
  have groom := (solo.fit.broad e).groom v
  have full : (a.half e v).haze a.short c = 1 :=
    lit.elim (fun l => groom.haze_light a.short (positive l))
      (fun l => groom.haze_mark (positive l))
  exact full.symm ▸ one

public theorem Seatbelt.region (h : Seatbelt p a) {e v c}
    (lit : Bright ((a.half e v).haze a.short c)) :
    a.role.region p.hall ((a.half e v).win.pos c) := by
  rw [← h.hall]
  exact (h.places lit).region

/-- Unbreezed place. -/
public theorem Seatbelt.place {t} (h : Seatbelt p a)
    (v : K → K) {e x stamp c}
    (hc : Place (a.gear t) a.short (((a.costume t).pull v).half e) x stamp c) :
    a.role.region p.hall (x 0) := by
  rw [← hc.pos 0 zero_mem_delta]
  have hz : Bright ((a.half e (v 0)).haze a.short (c 0)) := hc.hazy.fires 0 zero_mem_delta
  exact h.region hz

private theorem Seatbelt.disjoint (ha : Seatbelt p a) (hb : Seatbelt p b)
    (apart : ∀ x, a.role.region p.hall x → b.role.region p.hall x → False)
    (t : Toll) (i : Bool) :
    a.Duet b t i .clear := by
  have dis (e v c d)
      (h : Bright ((a.half e v).light c) ∨ Bright ((a.half e v).mark a.short c))
      (k : Bright ((b.half i v).light d))
      (eq : (a.half e v).win.pos c = (b.half i v).win.pos d) : False := by
    apply apart _ (ha.region (ha.haze h))
    rw [eq]
    exact hb.region (hb.haze (.inl k))
  have no {P : Prop} (h : false = true) : P := Bool.noConfusion h
  exact {
    pledge := {
      strong := fun _ e v => ⟨
        fun h k eq => (dis e v _ _ (.inl h) k eq).elim,
        fun h k eq => (dis e v _ _ (.inr h) k eq).elim⟩
      weak := no
      tiled := no
      roll := no
      rolled := no
      holds := no }
    concord := no
    sparkles := by
      intro _ _ _ _ v x e c d hc hd
      exact (apart _ (ha.place (t := t) v hc) (hb.place (t := t) v hd)).elim
  }

variable [Aperture] [Vista] [Bell] [Rider] [Desk] [Calendar] [AlmanacTables]

/-- Inter-layer tests, just at the possible borders. -/
public structure Borders : Prop where
  rim_fly : Role.Mixed .rim .fly
  rim_arc : Role.Mixed .rim .arc
  arc_bridge : Role.Mixed .arc .bridge
  arc_mate : Role.Mixed .arc .mate
  bridge_mate : Role.Mixed .bridge .mate
  bridge_wall : Role.Mixed .bridge .wall
  mate_wall : Role.Mixed .mate .wall
  wall_pole : Role.Mixed .wall .pole

public theorem exchange {r s : Role} (h : r.Mixed s) : s.Mixed r :=
  fun _ _ hp hg _ _ _ _ _ vs pair => h hp hg vs (Or.symm pair)

variable [Cash] [Unary] (years : ∀ r : Role, r.Years)
include years

private theorem payAgain {s : Stagebill} (hp : p.OK) (hs : s.OK p)
    {t} (f : a.Pays s t) :
    Seatbelt p a := by
  have atBase : a.At s (Toll.base s.b.slip.year) := by
    refine ⟨f.plays, f.eq, ?_⟩
    rw [f.eq]
    exact (Cash.audit hp (s := s) hs).base _ _
  exact .of (by rw [f.eq, hs.hall])
    (Unary.runs _ hp hs rfl atBase) (years _ hp hs rfl atBase)

private theorem mixed_disjoint {r s : Role}
    (apart : ∀ g x, r.region g x → s.region g x → False) : r.Mixed s := by
  intro p g hp hg d a d' b t _ pair f f' i
  have ha := payAgain years hp (hg.day d) f
  have hb := payAgain years hp (hg.day d') f'
  refine ha.disjoint hb ?_ t i
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact apart _
  · exact fun x h k => apart _ x k h

private theorem increasing (m : Borders) {r s : Role} (lt : r.rank < s.rank) :
    r.Mixed s := by
  have e : (0.006 : K) < 0.06 := by norm_num
  cases r <;> cases s <;> try (exfalso; revert lt; decide)
  -- Rim versus later
  · exact m.rim_fly
  · exact m.rim_arc
  · exact mixed_disjoint years fun _ _ h k => not_lt_of_ge h k.2.1
  · exact mixed_disjoint years fun _ _ h k => not_lt_of_ge h k.2.1
  · exact mixed_disjoint years fun _ _ h k => not_lt_of_ge h (e.trans k.2)
  · exact mixed_disjoint years fun _ _ h k => not_lt_of_ge h (e.trans k.2.1)
  -- Fly versus later
  · exact mixed_disjoint years fun _ _ h k => k.1 h
  · exact mixed_disjoint years fun _ _ h k => k.1 h
  · exact mixed_disjoint years fun _ _ h k => k.1 h
  · exact mixed_disjoint years fun _ _ h k => k.1 h
  · exact mixed_disjoint years fun _ _ h k => k.1 h
  -- Arc versus later
  · exact m.arc_bridge
  · exact m.arc_mate
  · exact mixed_disjoint years fun _ _ h k => not_lt_of_ge h.2 k.2
  · exact mixed_disjoint years fun _ _ h k => not_lt_of_ge h.2 k.2.1
  -- Remaining
  · exact m.bridge_mate
  · exact m.bridge_wall
  · exact mixed_disjoint years fun _ _ h k => h.2.2 k.2.2
  · exact m.mate_wall
  · exact mixed_disjoint years fun _ _ h k => h.2.2 k.2.2
  · exact m.wall_pole

public theorem allMixed (m : Borders) {r s : Role} (ne : r ≠ s) :
    r.Mixed s :=
  (lt_or_gt_of_ne (fun e => ne (Role.rank_injective e))).elim
    (increasing years m)
    (fun lt => exchange (increasing years m lt))

end

/-! ## Obligations per pose

We have to commit to strong or weak clearance and rolls
*before* testing any of the special probe families.
-/

section
variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
variable [Rider] [PiecerAll] [Press]
variable [Zoom] [Desk] [Calendar] [AlmanacTables]

/-- In an admissible order. -/
public structure Run (p : Province) (o : Order) : Prop where
  province : p.OK
  order : o.OK p
  house : House p
  finale : Finale p

/-- Bundle all the requirements on that commitment.
Across layers we always use strong clearance. In the bounds
we do not actually have to exhibit a roll in that case.
-/
public structure Union (o : Order) (d : Bool) (a : Take)
    (d' : Bool) (b : Take) (i : Bool) (B : Bond K) : Prop where
  first : o.Called d a
  second : o.Called d' b
  versus : Versus o.e d a d' b
  duet : a.Duet b o.toll i B
  clear : a.role ≠ b.role → B = .clear
  reprice : a.role ≠ .fly → ∀ ⦃t⦄,
    a.Pays (o.e.day d) t → b.Pays (o.e.day d') t → a.Duet b t i B
  fly : a.role = .fly → b.role = .fly →
    (∀ v x, openWake a.b o.toll v x → openWake b.b o.toll v x →
       Double o.toll.wide ((a.booth o.toll).pull v) ((b.booth o.toll).pull v)
         i (B.pull (fun u => v u 2)) x) ∧
    (d = d' → warm (o.e.day d) → ∀ v x, openQuiet a.b v x →
       Double o.toll.wide ((a.costume o.toll).pull v) ((b.costume o.toll).pull v)
         i (B.pull v) x)

/-- Single-case pose tests. -/
public structure Test (o : Order) (a : Take) (c : Costume K) (x : K → K4) : Prop where
  single : Single o.toll.wide c x
  jacket : a.role.rank ≤ 4 → Jacket o.toll.wide c x

/-- All the tests within one probe. -/
public structure Tests (o : Order) (v : K → Passport.Sky) (x : K → K4) : Prop where
  test {d a} : o.Called d a → Test o a ((a.booth o.toll).pull v) x
  double {d a d' b i B} : Union o d a d' b i B →
    Double o.toll.wide ((a.booth o.toll).pull v) ((b.booth o.toll).pull v)
      i (B.pull (fun u => v u 2)) x

variable {p : Province} {o : Order} {d d' : Bool} {a b : Take}

omit [Aperture] [Vista] [Rider] [Press] in
/-- Testing in the original frame. -/
public theorem tests_calm {v : K → K} {x : K → K4}
    (test : ∀ {d a}, o.Called d a → Test o a ((a.costume o.toll).pull v) x)
    (double : ∀ {d a d' b i B}, Union o d a d' b i B →
      Double o.toll.wide ((a.costume o.toll).pull v) ((b.costume o.toll).pull v)
        i (B.pull v) x) :
    Tests o (Passport.calm ∘ v) x where
  test h := by
    rw [Take.booth, Costume.pull_sky_calm]
    exact test h
  double u := by
    rw [Take.booth, Take.booth, Costume.pull_sky_calm, Costume.pull_sky_calm]
    exact double u

namespace Run

variable (h : Run p o)
include h

public theorem day (d) : (o.e.day d).OK p := h.order.1.day d

public theorem hall (ha : o.Called d a) : a.b.hall = p.hall := by
  rw [ha.eq, (h.day d).hall]

private theorem bond [Era]
    (ha : o.Called d a) (hb : o.Called d' b)
    (vs : Versus o.e d a d' b) (i : Bool) :
    ∃ B, Union o d a d' b i B := by
  by_cases same : a.role = b.role
  · by_cases fa : a.role = .fly
    · obtain ⟨B, duet, tests⟩ :=
        h.finale.duets h.order.1 vs fa (same.symm.trans fa) ha.toAt hb.toAt i
      exact ⟨B, ha, hb, vs, duet, fun ne => (ne same).elim, fun ne => (ne fa).elim,
        fun _ _ => tests⟩
    · obtain ⟨B, duet⟩ :=
        Era.duets fa h.province h.order.1 vs rfl same.symm ha.toAt hb.toAt i
      exact ⟨B, ha, hb, vs, duet ha.pays hb.pays, fun ne => (ne same).elim, fun _ => duet,
        fun fly => (fa fly).elim⟩
  · have duet ⦃t⦄ (c : a.Pays (o.e.day d) t) (e : b.Pays (o.e.day d') t) : a.Duet b t i .clear :=
      Era.mixed same h.province h.order.1 vs (.inl ⟨rfl,rfl⟩) c e i
    exact ⟨.clear, ha, hb, vs, duet ha.pays hb.pays, fun _ => rfl,
      fun _ => duet, fun f g => (same (f.trans g.symm)).elim⟩

public theorem roleAt [Era] (ha : o.Called d a) : a.RoleAt o.toll :=
  Era.years a.role h.province (h.day d) rfl ha.toAt

public theorem belt [Unary] [Era] (ha : o.Called d a) : Seatbelt p a :=
  .of (h.hall ha)
    (Unary.runs a.role h.province (h.day d) rfl ha.toAt)
    (h.roleAt ha)

end Run

omit [Aperture] [Vista] [Rider] [Press] in
private theorem called_fees (ha : o.Called d a) :
    Fees o.toll (o.e.day d).i (o.e.day d).b.slip (o.e.day d).w a.crop a.role.rank := by
  have paid := ha.pays.fees
  rw [ha.eq] at paid
  exact paid

omit [Forecast] [Aperture] [Vista] [Bell] [Rider] [PiecerAll] [Press]
  [Desk] [Calendar] [AlmanacTables] in
/-- Only the first two layers reach the annular zone. -/
public theorem near_role {r : Role} {g : Hall K} {x : K4} (where_ : r.region g x)
    (near : g.level x ≤ 2 * g.d ^ s 612) :
    r = .rim ∨ r = .fly := by
  cases r
  · exact .inl rfl
  · exact .inr rfl
  all_goals exact (where_.1 near).elim

namespace Run

variable (h : Run p o)
include h

private theorem rich [Cash] (ha : o.Called d a) (rank : a.role.rank ≤ 4) :
    o.toll.cap ≠ 0 := by
  have m := (Cash.audit h.province (h.day d)).means (called_fees ha)
  have high : 0 < o.toll.η := lt_of_le_of_lt (by eprice [Calendar.dw_nonneg]) m.η
  rcases m.fee with eq|⟨later,_⟩
  · exact (high.trans_le (eq.ge.trans m.cap_fee)).ne'
  · exact ((by decide : ¬ (6 : Year.Rank) ≤ 4) (later.trans rank)).elim

variable [Unary] [Era]

private theorem dummy (ha : o.Called d a) (late : ¬ a.role.rank ≤ 4) : a.Dummy := by
  intro e v c
  dsimp only
  rw [h.hall ha]
  intro near
  have low : p.hall.level ((a.half e v).win.pos c) ≤ 2 * p.hall.d ^ s 612 :=
    ((le_abs_self _).trans near).trans (by
      linarith only [h.house.thin.1, (h.house.d.pow (s 630)).pos])
  have belt := h.belt ha
  apply not_or.mp
  intro lit
  apply late
  rcases near_role (belt.region (belt.haze lit)) low with r|r
  · rw [r]; decide
  · rw [r]

variable [Cash]

public theorem lit {P : Tabs.Weather (Fin 3)}
    (probes : ∀ q ∈ P \ Passport.broad o.toll, ∃ v x,
      Tests o v x ∧ q = Tabs.ray (fun u => (v u, x u))) :
    o.Lit P where
  token ha fly := h.finale.token (h.day _) fly ha.toAt
  single ha _ path :=
    let ⟨v,x,t,eq⟩ := probes _ path
    ⟨v,x,(t.test ha).single,eq⟩
  lining {d a} ha := by
    by_cases rank : a.role.rank ≤ 4
    · refine .inr ⟨(h.roleAt ha).clad rank, h.rich ha rank, ?_⟩
      intro q path
      obtain ⟨v,x,t,eq⟩ := probes _ path
      exact ⟨v,x,(t.test ha).jacket rank,eq⟩
    · exact .inl (h.dummy ha rank)
  double ha hb vs i := by
    obtain ⟨B,u⟩ := h.bond ha hb vs i
    refine ⟨B, u.duet.pledge, ?_⟩
    intro q path
    obtain ⟨v,x,t,eq⟩ := probes _ path
    exact ⟨v,x,t.double u,eq⟩

/-! ## Awake probes -/

/-- Off the glider, dispense even with leasing to challenges:
there are no encounters through a silent neighborhood. -/
private theorem hidden (ha : o.Called d a) (fa : a.role ≠ .fly)
    {x y : K4} (hx : Silent o.e.y.b x) (hy : High (1000*o.toll.charge) (y - x))
    {e v c} (lit : Bright (((a.booth o.toll).half e v).haze a.short c))
    (eq : ((a.booth o.toll).half e v).win.pos c = y) :
    False := by
  obtain ⟨near, no⟩ :=
    quiet_angle h.province h.house h.order.1 (called_fees ha) hx hy v
  change (Passport.wind v).symm.pos ((a.half e (v 2)).win.pos c) = y at eq
  rw [← eq, Rotate.Iso.pos_pos_symm] at near no
  change Bright ((a.half e (v 2)).haze a.short c) at lit
  have belt := h.belt ha
  have rim := (near_role (belt.region lit) near).resolve_right fa
  apply no
  rw [← belt.hall]
  exact ((belt.places lit).rim rim).2

end Run

variable {v : K → Passport.Sky} {x : K → K4}

omit [Aperture] [Vista] [Rider] [Press] in
private theorem opens (ha : o.Called d a) (fa : a.role = .fly)
    (path : o.Awake (fun u => (v u, x u))) :
    openWake a.b o.toll v x := by
  have r : a.role.rank = 4 := by rw [fa]
  rw [ha.eq]
  exact ⟨path.wake d _ ha.outer r, path.arc, path.nom d⟩

namespace Run

variable [Unary] [Era] [Cash] (h : Run p o)
include h

private theorem lease (ha : o.Called d a) (path : o.Awake (fun u => (v u, x u))) :
    let c := (a.booth o.toll).pull v
    ∃ σ, Charged o.toll.wide false c x σ ∧ Lined c x σ ∧
      ∀ e b, σ e b → a.role = .fly := by
  by_cases fa : a.role = .fly
  · obtain ⟨σ, bc, lined⟩ :=
      h.finale.wake (h.day d) fa ha.toAt v x (opens ha fa path)
    exact ⟨σ, bc, lined, fun _ _ _ => fa⟩
  have r : a.role.rank ≠ 4 := fun eq => fa (Role.rank_injective eq)
  have quiet := path.silent d _ ha.outer r
  have nom : Tabs.Solid Tabs.arc (fun u => Passport.base a.b.nom (v u) (x u)) := by
    rw [ha.eq]
    exact path.nom d
  refine ⟨fun _ _ => False, ?_, fun _ _ a => False.elim a.stamp, fun _ _ => False.elim⟩
  exact {
    arc := path.arc
    fixed := by intro bad; cases bad
    nom := nom
    cut := fun _ _ a => False.elim a.stamp
    lease := by
      intro e y _ hy _ u hu c lit eq
      exact (h.hidden ha fa (quiet u hu) (hy u hu) (e := e) (v := v u) (c := c) lit eq).elim
  }

public theorem awake (path : o.Awake (fun u => (v u, x u))) : Tests o v x where
  test ha := by
    obtain ⟨_, charged, lined, _⟩ := h.lease ha path
    exact ⟨⟨_, _, charged⟩, fun _ => .inr ⟨_, charged, lined⟩⟩
  double {d a d' b i B} u := by
    by_cases both : a.role = .fly ∧ b.role = .fly
    · exact (u.fly both.1 both.2).1 v x (opens u.first both.1 path)
        (opens u.second both.2 path)
    obtain ⟨_, charged, _, fa⟩ := h.lease u.first path
    obtain ⟨_, charged', _, fb⟩ := h.lease u.second path
    exact ⟨false, _, _, charged, charged', fun _ _ _ a b =>
      (both ⟨fa _ _ a.stamp, fb _ _ b.stamp⟩).elim⟩

public theorem aware {P} (paths : o.Aware P) : o.Lit P := by
  apply h.lit
  intro q hq
  obtain ⟨a, path, eq⟩ := paths q hq
  exact ⟨_, _, h.awake (v := fun u => (a u).1) (x := fun u => (a u).2) path, eq⟩

end Run
end

/-! ## Thus the treaty follows -/

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
variable [Rider] [PiecerAll] [Press] [Head]

public theorem treaty [Producer] [Gaslamp] : Treaty :=
  Producer.treaty (fun hp ho paths => Gaslamp.awake hp ho paths)

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Theater.treaty

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Theater
