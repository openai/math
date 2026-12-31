module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnFuseBank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Admission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineOffice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# The trading floor

Calendar geometry of potential failure of currency compatibility.
For F.D9. An activated desk (`Desk`) has at least one slot and an
eligible footprint `Chamber` (crossing or fresh meeting). In
particular old meetings have been avoided here.

* A fresh noncutting issuer assures a desk.
* Likewise any issuer in the cropped region (step age).

And at full meetings the aperture depths are localized as expected.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Fuse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Place Aurora
open scoped Classical
open ZoomCalc Finset

variable [Request] [Design] [Forecast] [Zoom] [Size] {m : Menu} {b : Book}

variable (o : Office b) (e : Age)

/-- Credentials used in the classification, low in the Era hierarchy. -/
structure Scene : Prop where
  ready : b.Ready
  tariff : o.a.Tariff
  venue : o.a.Venue
  banked : Banked o.a
  geometry : o.Geometry
  admission {e : Age} : e.Valid b → (e.showing o.toJar).Admission
  coinage : o.vignette.Coinage

section

variable (d : SeatPoint) (c : o.a.Cell)

/-- Active candidate ray; all payloads are tested for linear price
compatibility without regard to digit budgets. -/
structure Present (r : Ray b.page) : Prop where
  active : (e.showing o.toJar).Active d c r.node.job
  hit : (e.showing o.toJar).Hit d c r.node.job r

def rays : Set (Ray b.page) := {r | Present o e d c r}

/-- Simultaneous appointments are possible, but only fresh ones. -/
structure Desk : Prop where
  nonempty : (rays o e d c).Nonempty
  chamber : Chamber e.j (rays o e d c)

/-- At the meeting. -/
structure Pit (n : Node b.page) : Prop where
  active : (e.showing o.toJar).Active d c n.job
  wing : (e.showing o.toJar).Wing d c n.job n

end

/-- Region used to avoid old meetings. -/
def Strip (X : K4) : Prop :=
  Fuzzy (b.ann.level X) (o.a.depth (e.j - 0.24))

variable {o e} {d : SeatPoint} {c : o.a.Cell}
  {r : Ray b.page} {n : Node b.page} {job : Job b.page} {k : Stem o.a}

lemma speaks_present (p : (e.showing o.toJar).Speaks d k) : Present o e d k.c k.r :=
  ⟨p.active, p.hit⟩

lemma Present.works (p : Present o e d c r) : o.a.works c r.node.job :=
  p.active.slot.works

namespace Scene
variable (scene : Scene o) (ev : e.Valid b)
include scene ev

lemma sound : (e.showing o.toJar).Sound :=
  ⟨ev.program_sound scene.tariff.f _, ev.width_x scene.tariff.f,
    ev.width_time scene.tariff.f, fun eq => by cases eq⟩

lemma py_pos : 0 < b.py e.t :=
  lt_of_lt_of_le (by have := scene.tariff.f; eprice [this])
    (scene.sound ev).program.pad.1

lemma py_le : b.py e.t ≤ 0.2 * b.d :=
  (scene.sound ev).program.pad.2.trans (by have := scene.tariff.f; eprice [this])

lemma age_unique {c' job'}
    (a : (e.showing o.toJar).Active d c job) (a' : (e.showing o.toJar).Active d c' job') :
    c = c' ∧ job = job' :=
  scene.geometry.seating.unique (scene.sound ev) (scene.sound ev) a a'

lemma unique {c' : o.a.Cell} {r'}
    (p : Present o e d c r) (p' : Present o e d c' r') : c = c' :=
  (scene.age_unique ev p.active p'.active).1

private lemma candidates (a : (e.showing o.toJar).Active d c job) :
    rays o e d c = {r | (e.showing o.toJar).Hit d c job r} := by
  ext r; constructor
  · intro p
    change Present .. at p
    rw [(scene.age_unique ev a p.active).2]
    exact p.hit
  · intro h
    change (e.showing o.toJar).Hit .. at h
    obtain rfl := h.job
    exact ⟨a, h⟩

lemma pit_wing (p : Pit o e d c n) :
    rays o e d c = n.wing := by
  rw [scene.candidates ev p.active]
  exact ((scene.admission ev).grammar.wing p.active p.wing).1

private lemma desk_if (p : Present o e d c r)
    (hp : ∀ n, Pit o e d c n → r ∈ n.wing → n ∈ hot e.j ∧ n.kind ≠ .cut) :
    Desk o e d c := by
  refine ⟨⟨r, p⟩, ?_⟩
  rcases (scene.admission ev).grammar.crossing p.active ⟨r, p.hit⟩ with
    ⟨n, w⟩ | ⟨r, r', eq⟩
  · have pit : Pit o e d c n := by
      constructor
      · rw [w.1]; exact p.active
      · rw [w.1]; exact w
    rw [scene.pit_wing ev pit]
    obtain ⟨f, nc⟩ := hp _ pit (by rw [← scene.pit_wing ev pit]; exact p)
    exact .inr ⟨_, f, nc, Set.Subset.rfl⟩
  · rw [scene.candidates ev p.active, eq]
    exact .inl ⟨_, _, Set.Subset.rfl⟩

lemma fresh_desk (p : Present o e d c r) (fr : Fresh e.j r) (nc : r.node.kind ≠ .cut) :
    Desk o e d c := by
  refine scene.desk_if ev p ?_
  rintro n _ (e|⟨_, t⟩)
  · subst n; exact ⟨fr, nc⟩
  · refine ⟨Nat.le_trans fr (Node.prior_lt t).le, ?_⟩
    cases n using Node.cases
    · cases t
    · intro h; cases h

private lemma location (p : Pit o e d c n) :
    Price (b.py e.t) (o.a.cartDay d.2.2 - o.a.birth c n) ∧
      Fuzzy (o.a.depth (o.a.birth c n)) (b.ann.level d.2.2) := by
  obtain ⟨q, hq, _⟩ := scene.geometry.seating.center p.active.lit p.active.slot.window
  have on := ((scene.geometry.seating.seated hq).node _ _).mp p.wing.2.2
  obtain ⟨_, price, fuzzy, _⟩ := scene.geometry.layout.born_node _ p.active.slot.works
    (scene.py_pos ev) (scene.py_le ev) on
  rw [Atlas.cartDay, ← hq.screen, Atlas.screen, scene.geometry.aperture.level
    (scene.geometry.aperture.shutter hq.stalls.2)]
  exact ⟨price, fuzzy⟩

lemma pit_price (p : Pit o e d c n) :
    Price (b.py e.t) (o.a.cartDay d.2.2 - o.a.birth c n) :=
  (scene.location ev p).1

omit ev in
private lemma length_pos : 0 < o.a.stretch * b.δ^2 :=
  mul_pos scene.venue.pos (pow_pos scene.tariff.δ_pos _)

lemma pit_depth (p : Pit o e d c n) :
    High (2*b.d) (b.ann.level d.2.2 - o.a.depth (o.a.birth c n)) := by
  have scale := scene.venue.stretch.mul (scene.tariff.δ.price.pow 2)
  have factor {x y : K} :
      x - o.a.depth y = -(o.a.toFieldData.day b x - y) * (o.a.stretch * b.δ^2) := by
    rw [Atlas.depth_eq, FieldData.day]
    have h := div_mul_cancel₀ x scene.length_pos.ne'
    linear_combination -h
  rw [factor, ← Atlas.cartDay]
  exact ((scene.pit_price ev p).neg.mul scale).high (by push_cast; linarith only [scene.py_pos ev])

omit scene ev [Zoom] [Size] in
lemma uncut {n : Node m} (pos : 0 < e.j) (fr : n ∈ hot e.j) : n.kind ≠ .cut := by
  intro k
  have zero : n.date.val = 0 := by
    cases n using Node.cases with
    | root job => cases job <;> cases k; rfl
    | kid => cases k
  exact (Nat.lt_irrefl _) ((show 0 < n.date.val from lt_of_lt_of_le pos fr).trans_le zero.le)

lemma strip_desk (p : Present o e d c r) (x : Strip o e d.2.2)
    (pos : 0 < e.j) (last : e.j ≤ Rung.steps b.page) :
    Desk o e d c := by
  refine scene.desk_if ev p (fun n pit _ => ?_)
  suffices fr : e.j ≤ n.date.val from ⟨fr, uncut pos fr⟩
  by_contra! lt
  have sci n b d : K.real (OfScientific.ofScientific n b d) = OfScientific.ofScientific n b d := by
    erw [NNRatCast.toOfScientific_def, map_nnratCast]
    rfl
  have fuzzy := (scene.location ev pit).2.trans x
  rw [Atlas.depth_eq, Atlas.depth_eq,
    show (_ : K) - ((e.j:K)-0.24) =
      K.real ((Rung.steps b.page : ℝ) + 2 - (e.j - 0.24)) by
      simp only [map_sub, map_add, map_natCast, map_ofNat, sci]] at fuzzy
  have hi := scene.geometry.layout.earlier n pit.active.slot.works
    (Nat.ne_of_lt (lt.trans_le last))
  have wanted := fuzzy.lt_coeff scene.length_pos
    (b := (Rung.steps b.page : ℝ) + 2 - (n.date.val + 0.73)) (by
      have g : (n.date.val : ℝ) + 1 ≤ e.j := by exact_mod_cast lt
      linarith only [g])
  simp only [map_sub, map_add, map_natCast, map_ofNat, sci] at wanted
  exact (not_lt.mpr (sub_le_sub_left hi _)) (lt_of_mul_lt_mul_right wanted scene.length_pos.le)

omit ev in
lemma pit_of_hits (h : Ask b.page)
    (all : ∀ p, Present o e d c (h.hit p)) :
    Pit o e d c h.node := by
  refine ⟨(all dims.mate).active, rfl, (all dims.mate).hit.allows, ?_⟩
  exact scene.geometry.layout.wing h.node (all dims.mate).works (.inl rfl) (.inl rfl)
    (fun eq => dims.mate_ne (by rw [← part_hit h dims.mate, eq, part_hit]))
    (all dims.mate).hit.onRay (all dims.mark).hit.onRay

omit scene ev in
lemma pit_prev (p : Pit o e d c n) {arm} (prev : n.prev? = some (r, arm)) :
    n.date.val ≤ e.j ∧ ¬ Fresh e.j r := by
  have allowed := p.wing.2.1
  have pair : n.kind = .pair := by
    cases n using Node.cases
    · cases prev
    · rfl
  have lt : n.date.val < e.j + 1 := by
    rcases allowed with h|⟨_, h⟩|h
    · rw [pair] at h; contradiction
    · rw [pair] at h; contradiction
    exact h.trans_le e.count_bounds.2
  have prior := Fin.lt_def.mp (Node.prior_lt prev)
  have le := Nat.le_of_lt_succ lt
  exact ⟨le, not_le.mpr (prior.trans_le le)⟩

variable {d' : SeatPoint}

lemma speaks_close (p : (e.showing o.toJar).Speaks d k)
    (close : High (100*b.d) (d'-d)) :
    (e.showing o.toJar).Speaks d' k :=
  ((scene.admission ev).sturdy.small p.active.lit close).speaks.mp p

lemma present_close (p : Present o e d c r)
    (close : High (100*b.d) (d'-d)) :
    Present o e d' c r :=
  let also := (scene.admission ev).sturdy.small p.active.lit close
  ⟨also.active.mp p.active, (also.hit p.active).mp p.hit⟩

lemma rays_close (close : High (100*b.d) (d'-d)) (c : o.a.Cell) :
    rays o e d' c = rays o e d c :=
  Set.ext fun _ =>
    ⟨fun p => scene.present_close ev p (by rw [← neg_sub]; exact close.neg),
     fun p => scene.present_close ev p close⟩

lemma desk_close (desk : Desk o e d c) (close : High (100*b.d) (d'-d)) :
    Desk o e d' c := by
  constructor <;> rw [scene.rays_close ev close]
  · exact desk.nonempty
  · exact desk.chamber

omit ev in
lemma pit_of_rays (sub : n.wing ⊆ rays o e d c) :
    Pit o e d c n :=
  scene.pit_of_hits (n.ask (Classical.arbitrary _)) fun _ => sub (.inl rfl)

lemma pit_close (p : Pit o e d c n) (close : High (100*b.d) (d'-d)) :
    Pit o e d' c n :=
  scene.pit_of_rays (by rw [scene.rays_close ev close, scene.pit_wing ev p])

end Scene

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Fuse
