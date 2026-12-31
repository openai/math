module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Truck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Shelter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnPacket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GraftVentLaw

/-!
# Protecting chambers by screening

Physics tools for the active chamber (F D8–9):

* Stability of the vault and of observing regions. Projecting
  a floor law.
* The mesh burn: solutions and variations respect screened
  support and sky symmetries specified by a gate (`Brazier.grade`).
* The quarantine gate, which suppresses pure G-nonzero waves.
* Comparing inputs near just a single yaw and sky. In the
  quarantine and at full mac retention we get a truly local
  pressure law (`Roost.serve`). Consequences for support.

This works without specifying exactly which office or sky schedule
we are using, so long as it meets the local axioms of the setting.
Later we verify these. In particular we use this calculus both
at cuts and in the suffix.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

open ZoomCalc Place Aurora
open scoped Classical

section
variable [Request] [Design] [Forecast] [Zoom] {b : Book}

open Band

/-! ## Geometry -/

section

open Band.Shelter
variable {a : Atlas b} (h : Shelter a)
include h

omit h in
private theorem shade_of_tiny {X : K4} (hx : Price (2*b.d) (b.ann.level X)) :
    Fuzzy |b.ann.level X| (2*b.dial.Hdiam) := by
  have p : High (largeCost b) _ := hx.high (by linarith only [large_d b, Band.d_pos b])
  have g := p.abs_lt (twice_H b).low
  rw [abs_of_pos (show 0 < 2*b.dial.Hdiam from mul_pos (by norm_num) b.yr.nextScale.Hdiam_pos)] at g
  exact .of_le g.le

theorem shade_lit {X} (hx : b.Lit X) : Fuzzy |b.ann.level X| (2*b.dial.Hdiam) := by
  obtain ⟨p,hp,rfl⟩ := hx
  exact shade_of_tiny ((h.shutter_level hp).symm ▸ hp.depth)

theorem shade_walk {p} (hp : Walk b p) {Y}
    (hy : Price (101*b.d) (Y - b.ann.pocketChart p)) :
    Fuzzy |b.ann.level Y| (2*b.dial.Hdiam) := by
  have he : High (2*b.d) (b.ann.level Y - b.ann.level (b.ann.pocketChart p)) :=
    Door.high_level h.regular (hy.high (by linarith only [h.w_d, Band.d_pos b]))
  rw [h.chart_level (hp.2.mono (small_cost _))] at he
  exact shade_of_tiny (by simpa using he.price.add hp.2)

private theorem day_carry (q : ℝ) :
    ∃ r, ∀ ⦃X Y⦄, Price r (Y-X) → Price q (a.cartDay X - a.cartDay Y) := by
  obtain ⟨p,hp⟩ := exists_price ((a.stretch * b.δ^2)⁻¹)
  refine ⟨q-p+b.w+1, fun {X Y} hy => ?_⟩
  have g : High (q-p) (b.ann.level Y - b.ann.level X) :=
    Door.high_level h.regular (hy.high (lt_add_one _))
  rw [Atlas.cartDay, Atlas.cartDay, FieldData.day, FieldData.day, sub_sub_sub_cancel_left,
    ← sub_div, div_eq_mul_inv]
  simpa only [sub_add_cancel] using g.price.mul hp

theorem choke_leak (j : ℕ) (X : K4) :
    ∀ᶠ Y in nhdsZ X, b.Lit Y → Age.Choke a j Y → Age.Choke a j X := by
  obtain ⟨r, hr⟩ := day_carry h (b.py (j+0.2))
  refine eventually_nhdsZ_iff.mpr ⟨max r (radius b + 1), ?_⟩
  intro Y hy l k
  have g : Price (largeCost b) (b.ann.level Y) := by
    obtain ⟨p,hp,rfl⟩ := l
    rw [h.shutter_level hp]
    exact hp.depth.mono (small_cost _)
  refine ⟨?_, h.admit_of_near g k.2 ?_⟩
  · simpa only [sub_add_sub_cancel] using (hr (hy.mono (le_max_left ..))).add k.1
  · exact (hy.high (lt_of_lt_of_le (lt_add_one _) (le_max_right ..))).sub_symm

end

variable [E.Size] {o : Office b}

section

variable {s : Show o.toJar} (st : s.Sturdy) (late : s.program.stage = .late)
include st late

omit st in
theorem vault_not_open {X} (hx : Vault o X) : ¬ s.Open X :=
  fun h => hx.2 (h.resolve_left (not_not.mpr late))

theorem vault_lock {X Y} (hx : Vault o X) (hy : Price (101*b.d) (Y-X)) : Vault o Y := by
  have k : Price (101*b.d) ((0,0,Y)-(0,0,X) : SeatPoint) := by
    rw [Prod.mk_sub_mk, Prod.mk_sub_mk, sub_self, sub_self]
    exact .pair .zero (.pair .zero hy)
  have a := st.small hx.1 (k.high (by linarith only [Band.d_pos b]))
  exact ⟨a.lit.mp hx.1, fun w =>
    vault_not_open late hx ((a.open_slot hx.1).mpr (.inr w))⟩

theorem not_vault_halo {X} (hx : ¬ Vault o X) : ∀ᶠ Y in nhdsZ X, ¬ Vault o Y :=
  eventually_nhdsZ_iff.mpr
    ⟨_, fun _ hy hw => hx (vault_lock st late hw hy.sub_symm)⟩

end

/-! ## Paying a floor law -/

variable [Place.Socket] {j : ℕ}

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

section

variable {P : Packet b.page → Packet b.page}
  {L : Packet b.page → Packet b.page → Packet b.page} {p p' : ℝ}
  (pnl : FloorLaw o j P L p)

include pnl

theorem FloorLaw.raise_loss (le : p ≤ p') : FloorLaw o j P L p' :=
  { pnl with
    price h k v := (pnl.price h k v).mono (by gcongr)
    lip h k v := (pnl.lip h k v).mono (by gcongr)
    lipL h k a f g := (pnl.lipL h k a f g).mono (by gcongr)
    first h k a f g := (pnl.first h k a f g).mono (by gcongr) }

omit pnl in
private theorem pay_at (latch : Latch o (.wage j true)) {X u v}
    (hu : Cabin o (.wage j true) u) (hv : Cabin o (.wage j true) v)
    (e : AtCart X u v) : AtCart X (pay o u) (pay o v) := by
  intro a w
  by_contra h
  have ne : pay o (u-v) a (w,X) ≠ 0 := by
    rw [(linear_pay o).map_sub]
    exact sub_ne_zero.mpr h
  obtain ⟨_, _, h'⟩ := latch.pay_law.origin (latch.sub hu hv) ne
  exact h' (sub_eq_zero.mpr (e _ _))

theorem FloorLaw.pay (latch : Latch o (.wage j true))
    (adv : ∀ ⦃u v⦄, Floorboard o j u → Floorboard o j v → Floorboard o j (u+v))
    (le : p + handle o ≤ p') :
    FloorLaw o j (fun u => pay o (P u)) (fun u v => pay o (L u v)) p' where
  zero := by rw [pnl.zero, pay_zero]
  add h k a := by rw [pnl.add h k a, (linear_pay o).map_add]
  smul h k c := by rw [pnl.smul h k, (linear_pay o).map_smul]
  price h k v := (latch.pay_law.price (pnl.cabinL h k) (pnl.price h k v)).mono
    (by linarith only [le])
  lip h k v := by
    rw [← (linear_pay o).map_sub]
    exact (latch.pay_law.price (latch.sub (pnl.cabin h) (pnl.cabin k)) (pnl.lip h k v)).mono
      (by linarith only [le])
  lipL h k a f g := by
    rw [← (linear_pay o).map_sub]
    exact (latch.pay_law.price (latch.sub (pnl.cabinL h a) (pnl.cabinL k a))
      (pnl.lipL h k a f g)).mono (by linarith only [le])
  first h k a f g := by
    rw [← (linear_pay o).map_sub, ← (linear_pay o).map_sub]
    exact (latch.pay_law.price
      (latch.sub (latch.sub (pnl.cabin (adv h k)) (pnl.cabin h)) (pnl.cabinL a k.toPlank))
      (pnl.first h k a f g)).mono (by linarith only [le])
  cabin h := latch.pay_law.closed (pnl.cabin h)
  cabinL h k := latch.pay_law.closed (pnl.cabinL h k)
  real h e := by rw [← latch.pay_companion (pnl.cabin h), pnl.real h e]
  realL h k e g := by rw [← latch.pay_companion (pnl.cabinL h k), pnl.realL h k e g]
  germ h k e := pay_at latch (pnl.cabin h) (pnl.cabin k) (pnl.germ h k e)
  germL h k r s f g := pay_at latch (pnl.cabinL h r) (pnl.cabinL k s) (pnl.germL h k r s f g)
  rear h k f g _ hl := by
    rw [latch.out_pay (pnl.cabin h) _ hl, latch.out_pay (pnl.cabin k) _ hl, pnl.rear h k f g _ hl]

theorem FloorLaw.choke (h : Shelter o.a) (zero : Plank o j 0) {u v}
    (hu : Floorboard o j u) (hv : Plank o j v)
    (k : ∀ ⦃a z⦄, v a z ≠ 0 → Age.Choke o.a j z.2) {a z}
    (nz : L u v a z ≠ 0) : Age.Choke o.a j z.2 := by
  refine Classical.byContradiction fun hx => ?_
  have e : ByCart z.2 v 0 := by
    apply (choke_leak h j z.2).mono
    intro Y hf a w
    change v a (w,Y) = 0
    exact by_contra fun n => hx (hf (hv.cabin.vault n).1 (@k a (w,Y) n))
  have zeroL : L u 0 = 0 := by simpa using pnl.smul hu zero 0
  exact nz ((pnl.germL hu hu hv zero (Filter.Eventually.of_forall fun _ _ _ => rfl) e a z.1).trans
    (by rw [zeroL]; rfl))

end

end

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom] {m : Menu} {b : Book}

/-! ## Gates -/

/-- Meeting the screen. -/
def Keen (g : Gate m) (f : Packet m) : Prop :=
  ∀ i j, g.Holds (fun z => f z.1 z.2 i j)

namespace Keen

variable {g : Gate m} {f : Packet m} (hf : Keen g f)

private theorem ent (f : Packet m) (d l i j) :
    f.seats d l i j = seat (fun z => f z.1 z.2 i j) d l :=
  seat_entry ..

include hf

theorem ok : Routed g.ok f := by
  intro d l hl ne
  by_contra h
  apply ne
  ext i j : 1
  rw [ent]
  exact by_contra fun hz => h ((hf i j).ok hl hz)

theorem axis {d l} (h : g.axis d) (hl : CartInt l) (u : K) :
    f.seats (d.shift u) l = g.weight u d l • f.seats d l := by
  ext i j : 1
  rw [Matrix.smul_apply, ent, ent]
  exact (hf i j).axis hl h u

omit hf

theorem make (hq : g.quiet = ∅) (ok : Routed g.ok f)
    (axis : ∀ ⦃d l⦄, g.axis d → CartInt l → ∀ u,
      f.seats (d.shift u) l = g.weight u d l • f.seats d l) :
    Keen g f := fun i j => {
  ok hl ne := ok hl (fun h => ne (by rw [← ent, h]; rfl))
  axis hl h u := by rw [← ent, ← ent, axis h hl]; rfl
  quiet hx := by rw [hq] at hx; exact hx.elim
}

end Keen

abbrev stockade (ok : PixelSite → Label m → Prop) : Gate m :=
  { Gate.blank with ok }

theorem Routed.keen {ok : PixelSite → Label m → Prop} {f}
    (hf : Routed ok f) : Keen (stockade ok) f :=
  .make rfl hf fun _ _ h => h.elim

namespace Mesh
omit [Size] [Socket]

variable {j : Jar b} {s : Show j} {t : Ret} {ok}
    (h : Mesh s t ok)
include h

theorem tile : (stockade ok).Tile s .bare where
  zero := h.zero
  add := h.add
  weight_zero _ _ := rfl
  weight_add _ _ _ _ _ _ hx := hx.elim
  axis := Iff.rfl
  halo hx := hx.elim
  closed := .bare
  plate _ hx := hx.elim
  still _ hx := hx.elim
  band p a v v' k := ⟨h.band p a v v' k, fun _ _ _ => rfl⟩
  fixed := by
    obtain ⟨r, hr⟩ := h.fixed
    exact ⟨r, fun _ _ p a v k => ⟨iff_of_eq (congrFun (hr p a v) k), fun _ _ _ => rfl⟩⟩

theorem rail (ht : t ≠ .full) : (stockade ok).Rail s t Set.univ where
  ride r _ hl hx hy hy' := ⟨h.ride r hl hx hy hy', False.elim, False.elim⟩
  focus _ := rfl
  quiet _ := rfl
  global he := (ht he).elim

end Mesh

/-! ## The screened burn -/

variable (o : Office b) (s : Show o.toJar) (t : Ret)

structure Brazier : Prop where
  hot : o.Hot
  guarded : o.Guarded
  venue (i j) : (fun a x => o.oracle.venue a x i j) ∈ (o.oracle.cue .bare).cue
  valid : s.Valid
  not_full : t ≠ .full
  wild {u} : MetB (o.house s .warm) u → (o.house s .warm).Wild u.split
  paid {u} : Kindling b (o.house s .warm) u →
    (o.house s .warm).Paid (o.rig.furnace t) .bare (u.spill o.oracle.venue)

variable {o s t}

namespace Brazier

variable {g : Gate b.page} (B : Brazier o s t) (tile : g.Tile s .bare)
    {u : Packet b.page}

include B tile

theorem corner : o.Corner s .warm g .bare :=
  B.guarded.corner B.valid Season.warm_valid tile

private theorem tent_stable : (o.tent s .warm g).space.Stable :=
  (B.corner tile).room.full.stable

theorem venue_met : (o.tent s .warm g).Met o.oracle.venue :=
  fun i j => (B.corner tile).room.heard.signal (B.venue i j)

private theorem split₁ (hu : (o.tent s .warm g).Has u) :
    (o.tent s .warm g).Met u.split.1 := by
  intro i j
  change o.booth s .warm g (fun z => Clock.mean (u z.1) z.2.2 i j)
  simp_rw [Clock.mean_apply_apply]
  exact (B.corner tile).room.mean (hu i j)

private theorem refine_wave (hu : (o.tent s .warm g).Has u)
    (hw : (o.house s .warm).Wave u.split.2) :
    (o.tent s .warm g).Wave u.split.2 where
  has := hu.sub (B.tent_stable tile) (B.split₁ tile hu)
  mean := hw.mean
  sliced := hw.sliced

theorem tent_paid (hu : Kindling b (o.house s .warm) u) (ku : Keen g u) :
    (o.tent s .warm g).Paid (o.rig.furnace t) .bare (u.spill o.oracle.venue) := by
  have hm : (o.tent s .warm g).Has u := fun i j => ⟨hu.met.has i j, ku i j⟩
  have h := B.paid hu
  exact ⟨⟨(B.venue_met tile).add (B.tent_stable tile) (B.split₁ tile hm), h.metric.2⟩,
    B.refine_wave tile hm h.wave, h.price⟩

theorem tent_wild (hu : MetB (o.house s .warm) u) (ku : Keen g u) :
    (o.tent s .warm g).Wild u.split := by
  have hm : (o.tent s .warm g).Has u := fun i j => ⟨hu.met.has i j, ku i j⟩
  have h := B.wild hu
  exact ⟨B.split₁ tile hm, h.symm, B.refine_wave tile hm h.wave, h.bound⟩

theorem wave_buzz {t'} (hu : (o.tent s .warm g).Wave u) :
    Keen g (buzz o.rig t' u) := by
  have h : (o.tent s .warm g).Has (buzz o.rig t' u) := by
    simpa only [Clock.osc_of_mean_zero (hu.mean _)] using! (B.corner tile).buzz t' hu.has
  exact fun i j => (h i j).2

variable [VentTheory] [ButterflyTheory]

/-- The retained coefficient respects screening when all directions it
actually uses respect it. -/
theorem grade (rail : g.Rail s t Set.univ)
    {σ : Type} [Finite σ] {v : σ → Packet b.page} {I : Finset σ}
    (hu : Kindling b (o.house s .warm) u)
    (hv : ∀ i, MetB (o.house s .warm) (v i))
    (ku : Keen g u) (kv : ∀ i ∈ I, Keen g (v i)) :
    (o.tent s .warm g).Graded (o.rig.furnace t) (mold o.rig t u v I) := by
  have lit : (o.tent s .warm g).Lit (o.rig.furnace t) .bare :=
    VentTheory.lit B.hot.sound ((B.corner tile).place (fun e => (B.not_full e).elim) rail)
  let w i := if i ∈ I then v i else 0
  have hw (i) : (o.tent s .warm g).Wild (w i).split := by
    unfold w
    split
    · exact B.tent_wild tile (hv i) (kv i ‹_›)
    · rw [Packet.split_zero]; exact lit.wild_zero
  rw [mold_on _ _ _ (v' := w) (fun i hi => (ite_eq_left hi).symm)]
  exact (ButterflyTheory.burn lit (B.tent_paid tile hu ku) hw I).graded

end Brazier

theorem keen_of_tent {g} {u} (hu : (o.tent s .warm g).Has u) : Keen g u :=
  fun i j => (hu i j).2

/-! ## Vault quarantine -/

theorem AtCart.seats {u v : Packet m} {X} (e : AtCart X u v) (a θ) :
    u.seats (a,θ,X) = v.seats (a,θ,X) := by
  unfold Packet.seats seat
  simp only [e a]

variable {e : Age}

theorem cabin_drafted (late : e.stage = .late) {u} (hu : Cabin o e u) :
    Drafted o e u := by
  intro d l _ ne
  rw [penNib, ite_eq_right (by simp [late])]
  right
  by_contra h
  have eq : AtCart d.2.2 u 0 := fun a w => by_contra fun n => h (hu.vault n)
  exact ne ((congrFun (eq.seats d.1 d.2.1) l).trans (by rw [seats_zero]; rfl))

structure Buttress (o : Office b) (e : Age) : Prop where
  stage : e.stage = .cut ∨ e.stage = .late
  sturdy : (e.showing o.toJar).Sturdy
  vault : e.stage = .late → ∀ ⦃d k⦄, (e.showing o.toJar).Speaks d k →
    e.j ≤ k.r.node.date.val → Vault o d.2.2

namespace Buttress

variable (B : Buttress o e)
include B

omit [Socket] in
private theorem pass {x y} (p : Price (101*b.d) (y-x)) (a θ θ' l) :
    penNib o e (a, θ, x) l ↔ penNib o e (a, θ', y) l := by
  unfold penNib
  split
  · rfl
  · have late := B.stage.resolve_left ‹_›
    exact or_congr Iff.rfl ⟨fun hx => vault_lock B.sturdy late hx p,
      fun hy => vault_lock B.sturdy late hy p.sub_symm⟩

omit [Socket] in
theorem mesh {d} (hd : d = none ∨ d = some e.j) :
    Mesh (e.showing o.toJar) (.mac d) (penNib o e) where
  zero _ := by unfold penNib; split; rfl; exact .inl rfl
  add _ _ _ _ := by
    unfold penNib
    split
    · intro h h'; rw [Prod.snd_add, h, h', add_zero]
    · rintro (rfl|h) h'
      · rwa [zero_add]
      · exact .inr h
  fixed := ⟨_, fun _ _ p a θ => funext fun l => propext (B.pass p a θ θ l)⟩
  band p _ _ _ _ := B.pass p ..
  ride r _ _ _ := by
    unfold penNib
    split
    · exact id
    intro _
    rcases hd with rfl | rfl
    · exact False.elim r.release
    exact .inr (B.vault (B.stage.resolve_left ‹_›) r.speaks r.release)

theorem hush :
    o.booth (e.showing o.toJar) .warm (stockade (penNib o e)) ≤ hushed b.page := by
  intro y hy d l hl ne gl
  have ha : (e.showing o.toJar).Admits d l := hy.1.1.carries hl ne
  have hp : penNib o e d l := hy.2.ok hl ne
  apply gl.2
  unfold penNib at hp
  split at hp
  · exact hp
  rcases hp with rfl | h
  · rfl
  exact ha.zero (vault_not_open (B.stage.resolve_left ‹_›) h) gl.1

omit B [Socket] [Size] in
private theorem star_copy (n : Node m) (h : n.kind = .star) (y : Slate m K) :
    n.job.copy y = 0 := by
  obtain ⟨_,k,_,r⟩ := n
  change k = _ at h
  cases r
  · rename_i j; cases j <;> cases h; rfl
  all_goals cases h

omit B [Socket] in
private theorem tail_zero [Wire] (k : Stem o.a) (h : k.r.node.kind = .star) :
    k.word.2 = 0 :=
  have hh : k.page.Owned k.job := by
    intro r hr
    by_cases e : r = k.r
    · subst r; rfl
    · exact (hr (Pi.single_eq_of_ne e _)).elim
  (Wire.law.copy_owned hh).trans (star_copy _ h _)

variable [VentTheory] [ButterflyTheory]

local notation "showE" => e.showing o.toJar
local notation "release" => some e.j
local notation "gate" => stockade (penNib o e)

theorem grade {d} (hd : d = none ∨ d = release)
    (brazier : Brazier o showE (.mac d))
    {σ : Type} [Finite σ] {u} {v : σ → Packet b.page} {I : Finset σ}
    (hu : Kindling b (o.hearth e) u) (hv : ∀ i, MetB (o.hearth e) (v i))
    (du : Drafted o e u) (dv : ∀ i, Drafted o e (v i)) :
    (o.tent showE .warm gate).Graded (o.rig.furnace (.mac d))
      (mold o.rig (.mac d) u v I) :=
  brazier.grade (B.mesh hd).tile ((B.mesh hd).rail brazier.not_full)
    hu hv du.keen (fun i _ => (dv i).keen)

theorem oar [Wire] (kit : Kettle o showE)
    (braz : ∀ d, Brazier o showE (.mac d)) : Oar o e where
  cabin late := cabin_drafted late
  seed f hf _ _ hl ne := by
    obtain ⟨k,hk,sp,rfl⟩ := kit.speaks f hl ne
    unfold penNib
    split
    · exact tail_zero _ ((hf k hk).2 ‹_›)
    exact .inr (B.vault (B.stage.resolve_left ‹_›) sp (hf k hk).1)
  primary hu hv du dv :=
    ((braz release).wave_buzz (B.mesh (.inr rfl)).tile
      (B.grade (.inr rfl) (braz release) hu (fun _ => hv) du (fun _ => dv)).y).ok
  filter hu du d hd :=
    ⟨_, (B.mesh hd).tile, (B.mesh hd).rail (braz d).not_full, B.hush,
      (braz d).tent_paid (B.mesh hd).tile hu du.keen⟩
  y_hushed hu hv du dv I _ _ :=
    B.hush _ ((B.grade (.inr rfl) (braz release) hu hv du dv (I := I)).y.has _ _)

end Buttress

/-! ## Comparing faces

A comparison asks for fixed sky and yaw and possibly a shift of the
remaining clocks. In Fourier terms: compare seats with a phase.
In the fully retained solver the face comparison travels all the way
from input fuel to the pressure, and we can read out a coefficient
under rules as local as germ-wise agreement.
-/

def AlbumRow (u : Packet m) (d : PixelSite) (z : Label m) : KM :=
  u d.1 (pack (z,d.2.1), d.2.2)

def Album (u : Packet m) : Prop :=
  ∀ d, Lifts (AlbumRow u d) ∧ PeriodicZ (AlbumRow u d)

/-- Two skies, a fixed angle and a clock shift. -/
structure Facet (m : Menu) where
  a : Air
  c : Air
  θ : K
  shift : Label m

namespace Facet

variable (p : Facet m)

def Snap (x : K4) (u v : Packet m) : Prop :=
  ∀ l, CartInt l →
    u.seats (p.a,p.θ,x) l = waveZ l p.shift • v.seats (p.c,p.θ,x) l

def Same (x : K4) (u v : Packet m) : Prop :=
  ∀ w, AlbumRow u (p.a,p.θ,x) w = AlbumRow v (p.c,p.θ,x) (w+p.shift)

structure Like (x : K4) (u v : Packet m) : Prop where
  mean : Clock.mean (u p.a) x = Clock.mean (v p.c) x
  snap : p.Snap x u v

open scoped ArrayFast

theorem snap_iff [FourierTheory] {x} {u v} (hu : Album u) (hv : Album v) :
    p.Snap x u v ↔ p.Same x u v := by
  obtain ⟨lu,pu⟩ := hu (p.a,p.θ,x)
  obtain ⟨lv,pv⟩ := hv (p.c,p.θ,x)
  let g (w) := AlbumRow v (p.c,p.θ,x) (w+p.shift)
  have seat_g (l) (hl : CartInt l) :
      fourierCoeffZ g l = waveZ l p.shift • v.seats (p.c,p.θ,x) l :=
    fourierCoeffZ_translate lv pv _ hl
  constructor
  · intro h
    have lg : Lifts g := lv.comp (LiftsOn.id.add (.const _)) fun _ _ => Set.mem_univ _
    have pg : PeriodicZ g := by
      intro a z hz
      unfold g
      rw [add_right_comm]
      exact pv _ _ hz
    exact congrFun (fourierCoeffZ_inj lu pu lg pg (fun l hl => (h l hl).trans (seat_g l hl).symm))
  · intro h l hl
    rw [← seat_g l hl, ← show AlbumRow _ _ = g from funext h]
    rfl

def flat (a : Air) (θ : K) : Facet m where
  a := a
  c := a
  θ := θ
  shift := 0

theorem flat_snap {a θ x} {u v : Packet m} :
    (flat a θ).Snap x u v ↔ ∀ l, CartInt l → u.seats (a,θ,x) l = v.seats (a,θ,x) l := by
  simp [Snap, flat]

theorem Like.zero {x} : p.Like x 0 0 where
  mean := by simp [Clock.mean_zero]
  snap _ _ := by simp [seats_zero]

theorem ext [FourierTheory] {x} {u v : Packet m} (hu : Album u) (hv : Album v)
    (hh : ∀ a θ, (flat a θ).Snap x u v) :
    AtCart x u v := by
  intro a w
  obtain ⟨⟨l,θ⟩,rfl⟩ := pack.surjective w
  have h : AlbumRow u (a,θ,x) l = AlbumRow v (a,θ,x) (l+0) :=
    (snap_iff _ hu hv).mp (hh a θ) l
  rwa [add_zero] at h

def Agree (x : K4) (u v : Fuel (Fin (G.dim m))) : Prop :=
  u.1 p.a x = v.1 p.c x ∧ p.Same x u.2 v.2

variable {p}

theorem Like.agree [FourierTheory] {x} {u v} (l : p.Like x u v)
    (hu : Album u) (hv : Album v) :
    p.Agree x u.split v.split :=
  ⟨l.mean, fun w => congrArg₂ (·-·) ((snap_iff _ hu hv).mp l.snap w) l.mean⟩

theorem Like.spill [FourierTheory] {x} {u v} (l : p.Like x u v)
    (hu : Album u) (hv : Album v) {venue : Air → K4 → KM}
    (h : venue p.a x = venue p.c x) :
    p.Agree x (u.spill venue) (v.spill venue) :=
  ⟨congrArg₂ (·+·) h l.mean, (l.agree hu hv).2⟩

open Butterfly

theorem Agree.affine {σ : Type} [Finite σ] {x u u' v v'}
    (h : p.Agree x u u') (hv : ∀ i, p.Agree x (v i) (v' i)) (z : σ → K) :
    p.Agree x (affine u v z) (affine u' v' z) := by
  let := Fintype.ofFinite σ
  rw [affine_eq, affine_eq]
  generalize (Finset.univ : Finset σ) = I
  induction I using Finset.induction_on with
  | empty => simpa
  | @insert i _ n ih =>
    rw [Finset.sum_insert n, Finset.sum_insert n, add_left_comm u, add_left_comm u']
    exact ⟨congrArg₂ (·+·) (congrArg (z i • ·) (hv i).1) ih.1,
      fun w => congrArg₂ (·+·) (congrArg (z i • ·) ((hv i).2 w)) (ih.2 w)⟩

end Facet

open scoped ArrayFast

theorem album {τ u} (hu : (o.house s τ).Has u) : Album u := by
  rintro ⟨a,θ,x⟩
  constructor
  · refine LiftsOn.matrix fun i j => (hu i j).1.regular.width.lifts.comp
      (LiftsOn.pair (.const _) (.pair ?_ (.const _))) fun _ _ => Set.mem_univ _
    exact lifts_pack.comp (.pair .id (.const _)) fun _ _ => Set.mem_univ _
  · intro w z hz
    have k : pack (w+z,θ) = pack (w,θ) + pack (z,0) := by
      rw [← map_add, show _ = (w+z,θ+0) from Prod.mk_add_mk .., add_zero]
    ext i j : 1
    unfold AlbumRow
    rw [k]
    exact (hu i j).1.regular.loop a x _ _
      (pack_reindex.cartInt_iff.mpr (cartInt_prod.mpr ⟨hz,.zero⟩))

theorem tent_house {τ g u} (hu : (o.tent s τ g).Has u) : (o.house s τ).Has u :=
  fun i j => (hu i j).1

theorem AtCart.like {u v : Packet m} {X} (h : AtCart X u v) (a θ) :
    (Facet.flat a θ).Like X u v :=
  ⟨Clock.mean_congr (h a), Facet.flat_snap.mpr (fun l _ => congrFun (h.seats a θ) l)⟩

/-! ## Facet transport -/

open Butterfly Filter

structure Cup (o : Office b) (e : Age) (u : Packet b.page) : Prop where
  kindling : Kindling b (o.hearth e) u
  drafted : Drafted o e u

structure Sip (o : Office b) (e : Age) (v : Packet b.page) : Prop where
  metB : MetB (o.hearth e) v
  drafted : Drafted o e v

variable {σ : Type} [Finite σ]

abbrev toast (o : Office b) := mold (σ := σ) o.rig (.mac none)
abbrev tin (o : Office b) (u : Packet b.page) (v : σ → Packet b.page) :=
  affine (u.spill o.oracle.venue) (fun i => (v i).split)

structure Roost (o : Office b) (e : Age) : Prop where
  brazier : Brazier o (e.showing o.toJar) (.mac none)
  valve : o.Valve (e.showing o.toJar) .warm
  buttress : Buttress o e

namespace Roost

variable (r : Roost o e) {u u' : Packet b.page} {v v' : σ → Packet b.page}
include r

theorem stable : (o.hearth e).space.Stable :=
  (r.brazier.hot.room r.brazier.valid Season.warm_valid (l := .bare)).full.stable

theorem cup_zero : Cup o e 0 :=
  ⟨⟨.zero r.stable,.zero⟩, Routed.zero⟩

theorem sip_zero : Sip o e 0 :=
  ⟨⟨.zero r.stable,0,.zero⟩, Routed.zero⟩

variable [VentTheory]

theorem tin_filtered [Axis.Theory] (hu : Cup o e u) (hv : ∀ i, Sip o e (v i)) :
    ∀ᶠ z in nhdsZ 0, o.Filtered (e.showing o.toJar) .warm none (tin o u v z) := by
  have mesh := r.buttress.mesh (.inl rfl)
  have rice := (r.brazier.corner mesh.tile).place (by simp) Gate.Rail.mac_none
  have lit : (o.tent _ _ _).Lit (o.rig.furnace (.mac none)) .bare :=
    VentTheory.lit r.brazier.hot.sound rice
  obtain ⟨p, hp⟩ := (lit.scale_all
    (fun i => r.brazier.tent_wild mesh.tile (hv i).metB (hv i).drafted.keen)).exists
  filter_upwards [disc_mem_nhdsZ p] with _ hz
  exact ⟨_, mesh.tile, .mac_none, r.buttress.hush,
    lit.paid_disc (r.brazier.tent_paid mesh.tile hu.kindling hu.drafted.keen) hp hz⟩

variable [ButterflyTheory]

theorem toast_has (hu : Cup o e u) (hv : ∀ i, Sip o e (v i)) (I) :
    (o.hearth e).Has (toast o u v I).y ∧ (o.hearth e).Has (toast o u v I).F := by
  have g := r.buttress.grade (.inl rfl) r.brazier hu.kindling
    (fun i => (hv i).metB) hu.drafted (fun i => (hv i).drafted) (I := I)
  exact ⟨tent_house g.y.has, tent_house g.F⟩

variable [Axis.Theory] [FourierTheory]
variable {x : K4} {p : Facet b.page}

abbrev draw (o : Office b) := o.rig.solve (.mac none) .bare

omit [VentTheory] [ButterflyTheory] [Axis.Theory] [FourierTheory] in
theorem draw_same {k k'}
    (h : o.Filtered (e.showing o.toJar) .warm none k)
    (h' : o.Filtered (e.showing o.toJar) .warm none k')
    (l : ∀ᶠ y in nhdsZ x, p.Agree y k k') :
    p.Same x (draw o k).y (draw o k').y ∧ p.Same x (draw o k).F (draw o k').F := by
  obtain ⟨a, g⟩ := eventually_nhdsZ_iff.mp l
  let U := {y | Price a (y-x)}
  have hx : x ∈ U := (show Price a (x-x) by rw [sub_self]; exact .zero)
  have hn : ∀ y ∈ U, ∃ p, disc p y ⊆ U :=
    fun y hy => ⟨a, fun z hz => by
      simpa using! (High.price hz).add hy⟩
  have w := r.valve.slice h h' hn (fun y hy => (g y hy).1) (θ := p.θ) (θ' := p.θ)
    (z := p.shift) (fun y hy => (g y hy).2)
  exact ⟨w.1 hx,w.2 hx⟩

omit r [VentTheory] [ButterflyTheory] [Axis.Theory] [FourierTheory] in
private theorem extract {I : Finset σ}
    (h : ∀ᶠ z in nhdsZ 0,
      p.Same x (draw o (tin o u v z)).y (draw o (tin o u' v' z)).y ∧
      p.Same x (draw o (tin o u v z)).F (draw o (tin o u' v' z)).F) :
    p.Same x (toast o u v I).y (toast o u' v' I).y ∧
    p.Same x (toast o u v I).F (toast o u' v' I).F := by
  constructor <;> intro w <;> ext i j : 1 <;>
    simp only [AlbumRow, toast, mold, Furnace.response, Matrix.of_apply] <;>
    rw [variation_eq_mixed, variation_eq_mixed] <;>
    apply mixed_congr
  · exact h.mono fun _ he => Matrix.ext_iff.mpr (he.1 w) i j
  · exact h.mono fun _ he => Matrix.ext_iff.mpr (he.2 w) i j

private theorem serve_all (hu : Cup o e u) (hu' : Cup o e u')
    (hv : ∀ i, Sip o e (v i)) (hv' : ∀ i, Sip o e (v' i))
    (venue : ∀ᶠ y in nhdsZ x, o.oracle.venue p.a y = o.oracle.venue p.c y)
    (lu : ∀ᶠ y in nhdsZ x, p.Like y u u')
    (lv : ∀ i, ∀ᶠ y in nhdsZ x, p.Like y (v i) (v' i)) (I) :
    p.Snap x (toast o u v I).y (toast o u' v' I).y ∧
    p.Snap x (toast o u v I).F (toast o u' v' I).F := by
  have h := r.toast_has hu hv I
  have h' := r.toast_has hu' hv' I
  rw [Facet.snap_iff _ (album h.1) (album h'.1), Facet.snap_iff _ (album h.2) (album h'.2)]
  apply extract
  filter_upwards [r.tin_filtered hu hv, r.tin_filtered hu' hv'] with z hz hz'
  apply r.draw_same hz hz'
  filter_upwards [lu, venue, eventually_all.mpr lv] with y l ev lv
  exact (l.spill (album hu.kindling.met.has) (album hu'.kindling.met.has) ev).affine
    (fun i => (lv i).agree (album (hv i).metB.met.has) (album (hv' i).metB.met.has)) z

theorem serve {I : Finset σ} (hu : Cup o e u) (hu' : Cup o e u')
    (hv : ∀ i, Sip o e (v i)) (hv' : ∀ i, Sip o e (v' i))
    (venue : ∀ᶠ y in nhdsZ x, o.oracle.venue p.a y = o.oracle.venue p.c y)
    (lu : ∀ᶠ y in nhdsZ x, p.Like y u u')
    (lv : ∀ i ∈ I, ∀ᶠ y in nhdsZ x, p.Like y (v i) (v' i)) :
    p.Snap x (toast o u v I).y (toast o u' v' I).y ∧
    p.Snap x (toast o u v I).F (toast o u' v' I).F := by
  let clip (f : σ → Packet b.page) i := if i ∈ I then f i else 0
  have h (u v) : toast o u v I = toast o u (clip v) I :=
    mold_on _ _ _ (fun _ hi => (ite_eq_left hi).symm)
  have hs {f} (hf : ∀ i, Sip o e (f i)) (i) : Sip o e (clip f i) := by
    unfold clip
    split
    · exact hf _
    · exact r.sip_zero
  rw [h u v, h u' v']
  exact r.serve_all hu hu' (hs hv) (hs hv') venue lu (fun i => by
    by_cases hi : i ∈ I
    · simpa [clip, hi] using lv i hi
    · simp_rw [clip, ite_eq_right hi]
      exact Eventually.of_forall fun _ => .zero _) I

theorem serve_cart (hu : Cup o e u) (hu' : Cup o e u')
    (hv : ∀ i, Sip o e (v i)) (hv' : ∀ i, Sip o e (v' i))
    (lu : ByCart x u u')
    (lv : ∀ i, ByCart x (v i) (v' i)) (I) :
    AtCart x (toast o u v I).y (toast o u' v' I).y ∧
    AtCart x (toast o u v I).F (toast o u' v' I).F := by
  have h (a θ) := r.serve_all (p := .flat a θ) hu hu' hv hv' (Eventually.of_forall fun _ => rfl)
    (lu.mono fun _ hh => hh.like ..) (fun i => (lv i).mono fun _ hh => hh.like ..) I
  have t := r.toast_has hu hv I
  have t' := r.toast_has hu' hv' I
  exact ⟨Facet.ext (album t.1) (album t'.1) fun _ _ => (h ..).1,
    Facet.ext (album t.2) (album t'.2) fun _ _ => (h ..).2⟩

theorem stress_cart (hu : Cup o e u) (hu' : Cup o e u') (l : ByCart x u u') :
    AtCart x (stress o.rig u) (stress o.rig u') := by
  have h := (r.serve_cart hu hu' (fun _ : Empty => r.sip_zero) (fun _ => r.sip_zero)
    l (fun i => nomatch i) ∅).2
  simp only [toast, mold, Furnace.response_empty] at h
  exact fun a w => congrArg (· - _) (h a w)

theorem stress_rear (hu : Cup o e u) (hu' : Cup o e u') (c : center u = center u')
    {d : PixelSite}
    (l : ∀ᶠ X in nhdsZ d.2.2, ∀ l, CartInt l →
      u.seats (d.1,d.2.1,X) l = u'.seats (d.1,d.2.1,X) l) :
    ∀ k, CartInt k → (stress o.rig u).seats d k = (stress o.rig u').seats d k := by
  have h := (r.serve_all (p := .flat d.1 d.2.1) hu hu' (fun _ : Empty => r.sip_zero)
    (fun _ => r.sip_zero) (Eventually.of_forall fun _ => rfl) (l.mono fun y hh =>
      ⟨congrFun (congrFun c d.1) (0,y), Facet.flat_snap.mpr hh⟩)
    (fun i => nomatch i) ∅).2
  simp only [toast, mold, Furnace.response_empty, Facet.flat_snap] at h
  intro k hk
  rw [stress, stress, linear_seats.map_sub, linear_seats.map_sub]
  exact congrArg (· - _) (h k hk)

end Roost

/-! ## Consequences for support -/

section
omit [Request] [Design] [Forecast] [Size] [Socket] [Finite σ]

variable {X : Type} [AddCommGroup X] [Module K X]

private theorem iter_zero_dir (f : X → KC) (x) {n : ℕ} (v : Fin n → X)
    (i : Fin n) (h : v i = 0) : iterZ n f x v = 0 := by
  induction n generalizing x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [iterZ_succ]
    cases i using Fin.cases with
    | zero => rw [h, difZ_dir_zero]
    | succ i =>
      simp_rw [fun y => ih y (fun k => v k.succ) i h]
      exact difZ_const ..

theorem variation_stops (f : X → KC) (x) {v : σ → X} {I} {i}
    (hi : i ∈ I) (h : v i = 0) : variation f x v I = 0 := by
  rw [variation_eq]
  apply iter_zero_dir _ _ _ (I.equivFin ⟨i,hi⟩)
  simpa using h

end

omit [Socket] [Finite σ] in
theorem mold_stops (rig : Rig (Fin (G.dim m))) (t) (u)
    {v : σ → Packet m} {I} {i} (hi : i ∈ I) (h : v i = 0) :
    (mold rig t u v I).y = 0 ∧ (mold rig t u v I).F = 0 := by
  constructor <;> funext a z <;> ext _ _ : 1 <;>
    simp only [mold, Furnace.response, Matrix.of_apply] <;>
    exact variation_stops _ _ hi (by rw [h, Packet.split_zero])

namespace Roost

variable [VentTheory] [ButterflyTheory] [Axis.Theory] [FourierTheory]
variable (r : Roost o e) {u : Packet b.page} {v : σ → Packet b.page}
include r

theorem spoke (hu : Cup o e u) (hv : ∀ i, Sip o e (v i))
    {I} {d : PixelSite} {l} (hl : CartInt l)
    (ne : Packet.seats (toast o u v I).y d l ≠ 0 ∨ Packet.seats (toast o u v I).F d l ≠ 0)
    {i} (hi : i ∈ I) (mean : Clock.mean (v i d.1) = 0) :
    ∃ᶠ X in nhdsZ d.2.2, ∃ k, CartInt k ∧ (v i).seats (d.1,d.2.1,X) k ≠ 0 := by
  intro off
  let w j := if j = i then 0 else v j
  have hw (j) : Sip o e (w j) := by
    unfold w
    split
    · exact r.sip_zero
    · exact hv j
  let p : Facet b.page := .flat d.1 d.2.1
  have self (X x) : p.Like X x x := ⟨rfl, Facet.flat_snap.mpr (fun _ _ => rfl)⟩
  have lw (j) : ∀ᶠ X in nhdsZ d.2.2, p.Like X (v j) (w j) := by
    refine off.mono fun X hz => ?_
    unfold w
    split
    · subst j
      exact ⟨congrFun (mean.trans Clock.mean_zero.symm) X, Facet.flat_snap.mpr fun k hk =>
        by rw [seats_zero]; exact by_contra fun n => hz ⟨k,hk,n⟩⟩
    · exact self ..
  have t := r.serve_all (p := p) hu hu hv hw (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun _ => self ..) lw I
  have h : (toast o u w I).y = 0 ∧ (toast o u w I).F = 0 :=
    mold_stops _ _ _ hi (ite_eq_left rfl)
  rw [h.1,h.2] at t
  rcases ne with ne | ne
  · exact ne ((Facet.flat_snap.mp t.1 l hl).trans (by rw [seats_zero]; rfl))
  · exact ne ((Facet.flat_snap.mp t.2 l hl).trans (by rw [seats_zero]; rfl))

variable (late : e.stage = .late)
include late

omit [VentTheory] [ButterflyTheory] [Axis.Theory] [FourierTheory] in
theorem cabin_out {x} (hx : ¬ Vault o x) (cu : Cabin o e u) :
    ByCart x u 0 :=
  (not_vault_halo r.buttress.sturdy late hx).mono
    (fun Y hy a w => by_contra fun h => hy (@cu.vault a (w,Y) h))

theorem toast_out (hu : Cup o e u) (hv : ∀ i, Sip o e (v i))
    (cv : ∀ i, Cabin o e (v i)) {I} (hi : Finset.Nonempty I) {x} (hx : ¬ Vault o x) :
    AtCart x (toast o u v I).y 0 ∧ AtCart x (toast o u v I).F 0 := by
  obtain ⟨i,hi⟩ := hi
  have h := r.serve_cart hu hu hv (fun _ => r.sip_zero)
    (Eventually.of_forall fun _ _ _ => rfl)
    (fun j => r.cabin_out late hx (cv j)) I
  obtain ⟨t,s⟩ := mold_stops o.rig (.mac none) u (v := fun _ => 0) hi rfl
  rwa [toast, t, s] at h

theorem stress_out (hu : Cup o e u) (cu : Cabin o e u) {x} (hx : ¬ Vault o x) :
    AtCart x (stress o.rig u) 0 := by
  have h := r.stress_cart hu r.cup_zero (r.cabin_out late hx cu)
  rwa [show stress o.rig 0 = 0 from sub_self _] at h

end Roost

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
