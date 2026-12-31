module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.BankPersey
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Bank.Drafts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Quiet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastLamp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Crossing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Glass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoWarrant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.FoyerFacing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Kit for configuring synthetic calls

* Geometry checks in observer portfolios imply eligibility for
  calls, including testing symmetries (bringing in geometry).
* Combined weather for these portfolios: sharp probes, jumps
  (journeys).
* Works at startup too, with short chords in the annulus
  (narrow paths, quiet aperture).
* Interface: basic conditions on the setup should suffice
  (common bank).

In particular these synthetic setups have stages, cases producing
geometry checks, etc., much like actual constructions.

For ADS `rell`, `rattach`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Bringing in observer geometry

Processes a grant of synthetic case data (cash). Includes
commissioning the nominal and deploying portfolio credentials for the
synthetic calls; the downstream users need not follow the changes of
observer. See ADS `rell`, `rattach`.
-/

section
namespace Packet

open ZoomCalc Rotate AxK Crown Relay Ext.Stage Crown.Stage Silo Silo.Passport Bank
open scoped Matrix

/-! ### Still geometry -/

section

variable [Zoom]

-- As in the internal proof for health in `Silo.Binder.Passport.Facing`.

private theorem price_matrix (i : Iso) : Price 0 i.m := by
  intro j k
  refine Price.one.of_abs_le (sq_le_sq.mp ?_)
  calc
    i.m j k ^ 2 ≤ ∑ a, i.m a k ^ 2 :=
      Finset.single_le_sum (f := fun a => i.m a k ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    _ = (i.mᵀ * i.m) k k := by simp only [pow_two, Matrix.mul_apply, Matrix.transpose_apply]
    _ = 1^2 := by rw [i.orth, Matrix.one_apply_eq, one_pow]

theorem Stationary.swing {g} (h : Stationary g) (v w t z x) :
    g w ((Iso.az t z).pos x) = (Iso.az t z).m * g v x * (Iso.az t z).mᵀ := by
  rw [Iso.pos_az_eq, h.const w v, (h.toric _ _).time t,
    (h.toric _ _).axial, Iso.m_az, Iso.azMat_eq_rotM]

theorem Stationary.turn {g} (h : Stationary g) (v x) :
    g v (Iso.rev.pos x) = Iso.rev.m * g v x * Iso.rev.mᵀ := by
  have T : revMᵀ = revM := Matrix.diagonal_transpose _
  rw [Iso.pos_rev, Iso.m_rev, T]
  exact h.rev v x

omit [Zoom] in
theorem lt_round (k : Case) : k.upper → k.round = false := by
  cases k <;> decide

theorem swing_of_kick {k : Case} {τ} {g : K → Cloth K}
    (below : ¬k.upper → Stationary g)
    (above : k.upper → ∀ u t, τ u t → ∀ v x, g (v + u) (shiftT t x) = g v x)
    {u t z} (ok : k.kick τ u t z) (v x) :
    g (v + u) ((Iso.az t z).pos x) = (Iso.az t z).m * g v x * (Iso.az t z).mᵀ := by
  by_cases h : k.upper
  · rw [ok.2 (lt_round k h), Iso.pos_az_shift, above h u t (ok.1 h), Iso.m_az, Iso.azMat_zero,
      Matrix.transpose_one, one_mul, mul_one]
  · exact (below h).swing ..

theorem base_uniform [ArcTheory] [ElemTheory] {f : K → Cloth K} {w : ℝ}
    (h : UniformZ w (Function.uncurry f)) {b} (hf : ∀ v x, 6 ≤ Hall.radius x → f v x = b)
    (hw : 0 ≤ w) :
    UniformZ w (Function.uncurry (base f)) := by
  have eq : Function.uncurry (base f) = (fun p =>
      Breeze.base (Iso.az (p.1 0) (p.1 1)) (fun x => Function.uncurry f (p.1 2, x)) p.2) := by
    funext p
    unfold Function.uncurry base wind
    rfl
  rw [eq]
  exact Breeze.base_width h hf hw

variable [Request] [Design] [Forecast] [Block]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Inset]
variable {p : Packet} {k : Case} {τ : K → K → Prop}

private theorem alpha_move {v w x y} (hx : p.hall.level y = p.hall.level x) :
    (p.docket k).alpha (w, y) = (p.docket k).alpha (v, x) := by
  dsimp only [docket]
  split
  · rfl
  · dsimp only [ramp]
    rw [hx]

theorem Still.preserves (h : p.Still k τ) (v u t z) (ok : k.kick τ u t z) :
    Preserves (p.docket k) v (v + u) (.az t z) where
  alpha x := alpha_move (by rw [Iso.pos_az_eq, h.level_time, h.level_rot])
  wall x := h.steady.swing ..
  pivot x := swing_of_kick h.pivot_still h.pivot_time ok ..

theorem Still.preserves_rev (h : p.Still k τ) (hr : k.round) (v) :
    Preserves (p.docket k) v v .rev where
  alpha x := alpha_move (by rw [Iso.pos_rev, h.level_rev])
  wall x := h.steady.turn ..
  pivot x := (h.pivot_still fun hu => Bool.noConfusion (hr.symm.trans (lt_round k hu))).turn ..

def nos (v t z : K) : Sky := ![t, z, v]

omit [Block] [D.Geo.Widget] [Press] [T.Disk.Engine] [Inset] in
theorem Still.eqBase (h : p.Still k τ) (a : Stand) (v u t z)
    (ok : k.kick τ u t z) :
    base (p.brochure k a).nom (calm v) =
      base (p.brochure k a).nom (nos (v+u) t z) := by
  funext x
  rw [base_calm]
  let i := Iso.az t z
  change _ = i.mᵀ * (p.brochure k a).nom (v+u) (i.pos x) * i.m
  have e := swing_of_kick (fun hl => h.nom_still hl a) (fun hu => h.nom_time hu a)
    ok v x
  rw [e]
  simp only [← mul_assoc]
  rw [mul_assoc, i.orth, mul_one, one_mul]

end

/-! ### Episodes -/

variable [Request] [Design] [Forecast] [Zoom] [Block]
variable [Aperture] [Vista] [Bell] [AlmanacTables] [Desk] [Calendar]

/-- Basic persistent venue conditions for all events under consideration. -/
structure Shelter (pr : Province) : Prop where
  healthy {i b w} : Event pr i b w → ∀ v x, Healthy (b.nom v x)
  far : ∃ b, ∀ x, 6 ≤ Hall.radius x → pr.venue x = b

variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]
variable {p : Packet} {k : Case} {i : ℤ} {pr : Province} {τ : K → K → Prop}

section
variable [Inset]

namespace Cash

theorem event (h : p.Cash k i pr τ) (a) :
    Event pr (p.yearIndex i a) (p.brochure k a) (p.stipend k Calendar.dw) := by
  cases a
  · exact h.ensemble.z
  · exact h.ensemble.y

theorem stipend_nonneg (h : p.Cash k i pr τ) :
    0 ≤ p.stipend k Calendar.dw :=
  (h.event .now).nonneg

theorem stipend_le (h : p.Cash k i pr τ) :
    p.stipend k Calendar.dw ≤ (k.toll p.y).charge := calc
  _ ≤ _ := le_mul_of_one_le_left h.stipend_nonneg (by norm_num)
  _ ≤ _ := h.loan

theorem wallFee_le (h : p.Cash k i pr τ) :
    Calendar.dw * s 635 ≤ (k.toll p.y).charge := by
  by_cases he : 0 ≤ Calendar.dw * s 635
  · exact (le_mul_of_one_le_left he (by norm_num : (1:ℝ) ≤ 10^100)).trans h.charge
  · exact (le_of_not_ge he).trans (h.stipend_nonneg.trans h.stipend_le)

theorem charge_le (h : p.Cash k i pr τ) : (k.toll p.y).charge ≤ p.y.year.B0 := by
  refine h.valid.toll.charge_max.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) p.y.pos.le)
  exact (Slot.lt_step _).le.trans (c_step (by decide) (by decide) (by decide))

theorem nom (h : p.Cash k i pr τ) (a) : UniformZ p.y.year.B0 ((p.docket k).nom a) :=
  (h.event a).taut.width.mono' (h.stipend_le.trans h.charge_le)

theorem base_width [ArcTheory] [ElemTheory] (h : p.Cash k i pr τ) (hs : Shelter pr) (a) :
    UniformZ (p.stipend k Calendar.dw)
      (Function.uncurry (base (p.brochure k a).nom)) := by
  obtain ⟨b, hb⟩ := hs.far
  have t := (h.event a).taut
  exact base_uniform t.width (fun v x hx => (t.fake v x hx).trans (hb x hx)) h.stipend_nonneg

theorem base_healthy (h : p.Cash k i pr τ) (hs : Shelter pr) (a z x) :
    Healthy (base (p.brochure k a).nom z x) :=
  healthy_base (hs.healthy (h.event a)) z x

theorem determinant (h : p.Cash k i pr τ) (hs : Shelter pr) (a z x) :
    ExactPrice 0 (base (p.brochure k a).nom z x).det := by
  have hx := h.base_healthy hs a z x
  have e := hx.price.detZ
  rw [mul_zero] at e
  exact ⟨e, hx.det_low⟩

end Cash

/-- Extra paths which work on the nominations. -/
def Route (p : Packet) (k : Case) : Extra :=
  {f | Arc (fun v => (f v).2) ∧ ∀ a, Arc (fun v =>
    base (p.brochure k a).nom (f v).1 (f v).2)}

namespace Cash

theorem jump_route (h : p.Cash k i pr τ) (v u t z) (ok : k.kick τ u t z) :
    jump (calm v) (nos (v+u) t z) ⊆ Route p k := by
  rintro f ⟨x, rfl⟩
  refine ⟨Arc.const x, fun a =>
    (Arc.const (base (p.brochure k a).nom (calm v) x)).congr (fun j _ => ?_)⟩
  dsimp only
  unfold leap
  split
  · rfl
  · rw [h.toStill.eqBase a v u t z ok]

theorem solid [ArcTheory] (h : p.Cash k i pr τ) (hs : Shelter pr)
    {f} (hf : f ∈ Route p k) (a) :
    Tabs.Solid Tabs.arc (fun v => base (p.brochure k a).nom (f v).1 (f v).2) where
  shape r c := hf.2 a r c
  det := ⟨0, h.determinant hs a .., by
    rw [add_zero]
    exact Tabs.arc_little.mpr (fun _ ht =>
      (hf.2 a).detZ.high_sub (fun _ _ => (h.determinant hs a ..).1) ht zero_mem_delta)⟩

theorem base_both (h : p.Cash k i pr τ) (hp : p.pair) (z x) :
    Price p.y.year.tol
      (base (p.brochure k .now).nom z x - base (p.brochure k .ahead).nom z x) := by
  have lb : p.y.year.tol ≤ p.y.x * p.y.page.v 221 := by
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) p.y.pos.le
    rw [← p.y.page.agree (by decide)]
    exact (Slot.lt_step _).le.trans (p.y.page.step (by decide) (by decide) (by decide))
  have b := ((h.ensemble.pair hp).2.2.price (z 2) ((wind z).pos x)).mono lb
  have ht : Price 0 (wind z).mᵀ := price_matrix (wind z).symm
  unfold base Breeze.base
  rw [← sub_mul, ← mul_sub]
  have e := (ht.mul b).mul (price_matrix (wind z))
  rw [zero_add, add_zero] at e
  exact e

end Cash
end

/-! ### Deploying portfolio credentials -/

open Marshal
attribute [local instance] inset
variable [Relay.Head]

abbrev Test (p : Packet) (k : Case) (E : Extra) :=
  Checked (p.docket k) (films p k) E

omit [Aperture] [Vista] [Bell] [AlmanacTables] [Desk] [Calendar] in
theorem Test.sub {E E'} (h : Test p k E) (s : E' ⊆ E) : Test p k E' :=
  let sub : temper E' _ ⊆ temper E (k.toll p.y) :=
    Set.union_subset_union (Set.Subset.refl _) (Set.image_mono s)
  ⟨h.valid, h.scene, h.year, fun a => (h.stamp a).sub sub, h.after.sub sub⟩

namespace Cash

variable [ArcTheory] [Silo.Tabs.Theory] [Pen.Glass.Theory]

theorem ready (h : p.Cash k i pr τ) {E} (hE : Test p k E) :
    (p.docket k).Ready where
  toValid := h.valid
  nom a _ := h.nom a
  firm := hE.firm
  aura := hE.aura
  deserves := hE.deserves

end Cash

abbrev observer (p : Packet) (k : Case) : Scenes (Fin 3) :=
  fun s => (films p k s).scene

/-- Matching of the poses through a jump. -/
structure Bounce (p : Packet) (k : Case) (z z' : Sky) : Prop where
  test : Test p k (jump z z')
  glass (s) : ∀ a ∈ (p.roster k).cells s, ∀ j, ∀ w ∈ phase,
    ((observer p k).glass s a z).χ j w = ((observer p k).glass s a z').χ j w ∧
    ((observer p k).glass s a z).I j w = ((observer p k).glass s a z').I j w
  twin (s) : ∀ a ∈ (p.roster k).cells s, ∀ b,
    TwinDeck (((observer p k).stave s a z).wing b) (((observer p k).stave s a z').wing b)

namespace Cash

variable [ArcTheory] [ElemTheory] [Silo.Tabs.Theory] [Pen.Glass.Theory]

theorem echo (h : p.Cash k i pr τ) (hs : Shelter pr) {v u t z : K} (ok : k.kick τ u t z)
    (b : Bounce p k (calm v) (nos (v+u) t z)) :
    (p.roster k).Echo (observer p k) (calm v) (nos (v+u) t z) where
  nom a _ := (h.base_width hs a).mono' (h.stipend_le.trans h.charge_le)
  symm a _ _ := (h.base_healthy hs a ..).symm
  bound a _ _ := (h.base_healthy hs a ..).price
  det_neg a _ _ := (h.base_healthy hs a ..).det_neg
  det_price a _ x := h.determinant hs a x.1 x.2
  both _ hf _ := h.base_both (p.pair_of_occupied k hf) _ _
  firm := b.test.mountain_firm.mono (fun _ hf => ⟨air_width hf, jump_cue hf⟩)
  aura := b.test.mountain_aura
  deserves := b.test.mountain_deserves
  eqNom a _ := h.toStill.eqBase a _ _ _ _ ok
  eqGlass := b.glass
  twin := b.twin

end Cash

end Packet
end

section
namespace Packet
open ZoomCalc Rotate Crown Relay Ext.Stage Crown.Stage Silo Silo.Passport Bank Marshal
open scoped Matrix

/-! ### Observer changes themselves match cells -/

variable [Zoom]

private theorem trans_id (φ : Iso) : φ.trans .ident = φ := by
  apply Iso.ext
  · rw [Iso.m_trans, Iso.m_ident, one_mul]
  · rw [Iso.a_trans, Iso.pos_ident]

theorem nom_calm (g : K → Cloth K) (z : Sky) :
    NomMatch (wind z) Set.univ (base g z) (base g (calm (z 2))) := by
  rw [base_calm]
  intro x _
  unfold base Breeze.base
  simp only [← mul_assoc]
  rw [mul_assoc, (wind z).orth', mul_one, one_mul]

theorem front_calm [ArcTheory] (p : ℝ) (r : K) (s : K → Stave K) (b : K → K4 → K) (z : Sky)
    (h : Mobile (stave s (calm (z 2)))) :
    Facing p r Set.univ (wind z) false false
      (stave s z) (stave s (calm (z 2))) (band b z) (band b (calm (z 2))) := by
  rw [stave_calm] at h
  have e := (Facing.refl p r false (s (z 2)) (b (z 2))).breeze
    (wind z) (wind (calm (z 2))) h h
  rw [Set.preimage_univ, trans_id] at e
  have : (wind z).trans (wind (calm (z 2))).symm = wind z := by
    rw [wind_calm, Iso.symm_ident, trans_id]
  rw [this] at e
  exact e

/-! ### Licensing -/

variable [Request] [Design] [Forecast]

private theorem open_cell [Rotate.GlassTheory]
    {q : Portfolio (Fin 3)} {P t A} (h : q.Valid P t A)
    {a} (ha : a ∈ A) {φ flip} {z z'}
    (nom : NomMatch φ Set.univ (q.base z) (q.base z'))
    (face : Facing (q.year.pen a 20000) (q.leaflet.ratio a) Set.univ φ flip false
      (q.stave a z) (q.stave a z') (q.band a z) (q.band a z')) :
    CellMatch ⟨φ, false⟩ Set.univ phase 1 q.year q.leaflet a flip false
      (q.lobby z) (q.lobby z') :=
  h.cell h ha ha rfl nom face fun _ _ => Set.mem_univ _

variable [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head]
attribute [local instance] inset

variable {p : Packet} {k : Case}

/-- Reversal check for a single snapshot. -/
def Back (b : Brochure) (q : Survey) (v : K) (a : Year.Cell) : Prop :=
  Facing (b.slip.year.pen a 20000) (b.slip.leaflet.ratio a) Set.univ .rev true false
    (b.stave q a v) (b.stave q a v) (b.band q a v) (b.band q a v)

variable {E : Extra} {τ : K → K → Prop}

theorem lobbyCalm (p : Packet) (k : Case) (s) (v) :
    Scenes.lobby (p.docket k).scene s (fun _ => v) =
      (films p k s).lobby (calm v) :=
  (lobby_calm ..).symm

theorem to_pose (p : Packet) (k : Case) (v : K) :
    (p.roster k).Faces (p.docket k).scene (fun _ => v)
      (observer p k) (calm v) .ident (fun _ _ => false) where
  leaflet _ _ := rfl
  cell s a _ := by
    rw [lobbyCalm]
    exact .refl

variable [Rotate.GlassTheory]

theorem of_pose [ArcTheory] (h : Test p k E) (z) :
    (p.roster k).Faces (observer p k) z
      (p.docket k).scene (fun _ => z 2) (wind z) (fun _ _ => false) where
  leaflet _ _ := rfl
  cell s a ha := by
    have yr : _ = (p.roster k).year s := h.year s ⟨_, ha⟩
    rw [lobbyCalm, ← yr]
    have mo := mobile ((h.stamp s).each ha).quality (calm (z 2))
    exact open_cell (h.stamp s) ha
      (nom_calm (p.brochure k s).nom z)
      (front_calm _ _ ((p.brochure k s).stave k.survey a)
        ((p.brochure k s).band k.survey a) z mo)

theorem facing_rev
    (h : Test p k E) (st : p.Still k τ) (r : k.round) (v)
    (back : ∀ s, ∀ a ∈ (p.roster k).cells s, Back (p.brochure k s) k.survey v a) :
    (p.docket k).Facing v v .rev (fun _ _ => true) where
  leaflet _ _ := rfl
  cell s a ha := by
    rw [lobbyCalm, ← h.year s ⟨_, ha⟩]
    apply open_cell (h.stamp s) ha
    · change NomMatch _ _ (base _ _) (base _ _)
      rw [base_calm]
      exact fun x _ => (st.nom_still (fun b => Bool.noConfusion (r.symm.trans (lt_round k b))) s).turn v x
    · change Facing _ _ _ _ _ _
        (stave ((p.brochure k s).stave k.survey a) (calm v))
        (stave ((p.brochure k s).stave k.survey a) (calm v))
        (band ((p.brochure k s).band k.survey a) (calm v))
        (band ((p.brochure k s).band k.survey a) (calm v))
      rw [stave_calm, band_calm]
      exact back s a ha

variable [ArcTheory] [ElemTheory] [Silo.Tabs.Theory] [Pen.Glass.Theory]
variable [Aperture] [Vista] [Bell] [AlmanacTables] [Desk] [Calendar]
variable {i : ℤ} {pr : Province}

theorem Cash.license (h : p.Cash k i pr τ) (hs : Shelter pr)
    (test : Test p k E)
    (bounce : ∀ v u t z, k.kick τ u t z → Bounce p k (calm v) (nos (v+u) t z))
    (back : k.round → ∀ v s, ∀ a ∈ (p.roster k).cells s, Back (p.brochure k s) k.survey v a) :
    p.License k τ where
  ready := h.ready test
  bedside := h.bedside
  kicker := {
    echo := fun v u t z ok => ⟨_, _, _, h.echo hs ok (bounce v u t z ok),
      to_pose .., of_pose test (nos (v+u) t z)⟩
    rev := fun r v => ⟨_, facing_rev test h.toStill r v (back r v)⟩
    preserves := h.toStill.preserves
    preserves_rev := h.toStill.preserves_rev
  }
  valid := h.valid
  pivotFit := h.fit
  alpha := h.alpha.mono' h.wallFee_le
  wall := h.wall.mono' h.wallFee_le

end Packet
end

section
namespace Packet
open ZoomCalc Crown Silo Silo.Passport Bank Marshal Zones

/-! ### Motion criteria -/

variable [Zoom] [Request] [Design] [Forecast]

/-- Ordinary breeze paths are suitable nominations whenever they
probe the snapshot nominals. -/
theorem routes_breeze {p : Packet} {k : Case} {r} (t : Room.Test r)
    (arc : ∀ a, On r (Function.uncurry (p.brochure k a).nom)) :
    breeze r ⊆ p.Route k := by
  rintro _ ⟨f, h, rfl⟩
  exact ⟨(t.arc f h).snd, fun a =>
    (arc a f h).congr fun v _ => (congrFun (base_calm (f v).1 _) (f v).2).symm⟩

omit [Zoom] [Forecast] in
private theorem bandages {j : Plan} (i : j.Leaf) (t : Toll) (hf : 0 ≤ t.fee) :
    0 ≤ i.band t ∧ i.band t ≤ t.wide := by
  have x : (i.cell.index : ℝ) ≤ 32 * c 50 := by exact_mod_cast i.cell.index_lt.le
  have y : (0:ℝ) ≤ i.cell.index := Nat.cast_nonneg _
  unfold Plan.Leaf.band
  split
  · unfold Toll.hFast
    eprice [hf, x, y]
  · unfold Toll.hSlow Toll.hFast
    eprice [hf, x, y]

variable [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]

abbrev line (b : Brochure) (q : Survey) (a : Year.Cell) (e : Bool) : K → DSL.Ruling :=
  fun v => Tabs.ruling ((b.stave q a v).wing e)

/-- Movement through one cell's rulings. -/
def Moves (w : Weather) (b : Brochure) (q : Survey) (t : Toll) (a : Year.Cell) : Prop :=
  ∀ H, 0 ≤ H → H ≤ t.wide → ∀ e, Boost w H (line b q a e)

theorem Moves.union {w w' : Weather} {b : Brochure} {q : Survey} {t} {a}
    (l : Moves w b q t a) (r : Moves w' b q t a) : Moves (w.union w') b q t a :=
  fun H h n e => (l H h n e).union (r H h n e)

def Playing (p : Packet) (k : Case) (w : Weather) : Prop :=
  ∀ s, ∀ a ∈ k.cells, Moves w (p.brochure k s) k.survey (k.toll p.y) a

variable {p : Packet} {k : Case} {w w' : Weather}

theorem Playing.union (l : Playing p k w) (r : Playing p k w') : Playing p k (w.union w') :=
  fun s a h => (l s a h).union (r s a h)

omit [D.Geo.Widget] in
theorem chosen_le (p : Packet) (k : Case) (s) :
    (p.roster k).cells s ⊆ k.cells := by
  cases s
  · change (if p.pair then k.cells else ∅) ⊆ _
    split
    · exact fun _ h => h
    · exact Finset.empty_subset _
  · exact fun _ h => h

variable [Relay.Head] [ArcTheory] [Silo.Tabs.Theory]
attribute [local instance] inset

theorem Playing.windy (pl : Playing p k w) (ok : w.OK)
    (test : Test p k (breeze (w.probes 0))) : (p.docket k).Windy w where
  ok := ok
  firm := test.moving.mono fun _ h => ⟨h.1, fun _ => h.2⟩
  boost s a ha b := fun _ =>
    let h := bandages (Cells.leaf ha) (k.toll p.y) test.valid.toll.fee_nonneg
    pl s a (p.chosen_le k s ha) _ h.1 h.2 b

end Packet
end

section
namespace Packet

/-! ### A symmetry criterion -/

open ZoomCalc Crown Silo Silo.Passport Bank Marshal Rotate Pen.Glass

variable [Zoom]

private theorem readings [Pen.Glass.Theory] {g g' s s' b b' τ}
    (h : BandMatch .ident Set.univ τ false g g' s s' b b') (j z) :
    (make τ g s b).χ j z = (make τ g' s' b').χ j z ∧
      (make τ g s b).I j z = (make τ g' s' b').I j z := by
  have jm : j.map (wingPerm false) = j := by
    cases j with
    | none => rfl
    | some e => exact congrArg some (Bool.xor_false e)
  have sign : indexSign false j = 1 := by cases j <;> rfl
  have e := Pen.Glass.Theory.rotate (h.compat (Set.mem_univ z.1) z.2) j
  rw [Iso.pos_ident, Iso.m_ident, Matrix.one_mulVec, jm, sign, one_mul] at e
  exact ⟨e.1.symm, e.2.symm⟩

variable [Request] [Design] [Forecast] [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]

/-- Equality observations between sky poses of a stave. -/
def Look (b : Brochure) (q : Survey) (a : Year.Cell) (u v : Sky) : Prop :=
  let g := base b.nom
  let s := stave (b.stave q a)
  let f := band (b.band q a)
  (∀ τ, BandMatch .ident Set.univ τ false (g u) (g v) (s u) (s v) (f u) (f v)) ∧
  ∀ e, TwinDeck ((s u).wing e) ((s v).wing e)

variable [Relay.Head]
attribute [local instance] inset

theorem bounce_of_look [Pen.Glass.Theory] {p : Packet} {k} {u v}
    (test : Test p k (jump u v))
    (h : ∀ s, ∀ a ∈ k.cells, Look (p.brochure k s) k.survey a u v) :
    Bounce p k u v where
  test := test
  glass s a ha j z _ := readings ((h s a (chosen_le _ _ _ ha)).1 _) j z
  twin s a ha := (h s a (chosen_le _ _ _ ha)).2

end Packet
end

/-!
## Widths outside the quiet region

Boundary conditions used to isolate regions of improved width.
-/

section
namespace Bank
open ZoomCalc AxK Relay Zones

variable [Request] [Design] [Block] [Zoom]

/-- Away from the quiet region. -/
abbrev Recess (h : Hall K) (x : KV 4) : Prop :=
  h.d ^ s 630 ≤ h.level x ∧ ¬ h.ann.Quiet (h.ann.pitch x)

/-- Requirements on that region. -/
structure Fence (h : Hall K) (dw : ℝ) : Prop where
  pos : 0 < h.d
  mass : 0 < h.m
  nonneg : 0 ≤ dw
  main {x} : 0.03 ≤ h.R x → Recess h x
  disc {x y} : 0.04 ≤ h.R x → High (Wage.sp dw) (y - x) → 0.03 ≤ h.R y
  far {x : KV 4} : (1 : K) ≤ |x 3| → Recess h x
  hood {x y : KV 4} : (2 : K) ≤ |x 3| → High 0 (y - x) → Recess h y
  collar {p} : p ∈ dawnCollar h.d h.s → 0.03 ≤ h.R (polar p)
  radial (x z t) : h.R (shiftT t (rot z x)) = h.R x

end Bank
end

/-!
## All journeys for the synthetic calls

The extra probe paths we'll use with our portfolios. They include
sharp-width motions and also jump tests for symmetries. We can deploy
the union of all these tests (for a single case of a packet), so that
we need just one certification from the geometry. For stationary
preparation and renewal; ADS `rell`, `rattach`.
-/

section

open ZoomCalc Relay Zones Silo Silo.Passport Marshal Crown Bank Ext.Stage Crown.Stage

/-! ### Admitted cases -/

private inductive Admit : Case → VenueLane → Prop
  | cap : Admit .crisp .cap
  | opening : Admit .crisp .opening
  | porch : Admit .ice .porch
  | floor : Admit .white .floor
  | wide {a} : a ∈ levels → Admit .wide (.face .wide a)
  | upper {a} : a ∈ levels → Admit .high (.face .upper a)
  | lower {a} : a ∈ levels → Admit .sharp (.face .lower a)

namespace Case.admits

variable {k : Case} {j : VenueLane}

private theorem admit_cases (h : k.admits j) : Admit k j := by
  unfold admits at h
  split at h
  · exact .cap
  · exact .opening
  · exact .porch
  · exact .floor
  · exact .wide h
  · exact .upper h
  · exact .lower h
  · exact h.elim

theorem crop (h : k.admits j) : k.survey.crop = j.crop := by
  cases admit_cases h <;> rfl

theorem chooses (h : k.admits j) (r : Year.Rank) : k.hasRank r = j.chooses r := by
  cases admit_cases h <;> rfl

theorem crisp (h : k.admits j) : k.crisp? := by
  cases admit_cases h <;> rfl

theorem late (h : k.admits j) (r : Year.Rank) (hr : k.hasRank r) : 6 ≤ r := by
  cases admit_cases h <;> revert r <;> decide

variable [Request] [Design] [Forecast] [Zoom]

theorem zeroToll (h : k.admits j) (y) : (k.toll y).cap = 0 ∧ (k.toll y).fee = 0 := by
  unfold Case.toll
  rw [ite_eq_left h.crisp]
  exact ⟨rfl, rfl⟩

private theorem crossover (p : Packet) (v) (h : 1 ≤ v) : p.y.x ≤ 1000 * (p.y.x * v) :=
  calc
    _ ≤ p.y.x * v := le_mul_of_one_le_right p.y.pos.le h
    _ ≤ _ := le_mul_of_one_le_left
      (mul_nonneg p.y.pos.le (zero_le_one.trans h)) (by norm_num)

theorem cost (h : k.admits j) (p : Packet) (ha : k = .white → p.y.age = 0) (dw) :
    j.cost (p.coupon k dw) ≤ 1000 * (k.toll p.y).charge := by
  have big : p.y.x * c 90 ≤ 1000 * p.y.year.charge := by
    change _ ≤ 1000 * (p.y.x * c 99)
    eprice [p.y.pos]
  cases admit_cases h with
  | cap | opening => exact crossover p (c 71) (by eprice [])
  | porch => exact crossover p (c 85) (by eprice [])
  | floor =>
    change _ ≤ 1000 * (Case.white.charge p.y)
    rw [Case.charge, ite_eq_left (ha rfl)]
    exact crossover p _ (by eprice [])
  | wide | upper | lower => exact big

theorem paid [Block] [Grain] [Peaks] (h : k.admits j) {p : Packet} {dw μ z}
    (ht : j = .opening → IsTop p.hall z)
    (ha : k = .white → p.y.age = 0) (l : p.Lease k dw μ) :
    j.paid (p.coupon k dw) μ z := by
  cases admit_cases h with
  | cap | porch => exact l.1 rfl
  | opening => exact ⟨l.1 rfl, ht rfl⟩
  | floor => exact ⟨l.2.2 rfl, ha rfl⟩
  | wide e | upper e => exact ⟨l.2.1 rfl, e⟩
  | lower e => exact ⟨l.2.2 rfl, e⟩

end Case.admits

abbrev Case.hushed (k : Case) : Prop := k = .dawn ∨ k = .crisp

theorem Case.hushed.morning {k : Case} : k.hushed → k.morning := by
  rintro (rfl|rfl) <;> rfl

theorem Case.hushed.rank {k : Case} : k.hushed → ∀ r, k.hasRank r → r ≤ 8 := by
  rintro (rfl|rfl) <;> decide

namespace Packet

variable [Request] [Design] [Forecast] [Block] [Zoom]

abbrev inside (p : Packet) (q : ℝ) : Weather :=
  (hush p.hall p.y).series q (Wage.step p.y.year)

abbrev entryFee (p : Packet) : ℝ :=
  Wage.quiet p.y.year 0

variable [Desk] [Calendar] [Bell]
variable [Grain] [Peaks] [Facia] [Keel] [Loom]

abbrev outside (p : Packet) (k : Case) (j : VenueLane) (z : KV 4 → K) : Weather :=
  ⟨fun _ => j.probes (p.coupon k Calendar.dw) Calendar.slow z⟩

structure Admit (p : Packet) (k : Case) (j : VenueLane) (z : KV 4 → K) : Prop where
  yes : k.admits j
  top : j = .opening → IsTop p.hall z

inductive Voyage (p : Packet) (k : Case) (τ : K → K → Prop) : (K → Tabs.State (Fin 3)) → Prop
  | echo {u t z} (ok : k.kick τ u t z) {v f}
      (h : f ∈ jump (calm v) (nos (v+u) t z)) : Voyage p k τ f
  | venue {j z} (adm : p.Admit k j z) {f} (h : f ∈ breeze ((p.outside k j z).probes 0)) :
      Voyage p k τ f
  | quiet (hush : k.hushed) {f} (h : f ∈ breeze ((p.inside p.entryFee).probes 0)) : Voyage p k τ f

abbrev pool (p : Packet) (k : Case) (τ : K → K → Prop) : Extra :=
  {f | Voyage p k τ f}

abbrev air (p : Packet) (k : Case) (τ : K → K → Prop) :=
  temper (p.pool k τ) (k.toll p.y)

variable {p : Packet} {k : Case} {τ : K → K → Prop}

theorem Climate.breeze_subset {w} (cw : p.Climate k Calendar.dw Calendar.slow w) :
    breeze (w.probes 0) ⊆ p.pool k τ := by
  induction cw with
  | venue h ht => exact fun _ => Voyage.venue ⟨h, ht⟩
  | quiet h e =>
    refine fun _ hf => Voyage.quiet h (Set.image_mono ?_ hf)
    exact Hush.quiet_anti _ (add_le_add_left e _)
  | union _ _ u v =>
    unfold breeze
    change _ '' (_ ∪ _) ⊆ _
    rw [Set.image_union]
    exact Set.union_subset u v

/-! ### Inputs from nominal regularity -/

structure Travel (p : Packet) (k : Case) : Prop where
  runs : ∀ {j z}, p.Admit k j z → j.Runs (p.coupon k Calendar.dw) Calendar.slow z
  ok : k.hushed → ∀ {q}, p.entryFee ≤ q → (p.inside q).OK
  inner : k.hushed → breeze ((p.inside p.entryFee).probes 0) ⊆ p.Route k

theorem Travel.good (a : Travel p k) {w} (cw : p.Climate k Calendar.dw Calendar.slow w) :
    w.OK := by
  induction cw with
  | venue h ht => exact ⟨fun _ => (a.runs ⟨h, ht⟩).test, fun _ _ _ => le_rfl⟩
  | quiet h e => exact a.ok h e
  | union _ _ u v => exact u.union v

variable [D.Geo.Widget] [Press] [T.Disk.Engine]

theorem Travel.alpha [Inset] (a : Travel p k) (f : Fence p.hall Calendar.dw)
    {w} (cw : p.Climate k Calendar.dw Calendar.slow w) :
    ∀ r ∈ w.probes 0, ∀ t ∈ delta, (p.docket k).alpha (r t) = 1 := by
  by_cases hk : k.morning
  · intros; dsimp only [docket]; rw [ite_eq_left hk]
  induction cw with
  | venue h ht =>
    intro r hr t ht'
    have b : Recess p.hall (r t).2 := by
      rcases (a.runs ⟨h, ht⟩).seat r hr t ht' with l | l
      · exact f.main ((by norm_num : (0.03 : K) ≤ 0.04).trans l)
      · exact f.far ((by norm_num : (1 : K) ≤ 2).trans l)
    dsimp only [docket]
    rw [ite_eq_right hk]
    exact ramp.outer f.pos ((mul_le_of_le_one_left (pow_nonneg f.pos.le _) (by norm_num)).trans b.1)
  | quiet h => exact (hk (Case.hushed.morning h)).elim
  | union _ _ u v => exact fun _ hr => Or.elim hr (u _) (v _)

/-- Paying for the different kinds of motion. -/
structure Flights (p : Packet) (k : Case) : Prop where
  outside : ∀ {j z}, p.Admit k j z → p.Playing k (p.outside k j z)
  inside : k.hushed → ∀ {q}, p.entryFee ≤ q → p.Playing k (p.inside q)

theorem Flights.play (a : Flights p k) {w} (cw : p.Climate k Calendar.dw Calendar.slow w) :
    p.Playing k w := by
  induction cw with
  | venue h ht => exact a.outside ⟨h, ht⟩
  | quiet h e => exact a.inside h e
  | union _ _ u v => exact u.union v

section
variable [Inset] [Aperture] [Vista] [AlmanacTables]

theorem Travel.routes (a : Travel p k) {i pr} (c : p.Cash k i pr τ) : p.pool k τ ⊆ p.Route k := by
  intro f h
  cases h with
  | echo ok h => exact c.jump_route _ _ _ _ ok h
  | venue adm h =>
    have r := a.runs adm
    refine routes_breeze r.test (fun s => ?_) h
    cases s
    · exact r.nom true
    · exact r.nom false
  | quiet hush h => exact a.inner hush h
end

variable [Relay.Head]
attribute [local instance] inset

theorem test_of_valid (h : (p.roster k).Valid)
    (v : ∀ s, (films p k s).Valid (p.air k τ) (k.toll p.y) k.cells)
    (b : p.pair → (films p k .now).After (p.air k τ) (k.toll p.y) k.cells
      (films p k .ahead) k.cells) :
    Test p k (p.pool k τ) :=
  checked_packet h (fun s => (v s).mono (p.chosen_le k s)) b

theorem Travel.funds [ArcTheory] [Tabs.Theory]
    (a : Travel p k) (f : Fence p.hall Calendar.dw)
    (fly : Flights p k) (test : Test p k (p.pool k τ)) :
    p.Funds k Calendar.dw Calendar.slow where
  use cw :=
    let ok := a.good cw
    ⟨ok, (fly.play cw).windy ok (Test.sub test cw.breeze_subset), a.alpha f cw⟩

end Packet
end

/-!
## Narrow-path tests for the annular geometry

For ADS `rell`, stationary preparation including L/O/H waves (but
omitting the very thin lip waves). One needs more than round widths:
in particular we move points along probes sensitive to the quiet
level. Short ruling moves and velocity comparisons can use pocket
coordinates. The angular price and taper cost here are cheap.
-/

section
namespace Bank

open ZoomCalc D.Geo Silo.Tabs Zones

variable [Zoom]

/-- Width criteria relative to an expected angular overhead `α`. -/
structure Nook (c : D.Geo.Skein) (z : Hush) (ξ α : ℝ) : Prop extends c.Spun where
  cut : c.cut ≤ α
  pad {w x} : c.Holds w → 0 < w.chart.pad x → High ξ (z.level x)
  leg {x y} : c.Leg x y → High ξ (y 2) ∧ c.b.pocketChart y ∈ z.away

namespace Nook

variable {c : D.Geo.Skein} {z : Hush} {ξ α : ℝ} (h : Nook c z ξ α)
include h

theorem yaw_pos : 0 < c.ζ := lt_of_lt_of_le
  (mul_pos (by norm_num) h.pattern.buffer_pos) h.ζ_lo

theorem yaw_lt : c.ζ < c.fee := lt_of_le_of_lt h.ζ_hi
  (lt_of_lt_of_le (lt_mul_of_one_lt_left h.pattern.pitch_pos (by norm_num)) h.pattern.fee_ge)

theorem fee_le : c.fee ≤ α :=
  (le_mul_of_one_le_left h.pattern.fee_pos.le (by norm_num : (1 : ℝ) ≤ 2)).trans
    (h.cut_ge.trans h.cut)

omit h [Zoom] in
private theorem cheap_nums {b e k a d : ℝ} (he : 0 < e) (heb : e < b)
    (hb : 2*b ≤ k) (hk : k ≤ a) (hd : 0 ≤ d) :
    2*b + e ≤ 10*a+d ∧ b+e ≤ 10*a ∧ k+e ≤ 10*a+d := by
  constructor
  · linarith
  constructor <;> linarith

theorem plausible {u : K4} {d : ℝ} (hd : 0 ≤ d) :
    c.Plausible (Hush.stool u α d) := by
  have a := cheap_nums h.yaw_pos h.yaw_lt h.cut_ge h.cut hd
  exact ⟨a.1, a.2.1, Or.inl a.2.2⟩

theorem sees [QuietTheory] {p ω} (m : z.Plumb c.b p ξ α)
    (hw : ω ≤ p/2) {a} (ha : a ∈ z.quiet p) {t} (ht : t ∈ delta) {w}
    (hc : c.Holds w) (hl : 0 < w.chart.pad (a t).2) :
    c.Sees ω (fun v => (a v).2) := by
  obtain ⟨u, d, j⟩ := QuietTheory.pose m a ha t ht (h.pad hc hl)
  exact ⟨u, ⟨j.arc, j.band, ⟨_, h.plausible j.basis.nonneg, j.rows⟩,
    fun _ hs => (j.angle _ hs).mono hw⟩, fun _ hv => j.chart _ hv⟩

theorem short [Echo] {w : K → Wing K} (hc : ∀ v, c.Holds (w v))
    (made : ∀ v, Echo.Made (ruling (w v))) {H} (u : 0 ≤ H) (v : H ≤ c.ζ / 10) :
    z.short c.b ξ α H c.fee (fun v => ruling (w v)) := by
  intro x d b _ m hm
  refine ⟨_, _, _, _, _, _, Echo.short h.toSpun hc made (h.plausible b.nonneg) b.rows hm u v,
    h.yaw_pos.le, h.yaw_lt, le_rfl, h.pattern.diam_pos, h.pattern.diam, ?_,
    fun _ _ _ _ hx => h.leg hx⟩
  exact fun g => absurd g (Echo.le_gapCost _ _).not_gt

theorem boost [Echo.SlideTheory] [Echo] [QuietTheory] {w : K → Wing K}
    (hc : ∀ v, c.Holds (w v)) (made : ∀ v, Echo.Made (ruling (w v)))
    {p step H} (m : z.Plumb c.b p ξ α) (s : 1000 * α ≤ step)
    (u : 0 ≤ H) (v : H ≤ c.ζ / 10) :
    Boost (z.series p step) H (fun v => ruling (w v)) := by
  refine QuietTheory.boostShort m s h.pattern.fee_pos.le h.fee_le ?_ (h.short hc made u v)
  intro v x _ active
  apply h.pad (hc v)
  by_contra! g
  obtain ⟨j, _, f, _, a⟩ := active
  exact a (Echo.SlideTheory.dark _ j g f)

end Nook

/-! ### Weather criteria -/

open Silo Silo.Passport

/-- Extra tests restricted to jumps and quiet paths. -/
def trails (z : Hush) (p : ℝ) : Extra :=
  {f | (∃ x, ∀ t, (f t).2 = x) ∨ f ∈ breeze (z.quiet p)}

private theorem bp {x : K} (h : Stave.Bright x) : 0 < x :=
  let ⟨_, a, b⟩ := h
  lt_of_lt_of_le (by simpa only [map_zero] using K.real_strictMono a) b

theorem Nook.fair [QuietTheory] [Request] [Design]
    {c : D.Geo.Skein} {z : Hush} {ξ α} (h : Nook c z ξ α)
    {p ω} (m : z.Plumb c.b p ξ α) (hw : ω ≤ p/2)
    {w : Sky → Wing K} (holds : ∀ v, c.Holds (w v))
    (place : ∀ v x, 0 < (w v).chart.pad x → ∃ u ∈ c.b.pocketBand, c.b.pocketChart u = x)
    {E : Extra} {t : Toll} (hs : E ⊆ trails z p) :
    c.Fair w (temper E t) ω t.charge := by
  intro q hq hb
  obtain ⟨f, hf, rfl⟩ := hq.1.resolve_left hq.2
  obtain ⟨i, hi, bi⟩ := hb
  have pos : 0 < (w (f i).1).chart.pad (f i).2 := bp bi
  refine ⟨f, rfl, ?_⟩
  rcases hs hf with ⟨x, hx⟩ | ⟨a, ha, rfl⟩
  · obtain ⟨u, hu, e⟩ := place _ _ pos
    exact ⟨fun _ => u, Echo.Pose.constant hu,
      fun j _ => ((hx j).trans (hx i).symm).trans e.symm⟩
  · exact h.sees m hw ha hi (holds _) pos

variable [Request] [Design] [Forecast] [Block] [D.Geo.Widget] [Relay.Press]
variable [T.Disk.Engine] [Relay.Head]

theorem made [Echo.SlideTheory] {b : Brochure} {q : Survey} {P t c}
    (h : (folio b q).Valid P t c) {a} (ha : a ∈ c) (v e) :
    Echo.Made (Tabs.ruling ((b.stave q a v).wing e)) := by
  rw [← stave_calm v (b.stave q a)]
  exact Echo.SlideTheory.palette (h.admitted ha e).quality () (calm v)

end Bank
end

/-!
## The quiet aperture at startup

Ranging through the short chords in stationary preparation:
widths and motion. At this point their fees, and even those of
the taper, are cheap (omit the lip row); and still these chords
occupy just a tiny collar of the quiet annulus. We have room for

* following relative-width probes through ruling moves, and
* verifying solver geometry on them and on jumps.

For ADS `rell`, `rattach` (refinement at the annulus).
-/

section
namespace Bank

open ZoomCalc D.Geo Zones Relay Silo Silo.Passport

variable [Request] [Design]

theorem no_lip {a : Year.Cell} (ha : ¬ isLip a) : row a ≠ .lip := by
  unfold row
  split
  · rename_i h
    split
    · exact (ha (isLip_iff.mpr ⟨Fin.ext h, by assumption⟩)).elim
    · decide
  · split <;> decide

variable [Forecast] [Block] [Zoom]

abbrev nookFee (y : Slip) : ℝ := y.x / y.page.v 244.46
abbrev baseFee (y : Slip) : ℝ := Wage.quiet y.year 0
abbrev stepFee (y : Slip) : ℝ := Wage.step y.year

structure Early (y : Slip) : Prop where
  age : y.age = 0
  page : y.oldPage = y.page
  x : s 790 < y.x / y.page.v 245

namespace Early

theorem of_patterns {y : Slip} (age : y.age = 0) (h : y.Patterns 1) : Early y where
  age := age
  page := by
    rcases h.d_cases with ⟨e, _⟩ | ⟨_, e, f⟩
    · norm_num at e
    · rw [e, f]
  x := by simpa only [one_mul] using h.x_base

omit [Block] in
private theorem bill (y : Slip) : baseFee y = y.x / y.page.v 243.95 := by
  unfold baseFee Wage.quiet
  rw [Nat.cast_zero, zero_mul, add_zero]

omit [Block] in
private theorem room (y : Slip) :
    0 < nookFee y ∧ 1000 * nookFee y ≤ stepFee y ∧
      0 < stepFee y ∧ 1000 * nookFee y ≤ baseFee y := by
  rw [bill]
  eprice [y.pos]

variable {y : Slip} (h : Early y)
include h

theorem base : s 700 ≤ baseFee y := by
  rw [bill]
  eprice [h.x]

theorem yaw : y.yaw ≤ baseFee y := by
  rw [bill, Slip.yaw, h.page]
  eprice [y.pos]

theorem plumb {a} (l : Lamp a y) {p} (hp : baseFee y ≤ p) :
    (hush a y).Plumb a.ann p (s 610) (nookFee y) :=
  l.plumb (h.base.trans hp) (by eprice [h.x]) ((room y).2.2.2.trans hp)

private theorem dial :
    2 * y.dialPrices.δ ≤ nookFee y ∧ y.dialPrices.W ≤ nookFee y ∧
      s 640 < y.dialPrices.W := by
  rw [Slip.dialPrices, h.age, h.page]
  change 2 * (_ * (1 / _)) ≤ _ ∧ y.x * (1 / _) ≤ _ ∧ s 640 < y.x * (1 / _)
  eprice [h.x]

theorem cut {r : Row} (hr : r ≠ .lip) (crop) :
    r.cut y crop ≤ nookFee y := by
  cases r with
  | lip => exact (hr rfl).elim
  | low | out => exact h.dial.1
  | high =>
    cases crop
    · exact h.dial.1
    · change 2 * (_ / 2) ≤ _
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact h.dial.2.1

theorem thin {x : K} (hx : |x| ≤ 2 * y.dial.Hdiam) : High (s 640) x := by
  have p := (Price.ofNat (n := 2) (A := K)).mul y.H_price.price
  rw [zero_add] at p
  exact (p.of_abs_le (hx.trans (le_abs_self _))).high h.dial.2.2

end Early

/-- Startup conditions. -/
structure Opening (a : Hall K) (y : Slip) : Prop extends Early y, Lamp a y where
  main : a.lane = .main
  dpos : 0 < a.d
  price : ExactPrice 1 a.d
  setback {x} : |a.level x| ≤ a.d ^ s 630 → a.off x ≤ -1

namespace Opening

variable {a : Hall K} {y : Slip} (h : Opening a y)
include h

theorem tiny {j : ℕ} (hj : j ≤ s 640) {x : K} (hx : High (s 640) x) :
    |x| < a.d ^ j := by
  have p := h.price.pow j
  rw [mul_one] at p
  exact (hx.abs_lt (p.low.mono (Nat.cast_le.mpr hj))).trans_eq
    (abs_of_pos (pow_pos h.dpos _))

theorem away {x} (hx : High (s 640) (a.level x)) : x ∈ (hush a y).away := by
  refine ⟨Or.inr hx, fun t ht => ?_⟩
  refine (h.setback (h.tiny (by eprice []) hx).le).trans ?_
  simpa only [map_neg, map_one] using
    K.real_strictMono.monotone ((by norm_num : (-1:ℝ) ≤ 0.15).trans ht.le)

end Opening

/-! ### The powered short chords -/

variable [Widget] [Warrant]

omit [Request] [Design] [Forecast] [Block] [Widget] [Warrant] in
private theorem pocket_level {b : T.Glide.Ann K} {u w} (h : b.Regular w) (hu : u ∈ b.pocketBand) :
    b.level (b.pocketChart u) = u 2 := by
  have p : b.pocket u ∈ b.band := hu
  change b.x (b.pitch (b.chart (b.pocket u))) = _
  rw [h.pitch_chart p]
  exact b.x_atDepth h.a.pos.ne' _

omit [Request] [Design] [Forecast] [Block] [Widget] [Warrant] in
private theorem girth {x r t : K} (hr : 0 < r) (ht : r ≤ t)
    (hx : x ∈ Set.Icc (-0.25 * r) (1.2 * r)) : |x| ≤ 2 * t :=
  abs_le.mpr ⟨by linarith only [hr, ht, hx.1], by linarith only [hr, ht, hx.2]⟩

namespace Opening

variable {v : Vintage} (h : Opening v.hall v.slip) (l : Wiring v) {a : Year.Cell}
include h l

omit [Warrant] in
theorem shallow {x} (hx : x ∈ v.ballast a) : High (s 640) x :=
  h.toEarly.thin
    (girth (v.slip.diam_pos _) (l.fresh.seq.diam_bounds (row a)).2 hx)

theorem nook (ha : a ∈ v.cells) (hl : ¬ isLip a) (crop e) :
    Nook (l.skein crop a e) (hush v.hall v.slip) (s 610) (nookFee v.slip) := by
  have small : (s 610 : ℝ) ≤ s 640 := by eprice []
  have j := l.stamp crop ha
  refine ⟨j.spun _, h.cut (no_lip hl) _, fun holds hp => ?_, ?_⟩
  · exact (h.shallow l (j.bound holds hp).1).mono small
  intro x y leg
  have hy := h.shallow l (j.child leg)
  refine ⟨hy.mono small, h.away ?_⟩
  change High _ (v.ann.level (v.ann.pocketChart y))
  rwa [pocket_level l.fresh.regular leg.inner]

end Opening

/-! ### Using a wiring on the brochure's year -/

abbrev vintage (b : Brochure) : Vintage := ⟨b.hall, b.slip, b.print.hall, b.print.year⟩

variable [Press] [T.Disk.Engine] {b : Brochure} {q : Survey} {a : Year.Cell}

section
omit [Warrant]

private theorem stave_of (r : a.rank.val < 3) :
    b.stave q a = fun _ => (vintage b).stave q.mild a := by
  funext _
  unfold Brochure.stave Ticket.stave
  rw [sector_inner.mpr r]

omit [Widget] in
private theorem band_of (r : a.rank.val < 3) :
    b.band q a = fun _ _ => bandK b.slip := by
  funext _
  unfold Brochure.band Ticket.band
  rw [sector_inner.mpr r]

end

theorem dark_dawn (h : Opening b.hall b.slip) (l : Wiring (vintage b))
    (ha : a ∈ inner (all b q))
    (v e x) (hx : b.hall.d ^ s 630 ≤ b.hall.level x) :
    ((b.stave q a v).wing e).chart.pad x ≤ 0 := by
  obtain ⟨ha, r⟩ := mem_inner.mp ha
  rw [stave_of r]
  by_contra! hp
  have j := l.stamp q.mild (((mem_cells_inner (sector_inner.mpr r)).mp ha).1)
  have ht := h.shallow l (j.bound (j.holds e) hp).1
  exact (hx.trans (le_abs_self _)).not_gt (h.tiny (by eprice []) ht)

namespace Opening

variable {k : Case} (h : Opening b.hall b.slip) (l : Wiring (vintage b))
include h

omit [Widget] [Warrant] in
theorem all_cases (k : Case) : k.cells ⊆ all b k.survey := by
  unfold all
  rw [h.main]
  exact fun _ ha => (Case.mem_cells.mp ha).1

variable (ha : a ∈ inner k.cells)
include ha

omit [Widget] [Warrant] in
private theorem uses : a ∈ (vintage b).cells :=
  let r := mem_inner.mp ha
  ((mem_cells_inner (sector_inner.mpr r.2)).mp (h.all_cases _ r.1)).1

include l

theorem back (v) : Packet.Back b k.survey v a := by
  unfold Packet.Back
  rw [stave_of (mem_inner.mp ha).2, band_of (mem_inner.mp ha).2]
  exact ((l.stamp k.survey.mild (h.uses ha)).flip h.main).weak

theorem look (u v) : Packet.Look b k.survey a u v := by
  unfold Packet.Look
  rw [stave_of (mem_inner.mp ha).2, band_of (mem_inner.mp ha).2]
  have j := l.stamp k.survey.mild (h.uses ha)
  have s := j.sky
  refine ⟨fun τ => ?_, fun e => j.twin (s.holds _ e) (s.holds _ e)⟩
  rw [← Rotate.Iso.az_zero]
  exact j.glass (s.holds u) (s.holds v)
    (by rw [s.sail]) (by rw [s.sail]) 0 0 τ _ _ (bandK b.slip)

private theorem nooky (e) :
    Nook (l.skein k.survey.mild a e) (hush b.hall b.slip) (s 610) (nookFee b.slip) :=
  h.nook l (h.uses ha) (Case.mem_cells.mp (mem_inner.mp ha).1).2.2 _ _

variable [Relay.Head] [QuietTheory]

theorem fair {E : Extra} (hs : E ⊆ trails (hush b.hall b.slip) (baseFee b.slip))
    (t) {ω} (hw : 10 * ω ≤ b.slip.yaw) (e) :
    (l.skein k.survey.mild a e).Fair (fun z => ((folio b k.survey).stave a z).wing e)
      (temper E t) ω t.charge := by
  have n := h.nooky l ha e
  have w : ω ≤ baseFee b.slip / 2 := by
    have p : 0 < b.slip.yaw := n.yaw_pos
    linarith only [p, h.yaw, hw]
  change Skein.Fair _ (fun z => (stave (b.stave k.survey a) z).wing e) _ _ _
  rw [stave_of (mem_inner.mp ha).2]
  have j := l.stamp k.survey.mild (h.uses ha)
  refine n.fair (h.toEarly.plumb h.toLamp le_rfl) w (fun z => j.sky.holds z e) ?_ hs
  intro z x hp
  obtain ⟨p, hp, eq, _⟩ := (j.bound (j.sky.holds z e) hp).2
  exact ⟨p, hp, eq⟩

theorem moves [Echo] [Echo.SlideTheory] {p} (hp : baseFee b.slip ≤ p)
    {P} {t : Toll} (ht : 10 * t.wide ≤ b.slip.yaw)
    (v : (folio b k.survey).Valid P t k.cells) :
    Packet.Moves ((hush b.hall b.slip).series p (stepFee b.slip)) b k.survey t a := by
  intro H u r e
  refine (h.nooky l ha e).boost ?_ (fun z => made v (mem_inner.mp ha).1 z e)
    (h.toEarly.plumb h.toLamp hp) (Early.room b.slip).2.1 u
    (r.trans ((le_div_iff₀' (by norm_num)).mpr ht))
  intro z
  rw [stave_of (mem_inner.mp ha).2]
  exact (l.stamp k.survey.mild (h.uses ha)).holds e

end Opening

end Bank
end

section
namespace Packet

open ZoomCalc Zones D.Geo Relay Crown Silo Silo.Passport Bank Rotate Ext.Stage Crown.Stage

private theorem stationary {k : Case} (h : k.morning) : ¬k.upper := by
  cases k <;> revert h <;> decide

variable [Zoom]

theorem Stationary.eq_observer {g} (h : Stationary g) (z : Sky) (v x) :
    base g z x = g v x := by
  let i := wind z
  have e : g (z 2) (i.pos x) = _ := h.swing v (z 2) _ _ _
  change i.m.transpose * g (z 2) (i.pos x) * i.m = _
  rw [e]
  simp only [← mul_assoc]
  rw [mul_assoc, i.orth, mul_one, one_mul]

variable [Request] [Design] [Forecast] [Block]

/-- Raw zone of encounters for inner pens. -/
def encounters (p : Packet) : Set K4 :=
  {x | |p.hall.level x| ≤ 2 * p.y.dial.Hdiam}

variable [Desk] [Calendar] [Widget]

/-- At the preparation we have extra quiet and the year wired up. -/
structure Prepay (p : Packet) (k : Case) (i : ℤ) : Prop extends Opening p.hall p.y where
  morning : k.morning
  index : i = 0
  solo : p.pair = false
  cheap : p.stipend k Calendar.dw ≤ s 650
  contact (v x) : |p.hall.level x| ≤ p.hall.d ^ s 610 →
    (p.brochure k .now).nom v x = p.hall.ann.gCart x
  wire : Nonempty (Wiring (vintage (p.brochure k .now)))

variable {p : Packet} {k : Case} {i : ℤ}

namespace Prepay

variable (e : p.Prepay k i)
include e

theorem charge : p.y.x * c 69 ≤ (k.toll p.y).charge := by
  have hk := e.morning
  cases k with
  | dawn | crisp =>
    change _ ≤ p.y.x * c 71
    eprice [p.y.pos]
  | pole | ice =>
    change _ ≤ p.y.x * c 85
    eprice [p.y.pos]
  | _ => exact Bool.noConfusion hk

theorem sky_quiet {τ} (h : p.Still k τ) (z : Sky) {x} (hx : x ∈ p.encounters) :
    base (p.brochure k .now).nom z x = p.hall.ann.gCart x :=
  ((h.nom_still (stationary e.morning) .now).eq_observer z 0 x).trans
    (e.contact _ _ (e.tiny (by eprice []) (e.thin hx)).le)

variable [Zones.SlideTheory]

theorem hush_ok {q} (b : baseFee p.y ≤ q) :
    ((hush p.hall p.y).series q (stepFee p.y)).OK :=
  (e.toEarly.plumb e.toLamp b).clear.weather_ok (Early.room p.y).2.2.1.le

variable [Press] [T.Disk.Engine] [Inset] [Aperture] [Vista] [Bell] [AlmanacTables]
variable {pr : Province} {τ : K → K → Prop}

theorem inner_routes (h : p.Cash k i pr τ) :
    breeze (((hush p.hall p.y).series (baseFee p.y) (stepFee p.y)).probes 0) ⊆ p.Route k := by
  refine routes_breeze ((e.hush_ok le_rfl).test 0) (fun a f hf => ?_)
  have b := e.cheap.trans (le_trans (by eprice []) e.base)
  unfold Hush.series at hf
  dsimp only at hf
  rw [Nat.cast_zero, zero_mul, add_zero] at hf
  exact (((h.event a).taut.width.mono' b).hol _).arc hf.1 (fun _ => hf.2.2.1 _)

end Prepay
end Packet
end

/-!
## A common bank

This is the interface between
* putting together the geometry data for synthetic calls,
* setting up the conditions in stationary preparation and renewal.

See ADS `rell`, `rattach`.
-/

open ZoomCalc Silo Relay Bank Stage

variable [Request] [Design] [Forecast] [Block] [Bell] [Aperture] [Vista]
variable [Grain] [Peaks] [Facia] [Keel] [Relay.Loom] [Rider]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]
variable [Inset]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

/-- A deposit of conditions for synthetic calls. -/
structure Packet.Paper (p : Packet) (k : Case) (i : ℤ) (pr : Province) (τ : K → K → Prop) : Prop where
  province : pr.OK
  cash : p.Cash k i pr τ
  lease : p.Lease k Calendar.dw Calendar.slow
  prep : k.morning → p.Prepay k i
  age : k = .white → p.y.age = 0

theorem Packet.Purse.paper {p : Packet} {k i pr τ} (h : p.Purse k i pr τ)
    (hk : ¬k.morning) : p.Paper k i pr τ :=
  ⟨h.province, h.cash, h.lease, fun m => (hk m).elim, h.age⟩

/-- To render lobby data. -/
def Packet.Guards (p : Packet) (k : Case) : Prop :=
  ∀ s, ∀ a ∈ k.cells, ∀ v,
    let b := p.brochure k s
    Guarded (b.slip.leaflet.tau a) (b.nom v) (b.stave k.survey a v) (b.band k.survey a v)

end

class ProvinceBank : Prop where
  shelter [AlmanacTables] [Zoom] [Desk] [Calendar] {pr : Province} : pr.OK → Packet.Shelter pr
  fence [AlmanacTables] [Zoom] [Desk] [Calendar] {pr : Province} : pr.OK → Fence pr.hall Calendar.dw

class CommonBank : Prop where
  draw [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Packet} {k i pr τ} :
    p.Paper k i pr τ → p.Purse k i pr τ ∧ p.Guards k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
