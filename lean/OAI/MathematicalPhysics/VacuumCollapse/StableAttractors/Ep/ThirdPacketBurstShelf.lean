module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTicket
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstSpark
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdPacketBurstRoster
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstSpark -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdPacketBurstIndex -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BirthSchedule.ThirdPacketBurstScheduleAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstDrawerAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Pour -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.MessageAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapesAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI

-- internal

/-!
# Letter assignments and cusp decomposition

Bijection: ribbon births ↔ good lenses, with the messages from
`ticket` (echo-compatible). Slow births from `Drawer`; on summing
their uncut waves we recover the cusp contribution of the slow
message. See `shelf`, also `hearth_echo` for both kinds of wave.

See EClip.3–4; in `Schedule` the
reindexing for both kinds, using an offset converting center epoch
to launch epoch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section
public section

open Packet ER

/-- Assign a ribbon birth to each good lens. -/
def bID [Epoch] : ℋ (Kit.Lens → BID) := /-impl-/ BirthSchedule.pin

@[expose] section
variable [Epoch]

def slowID : ℋ (BID → Bool) :=
  fun i => !(birth i).parcel.ribbon

/-- Sum on slow letters only. -/
def foldSlow [Cur] {E : Type} [NormedAddCommGroup E] (f : BID → E) : E :=
  fold fun i => if slowID i then f i else 0

/-- Properties of the message assignment. In `cusp`, the slow-beam sum is
taken in an arbitrary stage, with a common scalar multiplier (e.g. this can
account for the desired amplitude correction at the given time). -/
structure Shelf : Prop where
  bij : Ev (Set.BijOn bID {l | l.Ok} {i | i.2 ∈ origins ∧ slowID i = false})
  ribbon : Ev (∀ l : Kit.Lens, l.Ok →
    (birth (bID l)).center = l.t ∧ (birth (bID l)).parcel = (ticket l).parcel ∧
      letter (bID l) = (ticket l).letter)
  echo : Ev (∀ i : BID, i.2 ∈ origins → ∀ j, letter (i.shift j) = letter i)
  put {i : ℋ BID} : Born i → Stitch.Put (birth i).parcel (letter i) freight
  slow {i : ℋ BID} : Born i → Ev (slowID i = true) →
    Stitch.Put (birth i).parcel (letter i) 1
  cusp : Ev (∀ (s : Stage) (r : ℝ) (y : X 4),
    s.amp (y 0) = 1 → s.back (s.chart y) = y →
    Source.cusp (s.axis (y 0)) (s.slots (y 0)) rates Δ
      (fun _ => r • msgOn tuned) (y 0) (X.tail y) =
      foldSlow fun i => realPair (s.beam (birth i).center (r • letter i) (s.chart y)))

end

end

open scoped Tactic.Generic

-- begin internal

section
open Packet ER Source BirthSchedule Function Packet.Pour
open scoped Accelerate

private theorem tight {b : ℝ} (hb : 0 < b) : Tight (Drawer.region b) := by
  constructor
  · exact (isCompact_closedBall (0 : X 3) b).of_isClosed_subset (Drawer.closed_region _)
      (fun x hx => by simpa [Metric.mem_closedBall] using hx.1)
  · exact fun _ hx => norm_pos_iff.mp ((inv_pos.mpr hb).trans_le hx.2)

variable [Epoch] [Cur]

-- sum on slow births → sum on center epochs, then keys

set_option backward.isDefEq.respectTransparency.types false in
private theorem fold_sum {E : Type} [NormedAddCommGroup E] (f : BID → E) (S : Finset ℤ)
    (hoff : ∀ j ∉ S, ∀ n ∈ drawer.keys, f (idOf (.inl n) j) = 0) :
    foldSlow f = ∑ j ∈ S, ∑ n ∈ drawer.keys, f (idOf (.inl n) j) := by
  let e : (ℤ × ℕ) ↪ BID :=
    ⟨fun z => idOf (.inl z.2) z.1,
     fun _ _ h => Prod.ext (id_inj h).2 (Sum.inl.inj (id_inj h).1)⟩
  change ∑' i : BID, (if i.2 ∈ keys then
    if (!(build i).parcel.ribbon) then f i else 0 else 0) = _
  rw [tsum_eq_sum (s := (S ×ˢ drawer.keys).map e)]
  · rw [Finset.sum_map, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n hn => ?_
    dsimp only [e]
    have : (parcel (.inl n)).ribbon = false := rfl
    simp [id_mem, rack_left, hn, id_parcel, this]
  · intro i hi
    obtain ⟨a, j, rfl⟩ := id_surj i
    simp only [id_mem, id_parcel]
    cases a with
    | inr a =>
      have : (parcel (.inr a)).ribbon = true := rfl
      simp [this]
    | inl n =>
      simp only [rack_left, ite_eq_left (show (!(parcel (.inl n)).ribbon) = true from rfl)]
      split
      · rename_i hn
        refine hoff j (fun hj => hi ?_) n hn
        exact Finset.mem_map.mpr ⟨(j, n), Finset.mem_product.mpr ⟨hj, hn⟩, rfl⟩
      · rfl

private theorem cusp_fold
    (hg : Source.Good cfg rates)
    (hm : ∀ x j, msgOn tuned x j = ∑ n ∈ drawer.keys, 2 * (bin n x j).re)
    (hb : 0 < drawer.width)
    (hs : tsupport (msgOn tuned) ⊆ Drawer.region drawer.width)
    (hl : ∀ n ∈ drawer.keys, support (bin n) ⊆ (drawer.parcel n).cage)
    (hc : ∀ n ∈ drawer.keys, Clear (bin n))
    (s : Packet.Stage) (r : ℝ) (y : X 4)
    (ha : s.amp (y 0) = 1) (hy : s.back (s.chart y) = y) :
    cusp (s.axis (y 0)) (s.slots (y 0)) rates Δ
      (fun _ => r • msgOn tuned) (y 0) (X.tail y) =
      foldSlow fun i => realPair (s.beam (birth i).center (r • letter i) (s.chart y)) := by
  -- Decompose the message.
  let m := fun n => pairCLM ∘ (r • bin n)
  have cm : ∀ n ∈ drawer.keys, Clear (m n) :=
    fun n hn => ((hc n hn).smul r).clm pairCLM
  have msg : r • msgOn tuned = ∑ n ∈ drawer.keys, m n := by
    have h : msgOn tuned = ∑ n ∈ drawer.keys, pairCLM ∘ bin n := by
      funext x j
      rw [hm, Finset.sum_apply, Finset.sum_apply]
      rfl
    rw [h, Finset.smul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    funext x
    simp [m]
  -- Common finite set of center epochs via the support reserve.
  let B := Drawer.region drawer.width
  have mt : Tight B := tight hb
  have tail : tsupport (r • msgOn tuned) ⊆ B :=
    (tsupport_comp_subset (g := (r • ·)) (smul_zero _) _).trans hs
  have tails (n : ℕ) (hn : n ∈ drawer.keys) : tsupport (m n) ⊆ B := by
    apply (tsupport_comp_subset (g := fun x => pairCLM (r • x)) (by simp) (bin n)).trans
    exact closure_minimal ((hl n hn).trans (drawer.cage_region _)) mt.compact.isClosed
  have fin : (audience B rates Δ (y 0) (X.tail y)).Finite :=
    Tight.audience_finite hg Δ_pos mt
  let S := fin.toFinset
  have off : ∀ j ∉ S, locate rates (y 0 - j * Δ) (X.tail y) ∉ B :=
    fun _ hj h => hj (fin.mem_toFinset.mpr h)
  -- Reindex and use linearity.
  let f := fun i => realPair (s.beam (birth i).center (r • letter i) (s.chart y))
  have eq (j : ℤ) (n : ℕ) (hn : n ∈ drawer.keys) :
      f (idOf (.inl n) j) = cut (X.tail y) •
        Source.shell (s.axis (y 0)) (s.slots (y 0)) rates (m n) (y 0 - j * Δ) (X.tail y) := by
    dsimp only [f, birth, letter]
    rw [realPair_apply, id_center, id_page, show mid (.inl n) = 0 from rfl, zero_add,
      show paper (.inl n) = bin n from rfl,
      pair_beam ((hc n hn).smul r), Stage.cast, comp_apply, hy]
    simp [Stage.casing, ha, mark, m]
  have hoff : ∀ j ∉ S, ∀ n ∈ drawer.keys, f (idOf (.inl n) j) = 0 := by
    intro j hj n hn
    rw [eq j n hn, shell_eq_zero (fun h => off j hj (tails n hn h)), smul_zero]
  rw [fold_sum f S hoff, cusp_sum (S := S) (fun j hj h => off j hj (tail h)),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [msg, shell_sum cm, Finset.smul_sum]
  exact Finset.sum_congr rfl fun n hn => (eq j n hn).symm

end
open Packet BirthSchedule

-- end internal

public theorem shelf : Usually Shelf := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have R : Ready := demand% BirthSchedule.ready
    have g := demand% rates_good
    constructor
    · simpa [slowID, bID, origins, birth] using R.bij
    · exact R.pin_ok
    · exact Ev.all (fun _ _ _ => rfl)
    · intro i hi
      exact (R.papers i hi).put
    · intro i hi hs
      exact (R.papers i hi).slow (by simpa [slowID, birth] using hs)
    · have hc : Ev (∀ n ∈ drawer.keys, Pour.Clear (bin n)) := by
        rw [Ev.forall_iff]
        intro n
        rw [Ev.imp_iff]
        intro hn
        exact Pour.put_clear (R.drawer_ok.shape n hn) (R.slow n hn)
      evt [R.cut.eqn, R.drawer_ok.roomy, R.cut.tsupp, R.cut.label, hc] with e' hb hs hl hc
      exact cusp_fold g e' ((Real.log_pos K.one_lt).trans_le hb) hs hl hc

/-- Echo for the uncut beam. -/
public theorem hearth_echo : Usually (Ev (∀ i : Packet.BID, i.2 ∈ origins → ∀ j x,
    hearth.beam (birth (i.shift j)).center (letter (i.shift j)) (x + X.cons (mark j) 0) =
    hearth.beam (birth i).center (letter i) x)) := /-impl-/ by
  generic e =>
    have T := ((demand% tapeBook) tuned (Ev.all tuned_norm)).part
    evt [(demand% roster).echo, (demand% shelf).echo, T.per_slots, T.per_gPart]
      with he hl hs hg
    intro i hi j x
    let v : X 4 := X.cons (mark j) 0
    have per : Function.Periodic hearth.slots (mark j) := by
      simpa [mark] using! hs.zsmul j
    have cast (M : Source.Profile) (c : ℝ) :
        hearth.cast (c + mark j) M (x + v) = hearth.cast c M x := by
      have ax (t : ℝ) : hearth.axis (t + mark j) = hearth.axis t := by
        have g : Cyl.Periodic hearth.g (mark j) := Cyl.Periodic.int_mul hg j
        unfold Stage.axis Stage.chart Source.chart
        simp only [X.cons_zero, X.tail_cons]
        rw [per, g.cons]
      have tail : X.tail (x + v) = X.tail x := by simp [v]
      simp only [Stage.cast, Function.comp_apply, Stage.casing, Stage.back, Source.unchart,
        tail, show (x + v) 0 = x 0 + mark j from rfl, X.cons_zero, X.tail_cons]
      rw [ax, per, add_sub_add_right_eq_sub]
      rfl
    rw [he i hi j, hl i hi j]
    funext k
    simp only [Stage.beam, duet, Birth.shift]
    rw [cast, cast]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
