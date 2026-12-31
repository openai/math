module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SendAlbum
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendBench

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamSailing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamTraceAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse

/-!
# Exact separation of printing inputs

One spot per tube at a print vertex, feeding the actual solver rather
than taking leading powers. The low remainder is a sum of the individual
responses in powers. This applies also to the departing legs (all still
referring to inputs at the vertex).

Used for the sender aggregation in Send. Rather than a termwise
Taylor treatment of cross-spot nonlinearities, we apply locality of
the beam solver to compare two inputs at a point. Mark each point by
the spot it can see (a property simply of position, tested by the
ray labels). These marks are unique by spot separation, and are
stable on the elliptic scale.

Each contributing harmonic needs a marked raw input sample by the
support rule `PrintRuled.needs`. Thus its characteristic has a mark
throughout; in the leg case the mark is also there at the reading
point in the print interaction. So when two root inputs agree except
on certain marks, the outputs agree too except on those marks. This
gives separation (`separate`) for sums of inputs each localized at
one mark.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send

set_option autoImplicit false
open scoped Accelerate FastAdditive Like

open scoped EvRW
open Ep ER

variable [Epoch]

@[expose] public section

/-- Selected spots for one sender. -/
structure Catalogue (T : ℋ (Finset Spot)) (k : Bool) : Prop where
  valid : Album.Valid T.val
  sender : Ev (∀ s ∈ T, s.loom.sender = k)

/-- A marked sample, using the physical transverse label. -/
def Sticker (s : ℋ Spot) (i : ℋ Addr) (y : ℋ (X 3)) : Prop :=
  ∃ b : Bool, Ev (i = (s.loom.beam b).gate) ∧ K.Bd (-r/2) (y - spotY s b)

/-- Each contributing input sample has this sticker. -/
def Tubed (C : ℋ Cell) (s : ℋ Spot) (u : ℋ Feed) : Prop :=
  ∀ i : ℋ Addr, Ev (i ∈ C.root.inputs) →
    ∀ (j : ℋ ℤ) (Y : ℋ (X 3)), ¬ K.Negl (u i j Y) →
      Sticker s i (H.val⁻¹ • Y)

derive_ev Sticker

end

variable {T : ℋ (Finset Spot)} {k : Bool} {s t : ℋ Spot}
  {i : ℋ Addr} {p : ℋ Port} {x : ℋ (X 4)} {y : ℋ (X 3)} {C : ℋ Cell}

public section

namespace Catalogue
open scoped Dominance
variable (h : Catalogue T k)
include h

theorem card : K.Bd 0 (T.card : ℋ ℝ) := h.valid.card

theorem spot (hs : Ev (s ∈ T)) : ∃ c, Spot.Ready c s := h.valid.spot s hs

theorem same (hs : Ev (s ∈ T)) : Ev (s.loom.sender = k) := by
  evt [hs, h.sender] with hs hk; exact hk _ hs

theorem dab [DabKit] (hs : Ev (s ∈ T)) (ht : Ev (t ∈ T))
    (hne : Ev (s ≠ t)) (n : ℋ ℤ) : DabApart s t (brushCell s n) := by
  obtain ⟨_, hs'⟩ := h.spot hs
  obtain ⟨_, ht'⟩ := h.spot ht
  exact DabKit.apart hs' ht' (by evrw [h.same hs, h.same ht]; exact Ev.all rfl)
    (h.valid.apart _ _ hs ht hne) n

variable [Ladder] [DabKit]

theorem address (hs : Ev (s ∈ T)) (ht : Ev (t ∈ T)) (b b' : Bool)
    (he : Ev (s.loom.beam b = t.loom.beam b'))
    (hd : K.Bd (-r/2) (spotY s b 0 - spotY t b' 0)) :
    Ev (s = t) := by
  by_contra hn
  have hl := (h.dab hs ht (Ev.not_iff.mpr hn) 0).address b b' he
  dominance only [hd, hl]

theorem sticker (hs : Ev (s ∈ T)) (ht : Ev (t ∈ T))
    (hs' : Sticker s i y) (ht' : Sticker t i y) :
    Ev (s = t) := by
  obtain ⟨b, hb, hs'⟩ := hs'
  obtain ⟨b', hb', ht'⟩ := ht'
  refine h.address hs ht b b' ?_ ?_
  · evt [hb, hb'] with h h'
    exact Fibre.gate_injective (h.symm.trans h')
  · have hy : K.Bd (-r/2) (spotY s b - spotY t b') :=
      (ht'.sub hs').congr (Ev.all (sub_sub_sub_cancel_left ..))
    exact hy.mono_left (Ev.all (norm_le_pi_norm (spotY s b - spotY t b') 0))

end Catalogue

end

namespace Separate
open scoped Price

/-- Input traces only live at marked samples. -/
structure Stuck (T : ℋ (Finset Spot)) (C : ℋ Cell) (u : ℋ Feed) : Prop where
  fed : Disk C u
  ink (i : ℋ Addr) : Ev (i ∈ C.root.inputs) →
    ∀ (j : ℋ ℤ) (Y : ℋ (X 3)), ¬ K.Negl (u i j Y) →
      ∃ s : ℋ Spot, Ev (s ∈ T) ∧ Sticker s i (H.val⁻¹ • Y)

/-- This spot may be seen here. -/
def Seen (C : ℋ Cell) (s : ℋ Spot) (x : ℋ (X 4)) : Prop :=
  ∃ p : ℋ Port, Ev (C.Has p) ∧ Sticker s (C.slot p) ((C.tube p).labels x)

/-- Root traces agree on samples marked by the spot. -/
def Agree (C : ℋ Cell) (u v : ℋ Feed) (s : ℋ Spot) : Prop :=
  ∀ i : ℋ Addr, Ev (i ∈ C.root.inputs) →
    ∀ Y : ℋ (X 3), Sticker s i (H.val⁻¹ • Y) →
      ∀ j : ℋ ℤ, u i j Y ≈ₖ v i j Y

/-- Comparison region. -/
structure Clear (T : ℋ (Finset Spot)) (C : ℋ Cell) (u v : ℋ Feed) (x : ℋ (X 4)) : Prop where
  has : (Cell.view C).has x
  agree (s : ℋ Spot) : Ev (s ∈ T) → Seen C s x → Agree C u v s

/-! ## Sticker geometry -/

section
variable (h : Catalogue T k) (hc : OverPrint C k)
include h hc

theorem mount (hs : Ev (s ∈ T)) : Ev (C.root = brushCell s C.ep) := by
  unfold brushCell
  evrw [h.same hs]
  exact hc.root_eq

variable [BeamOK] [PatchKit]

theorem beam_seen (hs : Ev (s ∈ T)) (hs' : Seen C s x) :
    ∃ b : Bool, InDab (r/2) C s b x := by
  obtain ⟨p, hp, b, he, hd⟩ := hs'
  obtain ⟨_, hs'⟩ := h.spot hs
  have he' : Ev (p = (s.loom.beam b).port) := by
    evt [cellNet, hp, he, (patch hs' C.ep b).port, mount h hc hs] with hn hp he hport hm
    rw [← hm, ← he] at hport
    exact hp.root.port.symm.trans hport
  refine ⟨b, ?_⟩
  unfold InDab
  rw [← neg_div]
  evrw [← he']
  exact hd

variable [DabKit]

theorem unique (hx : (Cell.view C).has x)
    (hs : Ev (s ∈ T)) (ht : Ev (t ∈ T)) (hs' : Seen C s x) (ht' : Seen C t x) :
    Ev (s = t) := by
  by_cases hl : Ev (C.leg = none)
  · have he : Ev (brushCell s C.ep = C) := by
      evt [mount h hc hs, hl] with he hl
      rw [← he]; exact Cell.ext rfl hl.symm rfl
    by_contra hn
    have hd : DabApart s t C := by
      evrw [← he]; exact h.dab hs ht (Ev.not_iff.mpr hn) C.ep
    obtain ⟨b, hb⟩ := beam_seen h hc hs hs'
    obtain ⟨a, ha⟩ := beam_seen h hc ht ht'
    exact hd.tubes b a hx hb ha
  · obtain ⟨p, hp, hs'⟩ := hs'
    obtain ⟨q, hq, ht'⟩ := ht'
    have he : Ev (q = p) := by
      evt [hp, hq, Ev.not_iff.mpr hl] with hp hq hl
      exact Option.some.inj ((hq.2.resolve_left hl).symm.trans (hp.2.resolve_left hl))
    evrw [he] at ht'
    exact h.sticker hs ht hs' ht'

theorem clear {u v : ℋ Feed} (hx : (Cell.view C).has x)
    (hs : Ev (s ∈ T)) (hs' : Seen C s x) (ha : Agree C u v s) :
    Clear T C u v x :=
  ⟨hx, fun _ ht ht' => by evrw [← unique h hc hx hs ht hs' ht']; exact ha⟩

end

variable {u v : ℋ Feed} {f : ℋ LF} {j : ℋ ℤ} {Y : ℋ (X 3)}

theorem move [Ladder] {y' : ℋ (X 3)} (hs : Sticker s i y)
    (hd : K.Bd (-e/2) (y - y')) : Sticker s i y' :=
  let ⟨_, he, hy⟩ := hs
  ⟨_, he, (hy.sub (hd.mono (by price))).congr (Ev.all (sub_sub_sub_cancel_left ..))⟩

variable [BeamOK]

theorem Clear.ball (hx : Clear T C u v x) {x' : ℋ (X 4)}
    (hd : K.Bd (-(e/2)) (x'-x)) : Clear T C u v x' := by
  have : Ladder := inferInstance
  refine ⟨Cell.view_ball hx.has (hd.mono (by price)), ?_⟩
  rintro s hs ⟨p, hp, hs'⟩
  refine hx.agree s hs ⟨p, hp, move hs' ?_⟩
  rw [neg_div]
  exact (Cell.back_close hp (Cell.view_inside hx.has hp)
    (by price) hd).2.mono_left (Ev.all (X.norm_tail_le ((C.tube p).back x' - (C.tube p).back x)))

theorem along [DabKit] [PatchKit] (h : Catalogue T k) (hc : OverPrint C k) (hs : Ev (s ∈ T))
    (ha : Agree C u v s)
    (hp : Ev (C.Has p)) (hy : K.Bd (-a) y)
    (hs' : Sticker s (C.slot p) y)
    (t : ℋ ℝ) (ht : Cell.Window C t) :
    Clear T C u v ((C.tube p).emb (X.cons t y)) := by
  have : Ladder := inferInstance
  refine clear h hc ((ht.near hp (Cell.opening (by price) hy)).view hp) hs
    ⟨p, hp, ?_⟩ ha
  unfold Duct.labels
  evrw [((Cell.clear hp).sound (ht.here hp (hy.mono (by price)))).back_eq]
  simp only [X.tail_cons]; exact hs'

/-! ## Locality

Within a cell, we make the following hypothesis (`Threads`) on agreement
on actual and comparison inputs where root samples with the corresponding
sticker agree. We then get agreement of the solution on the clear region,
in particular wherever such a sticker is seen.

The hypothesis is automatic on the interaction cell. For a leg it is
then obtained by applying this first case — indeed for relevant inputs
the cut sample sees the sticker too. We end up with the comparison result
we wanted (agreement of low remainders on clear region), in all cases.
-/

def Threads (T : ℋ (Finset Spot)) (C : ℋ Cell) (f : ℋ LF) (u v : ℋ Feed) : Prop :=
  ∀ (p : ℋ Port), Ev (C.Has p) →
    ∀ (s : ℋ Spot), Ev (s ∈ T) → Agree C u v s →
      ∀ (j : ℋ ℤ) (Y : ℋ (X 3)), Sticker s (C.slot p) (H.val⁻¹ • Y) →
        (C.useAct f u (C.slot p) j Y ≈ₖ C.useAct f v (C.slot p) j Y) ∧
        (C.useCmp f u (C.slot p) j Y ≈ₖ C.useCmp f v (C.slot p) j Y)

variable (h : Catalogue T k) (hc : OverPrint C k) (hf : BeamLF 0.051 f)

include hc

theorem input (hp : Ev (C.Has p)) : Ev (C.slot p ∈ C.root.inputs) := by
  evt [cellNet, hp, hc.vertex] with net hp he
  have hu : C.root.inputs = C.root.slots := by
    have he' : C.root.vertex = .print k := he
    simp [Cell.inputs, he']
  rw [hu]; exact hp.root.slot

omit [BeamOK] in
theorem y_cut (x : ℋ (X 4)) (p : ℋ Port) :
    Ev (H.val⁻¹ • (C.inCut p).label x = (C.tube p).labels x) := by
  evt [hc.vertex] with he
  change H.val⁻¹ • toLocal p C.vertex ((C.tube p).labels x) = _
  simp [he, toLocal, inv_smul_smul₀ H.pos.ne']

theorem inlet (hl : Ev (C.leg = none)) : Threads T C f u v := by
  intro p hp s _ ha j Y hs
  simp only [Cell.useAct, Cell.useCmp]
  evrw [hl]
  simp only [↓reduceIte]
  refine ⟨ha _ (input hc hp) Y hs j, .of_eq ?_⟩
  evt [hc.vertex] with he
  simp [Cell.pumps, Cell.strong, he]

theorem read_seen (hp : Ev (C.Has p))
    (hr : Cell.Reading (C.root.outCut p) j Y)
    (hs : Sticker s (C.slot p) (H.val⁻¹ • Y)) :
    Seen C.root s ((C.root.outCut p).point Y) := by
  have hp' : Ev (C.root.Has p) := hp.mono fun hp => hp.root
  have hb := (Cell.has_outCut hp').back_point hr.op
  have he : Ev ((C.root.tube p).labels ((C.root.outCut p).point Y) = H.val⁻¹ • Y) := by
    evt [hb, hc.vertex] with hb hv
    have he : (C.root.outCut p).vertex = .print k := by
      simp only [Cell.outCut]; split <;> exact hv
    rw [(Cell.outCut_eqs _ _).1] at hb
    rw [Duct.labels, hb, X.tail_cons, Cell.labelOf, he]
    simp [fromLocal]
  exact ⟨p, hp', by evrw [he]; exact hs⟩

include hf

theorem shows [SlideKit] (hu : Stuck T C u)
    (hx : (Cell.view C).has x) (hp : Ev (C.Has p))
    (hm : Ev (.harm p j ∈ carrier.charges))
    (tag : FieldTag)
    (hn : ¬ K.Negl (C.run f u tag (.harm p j) x)) :
    ∃ s : ℋ Spot, Ev (s ∈ T) ∧ Sticker s (C.slot p) ((C.tube p).labels x) := by
  have hr := (bench hc hf).ruled hu.fed
  obtain ⟨Y, j', hd, hn⟩ := hr.needs tag x hx p j hp hm hn
  obtain ⟨_, hs, he⟩ := hu.ink _ (input hc hp) j' Y hn
  exact ⟨_, hs, move he hd⟩

variable [DabKit] [PatchKit] [SlideKit]
include h

theorem localize (hu : Stuck T C u) (hv : Stuck T C v)
    (ht : Threads T C f u v) (tag : FieldTag) :
    ((Cell.view C).restrict (Clear T C u v)).EnvNull carrier
      (C.run f u tag - C.run f v tag) := by
  have ru := (bench hc hf).run hu.fed
  have rv := (bench hc hf).run hv.fed
  refine Cell.solve_local hc.ok hf ru.act ru.cmp rv.act rv.cmp _
    (fun _ hx => hx.has) (fun _ _ hx => hx.ball) ?_ tag
  intro x p j hx ha
  obtain ⟨hp, _, hy, _⟩ := (SceneOK.charges hc.ok x hx.has).harmonic.mp ha
  by_cases ho : ∃ s : ℋ Spot, Ev (s ∈ T) ∧ Sticker s (C.slot p) ((C.tube p).labels x)
  · obtain ⟨s, hs, he⟩ := ho
    have hag := hx.agree s hs ⟨p, hp, he⟩
    exact .inl ⟨fun t htime => along h hc hs hag hp hy he t
      ((Cell.window_start hc.ok).uIcc (Cell.view_window hx.has hp) htime),
      fun _ => ht p hp s hs hag j _ (by evrw [y_cut hc x p]; exact he)⟩
  · right
    intro r _
    exact Scale.Negl.sub
      (not_not.mp fun hn => ho (shows hc hf hu hx.has hp ha.mem r hn))
      (not_not.mp fun hn => ho (shows hc hf hv hx.has hp ha.mem r hn))

theorem localize_pt (hu : Stuck T C u) (hv : Stuck T C v)
    (ht : Threads T C f u v) (tag : FieldTag)
    {q : ℋ Far.Charge} (hq : Ev (q ∈ carrier.charges)) (hx : Clear T C u v x) :
    C.run f u tag q x ≈ₖ C.run f v tag q x :=
  fun b => View.Bd.bare_val (d := (Cell.view C).restrict (Clear T C u v))
    ((localize h hc hf hu hv ht tag q hq).bd b) x ⟨hx.has, hx⟩

variable (hu : Stuck T C u) (hv : Stuck T C v)
include hu hv

theorem carry (hp : Ev (C.Has p))
    (hs : Ev (s ∈ T)) (ha : Agree C u v s)
    (j : ℋ ℤ) (hs' : Sticker s (C.slot p) (H.val⁻¹ • Y))
    (tag : FieldTag) :
    C.root.give (C.start f u tag) (C.slot p) j Y ≈ₖ
      C.root.give (C.start f v tag) (C.slot p) j Y := by
  have hp' : Ev (C.root.Has p) := hp.mono fun hp => hp.root
  have he : Ev (C.root.port (C.slot p) = p) := by
    evt [cellNet, hp] with net hp; exact hp.port
  have hc' : OverPrint C.root k := by
    refine ⟨?_, hc.vertex⟩
    evt [hc.root_eq] with e; rw [e]; trivial
  suffices this : K.Negl (C.root.give (C.start f u tag - C.start f v tag) (C.slot p) j Y) by
    refine this.congr ?_
    evt []; rw [(Cell.give_linear _).map_sub]; rfl
  simp only [Cell.give_grab]
  evrw [he]
  have ho := Cell.has_outCut hp'
  apply ho.grab_negl
  intro hr
  exact localize_pt h hc' hf (u := u) (v := v)
    ⟨hu.fed, hu.ink⟩ ⟨hv.fed, hv.ink⟩ (inlet hc' (Ev.all rfl)) tag hr.mem
    (clear h hc' (ho.at_view hr.op) hs (read_seen hc hp hr hs') ha)

theorem thread : Threads T C f u v := by
  by_cases hl : Ev (C.leg = none)
  · exact inlet hc hl
  intro p hp s hs ha j Y hs'
  have key := carry h hc hf hu hv hp hs ha j hs'
  constructor
  · refine (key .act).cong ?_ ?_ <;>
      exact (Ev.not_iff.mpr hl).mono fun hn => by rw [Cell.useAct, ite_eq_right hn]
  · refine (key .cmp).cong ?_ ?_ <;>
      exact (Ev.not_iff.mpr hl).mono fun hn => by rw [Cell.useCmp, ite_eq_right hn]

theorem compare (hx : Clear T C u v x) :
    pool C f u x ≈ₖ pool C f v x :=
  localize_pt h hc hf hu hv (thread h hc hf hu hv) .rem lf_mem hx

end Separate

/-! ## Separation via comparison -/

open Separate

variable {f : ℋ LF} {u v : ℋ Feed}

/-- Traces presented as the sum of single-spot inputs. -/
public structure Mosaic (T : ℋ (Finset Spot)) (C : ℋ Cell) (U : ℋ (Spot → Feed))
    (v : ℋ Feed) : Prop where
  one (s : ℋ Spot) (hs : Ev (s ∈ T)) : Disk C (U s) ∧ Tubed C s (U s)
  fed : Disk C v
  sum : FedEq C.root.inputs v (∑ s ∈ T, U s)

namespace Mosaic
variable (h : Catalogue T k) {U : ℋ (Spot → Feed)} (m : Mosaic T C U v)
include m

theorem point (hi : Ev (i ∈ C.root.inputs)) (j : ℋ ℤ) (Y : ℋ (X 3)) :
    v i j Y ≈ₖ ∑ s ∈ T, U s i j Y := by
  have he := m.sum i hi j Y
  simp only [Pi.sub_apply, Finset.sum_apply] at he
  exact he

theorem little (hs : Ev (s ∈ T)) : Stuck T C (U s) :=
  ⟨(m.one s hs).1, fun _ hi _ _ hn => ⟨s, hs, (m.one s hs).2 _ hi _ _ hn⟩⟩

omit m in
theorem none : Stuck T C 0 :=
  ⟨.zero, fun _ _ _ _ hn => (hn .zero).elim⟩

include h

theorem whole : Stuck T C v := by
  refine ⟨m.fed, fun i hi j Y hn => ?_⟩
  by_contra! hh
  refine hn ((m.point hi j Y).vanish (Scale.Negl.hsum h.card.modt fun s hs => ?_))
  exact not_not.mp fun hn => hh s hs ((m.one s hs).2 i hi j Y hn)

section
variable [Ladder] [DabKit]

theorem miss (hs : Ev (s ∈ T)) (ht : Ev (t ∈ T)) (hne : Ev (s ≠ t)) :
    Agree C (U t) 0 s := by
  intro i hi Y hy j
  refine Like.zero (not_not.mp fun hn => ?_)
  exact (Ev.not_iff.mp hne) (h.sticker hs ht hy ((m.one t ht).2 i hi j Y hn))

theorem agree (hs : Ev (s ∈ T)) : Agree C v (U s) s :=
  fun _ hi Y hy j => (m.point hi j Y).trans <|
    Like.isolate h.card.modt hs _ fun _ ht hne =>
      (m.miss h hs ht hne _ hi Y hy j).vanish .zero

end

variable [BeamOK] [DabKit] [PatchKit] [SlideKit]
variable (hc : OverPrint C k) (hf : BeamLF 0.051 f) (hx : (Cell.view C).has x)
include hc hf hx

theorem unseen (ht : Ev (t ∈ T)) (hn : ¬ Seen C t x) :
    K.Negl (pool C f (U t) x) := by
  refine (compare h hc hf (m.little ht) none ⟨hx, ?_⟩).vanish (cell_negl (pool_zero hc hf) hx)
  intro s hs hs'
  exact m.miss h hs ht (Ev.not_iff.mpr fun he => hn (by evrw [← he]; exact hs'))

theorem divide : pool C f v x ≈ₖ ∑ s ∈ T, pool C f (U s) x := by
  by_cases ho : ∃ s : ℋ Spot, Ev (s ∈ T) ∧ Seen C s x
  · obtain ⟨s, hs, hs'⟩ := ho
    refine (compare h hc hf (m.whole h) (m.little hs)
      (clear h hc hx hs hs' (m.agree h hs))).trans (.symm (Like.isolate h.card.modt hs _ ?_))
    intro t ht hne
    exact m.unseen h hc hf hx ht (fun ht' => Ev.not_iff.mp hne (unique h hc hx hs ht hs' ht'))
  · refine (compare h hc hf (m.whole h) none
      ⟨hx, fun _ hs hs' => (ho ⟨_, hs, hs'⟩).elim⟩).trans ?_
    exact .of_negl (cell_negl (pool_zero hc hf) hx)
      (Scale.Negl.hsum h.card.modt fun _ ht =>
        m.unseen h hc hf hx ht (fun ht' => ho ⟨_, ht, ht'⟩))

end Mosaic

/-- Print separation. -/
public theorem separate [BeamOK] [SlideKit] [DabKit] [PatchKit] (h : Catalogue T k)
    (hc : OverPrint C k) (hf : BeamLF 0.051 f)
    (U : ℋ (Spot → Feed)) (m : Mosaic T C U v) :
    (Cell.view C).Null (pool C f v - ∑ s ∈ T, pool C f (U s)) := by
  have hb := (View.Band.hsum (a := fun s => pool C f (U s)) h.card
    fun _ hs => pool_band hc hf (m.one _ hs).1).cap
  simp only [Finset.sum_fn (α := X 4)]
  exact cell_null ((pool_band hc hf m.fed).cap.sub hb) fun _ hx => m.divide h hc hf hx

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send
