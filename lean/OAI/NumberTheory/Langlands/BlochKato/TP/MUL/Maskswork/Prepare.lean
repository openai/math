module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork.Story
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Alit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Dust
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RawPortal
import OAI.NumberTheory.Langlands.BlochKato.TP.Quasi
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Taps
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Generate
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.OK
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Cover
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Slatted
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Sat
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Widths

/-!
# Preparing raw masks

The uniqueness hypotheses of `Story` follow from alignment and the
migration and forest theorems. For existence, we will use generation
and the tap criterion proved here: an input-output pair for the mask
at section level, witnessed by cellwise congruence in row sections,
gives a mask read at a channel of the lens complex.

Notably the cell criterion used here needs no regularity of the input
data across cells; rather, we exploit the separation (migration)
to check a candidate's behavior *after* constructing it in the raw fabric.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork

open DC Filter Studio Scale
open scoped ENNReal
open Studio.Lens

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
  {P : Packets K} {β : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}
  (U : Raw P β T) (I : ℕ → Type)
variable {U I}

theorem bridge (u : U.OK) (lit : (U.F I).Alit (P.hbed I β))
    (base : ∀ n, (U.base n).Loom (P.bed β) (shortRoad K)) :
    Bridge I U where
  ok := u
  slats n := (base n).covered.slatted
  reflect {d cuts} f {x} hx hm := by
    have reg : (U.pool I).Reg cuts :=
      T.fleet_reg _ (.of_forall fun n _ _ => (base n).reg) f
    have inj := u.migrate_slot_injective lit (fun n => (base n).alit) f.finite reg d
    refine ((U.F I).rf_zero cuts d ⟨x, hx⟩).mp (inj ?_)
    rw [Fabric.Goes.map_rf, map_zero, Fabric.rf_zero]
    exact hm

variable {a b : Knot I K}

variable (U) in
/-- Cellwise relation one level before the lens construction. -/
def Played (k : Color a b) (t : HD I K) (x y : U.ambient I) : Prop :=
  ∀ᶠ ω in T.env, ∀ i,
    Sees (U.X _) (reps t (T.idx ω) i) (a.pieces _ i) (b.pieces _ i) (k _ i)
      (T.rep x ω i) (T.rep y ω i)

/-- Input-output pairs on rows assemble to a witness under transfer.

The relation may additionally demand a constraint on the simultaneous
output in the whole batch. Here with none needed, stable cellwise
constraints suffice. -/
lemma exists_played (u : U.OK) (k : Color a b) {t : HD I K}
    (ha : (P.hbar I β).High (t - a.cut)) (hb : (P.hbar I β).High (t - b.cut))
    {x : U.ambient I} (hx : x ∈ U.w t) :
    ∃ y ∈ U.w t, Played U k t x y := by
  let Rel (n : ℕ) : Set ((I n → U.M n) × (I n → U.M n)) :=
    {p | ∀ i,
      p.2 i ∈ U.X n (reps t n i) ∧
      Sees (U.X n) (reps t n i) (a.pieces n i) (b.pieces n i) (k n i) (p.1 i) (p.2 i)}
  have stable (n) : (E n).Stable (Rel n) := by
    intro g p h i
    exact ⟨Submodule.smul_mem _ ((E n).of g) (h i).1, (h i).2.smul ((E n).of g)⟩
  have can : ∀ᶠ ω in T.env, ∃ y, (T.rep x ω, y) ∈ Rel (T.idx ω) := by
    rw [U.mem_w] at hx
    filter_upwards [hx,
      T.eventually ((((draw t).sub a.draw_cut).high P β).mp ha),
      T.eventually ((((draw t).sub b.draw_cut).high P β).mp hb)] with ω h ha hb
    have hy (i) := Sees.exists (k := k _ i) ((u.source _).slatted a.axis)
      ((u.source _).slatted b.axis) (ha i) (hb i) (h i)
    exact Classical.skolem.mp hy
  obtain ⟨y, h⟩ := T.solve Rel (Eventually.of_forall stable) x can
  refine ⟨y, ?_, ?_⟩
  · rw [U.mem_w]
    exact h.mono fun ω h i => (h i).1
  · exact h.mono fun ω h i => (h i).2

variable {m : ℕ}

private lemma back_piece (u : U.OK) {n : ℕ} (hn : m ≤ n) (i : I n)
    (j : Dot m) (d t : Paint K) (ht : d + (rowScore K n).bill j = t)
    (ha : (P.bar β).High (t - a.cut' n i))
    (l : (a.rl n i).J) {z : U.M n} (hz : z ∈ U.X n (t - a.pieces n i l)) :
    back U n j z ∈ space U n (d - a.pieces n i l) := by
  have high : (P.bar β).High (t - a.pieces n i l) :=
    ((u.source n).slatted a.axis).rises_sub ha ((a.rl n i).piece_le l)
  apply back_w U u hn
  rwa [sub_add_eq_add_sub, ht, (u.source n).sat_eq high]

lemma Played.reading (u : U.OK) {k : Color a b} {t d : HD I K}
    (j : Dot m) (eq : d + (hyperScore I K).bill j = t)
    (ha : (P.hbar I β).High (t - a.cut)) (hb : (P.hbar I β).High (t - b.cut))
    {x y : U.ambient I} (h : Played U k t x y)
    (hx : tap T.target.R _ j x ∈ ((U.F I).w d).space)
    (hy : tap T.target.R _ j y ∈ ((U.F I).w d).space) :
    Reading U k d (tap T.target.R _ j x) (tap T.target.R _ j y) := by
  refine ⟨hx, hy, ?_⟩
  have ht := (draw d).add (draw_bill I K j)
  rw [eq] at ht
  filter_upwards [h,
    T.eventually ((((draw t).sub a.draw_cut).high P β).mp ha),
    T.eventually ((((draw t).sub b.draw_cut).high P β).mp hb),
    T.eventually ht.eventually, row_tap U j x, row_tap U j y,
    T.eventually (show ∀ᶠ n in uf.f, m ≤ n from uf_le (eventually_ge_atTop m))]
    with ω h ha hb eq ex ey mn i
  rw [ex i, ey i]
  exact (h i).send (back U _ j)
    (fun l _ => back_piece u mn i j _ _ (eq i).symm (ha i) l)
    (fun l _ => back_piece u mn i j _ _ (eq i).symm (hb i) l)

local notation "bar" => (P.hbar I β)

variable (U)

/-- High criterion for gauge-preserving reads between two Grid gauges.
We ask for witnesses strictly in the lifted gauges on the numerator,
not just modulo denominator. -/
def Sidelit (k : Color a b) (g h : Grid.Gauge U.system) : Prop :=
  ∀ (t : HD I K), (bar).High t → (bar).High (t - a.cut) → (bar).High (t - b.cut) →
    ∀ x ∈ g.lift.val (reps t), ∃ y ∈ h.lift.val (reps t), Played U k t x y

variable {U} [Grid.Theory] [RawPortal]

lemma Sidelit.reading (clear : U.Clear I) (air : U.Air I)
    {k : Color a b} {g h : Grid.Gauge U.system} (hg : g.RectRule) (hh : h.RectRule)
    (high : Sidelit U k g h) {d : HD I K} {x : (U.F I).A}
    (hx : x ∈ ((U.F I).w d).space) (hxf : x ∈ (U.fold I g).space) :
    ∃ y ∈ (U.fold I h).space, Reading U k d x y := by
  let N : Submodule T.target.R (U.F I).A := {
    carrier := {x | ∃ y ∈ (U.fold I h).space, Reading U k d x y}
    zero_mem' := ⟨_, zero_mem _, .zero⟩
    add_mem' := by
      rintro _ _ ⟨_, hy, p⟩ ⟨_, hz, q⟩
      exact ⟨_, add_mem hy hz, p.add q⟩
    smul_mem' := by
      rintro r _ ⟨_, hy, p⟩
      exact ⟨_, Submodule.smul_mem _ _ hy, p.smul r⟩
  }
  have seed := (clear.ok.fueled air clear.batch).toSeed
  refine clear.generate_fold air hg d N ?_ ⟨hx, hxf⟩
  intro e he ed
  refine U.generate_taps_warp seed he (U.sheet I g) ?_
  have late (c : Knot I K) :
      ∀ᶠ u in (hyperScore I K).late, (bar).High (e + u - c.cut) := by
    have ne : (bar).Null (e - c.cut) := he.sub ((bar).null_mark _ _)
    simpa only [sub_add_eq_add_sub] using U.late_high seed ne
  filter_upwards [late a, late b] with u ha hb
  rintro m j rfl ht z hz hzs
  obtain ⟨y, hy, p⟩ := high _ ht ha hb z
    (by rw [← clear.inf_sheet hg ht]; exact ⟨hz, hzs⟩)
  rw [← clear.inf_sheet hh ht] at hy
  have read := p.reading clear.ok j rfl ha hb
    (U.tap_mem seed rfl ht hz) (U.tap_mem seed rfl ht hy.1)
  exact ⟨_, (Envelope.tap_warp ..).mpr hy.2, read.larger ed⟩

theorem Bridge.ready (clear : U.Clear I) (air : U.Air I)
    (br : Bridge I U) : Ready I U where
  toBridge := br
  full {a b} _ k d x hx := by
    have high : Sidelit U k U.full U.full := by
      intro t ht ha hb
      rw [clear.val_full ht]
      exact fun _ hx => exists_played br.ok k ha hb hx
    obtain ⟨y, _, hy⟩ := high.reading clear air U.full_rectRule U.full_rectRule hx
      ((clear.crew_ok air).cover d hx)
    exact ⟨y, hy⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork
