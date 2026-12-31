module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Settlement
public import OAI.NumberTheory.Langlands.LMS.AggregateAPI
public import OAI.NumberTheory.Langlands.LMS.VLimitAPI
public import OAI.NumberTheory.Langlands.LMS.ResizeAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Site

/-!
# Building the console

Strictify row limit and pull it back to V. Rebase, take V-limits at each
sample, then aggregate. Keep all strongly receivable families (`Rx`).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

open MeasureTheory ProbabilityTheory Filter Meters LMS
open scoped Topology SG

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]

open Raw
variable {P : Raw I C} {L : LabelCat C P.stack} [L.Law] {i : I}
variable {R : Printer P L}

namespace Receiver

variable (H : Receiver R i)

def Play (A) (u : H.Points A) := ∃ a, ∃ ha : R.Rep a A, ∃ x, H.Rx ha x u

theorem inputs : AggregateInputs (P.ν i) H.site H.Play where
  zero A := by
    obtain ⟨_, ha⟩ := R.surj A
    exact ⟨_, ha, _, H.ref ha⟩
  shift := by
    rintro A _ ⟨_, ha, _, hx⟩ t
    exact ⟨_, ha, _, hx.move t⟩
  act := by
    rintro _ B e _ ⟨_, ha, _, hx⟩
    obtain ⟨_, hb⟩ := R.surj B
    exact ⟨_, hb, hx.exists_act hb e⟩
  sum := by
    rintro _ _ h _ _ ⟨_, ha, _, hx⟩ ⟨_, _, _, hy⟩
    obtain ⟨_, hb, g⟩ := R.exists_same ha h
    obtain ⟨_, hy⟩ := hy.reseat hb
    exact ⟨_, _, _, hx.sum hy h g⟩
  mul := by
    rintro _ _ _ _ ⟨_, _, _, hx⟩ ⟨_, _, _, hy⟩
    exact ⟨_, _, _, hx.mul hy⟩
  integrable_dist_sq := by
    rintro _ _ _ ⟨_, ha, _, hx⟩ ⟨_, _, _, hy⟩
    obtain ⟨_, hy⟩ := hy.reseat ha
    exact (hx.reads_sq hy).integrable

variable {T : LMS L.cat} (d : T.Disintegration (P.ν i) H.site)

def link {a A} (ha : R.Rep a A) (x : P.Data i a) (z : T A) :=
  ∃ u, H.Rx ha x u ∧ d.Rel z u

def console (sound : P.Sound)
    (hd : ∀ {A u}, H.Play A u → d.Represents u) : Console R i where
  T := T
  site := H.site
  sitePure := H.site_pure sound
  d := d
  Link := H.link d
  ref ha := ⟨_, H.ref ha, d.rel_zero _⟩
  move h t := by
    obtain ⟨_, hx, hz⟩ := h
    exact ⟨_, hx.move t, hz.shift t⟩
  meet h h' := by
    obtain ⟨_, hx, hz⟩ := h
    obtain ⟨_, hy, hw⟩ := h'
    exact ⟨_, hx.meet hy, hz.inf hw⟩
  act hb _ _ h e _ he := by
    obtain ⟨_, hx, hz⟩ := h
    exact ⟨_, hx.act hb e he, hz.act e⟩
  sum h h' hab g := by
    obtain ⟨_, hx, hz⟩ := h
    obtain ⟨_, hy, hw⟩ := h'
    exact ⟨_, hx.sum hy hab g, hz.sum hw hab⟩
  mul h h' := by
    obtain ⟨_, hx, hz⟩ := h
    obtain ⟨_, hy, hw⟩ := h'
    exact ⟨_, hx.mul hy, hz.mul hw⟩
  mean h h' := by
    obtain ⟨_, hx, hz⟩ := h
    obtain ⟨_, hy, hw⟩ := h'
    rw [← hz.integral_dist_sq hw]
    exact (hx.reads_sq hy).integral
  sample_dist h h' := by
    obtain ⟨_, hx, hz⟩ := h
    obtain ⟨_, hy, hw⟩ := h'
    filter_upwards [hz, hw] with e he he'
    rw [he, he']
    exact hx.reads_dist hy e
  sample_rk h := by
    obtain ⟨_, hx, hz⟩ := h
    filter_upwards [hz] with e he
    rw [he]
    exact hx.reads_rk sound e
  tail h ε hε := by
    obtain ⟨_, hx, hz⟩ := h
    obtain ⟨t, ht⟩ := hx.tail ε hε
    use t
    filter_upwards [hz] with e he
    rw [he]
    exact ht e
  scalar ha x t ht h := by
    obtain ⟨_, hx⟩ := H.scalar ha x t ht h
    obtain ⟨_, hz⟩ := hd ⟨_, _, _, hx⟩
    exact ⟨_, _, hx, hz⟩
  eligible x h := by
    obtain ⟨_, hx⟩ := H.eligible x h
    obtain ⟨_, hz⟩ := hd ⟨_, _, _, hx⟩
    exact ⟨_, _, hx, hz⟩

end Receiver

variable (P L)

def printer : Printer P L where
  toLimit := stackLimit P.K L
  old := rep_old P.K L
  sensor := rep_sensor P.K L
  old_act := mark_old P.K L
  old_sum := mark_old_sum P.K L
  old_mul := mark_old_mul P.K L
  sensor_map := mark_sensor_map P.K L
  sensor_mul := mark_sensor_mul P.K L

variable [VLimitTheory.{0}] [ResizeTheory.{0}]

theorem receiver (i) : Nonempty (Receiver (printer P L) i) := by
  let B := ((stack_strict P.K L).reindex (v := P.V.ultra) P.tendsto_stage).limit
  choose S f using (fun j : P.Ix i => ResizeTheory.exists_resize j.ref 1 zero_lt_one)
  choose T lim using (fun e : P.Sample i =>
    VLimitTheory.exists_vlimit B (fun r => S (seed e r)))
  exact ⟨{
    rows := B
    row_rep := fun {a A} ha => P.tendsto_stage.eventually
      (show ∀ᶠ n in P.U.f, (stackMesh P.K L).Site A n (a n) from ha)
    mark := fun _ _ => id
    S := S
    f := fun j => (f j).some
    site := T
    lim := fun e => (lim e).some
  }⟩

public theorem loaded_console [HaveAggregation.{0,0}] (sound : P.Sound) :
    ∃ R : Printer P L, R.toLimit = stackLimit P.K L ∧
      ∀ i, ∃ D : Console R i, Nonempty D.Playback := by
  refine ⟨printer P L,rfl,?_⟩
  intro i
  obtain ⟨H⟩ := receiver P L i
  obtain ⟨T, d, hd⟩ := exists_aggregate H.inputs
  refine ⟨H.console d sound hd, ⟨?_⟩⟩
  exact {
    rows := H.rows
    row_rep := H.row_rep
    mark := H.mark
    S := H.S
    f := H.f
    lim := H.lim
    plays := fun hx => hd ⟨_, _, _, hx⟩
    link_iff := Iff.rfl
  }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Node
