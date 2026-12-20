module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.Joint
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.EchoNet
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.BoundOps

/-!
# Keeping old frames in the joint chart

Every column frame lifts to the joint shell by column links and
amplified filtrations. The lifting relation respects sums. By
`Corridor.Valid.echo`, interval scores are preserved.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor
open Sheet Energy Filter
open scoped Topology

variable {B : Blocks} {v : Dims B} {u : Ultrafilter ℕ} [UPTheory]
  {C D : Sheet} [C.Length] [C.Complete] {F : (UP u (fun _ => C)).Map D}
  {r : Corridor F v}

omit [UPTheory] in
theorem vrelax_transfer {ι : Type*} {L : ι → Type*} {X V : Type*}
    [TopologicalSpace V] [PartialOrder V]
    {l : Filter ι} {rep : (∀ i, L i) → X → Prop}
    {d e : ∀ i, Deg (L i) V} {d' e' : Deg X V}
    (h : Deg.VRelax l rep d d') (hd : ∀ i, (d i).Same (e i)) (he : d'.Same e') :
    Deg.VRelax l rep e e' where
  lower hr ev lim := by
    have hd' := ev.mono fun i hi => ((hd i).iff _).mpr hi
    obtain ⟨hx,hle⟩ := h.lower hr hd' (lim.congr' (hd'.mono fun i hi => ((hd i).eq hi).symm))
    exact ⟨(he.iff _).mp hx, hle.trans_eq (he.eq hx)⟩
  upper hx := by
    have hx' := (he.iff _).mpr hx
    obtain ⟨xs,hs⟩ := h.upper hx'
    refine ⟨xs, hs.rep, hx, hs.ev.mono fun i hi => ((hd i).iff _).mp hi, ?_⟩
    rw [← he.eq hx']
    exact hs.lim.congr' (hs.ev.mono fun i hi => (hd i).eq hi)

omit [UPTheory] in
theorem netCost {L : ℕ → Type*} [∀ i, OAI.NumberTheory.HeckeWeil.AR.RankLat (L i)]
    {d : ∀ i, Deg (L i) (Form v)} (h : Deg.ENet u d) :
    ∃ b : ℝ, ∀ᶠ i in u, ((d i).test 1).energy ≤ (b : EReal) :=
  let ⟨_, hc⟩ := h.test tendsto_const_nhds (.of_forall fun _ => zero_le_one)
  ⟨_, hc.mono fun _ hi => hi.eFin.coe_s.ge.trans (EReal.coe_le_coe hi.s_le)⟩

def Keep (r : Corridor F v) (a : r.W.Col) (z : r.Joint) : Prop :=
  ∃ b : ∀ i, (r.s i).W'.Col, r.l.Col z.m b a ∧ ∀ i, (z.A i).Amp (b i)

namespace Keep

variable {a a' : r.W.Col} {z z' : r.Joint} (h : r.Keep a z)
include h

theorem carrier : z.obj = a.total :=
  z.ends.tgt.symm.trans h.choose_spec.1.ends.tgt

theorem plus (h' : r.Keep a' z') : r.Keep (a.plus a') (z.plus z') :=
  let ⟨_, hm, ha⟩ := h
  let ⟨_, hm', ha'⟩ := h'
  ⟨_, hm.plus hm', fun i => (ha i).plus (ha' i)⟩

end Keep

omit [UPTheory] in
private theorem cost_eq {s : Stage C v} {A : s.Frame} {a : s.W'.Col}
    (h : A.Amp a) : A.cost = ((s.gr.lat a).test 1).energy := by
  change ((A.D.comap (Subtype.val : Set.Iic A.gr.full → _)).test 1).energy = _
  rw [h.gr]
  exact ((h.same.symm.comap _).map _).energy

variable [D.Length] [F.PP]

namespace Valid
variable (h : r.Valid)
include h

theorem ends : r.l.Endpoints (fun i => (r.s i).W') r.W := ⟨h.src, h.tgt⟩

def joint {a : r.W.Col} {b : ∀ i, (r.s i).W'.Col} {m}
    (hc : r.l.Col m b a) {A : ∀ i, (r.s i).Frame} (ha : ∀ i, Stage.Frame.Amp (A i) (b i)) :
    r.Joint where
  A := A
  m := m
  obj := a.total
  ends := by simp only [fun i => (ha i).gr]; exact hc.ends
  bdd := by
    simp only [fun i => cost_eq (ha i)]
    exact netCost (h.net _ _ hc.card).net

theorem keep (a : r.W.Col) : ∃ z, r.Keep a z := by
  obtain ⟨_, hc⟩ := h.ends.exists_col a
  exact ⟨h.joint hc (fun i => (h.stage i).cols_amp a.I),
    _, hc, fun i => (h.stage i).cols_amp a.I⟩

variable (ι : Type) [Finite ι]

def cols : r.Joint := h.joint (h.ends.col_cols ι) (fun i => (h.stage i).cols_amp ι)

theorem keep_cols : r.Keep (r.W.colsCol ι) (h.cols ι) :=
  ⟨_, h.ends.col_cols ι, fun i => (h.stage i).cols_amp ι⟩

end Valid

namespace Limit
variable [D.Complete] [F.LengthPreserving] (w : r.Limit)

theorem echo (X : Form v) (hX : 0 ≤ X) :
    EchoNet (r.d.test X) (w.c.test X) r.Keep where
  law := w.h.law X hX
  law' := w.law X hX
  carrier := Keep.carrier
  plus := Keep.plus
  total := w.h.keep
  echo {a z} hk := by
    obtain ⟨b,hc,ha⟩ := hk
    exact w.h.echo hc
      (vrelax_transfer (w.formLimit.relax (Joint.links z)) (fun i => (ha i).same.symm)
        (Deg.Same.refl _)) X hX

theorem echoFree [D.Ab] [Chart.FreeTheory] (X : Form v) (hX : 0 ≤ X) :
    EchoNet (r.d.free.test X) (w.c.free.test X)
      (EchoNet.FreeLift r.W.columnShell r.shell r.Keep) := by
  rw [Chart.test, Chart.test, Chart.map_free _ _ (map_sub _), Chart.map_free _ _ (map_sub _)]
  exact (w.echo X hX).free

end Limit
end OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor
