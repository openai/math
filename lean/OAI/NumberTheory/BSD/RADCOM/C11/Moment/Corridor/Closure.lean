module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.ChartAPI
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.MatrixLimitService
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Services
import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.BatchLace

/-!
# Finish the corridor

The batch lace glues the modified limits to the retained decoration.
This supplies the analytic assay.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor
open Sheet Energy Filter
open scoped Topology

variable {B : Blocks} {v : Dims B} {u : Ultrafilter ℕ} [UPTheory]
  {C D : Sheet} [C.Length] [C.Complete] {F : (UP u (fun _ => C)).Map D}
  {r : Corridor F v} [D.Length] [D.Complete] [F.PP]
  {α : Type} [MeasurableSpace α] {T : Trial v α}

namespace Run
variable [D.Ab] [F.LengthPreserving] [Chart.FreeTheory] (z : Run r T)

theorem decoration :
    ∃ Y s q, (z.p.lim.reframe Y (fun j => (z.P j).frame)
      (fun j => (z.N j).frame) s q).Decoration z.w.c.free T := by
  refine z.hp.lim.exists_reframe z.w.echoFree (fun j => ?_) (fun j => ?_)
  · rw [z.hp.limP]
    exact (z.w.echo 0 le_rfl).embed (z.w.h.keep_cols _)
  · rw [z.hp.limN]
    exact (z.w.echo 0 le_rfl).embed (z.w.h.keep_cols _)

theorem Batch.patch {z : Run r T} {k X} (h : z.Batch k X) :
    ∃ Y s q, (z.p.lim.reframe Y (fun j => (z.P j).frame)
      (fun j => (z.N j).frame) s q).Patched z.w.c.free T X.frame (z.RP X) (z.RN X) := by
  obtain ⟨Y,s,q,hd⟩ := z.decoration
  refine ⟨Y,s,q,z.ht,hd, fun Z hZ => ?_, z.w.total_d X⟩
  exact {
    law := z.w.freeLaw Z hZ
    exact := hd.exact Z hZ
    ok := z.w.ok X
    rank := hd.rank.trans h.rk.symm
    pos := h.pos
    neg := h.neg
    link := h.link
    regP := fun j => (h.litP j Z hZ).1
    regN := fun j => (h.litN j Z hZ).1
    degP := fun j => (h.litP j Z hZ).2
    degN := fun j => (h.litN j Z hZ).2 }

variable [FreeUl u]

theorem Batch.fixed {z : Run r T} {k X} (h : z.Batch k X) (n) (hk : k = fun _ => n) :
    T.Fixed (Trial.K n) (z.w.c.free.lat X.frame) := by
  subst k
  obtain ⟨_,_,_,hp⟩ := h.patch
  exact hp.fixed (K_pos n) (h.collar tendsto_const_nhds)

variable [Label.Scored.ChartAPI] [Nonempty α]

theorem Batch.large {z : Run r T} {k X} (h : z.Batch k X) (hk : Tendsto k u atTop) :
    T.Large X.obj (z.w.d X) := by
  obtain ⟨_,_,_,hp⟩ := h.patch
  exact hp.large (h.collar (invKlim.comp hk))

variable [F.Total]

theorem lifts (A : ∀ i, ℕ → (r.s i).Frame) (ha : ∀ i k, z.Mod i k (A i k))
    (e : ℕ → Euler v) (E : Euler v) :
    T.Lifts u (fun i k => (A i k).lat) e E := by
  intro k hn
  obtain ⟨X, h, hA⟩ := z.batch (fun i => ha i (k i)) hn.net
  refine ⟨D, inferInstance, inferInstance, inferInstance, X.obj, z.w.d X, ?_⟩
  let desired (a : ∀ i, (r.s i).Frame) :=
    ∃ c : RankCone u (fun i => Set.Iic (a i).gr.full) (Set.Iic X.obj.full),
      Deg.EILimit c (fun i => (a i).lat) (z.w.c.free.lat X.frame) e E
  have hd : desired (fun i => A i (k i)) := by
    change Deg.EINet u (fun i => ((fun j => A j (k j)) i).lat) e E at hn
    rw [hA] at hn ⊢
    exact ⟨_, z.w.ei_d X hn⟩
  obtain ⟨c,hc⟩ := hd
  exact ⟨c, fun _ => (z.w.freeLaw 0 le_rfl).le,
    fun Y hY => (z.w.freeLaw Y hY).law (z.w.ok X),
    hc, h.rk, z.w.total_d X, h.fixed, h.large⟩

variable [GradedEI.{1}]

theorem assay (A : ∀ i, ℕ → (r.s i).Frame) (ha : ∀ i k, z.Mod i k (A i k)) :
    T.Assay u (fun i k => (A i k).lat) (fun i => T.rank • (r.s i).e) (T.rank • r.e) z.raw where
  raw_rank := z.raw_rk
  raw_total := z.raw_total
  raw_fin := z.raw_fin
  raw_net := z.tight.1
  raw_tight := z.tight.2
  stage i k := (ha i k).ei
  rank i k := (ha i k).rk
  total i k := (A i k).total
  tail i k := (ha i k).tail
  e_lim := z.w.h.e_lim.const_smul _
  lifts := z.lifts A ha _ _

include z in
theorem outcome [C.Ab] [AssayService] : T.Outcome (T.rank • r.e) := by
  choose A ha using z.mod_exists
  exact AssayService.prove z.ht (z.assay A ha)

end Run
end OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor

namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Energy

public theorem corridorProvider
    [AssayService] [Chart.FreeTheory] [Label.Scored.ChartAPI]
    [GradedEI.{1}] [Deg.MatrixLimitService.{0}] :
    CorridorTheorem where
  outcome ht _ hr _ hp := by
    obtain ⟨w⟩ := hr.limit
    exact Corridor.Run.outcome ⟨w, _, ht, hp⟩

end OAI.NumberTheory.BSD.RADCOM.C11.Moment
