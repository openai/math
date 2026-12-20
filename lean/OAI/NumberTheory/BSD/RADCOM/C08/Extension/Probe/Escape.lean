module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Probe.Arrows
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.MapTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Plus
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Total
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation

/-!
# Generic shadow and witnesses of probe matrices

We track the vertical probe cut through changes of vertical family,
in particular through seating (tensoring on the left by a slot
generically). And we obtain horizontal and vertical witness
properties of the probe cuts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Renew.Probe.Plan
open Sheet Coh Diag

variable {T : Tower} {x y : ℕ} {D : Coh}
variable (p : Plan T x y)

section
variable [D.Strict]

private theorem map_rack : (p.rack D.C).map D.η = p.rack D.G := by
  rw [rack, D.η.map_stack, rack]
  simp only [D.η.ob_one]

theorem eta_vf (K : Pen T D.C) (i) :
    D.η.arr (p.vf K i) = p.vf K.gen i := by
  rw [vf, D.η.arr_liftT _ (p.ver_on K i), D.η.map_tensorLeft, p.map_rack]
  rfl

theorem eta_hg (H : Pen T D.C) (j) :
    D.η.arr (p.hg H j) = p.hg H.gen j := by
  rw [hg, D.η.arr_descT _ (p.hor_on H j), D.η.map_tensorRight, p.map_rack]
  rfl

theorem eta_f (K : Pen T D.C) :
    D.η.arr (p.f K) = p.f K.gen := by
  rw [f, D.η.arr_copairT ((p.vf_on ..).par (p.vf_on ..)).2, p.eta_vf, p.eta_vf, f]

theorem eta_g (H : Pen T D.C) :
    D.η.arr (p.g H) = p.g H.gen := by
  rw [g, D.η.arr_pairT ((p.hg_on ..).par (p.hg_on ..)).1, p.eta_hg, p.eta_hg, g]

/-- Transport of vertical cut under seating. -/
theorem vCut_cylinder (K F : Pen T D.C) (S : D.G.Ob)
    (a : F.gen.obj p.a = S * K.gen.obj p.a)
    (u : F.gen.obj p.u = S * K.gen.obj p.u)
    (map : ∀ s ∈ T.H (p.u-p.a),
      F.gen.map p.a p.u s = S.id * K.gen.map p.a p.u s) :
    p.vCut F = S.full * p.vCut K := by
  have eq i : p.vf F.gen i = S.id * p.vf K.gen i := by
    have e : (fun k => F.gen.map p.a p.u (p.ver i k)) =
        (fun k => S.id * K.gen.map p.a p.u (p.ver i k)) :=
      funext fun k => map _ (p.ver_mem i k)
    unfold vf
    rw [a, u, e, Stack.tensorLeft_mul]
    exact Stack.tensorLeft_lift _ (p.ver_on K.gen i) ⟨rfl,rfl⟩
  rw [vCut, vCut, p.eta_f, p.eta_f,
    ← Ob.im_id S, ← Arr.im_mul, f, f,
    Ob.im_mul_copair ((p.vf_on ..).par (p.vf_on ..)).2,
    Arr.im_copair ((p.vf_on ..).par (p.vf_on ..)).2, eq, eq]

theorem vCut_congr (K F : Pen T D.C)
    (a : F.gen.obj p.a = K.gen.obj p.a)
    (u : F.gen.obj p.u = K.gen.obj p.u)
    (map : ∀ s ∈ T.H (p.u-p.a),
      F.gen.map p.a p.u s = K.gen.map p.a p.u s) :
    p.vCut F = p.vCut K := by
  have eq i : p.vf F.gen i = p.vf K.gen i := by
    have e : (fun k => F.gen.map p.a p.u (p.ver i k)) =
        (fun k => K.gen.map p.a p.u (p.ver i k)) :=
      funext fun k => map _ (p.ver_mem i k)
    rw [vf, a, u, e, vf]
  rw [vCut, vCut, p.eta_f, p.eta_f, f, f, eq, eq]

end

/-! Witnesses. -/

universe w
variable [UPTheory] {ι : Type w} [Small.{1} ι] {U : Ultrafilter ι}
variable {W V : Coh} [W.Here] [V.Here] [D.Here]
variable {F : W.Strong V} {L : Joint U V D}
variable [Pack.Theory.{w}] [FreeUl U]

/-- Pack illustrating N. -/
def copies (F : W.Strong V) (L : Joint U V D) : Pack F L :=
  Pack.total (p.rack D.G) (fun _ => 1)

private theorem unitBase (i) :
    (1 : Pack F L).base = (p.rack D.G).part i :=
  Pack.base_one

private theorem stable :
    Pack.Stable (p.rack D.G) (fun _ => 1) (p.copies F L) :=
  Pack.stable_total _ p.unitBase

theorem tgt_copies : (p.copies F L).tgt = p.N D.C := by
  rw [p.stable.tgt]
  apply D.total_stack
  intro i
  exact ⟨D.bundle_one, D.η.ob_one⟩

theorem nl_copies : (p.copies F L).NL :=
  Pack.nl_total _ p.unitBase (fun _ => Pack.NL.one)

/-- Stability on rack tensored on the left. -/
private theorem stableL (P : Pack F L) :
    Pack.Stable ((p.rack D.G).tensorLeft P.base)
      (fun _ => P) (P * p.copies F L) := by
  have t := p.stable (F := F) (L := L)
  constructor
  · rw [Pack.base_mul, t.total, Stack.tensorLeft_total]
  · intro i
    rw [Stack.tensorLeft_part, rack_part, mul_one]
  · intro i
    simpa only [mul_one, Stack.tensorLeft_inc] using (Pack.Graph.id P).mul (t.inc i)
  · intro i
    simpa only [mul_one, Stack.tensorLeft_pr] using (Pack.Graph.id P).mul (t.pr i)

private theorem stableR (P : Pack F L) :
    Pack.Stable ((p.rack D.G).tensorRight P.base)
      (fun _ => P) (p.copies F L * P) := by
  have t := p.stable (F := F) (L := L)
  constructor
  · rw [Pack.base_mul, t.total, Stack.tensorRight_total]
  · intro i
    rw [Stack.tensorRight_part, rack_part, one_mul]
  · intro i
    simpa only [one_mul, Stack.tensorRight_inc] using (t.inc i).mul (Pack.Graph.id P)
  · intro i
    simpa only [one_mul, Stack.tensorRight_pr] using (t.pr i).mul (Pack.Graph.id P)

/-- Witness for the vertical probe cut. -/
theorem wit_vCut (K : Pen T D.C) (A B : Pack F L)
    (na : A.NL) (nb : B.NL)
    (a : K.gen.obj p.a = A.base) (u : K.gen.obj p.u = B.base)
    (graph : ∀ s ∈ T.H (p.u-p.a), A.Graph B (K.gen.map p.a p.u s)) :
    (B * p.copies F L).Wit (p.vCut K) := by
  have eq (i) : A.Graph (B * p.copies F L) (p.vf K.gen i) := by
    rw [vf, a, u]
    exact (p.stableL B).lift (fun k => graph _ (p.ver_mem i k))
  rw [vCut, p.eta_f]
  exact ((na.plus na).tight (nb.mul p.nl_copies)
    ((eq false).copair (eq true))).im

/-- Witnessed kernels for epi maps, directly via exchange. -/
private theorem ker (A B : Pack F L) {f : D.C.Arr}
    (on : f :ₒ A.tgt ⟶ B.tgt) (ep : f.Epi)
    (graph : A.Graph B (D.η.arr f)) :
    A.Wit (D.η.arr f).ker := by
  have e := graph.exchange A.wit_full B.wit_bot
  have src := graph.on.src
  have tgt := graph.on.tgt
  have full : (D.η.arr f).map A.base.full = B.base.full := by
    rw [← src, ← tgt, Arr.map_full rfl, (D.η.epi_arrT ep).im]
  have le : (D.η.arr f).ker ≤ A.base.full := by rw [← src]; exact Arr.ker_le_full _
  rw [full, sup_bot_eq, Arr.comap_bot, inf_eq_right.mpr le] at e
  apply (e ?_).1
  rw [(B.bundle.saturated_ker on).deg_eq (D.η.cut_kerT _),
    D.deg_full, D.deg_full, B.bundle.deg_bot, D.d_epi_eq on ep, add_zero, add_comm]

/-- Witness for the horizontal probe cut. -/
theorem wit_hCut (H : Pen T D.C) (A B : Pack F L)
    (b : H.obj p.b = A.tgt) (v : H.obj p.v = B.tgt)
    (graph : ∀ s ∈ T.H (p.v-p.b), A.Graph B (H.gen.map p.b p.v s))
    (epi : (p.g H).Epi) :
    (p.copies F L * A).Wit (p.hCut H) := by
  have eq (j) : (p.copies F L * A).Graph B (p.hg H.gen j) := by
    have b' : H.gen.obj p.b = A.base := congrArg D.η.ob b
    have v' : H.gen.obj p.v = B.base := congrArg D.η.ob v
    rw [hg, b', v']
    exact (p.stableR A).desc (fun k => graph _ (p.hor_mem j k))
  refine ker _ (B + B) ?_ epi ?_
  · rw [Pack.tgt_mul, Pack.tgt_plus, ← b, ← v, p.tgt_copies]
    exact p.g_on H
  · rw [p.eta_g]
    exact (eq false).pair (eq true)

end OAI.NumberTheory.BSD.RADCOM.Renew.Probe.Plan
