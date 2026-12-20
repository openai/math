module

public import OAI.NumberTheory.BSD.C10.Outer.Provenance
public import OAI.NumberTheory.BSD.C10.Stage.RankTr
import OAI.NumberTheory.BSD.Cat.Ultra.LimitMore
import OAI.NumberTheory.BSD.C08.Slot.CoreProof

/-!
# Computing outer ranks

We construct snapshots and show the rank limit of a rendering,
first over `Ind` (sum of normalized sample ranks with product weights),
then over the quadrature level for a fixed augmented stage,
then in the full outer index for a template at any selection.
-/

set_option autoImplicit false

public section

open OAI.NumberTheory.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.ShaFiniteness Stage Transport
open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

namespace OAI.NumberTheory.BSD.C10

variable {e : Engine} {Ω : Sample}

namespace Snapshot

theorem tendsto_vol {s : XStage .unit Ω} {A : e.P.External} {q : Ω.Quad}
    (v : Snapshot e s A q) (Y : Ind → e.C.Obj) (d : ∀ k, v.Split k (Y k)) :
    Tendsto (fun k => (Y k).vol) indFilter (𝓝 1) := by
  rw [← q.sum_wt]
  have h (i : q.idx) : Tendsto (fun k => ((v.part i).fin k).vol)
      indFilter (𝓝 (q.wt i)) := by
    rw [← v.vol_part i]
    exact e.ultra.tendsto_vol_one (v.part i).link
  exact (tendsto_finsetSum _ (fun i _ => h i)).congr fun k => (d k).vol_eq.symm

end Snapshot

variable [DSL] [e.Good] [e.N.CenterBasic]

namespace Snapshot

theorem nonempty (s : XStage .unit Ω) (A : e.P.External) (q : Ω.Quad)
    (hA : A.lim.vol = 1) :
    Nonempty (Snapshot e s A q) := by
  let m (i : q.idx) := Classical.choice ((s.ok (q.point i)).model)
  refine ⟨⟨m, fun i => e.weight (q.wt i / (e.sec (m i).q.cfg).lim.vol), ?_, hA⟩⟩
  intro i
  have h := e.sec_pos (m i).q
  rw [e.weight_lim_vol_of_nonneg (div_nonneg (q.pos i).le h.le), mul_div_cancel₀ _ h.ne']

end Snapshot

variable [e.N.SpreadBase]

namespace Snapshot

variable {s : XStage .unit Ω} {A : e.P.External} {q : Ω.Quad}
  (v : Snapshot e s A q)
  (I : Idx) (a : I → q.idx) (E : e.P.External)
  (t : Formula e (s.pow I).cfg (ampPow A I ⊗ₓ E))

theorem len_fragment :
    len (v.fragment I a E t).lim =
      (q.pow I).wt a * (s.pow I).p.rank ((s.pow I).X ((q.pow I).point a)) t := by
  rw [fragment, (v.backed_scope I a E).len_lim_cut,
    (v.merge I a).len_eval, mul_right_comm, ← v.vol_wtPow I a]

theorem tendsto_len_render (Y : Ind → e.C.Obj) (d : ∀ k, v.Split k (Y k)) :
    Tendsto (fun k => len (v.render I E k (d k) t)) indFilter
      (𝓝 ((q.pow I).mean fun x => (s.pow I).p.rank ((s.pow I).X x) t)) := by
  simp only [render, Direct.len_cut]
  rw [Sample.Quad.mean_apply]
  refine tendsto_finsetSum _ fun a _ => ?_
  rw [← v.len_fragment]
  exact e.ultra.tendsto_len_one (v.fragment I a E t).link

end Snapshot

variable {I : Idx} {E : e.P.External}

namespace XSystem

variable (X : XSystem e Ω) {s : X.Sel}

theorem rho_startTpl {r : XStage .unit Ω} (j : r.Emb (X.stage s))
    {Z} (hZ : (X.space s I).Legal Z)
    (t : Formula e (r.pow I).cfg E) :
    (X.space s I).rho Z (X.startTpl j t) = (r.pow I).rho Z t := by
  rw [startTpl, XStage.rho_grow (r := 1), mul_one, (j.pow I).rho_tr hZ]
  rw [mul_one]
  exact X.total_vol ..

namespace Rig

variable {X} (R : X.Rig) {r : X.Sel} (h : s ≤ r)

theorem rank_advance {Z} (hZ : ((R.aug r).pow I).Legal Z) (x) (t : X.Tpl s I E) :
    ((R.aug r).pow I).p.rank (((R.aug r).pow I).varX Z x) (R.advance h t) =
      (X.space s I).p.rank ((X.space s I).varX Z x) t := by
  rw [advance, ((R.emb r).pow I).rank_tr hZ,
    X.rank_lift h (((R.emb r).pow I).legal hZ)]

theorem rank_advance_zero (x) (t : X.Tpl s I E) :
    ((R.aug r).pow I).p.rank (((R.aug r).pow I).X x) (R.advance h t) =
      (X.space s I).p.rank ((X.space s I).X x) t := by
  simpa using R.rank_advance h ((R.aug r).pow I).legal_zero x t

end Rig
end XSystem

namespace Provenance

variable {X : XSystem e Ω}
  {M : Stage} [M.Tensor] {P : Carrier e.L M}
  {U : Transport (fun _ : X.Index => e.C) M}
  {S : Spool X.forget e.P P U} {R : X.Rig}
  (v : Provenance R S)

theorem tendsto_len_repr (s : X.Sel) (t : X.Tpl s I E) :
    Tendsto (fun i => len (v.repr s t i)) X.ultra
      (𝓝 ((X.space s I).rho 0 t)) := by
  rw [XStage.rho_zero]
  refine ExtInd.tendsto_ultra
    (fun _ n => ((Ω.quad n).pow I).mean fun x => (X.space s I).p.rank ((X.space s I).X x) t)
    (fun _ => _) ?_ (.of_forall fun _ => ?_) tendsto_const_nhds
  · filter_upwards [(eventually_ge_atTop s).filter_mono (ExtInd.sel_le X.Sel)] with r h
    refine .of_forall fun n => ?_
    simp only [v.repr_apply h, ← R.rank_advance_zero h _ t]
    exact (v.snap r n).tendsto_len_render I E _ _ (v.direct r n)
  · exact (Ω.quad_limit_pow I ((X.space s I).rank_continuous_zero t)).mono_left free_le

end Provenance
end OAI.NumberTheory.BSD.C10
