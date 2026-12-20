module

public import OAI.NumberTheory.BSD.C10.Outer.Ranks
import OAI.NumberTheory.BSD.C10.Outer.Render
import OAI.NumberTheory.BSD.C10.Outer.SpoolSlot
import OAI.NumberTheory.BSD.Cat.Ultra.LimitMore
import OAI.NumberTheory.BSD.Cat.Ultra.CutTens

/-!
# Constructing the outer realization

Given snapshots at the augmented stages, the ultrapower of their
pieces is admissible on account of volume convergence.
The carrier with this piece has an outer realization obtained by
rendering representatives. This proves `Outer.Existence`.
-/

set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR Topology
open Filter hiding map_top map_bot map_sup map_inf
open OAI.NumberTheory.ShaFiniteness Stage Transport
open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

namespace OAI.NumberTheory.BSD.C10

variable {e : Engine} {Ω : Sample} {X : XSystem e Ω}
  {I J : Idx} {E F : e.P.External}

namespace XSystem.Rig

variable (R : X.Rig) {s r : X.Sel} (h : s ≤ r)

private theorem advance_const (u : E.Cut) :
    R.advance h (.const e (X.space s I).cfg (⊤ ⊗ₛₓ u)) =
      Formula.const e ((R.aug r).pow I).cfg (⊤ ⊗ₛₓ u) := by
  refine Formula.ext fun g => ?_
  rw [advance, Formula.eval_tr, X.lift_apply, Formula.tr_const, Formula.eval_grow,
    Formula.eval_const, Formula.eval_const, liftSlot, External.Slot.tens_cut,
    External.Slot.tens_cut, External.Slot.id_cut, External.Slot.id_cut, External.Slot.cut_top]

private theorem advance_map (f : E ⟶ₓ F) (t : X.Tpl s I E) :
    R.advance h (t.map ((X.ampPow s I).id ⊗ₕₓ f)) =
      (R.advance h t).map ((X.ampPow r I).id ⊗ₕₓ f) := by
  refine Formula.ext fun g => External.Cut.ext fun k => ?_
  simp only [advance, Formula.eval_tr, X.lift_apply, Formula.tr_map,
    Formula.eval_map, External.Hom.map_fin, Formula.fin_eval_grow,
    liftSlot, extproj]
  exact (Slot.vertical_tens_tens (.id _) _ (f.fin k)).map _

private theorem advance_comap (f : F ⟶ₓ E) (t : X.Tpl s I E) :
    R.advance h (t.comap ((X.ampPow s I).id ⊗ₕₓ f)) =
      (R.advance h t).comap ((X.ampPow r I).id ⊗ₕₓ f) := by
  refine Formula.ext fun g => External.Cut.ext fun k => ?_
  simp only [advance, Formula.eval_tr, X.lift_apply, Formula.tr_comap,
    Formula.eval_comap, External.Hom.comap_fin, Formula.fin_eval_grow,
    liftSlot, extproj]
  exact (Slot.vertical_tens_tens (.id _) _ (f.fin k)).comap _

private theorem advance_push (d : I ↪ J) (p : E.Slot F) (t : X.Tpl s I E) :
    R.advance h (X.push s d p t) =
      ((R.advance h t).tr ((R.aug r).cfg.inj I J d)).grow (X.pushSlot r d p) := by
  rw [advance, advance, lift_push, push_apply, Formula.tr_grow]
  rfl

end XSystem.Rig

namespace Provenance

variable {M : Stage} [M.Tensor] {P : Carrier e.L M}
  {U : Transport (fun _ : X.Index => e.C) M} [U.Exact] [U.Monoidal]
  {S : Spool X.forget e.P P U} {R : X.Rig}
  (v : Provenance R S)

private noncomputable def outer : Outer X P where
  embed s {I} {E} t := (S.linkRaw I E).cut (v.repr s t)

private theorem renders : v.Renders v.outer :=
  fun _ {_ _} _ => Link.rel_cut ..

private theorem on_tail (s : X.Sel) {p : X.Index → Prop}
    (h : ∀ r, s ≤ r → ∀ n k, p (r, n, k)) :
    ∀ᶠ i in X.ultra, p i :=
  ((ExtInd.tendsto_sel_atTop X.Sel).eventually (eventually_ge_atTop s)).mono
    (fun i hi => h i.1 hi i.2.1 i.2.2)

variable [DSL] [e.Good] [e.N.CenterBasic] [e.N.SpreadBase]
  (hu : U.Ultra X.ultra)
include hu

private theorem len_outer (s : X.Sel) (t : X.Tpl s I E) :
    len (v.outer.embed s t) = (X.space s I).rho 0 t :=
  tendsto_nhds_unique (hu.tendsto_len_one (v.renders s t)) (v.tendsto_len_repr s t)

open XSystem Rig in
private theorem good [M.Full] [M.TensorVol] [M.TensorFlat]
    {sq : Square X.forget (fun _ => .id e.C) P.F e.P U}
    (hc : S.Compatible sq) (hm : sq.IsMonoidal) :
    v.outer.Good where
  len_embed s {I E} t := v.len_outer hu s t
  len_start {s r} j {I E} t :=
    (v.len_outer hu s _).trans (X.rho_startTpl j (X.space s I).legal_zero t)
  embed_top s I E := by
    refine hu.eq (v.renders s _) (Link.rel_top _) (on_tail s fun r h n k => ?_)
    rw [v.repr_apply h, advance, map_top, Formula.tr_top]
    exact Snapshot.render_top ..
  embed_bot s I E := by
    refine hu.eq (v.renders s _) (Link.rel_bot _) (on_tail s fun r h n k => ?_)
    rw [v.repr_apply h, advance, map_bot, Formula.tr_bot]
    exact Snapshot.render_bot ..
  embed_inf s {I E} t u := by
    refine hu.eq (v.renders s _) ((v.renders s t).inf (v.renders s u))
      (on_tail s fun r h n k => ?_)
    simp only [v.repr_apply h, advance, map_inf, Formula.tr_inf]
    exact Snapshot.render_inf ..
  embed_sup s {I E} t u := by
    refine hu.eq (v.renders s _) ((v.renders s t).sup (v.renders s u))
      (on_tail s fun r h n k => ?_)
    simp only [v.repr_apply h, advance, map_sup, Formula.tr_sup]
    exact Snapshot.render_sup ..
  embed_lift {s r} h {I E} t := by
    refine hu.eq (v.renders r _) (v.renders s t) (on_tail r fun a g n k => ?_)
    rw [v.repr_apply g, v.repr_apply (h.trans g), advance, advance, lift_lift]
  embed_const s I {E} u := by
    refine hu.eq (v.renders s _)
      ((Link.rel_top (Link.tensor fun _ : I => S.link)).tens (hc.rel_external_cut u))
      (on_tail s fun r h n k => ?_)
    rw [v.repr_apply h, advance_const]
    exact Snapshot.render_const ..
  embed_map s {I E F} f t := by
    refine hu.eq (v.renders s _) ((hc.rel_rawMap _ f).map (v.renders s t))
      (on_tail s fun r h n k => ?_)
    rw [v.repr_apply h, v.repr_apply h, advance_map]
    exact Snapshot.render_map ..
  embed_comap s {I E F} f t := by
    refine hu.eq (v.renders s _) ((hc.rel_rawMap _ f).comap (v.renders s t))
      (on_tail s fun r h n k => ?_)
    rw [v.repr_apply h, v.repr_apply h, advance_comap]
    exact Snapshot.render_comap ..
  embed_push s {I J} d {E F} p t := by
    refine hu.eq (v.renders s _) ((hc.rel_rawSlot hm _ _ d p).cut (v.renders s t))
      (on_tail s fun r h n k => ?_)
    rw [v.repr_apply h, v.repr_apply h, advance_push]
    exact Snapshot.render_inject ..

end Provenance

public theorem Outer.existence [DSL] : Outer.Existence := by
  constructor
  intro e _ _ _ Ω X R M _ _ _ _ _ U _ _ hu F _ _ _ sq hm
  let v s n := Classical.choice (Snapshot.nonempty (R.aug s) (X.amp s)
    (Ω.quad n) (X.amp_vol s))
  let Y (i : X.Index) := (v i.1 i.2.1).piece i.2.2
  have h : Tendsto (fun i => (Y i).vol) X.ultra (𝓝 1) :=
    ExtInd.tendsto_ultra (fun _ _ => 1) (fun _ => 1)
      (.of_forall fun s => .of_forall fun n => (v s n).tendsto_vol _ (v s n).direct)
      (.of_forall fun _ => tendsto_const_nhds)
      tendsto_const_nhds
  have ha : U.adm Y := by
    refine hu.adm ⟨2, ?_⟩
    simpa only [Pi.one_apply, one_mul] using h.eventually_le_const one_lt_two
  let P := Carrier.of F (U.obj ha)
  let S := Spool.ofSquare (P := P) sq Y (U.root ha)
  have hc : S.Compatible sq := Spool.compatible_ofSquare (P := P) sq Y (U.root ha)
  let w : Provenance R S := ⟨v, fun s n => (v s n).direct⟩
  exact ⟨U.obj ha, S, w.outer, ⟨‹F.Exact›, ‹F.Vol›,
    tendsto_nhds_unique (hu.tendsto_vol_one (U.root ha)) h⟩,
    hc, w.good hu hc hm, w, w.renders⟩

end OAI.NumberTheory.BSD.C10
