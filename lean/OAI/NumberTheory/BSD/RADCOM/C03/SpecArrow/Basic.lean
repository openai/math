module
public import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.RedPlus
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Arrow specialization calculus

Arrows with specializations are closed under additive category
operations, specializing accordingly. Such arrows preserve cut
inclusions upon specializing.

Use with extended places.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet Arr Ob Cut

attribute [wt_fwd] Specializes.nonneg Specializes.left Specializes.right
  Specializes.on Specializes.on'
attribute [local wt] red_plus

variable {W : Coh} {v : W.Place} {h : ℝ} {A B C D : W.C.Ob} {X Y : W.G.Cut}
  {f g : W.G.Arr} {f' g' : W.C.Arr}

theorem Specializes.unique (s : v.Specializes h A B f f')
    (t : v.Specializes h A B f g') : f' = g' :=
  (graph_inj (s.on'.par t.on')).mp (s.graph.symm.trans t.graph)

theorem Specializes.shadow (s : v.Specializes h A B f f') :
    v.shadow h A B f = f' :=
  s.specializable.specializes.unique s

@[simp, wt] theorem src_shadow (v : W.Place) (h A B f) :
    (v.shadow h A B f).src = v.red h A :=
  (v.shadow_on ..).src

@[simp, wt] theorem tgt_shadow (v : W.Place) (h A B f) :
    (v.shadow h A B f).tgt = v.red h B :=
  (v.shadow_on ..).tgt

namespace Specializable

variable (s : v.Specializable h A B f)
include s
@[wt_fwd] theorem nonneg : 0 ≤ h := s.specializes.nonneg
@[wt_fwd] theorem left : W.Bundle A := s.specializes.left
@[wt_fwd] theorem right : W.Bundle B := s.specializes.right
@[wt_fwd] theorem on : f :ₒ W.η.ob A ⟶ W.η.ob B := s.specializes.on

end Specializable

variable [W.Strict]

theorem specializes_arr (v : W.Place) (p : 0 ≤ h) (a : W.Bundle A) (b : W.Bundle B)
    {q : W.C.Arr} (hq : q :ₒ A ⟶ B) :
    v.Specializes h A B (W.η.arr q) (v.redArr h q) := by
  refine ⟨p, a, b, by wt, by wt, ?_⟩
  have hp : A.id.pair q :ₒ A ⟶ A ⊞ B := by wt
  have m : (v.redArr h (A.id.pair q)).Mono := by
    rwₒ [redArr_pair, redArr_id]
    exact (mono_id _).pair_left _
  have e := (a.dom_full v).spec_map_of_mono p (by wt) hp m
  rwₒ [v.spec_full p a, map_full, map_full, W.η.arr_pairT, W.η.arr_idT, redArr_pair, redArr_id] at e
  rw [graph, graph, (show (W.η.arr q).src = W.η.ob A by wt),
    (show (v.redArr h q).src = v.red h A by wt)]
  exact e

theorem specializes_id (v : W.Place) (p : 0 ≤ h) (a : W.Bundle A) :
    v.Specializes h A A (W.η.ob A).id (v.red h A).id := by
  simpa only [W.η.arr_idT, redArr_id] using v.specializes_arr p a a (q := A.id) (by wt)

theorem specializes_zero (v : W.Place) (p : 0 ≤ h) (a : W.Bundle A) (b : W.Bundle B) :
    v.Specializes h A B ((W.η.ob A).zero (W.η.ob B)) ((v.red h A).zero (v.red h B)) := by
  simpa only [W.η.arr_zeroT, redArr_zero_arr] using v.specializes_arr p a b (q := A.zero B) (by wt)

theorem eq_of_charge_red (v : W.Place) (p : 0 ≤ h)
    {U V : W.C.Cut} (hv : V ≤ (v.red h A).full)
    (le : U ≤ V) (h : W.charge V ≤ W.charge U) : U = V :=
  by_contra fun n => ((v.tor_red p A).strict.mono_lt hv (le.lt_of_ne n)).not_ge h

/-! ### Comparing with a specialized graph -/

namespace Extended

theorem dom_graph (e : v.Extended) (a : W.Bundle A) (b : W.Bundle B)
    (hf : f :ₒ W.η.ob A ⟶ W.η.ob B) : v.Dom (A ⊞ B) f.graph :=
  e.dom ⟨a.plus b, by rw [W.η.ob_plusT]; exact hf.graph_le_full⟩

theorem charge_spec_graph (e : v.Extended) (p : 0 ≤ h) (a : W.Bundle A) (b : W.Bundle B)
    (hf : f :ₒ W.η.ob A ⟶ W.η.ob B) :
    W.charge (v.spec h (A ⊞ B) f.graph) = W.charge.obj (v.red h A) := by
  rw [(e.dom_graph a b hf).charge_spec p, len_graph, hf.src]
  exact (v.d_red p a).symm

theorem specializes_of_le (e : v.Extended) (p : 0 ≤ h) (a : W.Bundle A) (b : W.Bundle B)
    (hf : f :ₒ W.η.ob A ⟶ W.η.ob B) (hg : f' :ₒ v.red h A ⟶ v.red h B)
    (le : v.spec h (A ⊞ B) f.graph ≤ f'.graph) : v.Specializes h A B f f' := by
  refine ⟨p, a, b, hf, hg, v.eq_of_charge_red (A := A ⊞ B) p ?_ le ?_⟩
  · rwₒ [red_plus]
    exact hg.graph_le_full
  · rw [e.charge_spec_graph p a b hf, W.charge.graph, hg.src]

theorem specializes_of_ge (e : v.Extended) (p : 0 ≤ h) (a : W.Bundle A) (b : W.Bundle B)
    (hf : f :ₒ W.η.ob A ⟶ W.η.ob B) (hg : f' :ₒ v.red h A ⟶ v.red h B)
    (ge : f'.graph ≤ v.spec h (A ⊞ B) f.graph) : v.Specializes h A B f f' := by
  refine ⟨p, a, b, hf, hg,
    (v.eq_of_charge_red p ((e.dom_graph a b hf).spec_le p) ge ?_).symm⟩
  rw [e.charge_spec_graph p a b hf, W.charge.graph, hg.src]
end Extended

namespace Specializes

theorem subgraph (s : v.Specializes h A B f f') (e : v.Extended)
    (hx : X ≤ (W.η.ob A).full) :
    v.spec h (A ⊞ B) (((W.η.ob A).id.pair f).map X) =
      ((v.red h A).id.pair f').map (v.spec h A X) := by
  have x := e.dom ⟨s.left, hx⟩
  have u := x.spec_le s.nonneg
  have d : v.Dom (A ⊞ B) (((W.η.ob A).id.pair f).map X) := by wt
  apply v.eq_of_charge_red (A := A ⊞ B) s.nonneg (by wt)
  · have inGraph := d.mono s.nonneg (e.dom_graph s.left s.right s.on)
        (by rw [Arr.graph, s.on.src]; exact map_le_im ..)
    rw [s.graph] at inGraph
    have first := d.map_spec s.nonneg x (f := A.fst B) (by wt) (by
      rwₒ [W.η.arr_fstT, ← map_comp, fst_comp_pair, map_id]
      exact inf_le_left)
    rwₒ [redArr_fst] at first
    intro z hz
    obtain ⟨hz',eq⟩ := s.on'.mem_graph.mp (inGraph hz)
    refine ⟨_, first ⟨_, hz, rfl⟩, ?_⟩
    rwₒ [pair_apply, eq, s.on'.tgt, tgt_id, zip_id_left, unzip hz']
  · rwₒ [W.charge.map_mono_arr ((mono_id _).pair_left _), x.charge_spec s.nonneg,
      d.charge_spec s.nonneg, ((mono_id _).pair_left _).len_map]

theorem map_spec (s : v.Specializes h A B f f') (e : v.Extended)
    (hx : X ≤ (W.η.ob A).full) (hy : Y ≤ (W.η.ob B).full) (le : f.map X ≤ Y) :
    f'.map (v.spec h A X) ≤ v.spec h B Y := by
  have d : v.Dom (A ⊞ B) (((W.η.ob A).id.pair f).map X) := by wt
  have k := d.map_spec s.nonneg (e.dom ⟨s.right, hy⟩) (f := A.snd B) (by wt) (by
    rwₒ [W.η.arr_sndT, ← map_comp, snd_comp_pair]; exact le)
  rwₒ [redArr_snd, s.subgraph e hx, ← map_comp, snd_comp_pair] at k
  exact k

theorem map_spec_le (s : v.Specializes h A B f f') (e : v.Extended)
    (hx : X ≤ (W.η.ob A).full) :
    f'.map (v.spec h A X) ≤ v.spec h B (f.map X) :=
  s.map_spec e hx (by wt) le_rfl

theorem spec_comap_le (s : v.Specializes h A B f f') (e : v.Extended)
    (hy : Y ≤ (W.η.ob B).full) :
    v.spec h A (f.comap Y) ≤ f'.comap (v.spec h B Y) := by
  rwₒ [← map_le_iff_le_comap]
  exact s.map_spec e (by wt) hy (by rw [map_comap]; exact inf_le_right)

theorem im_le_spec (s : v.Specializes h A B f f') (e : v.Extended) :
    f'.im ≤ v.spec h B f.im := by
  have t := s.map_spec_le e le_rfl
  rwₒ [map_full, v.spec_full s.nonneg s.left, map_full] at t
  exact t

theorem spec_ker_le (s : v.Specializes h A B f f') (e : v.Extended) :
    v.spec h A f.ker ≤ f'.ker := by
  have t := s.spec_comap_le e bot_le
  rw [comap_bot, v.spec_bot s.nonneg s.right, comap_bot] at t
  exact t

/-- Equations on points of an unknown graph, by mapping to a known graph. -/
theorem equation (s : v.Specializes h A B f f') (e : v.Extended)
    (c : W.Bundle C) (d : W.Bundle D)
    (hg : g :ₒ W.η.ob C ⟶ W.η.ob D)
    {a b : W.C.Arr} (ha : a :ₒ C ⟶ A) (hb : b :ₒ D ⟶ B)
    (sq : W.η.arr b ⊚ g = f ⊚ W.η.arr a) {x y : W.C.El}
    (hz : (v.red h C).zip (v.red h D) x y ∈ v.spec h (C ⊞ D) g.graph) :
    f' (v.redArr h a x) = v.redArr h b y := by
  have le := (e.dom_graph c d hg).map_spec s.nonneg (e.dom_graph s.left s.right s.on)
    (f := a ⊞ b) (by wt) (by rwₒ [W.η.arr_plusT, map_graph_le_iff]; exact sq)
  rwₒ [redArr_plus, s.graph] at le
  rwₒ [← s.on'.zip_mem_graph]
  refine le ⟨_, hz, ?_⟩
  rwₒ [plus_zip, (v.redArr_on h ha).tgt, (v.redArr_on h hb).tgt]

/-! ### Additive category operations -/

theorem plus (s : v.Specializes h A B f f') (t : v.Specializes h C D g g')
    (e : v.Extended) :
    v.Specializes h (A ⊞ C) (B ⊞ D) (f ⊞ g) (f' ⊞ g') := by
  have a := s.left.plus t.left
  have b := s.right.plus t.right
  have u : f ⊞ g :ₒ W.η.ob (A ⊞ C) ⟶ W.η.ob (B ⊞ D) := by wt
  have z : f' ⊞ g' :ₒ v.red h (A ⊞ C) ⟶ v.red h (B ⊞ D) := by wt
  apply e.specializes_of_le s.nonneg a b u z
  have le := (e.dom_graph a b u).spec_le s.nonneg
  rwₒ [red_plus] at le
  apply Cut.le_of_zip le
  intro x _ y hy hxy
  have j := s.equation e a b u (a := A.fst C) (b := B.fst D) (by wt) (by wt)
    (by rwₒ [W.η.arr_fstT, W.η.arr_fstT, fst_plus, s.on.src, t.on.src]) hxy
  have k := t.equation e a b u (a := A.snd C) (b := B.snd D) (by wt) (by wt)
    (by rwₒ [W.η.arr_sndT, W.η.arr_sndT, snd_plus, s.on.src, t.on.src]) hxy
  rwₒ [redArr_fst, redArr_fst] at j
  rwₒ [redArr_snd, redArr_snd] at k
  rw [z.zip_mem_graph hy, plus_apply, s.on'.src, t.on'.src, j, k, s.on'.tgt, t.on'.tgt]
  rwₒ [red_plus] at hy
  exact unzip hy

private theorem graph_comp {E : Sheet} {p q : E.Arr} {H : E.Ob}
    (hs : p.src = H) (hc : q.src = p.tgt) :
    (q ⊚ p).graph = (H.id ⊞ q).map p.graph := by
  rwₒ [Arr.graph, Arr.graph, ← im_comp, plus_pair, src_comp, id_comp]

theorem comp (t : v.Specializes h B C g g') (s : v.Specializes h A B f f')
    (e : v.Extended) :
    v.Specializes h A C (g ⊚ f) (g' ⊚ f') := by
  apply e.specializes_of_ge s.nonneg s.left t.right (by wt) (by wt)
  rwₒ [graph_comp s.on'.src, graph_comp s.on.src, ← s.graph]
  exact ((v.specializes_id s.nonneg s.left).plus t e).map_spec_le e (by wt)

theorem pair (s : v.Specializes h A B f f') (t : v.Specializes h A C g g')
    (e : v.Extended) :
    v.Specializes h A (B ⊞ C) (f.pair g) (f'.pair g') := by
  have k := (s.plus t e).comp (v.specializes_arr s.nonneg s.left (by wt)
    (q := A.id.pair A.id) (by wt)) e
  rwₒ [W.η.arr_pairT, W.η.arr_idT, plus_pair, comp_id, comp_id,
    redArr_pair, redArr_id, plus_pair, comp_id, comp_id] at k
  exact k

private theorem codiag (v : W.Place) (p : 0 ≤ h) (c : W.Bundle C) :
    v.Specializes h (C ⊞ C) C
      ((W.η.ob C).id.copair (W.η.ob C).id) ((v.red h C).id.copair (v.red h C).id) := by
  have k := v.specializes_arr p (c.plus c) c (q := C.id.copair C.id) (by wt)
  rwₒ [W.η.arr_copairT, W.η.arr_idT, redArr_copair, redArr_id] at k
  exact k

theorem copair (s : v.Specializes h A C f f') (t : v.Specializes h B C g g')
    (e : v.Extended) :
    v.Specializes h (A ⊞ B) C (f.copair g) (f'.copair g') := by
  have k := (codiag v s.nonneg s.right).comp (s.plus t e) e
  rwₒ [copair_plus, id_comp, id_comp, copair_plus, id_comp, id_comp] at k
  exact k

theorem add (s : v.Specializes h A B f f') (t : v.Specializes h A B g g')
    (e : v.Extended) :
    v.Specializes h A B (f + g) (f' + g') := by
  have k := (codiag v s.nonneg s.right).comp (s.pair t e) e
  rwₒ [copair_pair, id_comp, id_comp, copair_pair, id_comp, id_comp] at k
  exact k

theorem neg (s : v.Specializes h A B f f') (e : v.Extended) :
    v.Specializes h A B (-f) (-f') := by
  have k := s.comp (v.specializes_arr s.nonneg s.left s.left (q := -A.id) (by wt)) e
  rwₒ [W.η.arr_negT, W.η.arr_idT, comp_neg, comp_id,
    redArr_neg, redArr_id, comp_neg, comp_id] at k
  exact k

theorem sub (s : v.Specializes h A B f f') (t : v.Specializes h A B g g')
    (e : v.Extended) :
    v.Specializes h A B (f - g) (f' - g') :=
  s.add (t.neg e) e

/-! ### Reflection and exact map results -/

open OAI.NumberTheory.HeckeWeil.AR

theorem spec_map_of_mono (s : v.Specializes h A B f f') (e : v.Extended)
    (m : f'.Mono) (hx : X ≤ (W.η.ob A).full) :
    v.spec h B (f.map X) = f'.map (v.spec h A X) := by
  have y : v.Dom B (f.map X) := by wt
  have x := e.dom ⟨s.left, hx⟩
  apply Eq.symm
  apply v.eq_of_charge_red s.nonneg (y.spec_le s.nonneg) (s.map_spec_le e hx)
  rwₒ [W.charge.map_mono_arr m, y.charge_spec s.nonneg, x.charge_spec s.nonneg]
  exact mul_le_mul_of_nonneg_left (len_map_le ..) (mul_nonneg v.pos.le s.nonneg)

theorem spec_comap_of_epi (s : v.Specializes h A B f f') (e : v.Extended)
    (i : f'.Epi) (hy : Y ≤ (W.η.ob B).full) :
    v.spec h A (f.comap Y) = f'.comap (v.spec h B Y) := by
  have y := e.dom ⟨s.right, hy⟩
  have x : v.Dom A (f.comap Y) := by wt
  have gaple : W.charge.gap (v.red h A).full (v.spec h A (f.comap Y)) ≤
      W.charge.gap (v.red h A).full (f'.comap (v.spec h B Y)) := by
    rwₒ [← W.charge.gap_map, map_full, i.im, s.on'.tgt,
      x.gap_full_spec s.nonneg, y.gap_full_spec s.nonneg, ← Arr.gap_map]
    exact mul_le_mul_of_nonneg_left (gap_mono_left (by wt) _) (mul_nonneg v.pos.le s.nonneg)
  rwₒ [Charge.gap, Charge.gap, inf_of_le_right, inf_of_le_right, sub_le_sub_iff_left] at gaple
  exact v.eq_of_charge_red (A := A) s.nonneg (by wt) (s.spec_comap_le e hy) gaple

theorem mono (s : v.Specializes h A B f f') (e : v.Extended) (hp : 0 < h)
    (m : f'.Mono) : f.Mono := by
  have le := s.spec_ker_le e
  rw [m.ker, le_bot_iff] at le
  have x : v.Dom A f.ker := by wt
  have d := x.charge_spec s.nonneg
  rw [le, W.charge.zero] at d
  exact Cut.len_eq_zero.mp ((mul_eq_zero.mp d.symm).resolve_left (mul_pos v.pos hp).ne')

theorem epi (s : v.Specializes h A B f f') (e : v.Extended) (hp : 0 < h)
    (i : f'.Epi) : f.Epi := by
  have y : v.Dom B f.im := by wt
  have le := s.im_le_spec e
  rw [i.im, s.on'.tgt] at le
  have d := y.charge_spec s.nonneg
  rw [← le.antisymm (y.spec_le s.nonneg), ← v.spec_full s.nonneg s.right,
    (s.right.dom_full v).charge_spec s.nonneg] at d
  exact eq_of_len_eq f.im_le_full (s.on.tgt.symm ▸
    mul_left_cancel₀ (mul_pos v.pos hp).ne' d.symm)

theorem iso (s : v.Specializes h A B f f') (e : v.Extended) (hp : 0 < h)
    (i : f'.Iso) : f.Iso :=
  ⟨s.mono e hp i.mono, s.epi e hp i.epi⟩

end Specializes

/-! ### Projection criterion -/

theorem Extended.specializable_of_total (e : v.Extended)
    (p : 0 ≤ h) (a : W.Bundle A) (b : W.Bundle B)
    (hf : f :ₒ W.η.ob A ⟶ W.η.ob B)
    (total : ((v.red h A).fst (v.red h B)).map (v.spec h (A ⊞ B) f.graph) =
      (v.red h A).full) :
    v.Specializable h A B f := by
  suffices k : (v.red h A).IsGraph (v.red h B) (v.spec h (A ⊞ B) f.graph) by
    obtain ⟨g,hg,r⟩ := k.exists_arr
    exact ⟨g,p,a,b,hf,hg,r.symm⟩
  have l := (e.dom_graph a b hf).spec_le p
  rwₒ [red_plus] at l
  refine ⟨l, total, Eq.symm ?_⟩
  apply v.eq_of_charge_red (A := B) p (by wt) bot_le
  rw [W.charge.zero, W.charge.comap_mono_arr (mono_inr ..), im_inr, ← ker_fst, inf_comm]
  have g := W.charge.map ((v.red h A).fst (v.red h B)) l
  rw [total, W.charge.full, e.charge_spec_graph p a b hf] at g
  exact le_of_eq (add_left_cancel (g.trans (add_zero _).symm))

omit [W.Strict] in
theorem Specializable.total (s : v.Specializable h A B f) :
    ((v.red h A).fst (v.red h B)).map (v.spec h (A ⊞ B) f.graph) =
      (v.red h A).full := by
  obtain ⟨_,i⟩ := s
  rw [i.graph]
  exact i.on'.isGraph.total

namespace Specializes

theorem specializable_of_mono (t : v.Specializes h B C g g') (e : v.Extended)
    (hf : f :ₒ W.η.ob A ⟶ W.η.ob B) (m : g'.Mono)
    (s : v.Specializable h A C (g ⊚ f)) :
    v.Specializable h A B f := by
  have a := s.specializes.left
  have u := (v.specializes_id t.nonneg a).plus t e
  have k := s.total
  rwₒ [graph_comp hf.src, u.spec_map_of_mono e ((mono_id _).plus m),
    ← map_comp, fst_plus, t.on'.src, src_id, id_comp] at k
  exact e.specializable_of_total t.nonneg a t.left hf k

theorem specializable_of_epi (s : v.Specializes h A B f f') (e : v.Extended)
    (hg : g :ₒ W.η.ob B ⟶ W.η.ob C) (i : f'.Epi)
    (t : v.Specializable h A C (g ⊚ f)) :
    v.Specializable h B C g := by
  have c := t.specializes.right
  apply e.specializable_of_total s.nonneg s.right c hg
  apply le_antisymm (by wt)
  have u := s.plus (v.specializes_id s.nonneg c) e
  have hmap : (f ⊞ (W.η.ob C).id).map (g ⊚ f).graph ≤ g.graph := by
    rwₒ [map_graph_le_iff, id_comp]
  have k := ((v.red h B).fst (v.red h C)).map_mono (u.map_spec e (by wt) (by wt) hmap)
  rwₒ [← map_comp, fst_plus, map_comp, s.on'.src, src_id, t.total,
    map_full, i.im, s.on'.tgt] at k
  exact k

theorem of_mono (t : v.Specializes h B C g g') (e : v.Extended)
    (hf : f :ₒ W.η.ob A ⟶ W.η.ob B) (hf' : f' :ₒ v.red h A ⟶ v.red h B)
    (m : g'.Mono) (s : v.Specializes h A C (g ⊚ f) (g' ⊚ f')) :
    v.Specializes h A B f f' := by
  obtain ⟨r,u⟩ := t.specializable_of_mono e hf m s.specializable
  have k := s.unique (t.comp u e)
  have eq : f' = r := m.cancel (by wt) (by wt) k
  rwa [eq]

theorem of_epi (s : v.Specializes h A B f f') (e : v.Extended)
    (hg : g :ₒ W.η.ob B ⟶ W.η.ob C) (hg' : g' :ₒ v.red h B ⟶ v.red h C)
    (i : f'.Epi) (t : v.Specializes h A C (g ⊚ f) (g' ⊚ f')) :
    v.Specializes h B C g g' := by
  obtain ⟨r,u⟩ := s.specializable_of_epi e hg i t.specializable
  have k := t.unique (u.comp s e)
  have eq : g' = r := i.cancel (by wt) (by wt) k
  rwa [eq]

theorem inv (s : v.Specializes h A B f f') (e : v.Extended) (i : f.Iso) (j : f'.Iso) :
    v.Specializes h B A f.inv f'.inv := by
  apply s.of_epi e (by wt) (by wt) j.epi
  rw [i.inv_comp, j.inv_comp, s.on.src, s.on'.src]
  exact v.specializes_id s.nonneg s.left

end Specializes
end OAI.NumberTheory.BSD.RADCOM.Coh.Place
