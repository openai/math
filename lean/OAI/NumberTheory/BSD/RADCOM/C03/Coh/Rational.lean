module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Domain
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntervalIntegral
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntAdd
import OAI.NumberTheory.BSD.RADCOM.Cat.Structural.Plus

/-!
# Rational maps

Inverses, operation on cuts, degree control, subquotients, sums.
-/

set_option maxHeartbeats 60000

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable {W : Coh} [W.Strict] {A B C D : W.C.Ob} {f g : W.G.Arr} {X Y : W.G.Cut}

omit [W.Strict] in
theorem Integral.map_supermod (h : W.Integral A B f) (x : W.Reg A X) (y : W.Reg B Y) :
    W.deg A X + W.deg B Y ≤
      W.deg A (X ⊓ f.comap Y) + W.deg B (Y ⊔ f.map X) := by
  rw [← h.eta_lift]
  exact W.map_supermod (by wt) x y

namespace Rational

private theorem plusSwap' (a : W.Bundle A) (b : W.Bundle B) :
    W.Isom (A ⊞ B) (B ⊞ A) ((W.η.ob A).plusSwap (W.η.ob B)) :=
  W.isom (a.plus b) (by wt) (A.iso_plusSwap B)
    (by rwₒ [Ob.plusSwap, Ob.plusSwap, W.η.arr_pairT, W.η.arr_fstT, W.η.arr_sndT])

variable (h : W.Rational A B f)
include h

theorem inv (i : f.Iso) : W.Rational B A f.inv := by
  have on := h.on
  refine ⟨h.right,h.left,by wt, ?_⟩
  rw [← on.map_plusSwap_graph i]
  exact (plusSwap' h.left h.right).reg_map h.graph

theorem deg_graph_inv (i : f.Iso) :
    W.deg (B ⊞ A) f.inv.graph = W.deg (A ⊞ B) f.graph := by
  rw [← h.on.map_plusSwap_graph i, (plusSwap' h.left h.right).deg_map h.graph]

theorem pole_inv (i : f.Iso) :
    W.pole B A f.inv = W.pole A B f + (W.d B - W.d A) := by
  rw [pole, pole, h.deg_graph_inv i]
  ring

theorem d_domain_inv (i : f.Iso) :
    W.d (W.domain B A f.inv) = W.d (W.domain A B f) := by
  have e := h.pole_inv i
  rw [(h.inv i).pole_eq, h.pole_eq] at e
  linarith

theorem isom_domain (i : f.Iso) :
    W.Isom (W.domain A B f) (W.domain B A f.inv) f := by
  apply Integral.isom _ i (h.d_domain_inv i).le
  rw [← (h.inv i).integral_comp_iff h.integral, i.inv_comp, h.integral.on.src]
  exact h.below.toIntegral

theorem reg_map (x : W.Reg A X) : W.Reg B (f.map X) :=
  h.integral.reg_map (h.below.reg_iff.mpr x)

theorem reg_comap (y : W.Reg B Y) : W.Reg A (f.comap Y) :=
  h.below.reg_iff.mp (h.integral.reg_comap y)

theorem reg_im : W.Reg B f.im := by
  rw [← Arr.map_full h.on.src]
  exact h.reg_map h.left.reg_full

theorem reg_ker : W.Reg A f.ker :=
  h.reg_comap h.right.reg_bot

theorem map_supermod (x : W.Reg A X) (y : W.Reg B Y) :
    W.deg A X + W.deg B Y ≤
      W.deg A (X ⊓ f.comap Y) + W.deg B (Y ⊔ f.map X) + W.pole A B f := by
  have x' := h.below.reg_iff.mpr x
  rw [h.pole_eq]
  linarith [h.integral.map_supermod x' y, h.below.deg_diff_le x',
    h.below.deg_le (x'.inf (h.integral.reg_comap y))]

theorem le_deg_map (m : f.Mono) (x : W.Reg A X) :
    W.deg A X ≤ W.deg B (f.map X) + W.pole A B f := by
  have x' := h.below.reg_iff.mpr x
  rw [h.pole_eq]
  linarith [h.below.deg_diff_le x', h.integral.le_deg_map m x']

theorem deg_ker_im :
    W.d A ≤ W.deg A f.ker + W.deg B f.im + W.pole A B f := by
  have := h.map_supermod h.left.reg_full h.right.reg_bot
  rwa [W.deg_full, h.right.deg_bot, add_zero, bot_sup_eq, Arr.map_full h.on.src,
    ← Arr.ker, inf_eq_right.mpr h.reg_ker.le] at this

theorem d_le (i : f.Iso) : W.d A ≤ W.d B + W.pole A B f := by
  linarith [(h.inv i).pole_nonneg, h.pole_inv i]

/-! ## Subquotients -/

section
variable (x : W.Reg A X) (y : W.Reg B Y) (le : f.map X ≤ Y)
include x y le

theorem subMap : W.Rational (W.pre A X) (W.pre B Y) (f.subMap X Y) :=
  (h.below.pre (h.below.reg_iff.mpr x)).rational
    (h.integral.subMap (h.below.reg_iff.mpr x) y le)

theorem quotMap : W.Rational (W.post A X) (W.post B Y) (f.quotMap X Y) :=
  (h.below.post (h.below.reg_iff.mpr x)).rational
    (h.integral.quotMap (h.below.reg_iff.mpr x) y le)

/-- Sum of poles on subquotients ≤ total. -/
theorem pole_pre_post :
    W.pole (W.pre A X) (W.pre B Y) (f.subMap X Y) +
      W.pole (W.post A X) (W.post B Y) (f.quotMap X Y) ≤ W.pole A B f := by
  have x' := h.below.reg_iff.mpr x
  have l := (h.below.pre x').pole_le (h.integral.subMap x' y le)
  have r := (h.below.post x').pole_le (h.integral.quotMap x' y le)
  refine (add_le_add l r).trans_eq ?_
  rw [h.pole_eq, x.d_pre, x.d_post, x'.d_pre, x'.d_post]
  ring

theorem pole_subMap :
    W.pole (W.pre A X) (W.pre B Y) (f.subMap X Y) ≤ W.pole A B f :=
  le_trans (le_add_of_nonneg_right (h.quotMap x y le).pole_nonneg)
    (h.pole_pre_post x y le)

theorem pole_quotMap :
    W.pole (W.post A X) (W.post B Y) (f.quotMap X Y) ≤ W.pole A B f :=
  le_trans (le_add_of_nonneg_left (h.subMap x y le).pole_nonneg)
    (h.pole_pre_post x y le)
end

/-! ## Cancellation -/

/-- Precomposition with an integral epimorphism preserves pole.
Here epimorphism means in W.C. -/
theorem pole_precomp_epi (k : W.Integral C A g) (e : (W.lift C A g).Epi) :
    W.pole C B (f ⊚ g) = W.pole A B f := by
  rw [h.pole_precomp k, e.im, W.tgt_lift, Charge.gap,
    inf_eq_right.mpr h.below.fullCut.le, W.charge_full, h.below.charge_im, h.pole_eq]

theorem pole_postcomp_le (k : W.Integral B C g) :
    W.pole A C (g ⊚ f) ≤ W.pole A B f := by
  simpa only [k.pole_zero, zero_add] using k.rational.pole_comp h

theorem below_domain_postcomp (k : W.Integral B C g) :
    W.Below (W.domain A B f) (W.domain A C (g ⊚ f)) :=
  h.below.below_domain (k.comp h.integral)

theorem domain_postcomp (k : W.Integral B C g) (m : g.Mono)
    (s : W.Saturated C (W.lift B C g).im) :
    W.domain A C (g ⊚ f) = W.domain A B f := by
  refine Eq.symm ((h.below_domain_postcomp k).antisymm ?_)
  have r := k.rational.comp h
  rw [← h.integral_iff r.below,
    ← W.integral_cancel_mono k.right (W.lift_on _ _ g) (k.mono_lift.mpr m) s h.on.tgt,
    k.eta_lift]
  exact r.integral

theorem pole_postcomp (k : W.Integral B C g) (m : g.Mono)
    (s : W.Saturated C (W.lift B C g).im) :
    W.pole A C (g ⊚ f) = W.pole A B f := by
  rw [(k.rational.comp h).pole_eq, h.domain_postcomp k m s, h.pole_eq]

theorem pole_postcomp_isom (k : W.Isom B C g) :
    W.pole A C (g ⊚ f) = W.pole A B f := by
  apply h.pole_postcomp k.toIntegral k.iso.mono
  rw [k.iso_lift.epi.im, W.tgt_lift]
  exact W.saturated_full C

/-! ## Pairing -/

section
variable (k : W.Rational C D g)
include k

theorem plus : W.Rational (A ⊞ C) (B ⊞ D) (f ⊞ g) :=
  (h.below.plus k.below).rational (h.integral.plus k.integral)

/-- Domain respects biproducts. -/
theorem domain_plus :
    W.domain (A ⊞ C) (B ⊞ D) (f ⊞ g) = W.domain A B f ⊞ W.domain C D g := by
  refine Below.antisymm ?_
    ((h.below.plus k.below).below_domain (h.integral.plus k.integral))
  have hf := h.on
  have hg := k.on
  have r := h.plus k
  have l₁ := (W.integral_fst h.right k.right).comp r.integral
  have l₂ := (W.integral_snd h.right k.right).comp r.integral
  rwₒ [Arr.fst_plus, hf.src, hg.src, h.integral_comp_iff
    ((W.integral_fst h.left k.left).shrink r.below)] at l₁
  rwₒ [Arr.snd_plus, hf.src, hg.src, k.integral_comp_iff
    ((W.integral_snd h.left k.left).shrink r.below)] at l₂
  constructor
  rw [r.below.eta, W.η.ob_plusT, ← Arr.pair_fst_snd_id]
  exact l₁.pair l₂

theorem pole_plus :
    W.pole (A ⊞ C) (B ⊞ D) (f ⊞ g) = W.pole A B f + W.pole C D g := by
  rw [(h.plus k).pole_eq, h.domain_plus k, W.d_plus, W.d_plus, h.pole_eq, k.pole_eq]
  ring

end

theorem pair (k : W.Rational A D g) : W.Rational A (B ⊞ D) (f.pair g) := by
  have hf := h.on
  have hg := k.on
  have i := W.integral_id h.left
  have r := (h.plus k).precomp (i.pair i)
  rwa [Arr.plus_pair (by wt) (by wt), Arr.comp_id hf.src, Arr.comp_id hg.src] at r

theorem pole_pair (k : W.Rational A D g) :
    W.pole A (B ⊞ D) (f.pair g) ≤ W.pole A B f + W.pole A D g := by
  have hf := h.on
  have hg := k.on
  have i := W.integral_id h.left
  have r := (h.plus k).pole_precomp_le (i.pair i)
  rwa [Arr.plus_pair (by wt) (by wt), Arr.comp_id hf.src, Arr.comp_id hg.src, h.pole_plus k] at r

theorem copair (k : W.Rational C B g) : W.Rational (A ⊞ C) B (f.copair g) :=
  (h.below.plus k.below).rational (h.integral.copair k.integral)

theorem pole_copair (k : W.Rational C B g) :
    W.pole (A ⊞ C) B (f.copair g) ≤ W.pole A B f + W.pole C B g := by
  refine ((h.below.plus k.below).pole_le (h.integral.copair k.integral)).trans_eq ?_
  rw [h.pole_eq, k.pole_eq, W.d_plus, W.d_plus]
  ring

/-! ## Rational cancellation -/

theorem cancel_epi (e : f.Epi) (hs : g.src = W.η.ob B) :
    W.Rational A C (g ⊚ f) ↔ W.Rational B C g := by
  refine ⟨fun r => ⟨h.right,r.right,⟨hs,r.on.tgt⟩,?_⟩,fun k => k.comp h⟩
  have k := (h.pair r).reg_im
  have hf := h.on
  rwₒ [Arr.graph, hs, ← Arr.map_full (show _ = W.η.ob B by wt), ← hf.tgt, ← e.im,
    ← Arr.im_comp, Arr.pair_comp, Arr.id_comp]
  exact k

theorem cancel_mono (m : f.Mono) (ht : g.tgt = W.η.ob A) :
    W.Rational C B (f ⊚ g) ↔ W.Rational C A g := by
  refine ⟨fun r => ?_, h.comp⟩
  have on : g :ₒ W.η.ob C ⟶ W.η.ob A := ⟨r.on.src, ht⟩
  refine ⟨r.left,h.left,on,?_⟩
  have k := ((W.integral_id r.left).rational.plus h).reg_comap r.graph
  have hf := h.on
  have eq : ((W.η.ob C).id ⊞ f).map g.graph = (f ⊚ g).graph := by
    rwₒ [Arr.graph, ← Arr.im_comp, Arr.plus_pair, Arr.id_comp, Arr.graph, Arr.src_comp]
  have mm : ((W.η.ob C).id ⊞ f).Mono := by wt
  rwa [← eq, mm.comap_map (by wt)] at k

end Rational
end OAI.NumberTheory.BSD.RADCOM.Coh
