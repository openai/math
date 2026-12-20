module
public import OAI.NumberTheory.BSD.RADCOM.C14.Folding.Window
public import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Register

/-!
# Tensor compatibility and contraction of folding

Scalar projection is natural and monotone on tests, preserves
zone-weighted mean, contracts d₁ and commutes with independent
addition. We prove these via transfer of retained cuts.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Folding

open Sheet Ob Arr Cut Set C14.Beacon

variable {σ : Type} [Fintype σ] {Z : σ → Zone none}
variable {W : Coh} [W.Zonal] [BackAPI] [BackLocal]
  {A B T : W.C.Ob} {x y : σ → Fl W}
  {b h d : ℝ} {f : W.C.Back.Arr}

local notation "v" => Coh.place W none
local notation "red" => Place.bred v h

namespace Window

/-- To check an inclusion on the retention times a spectator,
it suffices to check terms. -/
theorem keep_left_le (w : Window Z b h A x) (t : W.Bundle T)
    {U} (one : ∀ i s, s ∈ Icc b (b+h) →
      (red T).full ⊛ zterm Z b h A x i s ≤ U) :
    (red T).full ⊛ keep Z b h A x ≤ U := by
  refine w.induction (P := fun a => (red T).full ⊛ a ≤ U)
    (by rw [Cut.rmul_bot]; exact bot_le) ?_ one
  intro a b' ha hb p q
  rw [← (v).bar_full w.nonneg t,
    (W.extended _).bar_rmul_sup w.nonneg ⟨t, le_rfl⟩ w.reg.bundle ha hb,
    (v).bar_full w.nonneg t]
  exact sup_le p q

theorem keep_right_le (w : Window Z b h A x) (t : W.Bundle T)
    {U} (one : ∀ i s, s ∈ Icc b (b+h) →
      zterm Z b h A x i s ⊛ (red T).full ≤ U) :
    keep Z b h A x ⊛ (red T).full ≤ U := by
  refine w.induction (P := fun a => a ⊛ (red T).full ≤ U)
    (by rw [Cut.bot_rmul]; exact bot_le) ?_ one
  intro a b' ha hb p q
  rw [← (v).bar_full w.nonneg t,
    (W.extended _).sup_rmul_bar w.nonneg w.reg.bundle ha hb ⟨t, le_rfl⟩,
    (v).bar_full w.nonneg t]
  exact sup_le p q

theorem map_keep (w : Window Z b h A x) (w' : Window Z (b+d) h B y)
    (t : W.Bundle T) (hf : f :ₒ (T*A).back ⟶ B.back)
    (maps : ∀ i s, (W.Harr f).map ((W.H T).full * (x i).cut s) ≤ (y i).cut (s+d)) :
    ((v).bredArr h f).map ((red T).full ⊛ keep Z b h A x) ≤ keep Z (b+d) h B y := by
  have p := w.nonneg
  have u := w.target.le
  rwₒ [map_le_iff_le_comap]
  refine w.keep_left_le t ?_
  intro i s hs
  have z := (w.le_keep i hs).trans u
  rwₒ [← map_le_iff_le_comap]
  refine le_trans ?_ (w'.le_keep i (s:=s+d) ⟨by linarith only [hs.1], by linarith only [hs.2]⟩)
  unfold zterm
  refine le_inf (le_inf ?_ ?_) ?_
  · refine (map_mono _ (rmul_mono le_rfl (inf_le_left.trans inf_le_left))).trans ?_
    have xi := w.recipe.cut_host i s
    rw [← (v).bar_full p t, ← (W.extended _).bar_mul p ⟨t,le_rfl⟩ xi]
    exact (W.extended _).map_bar p ⟨t.mul xi.bundle, by wt⟩
      (w'.recipe.cut_host i _) hf (maps i s)
  · refine (map_mono _ (rmul_mono le_rfl (inf_le_left.trans inf_le_right))).trans ?_
    rw [← W.zoneCut_mul_left _ _ ((v).local_bred p A), ← (v).bred_mul p]
    exact W.map_zoneCut_le _ ((v).local_bred p _) ((v).local_bred p B) (by wt)
  · refine (map_mono _ (rmul_mono le_rfl inf_le_right)).trans ?_
    have pos := sub_nonneg.mpr hs.1
    have l : s-b ≤ h := by linarith only [hs.2]
    rw [add_sub_add_right_eq_sub, ← (v).pfx_mul_left pos l]
    exact (v).map_pfx_le pos l (by wt)

end Window

namespace Partition
variable (z : Partition Z)
include z

theorem transfer_left (u : Family W A x) (w : Family W B y) (t : W.Neutral T)
    (hf : f :ₒ (T*A).back ⟶ B.back)
    (maps : ∀ i s, (W.Harr f).map ((W.H T).full * (x i).cut s) ≤ (y i).cut (s+d))
    (s : ℝ) :
    (W.Harr f).map ((W.H T).full * (fold W Z A x).cut s) ≤
      (fold W Z B y).cut (s+d) := by
  obtain ⟨c,k,p,q⟩ := z.windows u w d
  rw [p.fold_eq, q.fold_eq, out, out, project_shift (b:=c) (s:=d), NFlag.cut_shift,
    add_sub_cancel_right]
  simpa only [sub_zero] using p.target.transfer_left (b:=c) q.target
    (affordable_free t.free_full) hf (p.map_keep q t.bundle hf maps) s

theorem transfer (u : Family W A x) (w : Family W B y)
    (hf : f :ₒ A.back ⟶ B.back)
    (maps : ∀ i s, (W.Harr f).map ((x i).cut s) ≤ (y i).cut s)
    (s : ℝ) :
    (W.Harr f).map ((fold W Z A x).cut s) ≤ (fold W Z B y).cut s := by
  simpa only [H_one, Ob.full_one, one_mul, add_zero] using z.transfer_left
    (d:=0) (f:=f) u w W.neutral_one (by rwa [one_mul])
    (by simpa only [H_one, Ob.full_one, one_mul, add_zero]) s

theorem mono_cut (u : Family W A x) (w : Family W A y)
    (le : ∀ i s, (x i).cut s ≤ (y i).cut s) (s : ℝ) :
    (fold W Z A x).cut s ≤ (fold W Z A y).cut s := by
  have t := z.transfer (f:=A.back.id) u w (by wt)
    (fun i t => by rw [Harr_id, Ob.map_id]; exact inf_le_left.trans (le i t)) s
  rwa [Harr_id, Ob.map_id,
    inf_of_le_left (by rw [← z.host u]; exact NFlag.cut_le ..)] at t

theorem gap (u : Family W A x) (w : Family W A y) :
    (fold W Z A x).gap (fold W Z A y) ≤ ∑ i, (x i).gap (y i) * weights Z i := by
  let m i := x i ⊓ y i
  have a : Family W A m := ⟨u.reg, fun i => (u.test i).inf (w.test i)⟩
  have e := (z.host u).trans (z.host w).symm
  have ee i := (u.test i).host.trans (w.test i).host.symm
  have l : fold W Z A m ≤ fold W Z A x ⊓ fold W Z A y := by
    rw [NFlag.le_iff_cut (by rw [z.host a, NFlag.host_inf, z.host u])]
    intro s
    rw [NFlag.cut_inf e]
    exact le_inf
      (z.mono_cut a u (fun i _ => by rw [NFlag.cut_inf (ee i)]; exact inf_le_left) s)
      (z.mono_cut a w (fun i _ => by rw [NFlag.cut_inf (ee i)]; exact inf_le_right) s)
  rw [NFlag.gap_eq e]
  refine (sub_le_sub le_rfl (NFlag.mean_mono l)).trans_eq ?_
  rw [z.mean u, z.mean a, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← sub_mul, NFlag.gap_eq (ee i)]

theorem sum_weights (u : Family W A x) : ∑ i, weights Z i = 1 := by
  obtain ⟨_,_,w⟩ := z.window u
  simpa only [w.weight, r_one] using w.recipe.sum_weights

theorem d₁ (u : Family W A x) (w : Family W A y)
    {e : ℝ} (le : ∀ i, (x i).d₁ (y i) ≤ e) :
    (fold W Z A x).d₁ (fold W Z A y) ≤ e := by
  rw [NFlag.d₁_eq ((z.host u).trans (z.host w).symm)]
  refine (add_le_add (z.gap u w) (z.gap w u)).trans ?_
  rw [← Finset.sum_add_distrib, ← mul_one e, ← z.sum_weights u, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← add_mul, ← NFlag.d₁_eq ((u.test i).host.trans (w.test i).host.symm)]
  exact mul_le_mul_of_nonneg_right (le i) (Z i).weight_nonneg

theorem iso (u : Family W A x) (t : W.Register B) (hf : f :ₒ A.back ⟶ B.back) (e : f.Iso) :
    fold W Z B (fun i => (W.Harr f).act (x i)) = (W.Harr f).act (fold W Z A x) := by
  have w : Family W B (fun i => (W.Harr f).act (x i)) :=
    ⟨t, fun i => (u.test i).act hf e t.neutral⟩
  have k := W.iso_Harr e
  have a i := (u.test i).host.trans (W.Harr_on hf).src.symm
  have b := (z.host u).trans (W.Harr_on hf).src.symm
  symm
  apply NFlag.eq_of_mean
  · rw [NFlag.le_iff_cut (by rw [z.host w]; wt)]
    intro s
    rw [k.cut_act b]
    exact z.transfer u w hf (fun i _ => (k.cut_act (a i) _).ge) _
  · simp only [z.mean w, k.push.mean b, z.mean u, k.push.mean (a _), le_refl]

theorem mul (t : W.Register A) {p : Fl W} (hp : W.TestF A p) (u : Family W B y) :
    fold W Z (A*B) (fun i => p * y i) = p * fold W Z B y := by
  have w : Family W (A*B) (fun i => p * y i) :=
    ⟨t.mul u.reg, fun i => hp.mul (u.test i)⟩
  have e := z.host u
  symm
  apply NFlag.eq_of_mean
  · rw [NFlag.le_iff_cut (by rw [z.host w]; wt)]
    intro s
    refine hp.simple.cut_mul_le ?_
    intro d
    have k := hp.free d
    let C := W.bpre A (p.cut d)
    let g := W.binc A (p.cut d) * B.back.id
    have hf : g :ₒ (C*B).back ⟶ (A*B).back := by unfold C g; wt
    have map {U} (hu : U ≤ (W.H B).full) :
        (W.Harr g).map ((W.H C).full * U) = p.cut d * U := by
      unfold C g
      rwₒ [Harr_mul, Harr_id, Rectangle.map_mul, map_full, k.im_Harr_binc, Ob.map_id,
        inf_of_le_left hu]
    rw [← map (by wt)]
    have h := z.transfer_left (d:=d) u w k.neutral_bpre hf (fun i r => by
      rw [map (by rw [← (u.test i).host]; exact NFlag.cut_le ..)]
      exact NFlag.le_cut_mul _ _ (add_comm r d).le) (s-d)
    rwa [sub_add_cancel] at h
  · have rp : 0 < p.host.rk := by rw [hp.host, rk_H]; exact t.pos
    rw [z.mean w, NFlag.mean_mul rp (by rw [e, rk_H]; exact u.reg.pos), z.mean u,
      ← mul_one p.mean, ← z.sum_weights u, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact le_of_eq (Finset.sum_congr rfl fun i _ =>
      by rw [NFlag.mean_mul rp (by rw [(u.test i).host, rk_H]; exact u.reg.pos), add_mul])

theorem const (t : W.Register A) {p : Fl W} (hp : W.TestF A p) :
    fold W Z A (fun _ => p) = p := by
  let o : Fl W := (W.H 1).anchor 0
  have one : o = 1 := by unfold o; rw [H_one]; rfl
  have u : Family W 1 (fun _ : σ => o) :=
    ⟨W.register_one, fun _ => W.neutral_one.test_anchor 0⟩
  have w : Window Z 0 1 1 (fun _ => o) :=
    ⟨z, u, zero_lt_one, fun _ => (NFlag.inCap_iff rfl).mpr
      ⟨le_rfl, NFlag.anchor_mono _ (by norm_num)⟩⟩
  have e : fold W Z 1 (fun _ => o) = o := by
    symm
    apply NFlag.eq_of_mean
    · rw [w.fold_eq, out]
      simpa only [w.target.host] using (w.target.cap (b:=0)).left
    · rw [z.mean u]
      simp [o]
  have m := z.mul t hp u
  rw [mul_one, e, one, mul_one] at m
  simpa only [mul_one] using m

theorem valid : (fold W Z).Valid where
  host := z.host
  small u := by
    rw [(z.centered u).fold_eq, out]
    convert (z.centered u).target.cap (b:=-1) using 1
    norm_num
  mean u := by rw [z.mean u.toFamily]; simp [u.mean]
  affordable u s hs := by
    rw [(z.centered u).fold_eq, out]
    exact ((z.centered u).target.affordable s).weaken (by linarith only [hs])
  d₁ a b c := z.d₁ a b c
  const t p := z.const t p
  iso := z.iso
  mul t p := z.mul t p

end Partition
end OAI.NumberTheory.BSD.RADCOM.Coh.Folding
