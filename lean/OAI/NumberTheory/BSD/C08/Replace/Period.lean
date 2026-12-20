module
public import OAI.NumberTheory.BSD.C08.Replace.Frame
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.BSD.C04.Slot.Parts
import OAI.NumberTheory.BSD.C03.Place.Local
import OAI.NumberTheory.BSD.C03.TorsionStage
import OAI.NumberTheory.BSD.C08.Pose.Pi
import OAI.NumberTheory.BSD.C08.Replace.Miss
import OAI.NumberTheory.BSD.C08.Replace.Short

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj Function OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace OAI.NumberTheory.BSD.C08.Replace
open AC

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
variable {X Y : RDiag A pr} {c : ℝ}

variable {ι : Type} [Fintype ι]

omit [A.Tensor] in
/-- Joint miss. -/
def defect (Y : RDiag A pr) (v : A.BarePlace) (t : ℝ) (B : ι → Box) (w : ℝ) : ℝ :=
  A.degree (A.C.pi fun i => v.R t (Y.slot (B i) w)) -
    A.dlen (Y.jointRed v t B w).range

omit [A.Tensor] in
theorem defect_eq (Y : RDiag A pr) (v : A.BarePlace) (t : ℝ) (B : ι → Box) (w : ℝ) :
    defect Y v t B w =
      A.degree ((v.red t).obj (Hom.pi fun i => (Y.eval (B i) w).obj).range.quot) :=
  (v.degree_red_coker_pi ..).symm

omit [A.Tensor] in
theorem defect_nonneg (Y : RDiag A pr) (v : A.BarePlace) (t : ℝ) (B : ι → Box) (w : ℝ) :
    0 ≤ defect Y v t B w :=
  (defect_eq Y v t B w).symm ▸ A.degree_nonneg (v.vol_red ..)

omit [A.Tensor] in
theorem defect_le_of_small {v : A.BarePlace} {B : ι → Box} {w C : ℝ}
    (h : ∀ᶠ t in 𝓝[>] 0, defect Y v t B w ≤ t * C) (t : ℝ) :
    defect Y v t B w ≤ max t 0 * C := by
  simp only [defect_eq] at h ⊢
  exact v.degree_red_le_of_small _ h t

namespace Frame

/-- Reduced interval poses with upper endpoints. -/
structure Reduced (F : Frame X Y c) (v : A.Place) (t : ℝ) where
  tape (w : ℝ) : (v.R t (X.tape (w+c))).Pose (v.R t (Y.tape w))
  slot (B : Box) (w : ℝ) : (v.R t (X.slot B (w+c))).Pose (v.R t (Y.slot B w))
  eval (B : Box) (w : ℝ) : (tape w).Desc (slot B w)
    ((X.eval B (w+c)).red v t) ((Y.eval B w).red v t)
  tape_hi (w : ℝ) : (tape w).hi = v.spec t (X.tape (w+c)) (F.tape w).hi
  slot_hi (B : Box) (w : ℝ) :
    (slot B w).hi = v.spec t (X.slot B (w+c)) (F.slot B w).hi
  comap (p : pr) {a b : ℝ} (h : a ≤ b) :
    ((X.trad p (add_le_add_left h c)).red v t).comap (tape b).hi = (tape a).hi

namespace Top
variable {F : Frame X Y c} {r z : ℝ} {L : Law}
variable (h : F.Top r z L) (hx : X.Pre V)
variable {p : pr} {t : ℝ}
include h

section
variable (d : F.Reduced (V.place p) t)
include hx

private theorem shortage_tape (w : ℝ) (hw : 0 ≤ w+c) :
    A.degree ((V.place p).R t (X.tape (w+c))) - A.dlen (d.tape w).hi =
      max t 0 * dt L r z (w+c) := by
  rw [BarePlace.degree_R, d.tape_hi, Place.dlen_spec, V.wt_one, one_mul, ← mul_sub,
    h.deficit_tape hx w hw]

private theorem shortage_slot (B : Box) (w : ℝ) :
    A.degree ((V.place p).R t (X.slot B (w+c))) - A.dlen (d.slot B w).hi =
      max t 0 * ds L r z B.m := by
  rw [BarePlace.degree_R, d.slot_hi, Place.dlen_spec, V.wt_one, one_mul, ← mul_sub,
    h.deficit_slot hx]

private theorem shortage_pi (B : ι → Box) (w : ℝ) (hm : ∑ i, (B i).m = w) :
    A.degree (A.C.pi fun i => (V.place p).R t (X.slot (B i) (w+c))) -
      A.dlen (Pose.pi fun i => d.slot (B i) w).hi =
      max t 0 * ds L r z w := by
  rw [degree_pi, Pose.pi_hi, dlen_pi, ← Finset.sum_sub_distrib]
  simp only [shortage_slot h hx, ← Finset.mul_sum, ds_sum, hm]

include d in
private theorem incoming (B : ι → Box) (w : ℝ) (hm : ∑ i, (B i).m = w)
    (epi : Surjective (X.jointRed (V.place p) t B (w+c)))
    {a : ℝ} (ha : 0 ≤ a+c) (haw : a ≤ w)
    (zero : X.jointRed (V.place p) t B (w+c) ∘ₒ
      (X.trad p (add_le_add_left haw c)).red (V.place p) t = 0) :
    defect Y (V.place p) t B w ≤
      max t 0 * (dt L r z (w+c) - ds L r z w - dt L r z (a+c)) := by
  have j : (d.tape w).Desc (Pose.pi fun i => d.slot (B i) w)
      (X.jointRed (V.place p) t B (w+c)) (Y.jointRed (V.place p) t B w) :=
    Pose.Desc.pi fun i => d.eval ..
  have hw := ha.trans (add_le_add_left haw c)
  refine (j.miss_le_of_rad_slice A.torSlice (BarePlace.vol_R ..) ?_
    (BarePlace.vol_R ..) epi _ zero).trans_eq ?_
  · simp [torSlice_ok, vol_pi]
  · simp only [torSlice_wt, torSlice_len]
    rw [shortage_tape h hx d w hw, shortage_pi h hx d B w hm, d.comap p haw,
      shortage_tape h hx d a ha, ← mul_sub, ← mul_sub]

end

omit h [A.Tensor] in
private theorem red_vanish {S T : A.Bundle} {f : S ⟶ᵦ T} {v : A.BarePlace} {b : ℝ}
    (hf : f.red v b = 0) (hb : 0 < b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f.red v t = 0 := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)] with t ht
  apply (Hom.cancel_right (v.shorter_surjective (le_of_lt ht) S.obj)).mp
  unfold Bundle.Hom.red at hf ⊢
  rw [← v.shorter_natural, hf, Hom.comp_zero, Hom.zero_comp]

include hx

omit h in
private theorem killed (B : ι → Box) {a b : ℝ} (hab : a ≤ b)
    (hb : ∀ i, (B i).h * logp p < b - a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), X.jointRed (V.place p) t B b ∘ₒ
      (X.trad p hab).red (V.place p) t = 0 := by
  have hv : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, (X.srad (B i) p hab).red (V.place p) t = 0 :=
    eventually_all.mpr fun i =>
      red_vanish (hx.lower _ _ _) (mul_pos (sub_pos.mpr (hb i)) (B i).band.lower_pos)
  filter_upwards [hv] with t ht
  ext x
  funext i
  have sq := Bundle.Hom.red_sq (V.place p) t (hx.eval_rad (B i) p hab)
  rw [ht, Hom.zero_comp] at sq
  exact DFunLike.congr_fun sq x

theorem period (hc : 0 < c) (d : ∀ t, F.Reduced (V.place p) t)
    (B : ι → Box) (w : ℝ) (hw : 0 ≤ w)
    (hm : ∑ i, (B i).m = w) (hb : ∀ i, (B i).h * logp p ≤ w)
    (epi : ∀ t, Surjective (X.jointRed (V.place p) t B (w+c))) (t : ℝ) :
    defect Y (V.place p) t B w ≤ max t 0 * (r * L.put (-c)) := by
  have lim : Tendsto (fun ε => max t 0 * (r * (L.put (-c) + ε*z)))
      (𝓝[>] 0) (𝓝 (max t 0 * (r * L.put (-c)))) := by
    have l : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (((l.mul_const z).const_add (L.put (-c))).const_mul r).const_mul (max t 0)
  apply ge_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsGT hc] with ε he
  apply defect_le_of_small
  have haw : -ε ≤ w := (neg_nonpos.mpr he.1.le).trans hw
  have ha : 0 ≤ -ε + c := by rw [add_comm]; exact sub_nonneg.mpr he.2.le
  have hb' (i) : (B i).h * logp p < (w+c)-(-ε+c) := by
    rw [add_sub_add_right_eq_sub, sub_neg_eq_add]
    exact lt_add_of_le_of_pos (hb i) he.1
  filter_upwards [killed hx B (add_le_add_left haw c) hb', self_mem_nhdsWithin]
    with t zero tpos
  change 0 < t at tpos
  refine (incoming h hx (d t) B w hm (epi t) ha haw zero).trans ?_
  rw [max_eq_left tpos.le]
  exact mul_le_mul_of_nonneg_left (period_defect _ h.nonneg _ _ _ he.1.le) tpos.le

theorem period_parts [SlotAPI] (hc : 0 < c) (d : ∀ t, F.Reduced (V.place p) t)
    {s : Finset Band} {x : ℝ} (hs : Band.Parts s x (x + logp p))
    {g : ℝ} (hg : 0 < g) (t : ℝ) :
    defect Y (V.place p) t (fun i : s => ⟨i,g,hg⟩) (g * logp p) ≤
      max t 0 * (r * L.put (-c)) := by
  refine period h hx hc d _ _ (mul_pos hg (logp_pos p)).le ?_ (fun _ => le_rfl) ?_ t
  · refine (s.sum_attach (fun i => (Box.mk i g hg).m)).trans ?_
    rw [hs.sum_m hg, add_sub_cancel_left]
  · refine hx.jointRed_surjective p ?_ x (fun i => hs.bounds i.2)
      (fun _ => le_add_of_nonneg_right hc.le)
    exact fun i j ne => hs.apart i.2 j.2 (Subtype.val_injective.ne ne)

end Top
end Frame
end OAI.NumberTheory.BSD.C08.Replace
