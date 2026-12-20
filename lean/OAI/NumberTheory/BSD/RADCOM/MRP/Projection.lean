module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Fee
import OAI.NumberTheory.BSD.RADCOM.MRP.Kernel
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.MRP
open Sheet Sheet.Arr Sheet.Ob OAI.NumberTheory.HeckeWeil.AR Pack

universe u

section
variable {C : Sheet} [C.Tensor] {I : Type u}
variable {P : Pack C I} {U V : I → I → C.Cut}

namespace Table.Project

/-- Step adding a test. To refine an existing cut U by intersecting
with a kernel we need only project onto an auxiliary kernel. -/
theorem inf_kernel {x p q : Table P} (hp : p.Project U)
    (hq : q.Project (x*p).ker) :
    (p*q).Project (U ⊓ x.ker) := by
  intro i j
  change ((p*q).arr i j).ProjOn (P.obj i j) (U i j ⊓ (x.arr i j).ker)
  have k : (q.arr i j).ProjOn (P.obj i j) (x.arr i j ⊚ p.arr i j).ker := hq i j
  rwₒ [ker_comp] at k
  refine ProjOn.mk_of_el (by wt) (fun a => ⟨(hp i j).mem _, (mem_comap.mp (k.mem a)).2⟩) ?_
  rintro a ⟨ha, ha'⟩
  have e := (hp i j).fix ha

  have : q.arr i j a = a := by
    apply k.fix
    rw [mem_comap, src_arr, e]
    exact ⟨(hp i j).le_full ha, ha'⟩
  rw [arr_mul, comp_apply, this, e]

/-- Cost control passing to a smaller cut: the requisite change in
projector is bounded in rank by the codimension. -/
theorem len_adjust [C.Length] {p q : Table P} (hp : p.Project U)
    (hq : q.Project V) (h : U ≤ V) (i j : I) :
    len ((q - p*q).arr i j) = len (V i j) - len (U i j) := by
  have hv : V i j ≤ (P.obj i j).full := hq.le_full i j
  have e : q - p*q = (1-p)*q := by rw [sub_mul, one_mul]
  change len ((q - p*q).arr i j).im = _
  rwₒ [e, arr_mul, arr_rest, im_comp, (hq i j).im, len_map, gap_eq,
    (hp i j).toProj.ker_rest, (hp i j).im, inf_of_le_right (h i j)]

end Table.Project

open Table

variable [C.Rectangle] [C.Length] [C.ProductLength] [Fintype I]
variable {b ε : ℝ} {F : Fee C I b}

namespace Fee.Can

theorem descend (hu : U ≤ P.full) {Q : Pack C I} (hq : Q.Live)
    (h : F.Can (P*Q) (P.amp Q U) ε) : F.Can P U ε := by
  obtain ⟨R, hr, h⟩ := h
  refine ⟨Q*R, hq.mul hr, ?_⟩
  rw [← amp_amp _ _ _ hu, ← mul_assoc]
  exact h

theorem now {p : Table P} (hp : p.Project U) (hs : F.s p ≤ ε) : F.Can P U ε := by
  refine ⟨1, live_one, ?_⟩
  rw [amp_one _ hp.le_full, mul_one]
  exact ⟨p, hp, hs⟩

end Fee.Can

variable [C.Ab] [C.PureRects] [C.Ranked] [C.Catalytic]

theorem project_after_amp (hu : U ≤ P.full) :
    ∃ Q : Pack C I, Q.Live ∧ ∃ p : Table (P*Q), p.Project (P.amp Q U) := by
  obtain ⟨W, hw, k⟩ := Catalytic.split_cuts
    (fun a : I × I => P.obj a.1 a.2) (fun a => U a.1 a.2) (fun _ => hu ..)
  choose f hf using k
  have l (i j) : (f (i,j)).ProjOn ((P*rightAmp W).obj i j) (P.amp (rightAmp W) U i j) := by
    rw [amp_rightAmp _ _ hu, obj_mul_rightAmp]
    exact hf (i,j)
  exact ⟨rightAmp W, live_rightAmp hw, mk _ (fun i j => (l i j).toOn), l⟩

theorem kernel_after_amp (A : I → C.Ob) (X : I → C.Cut)
    (hx : ∀ i, X i ≤ (A i).full) :
    ∃ W : C.Ob, 0 < W.rk ∧ ∃ u : ∀ i, (A i * W).End, u*u = u ∧
      ∀ i, (u i).arr.ker = X i * W.full := by
  obtain ⟨W, hw, k⟩ := Catalytic.split_cuts A X hx
  choose f hf using k
  refine ⟨W, hw, fun i => ⟨(f i).rest, (hf i).toOn.rest⟩, ?_, ?_⟩
  · funext i
    exact Hom.ext (hf i).toProj.rest.idem
  · exact fun i => (hf i).toProj.ker_rest.trans (hf i).im

namespace Fee
variable [Halves C] {X Y : I → C.Cut}

theorem cross_kernel (F : Fee C I b)
    (hx : ∀ i, X i ≤ (P.l i).full) (hy : ∀ j, Y j ≤ (P.r j).full) :
    ∃ Q : Pack C I, Q.Live ∧
      ∃ x : Table (P*Q), x.ker = P.amp Q (P.cross X Y) ∧ F.s x ≤ 16*b := by
  obtain ⟨A, ha, u, -, hu⟩ := kernel_after_amp _ _ hx
  obtain ⟨B, hb, v, ev, hv⟩ := kernel_after_amp _ _ hy
  let Q : Pack C I := ⟨fun _ => A, fun _ => B⟩

  refine ⟨Q, ⟨fun _ => ha, fun _ => hb⟩,
    Table.left (P*Q) u * right (P*Q) v, ?_, ?_⟩
  · rw [amp_cross _ _ hx hy]
    funext i j
    rw [Table.ker, arr_local]
    change ((u i).arr * (v j).arr).ker = _
    rw [ker_mul_pure, hu, hv, Hom.src_arr, Hom.src_arr]
    rfl
  · apply (F.s_mul ..).trans
    rw [F.s_left (isLeft_left _)]
    apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (F.s_right_projector ev) (by norm_num)))
    linarith only

private def margin (ε : ℝ) : ℝ :=
  min (ε/12) (kernelCap (ε/12) / 72)

theorem margin_pos (hε : 0 < ε) : 0 < margin ε :=
  lt_min (by positivity) (div_pos (kernelCap_pos (by positivity)) (by norm_num))

variable [Nonempty I]

/-- Add a test expressed by a simple kernel. -/
theorem inf_kernel (hε : 0 < ε) (hb : b ≤ margin ε)
    (hp : P.Live) {p : Table P} (h : p.Project U) (hs : F.s p ≤ margin ε)
    (x : Table P) (hx : F.s x ≤ 16*b) :
    F.Can P (U ⊓ x.ker) ε := by
  obtain ⟨-, hb'⟩ := le_min_iff.mp hb
  obtain ⟨hs₁, hs₂⟩ := le_min_iff.mp hs
  have hk : 0 < ε/12 := by positivity
  have c : F.s (x*p) ≤ kernelCap (ε/12) := by
    linarith only [F.s_mul x p, hx, hb', hs₂]
  obtain ⟨Q, hq, q, hqk, hqs⟩ :=
    F.kernel hk (by linarith only [hb', kernelCap_pos hk]) hp (x*p) c
  rw [← ker_rise, map_mul] at hqk
  refine ⟨Q, hq, rise Q p * q, ?_, ?_⟩
  · rw [amp_inf _ _ h.le_full x.ker_le_full, ← ker_rise]
    exact (h.rise Q).inf_kernel hqk
  · apply (F.s_mul ..).trans
    rw [F.s_rise hq]
    linarith only [hs₁, hqs]

theorem inf_cross (hε : 0 < ε) (hb : b ≤ margin ε)
    (hp : P.Live) {p : Table P} (h : p.Project U) (hs : F.s p ≤ margin ε)
    (hx : ∀ i, X i ≤ (P.l i).full) (hy : ∀ j, Y j ≤ (P.r j).full) :
    F.Can P (U ⊓ P.cross X Y) ε := by
  obtain ⟨Q, hq, x, hk, hc⟩ := F.cross_kernel hx hy
  apply Can.descend (inf_le_left.trans h.le_full) hq
  rw [amp_inf _ _ h.le_full (P.cross_le_full hx hy), ← hk]
  exact inf_kernel hε hb (hp.mul hq) (h.rise Q) (by rw [F.s_rise hq]; exact hs) x hc

theorem Can.step (hε : 0 < ε) (hb : b ≤ margin ε)
    (hp : P.Live) (hu : U ≤ P.full) (h : F.Can P U (margin ε))
    (hx : ∀ i, X i ≤ (P.l i).full) (hy : ∀ j, Y j ≤ (P.r j).full) :
    F.Can P (U ⊓ P.cross X Y) ε := by
  obtain ⟨Q, hq, p, hk, hs⟩ := h
  apply Can.descend (inf_le_left.trans hu) hq
  rw [amp_inf _ _ hu (P.cross_le_full hx hy), amp_cross _ _ hx hy]
  exact inf_cross hε hb (hp.mul hq) hk hs
    (fun i => Cut.mul_le_full (hx i) le_rfl) (fun j => Cut.mul_le_full (hy j) le_rfl)

def simpleCap : ℕ → ℝ → ℝ
  | 0, ε => ε
  | m+1, ε => min (margin ε) (simpleCap m (margin ε))

theorem simpleCap_pos (m : ℕ) (hε : 0 < ε) : 0 < simpleCap m ε := by
  induction m generalizing ε with
  | zero => simpa [simpleCap] using hε
  | succ m ih =>
    rw [simpleCap]
    exact lt_min (margin_pos hε) (ih (margin_pos hε))

variable (F) {m : ℕ}

theorem can_simple (hε : 0 < ε) (hb : b ≤ simpleCap m ε)
    (hp : P.Live) (h : P.Simple m U) :
    F.Can P U ε := by
  induction h generalizing ε with
  | full => exact Can.now (project_one P) (by simpa using hε.le)
  | step h hx hy ih =>
    rw [simpleCap, le_min_iff] at hb
    exact Can.step hε hb.1 hp h.le_full (ih (margin_pos hε) hb.2) hx hy

theorem can_approx (hε : 0 < ε) (hb : b ≤ simpleCap m ε)
    (hp : P.Live) (h : P.Approx m (ε^2) U) :
    F.Can P U (2*ε) := by
  obtain ⟨V, hv, h, err⟩ := h
  have hu := h.trans hv.le_full
  obtain ⟨Q, hq, q₀, hq₀, hs₀⟩ := F.can_simple hε hb hp hv
  obtain ⟨R, hr, p, hpk⟩ := project_after_amp (P.amp_le_full Q U)
  apply Can.descend hu hq
  let q := rise R q₀
  have hqk := hq₀.rise R
  have le := (P*Q).amp_mono R (P.amp_mono Q h)
  refine ⟨R, hr, p*q, hpk.mul_of_le hqk le, ?_⟩
  have small : (q-p*q).SmallRank (ε^2) := by
    intro i j
    rw [hpk.len_adjust hqk le, amp_amp _ _ _ hu, amp_amp _ _ _ hv.le_full,
      len_amp _ _ hu, len_amp _ _ hv.le_full, ← sub_mul, mul_assoc P,
      rk_obj_mul P, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr (err i j)) (rk_nonneg _)
  rw [← sub_sub_cancel q (p*q)]
  have hs := F.s_le_sqrt _ (sq_nonneg ε) small
  rw [Real.sqrt_sq hε.le] at hs
  apply (F.s_sub ..).trans
  rw [F.s_rise hr q₀, two_mul]
  exact add_le_add hs₀ hs

end Fee
end

open Table

public theorem projection : Projection.{u} := by
  intro ε hε
  let η := ε/1200
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η^2, by positivity, fun m => ?_⟩
  let b := min η (Fee.simpleCap m η)
  refine ⟨b, lt_min hη (Fee.simpleCap_pos m hη), ?_⟩
  have hb : b ≤ Fee.simpleCap m η := min_le_right ..
  have hb' : b ≤ η := min_le_left ..
  have eε : ε = 1200*η := by unfold η; ring
  intro C _ _ _ _ _ _ _ _ _ I _ _ F P U V hp h hu hv
  -- Obtain both projectors cheaply on the same amplifier.
  obtain ⟨Q, hQ, p₀, hk₀, hs₀⟩ := F.can_approx hη hb hp hu
  obtain ⟨R, hR, q, hq, hqs⟩ := F.can_approx hη hb (hp.mul hQ) (hv.amp Q)
  let p := rise R p₀
  have hps : F.s p ≤ 2*η := by rw [F.s_rise hR p₀]; exact hs₀
  have live := (hp.mul hQ).mul hR

  -- Multiply to ensure compatibility.
  have hpq := (hk₀.rise R).mul_of_le hq ((P*Q).amp_mono R (P.amp_mono Q h))
  refine ⟨Q*R, hQ.mul hR, ?_⟩
  rw [← amp_amp _ _ _ hu.le_full, ← amp_amp _ _ _ hv.le_full, ← mul_assoc]
  refine ⟨(p*q).arr, q.arr, hpq, hq, ?_, F.light live (p*q) hpq.sq ?_, F.light live q hq.sq ?_⟩
  · intro i j
    rw [← arr_mul, mul_assoc p, hq.sq]
  · linarith only [eε, F.s_mul p q, hps, hqs, hb']
  · linarith only [eε, hqs, hb', hη]

end OAI.NumberTheory.BSD.RADCOM.MRP
