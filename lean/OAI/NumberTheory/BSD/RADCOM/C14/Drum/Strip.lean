module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Kernel

/-!
# Pinned strips and stable strips

`Pinned` lets us identify cuts at all widths using q. If also stable
under p, cost is affine in width. `D.rate` gives its slope.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
open Sheet Ob Arr Cut Coh OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} (D : Drum W)

def full : Thread W :=
  fun B w => (W.H (D.S B w)).full

theorem full_apply (B w) : D.full B w = (W.H (D.S B w)).full := rfl

attribute [wt] full_apply

/-- Extension using q from width w. -/
def tie (B : Box) (w : ℝ) (X : W.G.Back.Cut) : Strip W :=
  fun u => if u ≤ w then (D.del D.q B w u).map X else (D.del D.q B u w).comap X

/-- Rate of a stable strip. -/
def rate (B : Box) (U : Strip W) : ℝ :=
  D.cost B U 1 - D.cost B U 0

variable {D} [W.Here] [BackAPI]
variable {A B : Box} {U V : Strip W} {u w : ℝ} {X : W.G.Back.Cut}

namespace Pinned

omit [W.Here] [BackAPI] in
theorem le_full (x : D.Pinned B U) : U ≤ D.full B :=
  fun w => (x.regular w).le

theorem comap_q (x : D.Pinned B U) (h : D.Good) (l : u ≤ w) :
    (D.del D.q B w u).comap (U u) = U w := by
  rw [← x.q l]
  exact (h.iso_del h.q_mem B l).mono.comap_map (by wt)

theorem le_of_le (x : D.Pinned B U) (h : D.Good) (y : D.Pinned B V)
    (l : U w ≤ V w) : U ≤ V := by
  intro u
  rcases le_total u w with k|k
  · rw [← x.q k, ← y.q k]
    exact map_mono _ l
  · rw [← x.comap_q h k, ← y.comap_q h k]
    exact comap_mono _ l

theorem eq_of_eq (x : D.Pinned B U) (h : D.Good) (y : D.Pinned B V)
    (e : U w = V w) : U = V :=
  le_antisymm (x.le_of_le h y e.le) (y.le_of_le h x e.ge)

theorem len_eq (x : D.Pinned B U) (h : D.Good) (u w) :
    len (U u) = len (U w) := by
  wlog l : u ≤ w generalizing u w
  · exact (this _ _ (le_of_not_ge l)).symm
  rw [← x.q l]
  exact (h.iso_del h.q_mem B l).mono.len_map (by wt)

omit [W.Here] in
theorem sup (x : D.Pinned B U) (y : D.Pinned B V) : D.Pinned B (U ⊔ V) where
  regular w := (x.regular w).sup (y.regular w)
  q l := by simp only [Pi.sup_apply, Arr.map_sup, x.q l, y.q l]

theorem inf (x : D.Pinned B U) (h : D.Good) (y : D.Pinned B V) : D.Pinned B (U ⊓ V) where
  regular w := (x.regular w).inf (y.regular w)
  q l := by simp only [Pi.inf_apply, (h.iso_del h.q_mem B l).mono.map_inf, x.q l, y.q l]

theorem map_q_bar [BackLocal] (x : D.Pinned B U) (h : D.Good)
    {d} (hd : 0 ≤ d) (l : u ≤ w) :
    (D.v.bredArr d (D.bdel D.q B w u)).map (D.bar D.p d B w (U w)) =
      D.bar D.p d B u (U u) := by
  rw [h.map_q_bar hd l (x.regular _).toBHost, x.q l]

theorem map_up (x : D.Pinned A U) (h : D.Good) (B) :
    D.Pinned B (fun w => (D.up A B w).map (U w)) where
  regular w := h.regular_map_up (x.regular _) _
  q l := by rwₒ [← map_comp, h.del_up, map_comp, x.q l]

end Pinned

omit [W.Here] in
theorem Stable.sup (x : D.Stable B U) (y : D.Stable B V) : D.Stable B (U ⊔ V) where
  toPinned := x.toPinned.sup y.toPinned
  p l := by simp only [Pi.sup_apply, Arr.map_sup, x.p l, y.p l]

theorem Stable.inf (x : D.Stable B U) (h : D.Good) (y : D.Stable B V) :
    D.Stable B (U ⊓ V) where
  toPinned := x.toPinned.inf h y.toPinned
  p l := by simp only [Pi.inf_apply, (h.iso_del h.p_mem B l).mono.map_inf, x.p l, y.p l]

namespace Good
variable (h : D.Good)
include h

theorem del_full {p} (hp : p ∈ D.primes) (B) (l : u ≤ w) :
    (D.del p B w u).map (D.full B w) = D.full B u := by
  rw [full_apply, full_apply, ← h.src_del p B w u, ← h.tgt_del p B w u]
  exact (h.iso_del hp B l).epi.im

@[wt] theorem stable_bot (B) : D.Stable B ⊥ where
  regular _ := (h.bundle_S ..).regular_bot
  q _ := Arr.map_bot _
  p _ := Arr.map_bot _

@[wt] theorem stable_full (B) : D.Stable B (D.full B) where
  regular _ := (h.bundle_S ..).regular_full
  q l := h.del_full h.q_mem B l
  p l := h.del_full h.p_mem B l

theorem tie_eq (xl : X ≤ D.full B w) : D.tie B w X w = X := by
  rw [tie, ite_eq_left le_rfl, h.del_self h.q_mem]
  rw [map_id, inf_eq_left.mpr (by wt)]

theorem pinned_of_q (q : ∀ ⦃u w⦄, u ≤ w → (D.del D.q B w u).map (U w) = U u)
    (r : W.Regular (D.S B w) (U w)) : D.Pinned B U where
  q l := q l
  regular v := by
    rcases le_total v w with k|k
    · rw [← q k]
      wt
    have uv : U v ≤ (W.H (D.S B v)).full := by
      rw [← q (le_refl v)]
      wt
    have c := h.regular_comap_del r D.q v
    rwa [← q k, (h.iso_del h.q_mem B k).mono.comap_map (by wt)] at c

@[wt] theorem pinned_tie (x : W.Regular (D.S B w) X) : D.Pinned B (D.tie B w X) := by
  apply h.pinned_of_q (w := w)
  · intro u v k
    dsimp only [tie]
    by_cases vw : v ≤ w
    · rwₒ [ite_eq_left vw, ite_eq_left (k.trans vw), ← map_comp, h.del_comp _ _ k vw]
    rw [ite_eq_right vw]
    have wv := le_of_not_ge vw
    by_cases uw : u ≤ w
    · rwₒ [ite_eq_left uw, ← h.del_comp _ _ uw wv, map_comp,
        (h.iso_del h.q_mem B wv).epi.map_comap]
    rwₒ [ite_eq_right uw, ← h.del_comp _ _ (le_of_not_ge uw) k, comap_comp,
      (h.iso_del h.q_mem B k).epi.map_comap]
  · rwa [h.tie_eq x.le]

/-- To check p stability of a pinned strip it suffices to do so eventually. -/
theorem stable_of_tail (x : D.Pinned B U) (a : ℝ)
    (p : ∀ ⦃u w⦄, a ≤ u → u ≤ w → (D.del D.p B w u).map (U w) = U u) :
    D.Stable B U where
  toPinned := x
  p {u w} k := by
    obtain ⟨v, av, uv⟩ := exists_ge_ge a u
    have vt : v ≤ v+(w-u) := by linarith
    have wt' : w ≤ v+(w-u) := by linarith
    rwₒ [← x.q wt', ← map_comp,
      h.del_comm _ _ _ (v' := v) (by ring), map_comp, p av vt, x.q uv]

end Good

variable [DrumAPI] [BackLocal]

namespace Pinned

omit [W.Here] [BackAPI] [DrumAPI] [BackLocal] in
theorem cost_sub (x : D.Pinned B U) (l : u ≤ w) :
    D.cost B U w - D.cost B U u = D.drop D.q B w u (U w) := by
  rw [drop, x.q l, cost, cost]

theorem cost_mono (x : D.Pinned B U) (h : D.Good) : Monotone (D.cost B U) := by
  intro u w l
  rw [← sub_nonneg, x.cost_sub l]
  exact h.drop_nonneg h.q_mem l (x.regular w)

theorem cost_sub_mono (x : D.Pinned B U) (h : D.Good) (y : D.Pinned B V)
    (l : U ≤ V) (k : u ≤ w) :
    D.cost B U w - D.cost B U u ≤ D.cost B V w - D.cost B V u := by
  rw [x.cost_sub k, y.cost_sub k]
  exact h.drop_mono h.q_mem k (x.regular w) (y.regular w) (l w)

theorem cost_sub_le (x : D.Pinned B U) (h : D.Good) (l : u ≤ w) :
    D.cost B U w - D.cost B U u ≤ B.highDepth D.q (w-u) * len (U w) := by
  rw [x.cost_sub l]
  exact h.drop_le_high h.q_mem l (x.regular w)

omit [BackLocal] in
theorem cost_nonneg (x : D.Pinned B U) (h : D.Good) (hw : B.mass ≤ w) :
    0 ≤ D.cost B U w :=
  h.cost_nonneg hw (x.regular w)

end Pinned

omit [BackAPI] [DrumAPI] [BackLocal] in
private theorem affine_aux (f : ℝ → ℝ) (m : Monotone f)
    (h : ∀ s, 0 ≤ s → ∀ w u, f w - f (w-s) = f u - f (u-s)) (w) :
    f w - f 0 = w * (f 1 - f 0) := by
  let g : ℝ →+ ℝ := {
    toFun a := f a - f 0
    map_zero' := sub_self _
    map_add' a b := by
      rcases le_total 0 b with t|t
      · have e := h b t (a+b) b
        rw [add_sub_cancel_right, sub_self] at e
        linarith only [e]
      · have e := h (-b) (neg_nonneg.mpr t) a 0
        rw [sub_neg_eq_add, sub_neg_eq_add, zero_add] at e
        linarith only [e]
  }
  have gm : Monotone g := fun _ _ l => sub_le_sub_right (m l) _
  have gc := g.continuous_of_isBounded_nhds_zero
    (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one)
    (isCompact_Icc.isBounded.subset gm.image_Icc_subset)
  have e := map_real_smul g gc w (1 : ℝ)
  rwa [smul_eq_mul, mul_one] at e

namespace Stable
variable (x : D.Stable B U) (h : D.Good)
include x h

private theorem kernel_eq_sub (w) {s} (hs : 0 ≤ s) {d} (hd : B.highDepth D.p s ≤ d) :
    W.bmass (D.bar D.p d B w (U w) ⊓ D.ker D.p d B w s) =
      D.cost B U w - D.cost B U (w-s) := by
  have e := h.kernel_high (d := d) h.p_mem (sub_le_self w hs)
    (by rw [sub_sub_cancel]; exact hd) (x.regular _)
  rw [sub_sub_cancel, drop, x.p (sub_le_self _ hs)] at e
  exact e

private theorem affine (w) :
    D.cost B U w - D.cost B U 0 = w * D.rate B U := by
  refine affine_aux _ (x.cost_mono h) ?_ w
  intro s hs v u
  rw [← kernel_eq_sub x h _ hs le_rfl, ← kernel_eq_sub x h _ hs le_rfl]
  wlog l : u ≤ v generalizing u v
  · exact (this _ _ (le_of_not_ge l)).symm
  have nn := B.highDepth_nonneg D.p hs
  rwₒ [← x.map_q_bar h nn l, ← h.map_q_ker nn B l, ← (h.iso_q nn B l).mono.map_inf,
    W.bmass.map_mono_arr (h.iso_q nn B l).mono]

theorem cost_affine (w u) :
    D.cost B U w = D.cost B U u + (w-u) * D.rate B U := by
  rw [sub_mul, ← affine x h, ← affine x h]; abel

theorem kernel (w) {s} (hs : 0 ≤ s) {d} (hd : B.highDepth D.p s ≤ d) :
    W.bmass (D.bar D.p d B w (U w) ⊓ D.ker D.p d B w s) = s * D.rate B U :=
  by rw [kernel_eq_sub x h _ hs hd, x.cost_affine h w (w-s)]; ring

theorem rate_mono (y : D.Stable B V) (l : U ≤ V) : D.rate B U ≤ D.rate B V :=
  x.cost_sub_mono h y.toPinned l zero_le_one

theorem rate_nonneg : 0 ≤ D.rate B U :=
  sub_nonneg.mpr (x.cost_mono h zero_le_one)

end Stable

omit [BackAPI] [DrumAPI] [BackLocal] in
theorem slope_le {a r b s : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → a + t*r ≤ b + t*s) : r ≤ s := by
  by_contra! l
  have ab : a ≤ b := by simpa using h 0 le_rfl
  have pos := sub_pos.mpr l
  have z : 0 < b-a+1 := by linarith
  let t := (b-a+1)/(r-s)
  have : t*(r-s) = b-a+1 := div_mul_cancel₀ _ pos.ne'
  linarith only [this, h t (by unfold t; positivity)]

omit [BackAPI] [DrumAPI] [BackLocal] in
theorem slope_eq {a r b s : ℝ}
    (h : ∀ t : ℝ, a + t*r ≤ b + t*s) : r = s := by
  refine le_antisymm (slope_le (fun t _ => h t)) ?_
  apply slope_le (a := a) (b := b)
  intro t _
  linarith only [h (-t)]

namespace Stable
variable (x : D.Stable B U) (h : D.Good)
include x h

theorem nuLo_le_rate (w) : B.nuLo * len (U w) ≤ D.rate B U := by
  apply slope_le (a := -(B.h * logPrime D.q * (B.nuLo * len (U w)))) (b := 0)
  intro t ht
  rw [zero_add, ← x.affine h, x.toPinned.cost_sub ht]
  refine le_trans ?_ (h.low_le_drop h.q_mem ht (x.regular t))
  rw [sub_zero, x.len_eq h t w]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (B.sub_le_lowDepth _) (len_nonneg _))
  exact le_of_eq (by ring)

theorem rate_le_nuHi (w) : D.rate B U ≤ B.nuHi * len (U w) := by
  apply slope_le (a := 0) (b := B.h * logPrime D.q * (B.nuHi * len (U w)))
  intro t ht
  rw [zero_add, ← x.affine h]
  refine le_trans (x.cost_sub_le h ht) ?_
  rw [sub_zero, x.len_eq h t w, Box.highDepth]
  exact le_of_eq (by ring)

end Stable

omit [W.Here] [DrumAPI] [BackLocal] in
@[simp] theorem rate_bot (D : Drum W) (B) : D.rate B ⊥ = 0 := by
  simp [rate, cost]

end OAI.NumberTheory.BSD.RADCOM.C14.Drum
