module

public import OAI.NumberTheory.HeckeWeil.AR.Rank
import OAI.NumberTheory.HeckeWeil.AR.GapSum

@[expose] public noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.SlotProof

private theorem quadratic (f : ℝ → ℝ) {a M : ℝ} (ha : 0 ≤ a)
    (h : ∀ {x y}, 0 ≤ x → x ≤ y → y ≤ a → |f y - f x| ≤ M * (y - x)^2) :
    f a = f 0 := by
  have aux (n : ℕ) {x y} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ a) :
      (n+1:ℝ) * |f y - f x| ≤ M * (y - x)^2 := by
    induction n generalizing x y with
    | zero => simpa using h hx hxy hy
    | succ n ih =>
      have hm : x ≤ (x+y)/2 := by linarith
      have hm' : (x+y)/2 ≤ y := by linarith
      have h₁ := ih hx hm (hm'.trans hy)
      have h₂ := ih (hx.trans hm) hm' hy
      have ht := mul_le_mul_of_nonneg_left (abs_sub_le (f y) (f ((x+y)/2)) (f x))
        (show (0:ℝ) ≤ n+1 by positivity)
      push_cast
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (abs_nonneg (f y - f x))]
  by_contra hn
  have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨n, hn'⟩ := exists_nat_gt (M * (a-0)^2 / |f a - f 0|)
  have hlt := (div_lt_iff₀ hp).mp hn'
  linarith [aux n le_rfl ha le_rfl]

variable {L : Type*} [RankLat L]

structure AreaGrid (E Z : ℝ → L) (r T D : ℝ) : Prop where
  e_mono : Monotone E
  z_mono : Monotone Z
  e_zero : E 0 = ⊥
  z_zero : Z 0 = ⊥
  len_rect {i z : ℝ} (hi : 0 ≤ i) (hit : i ≤ T) (hz : 0 ≤ z) (hzd : z ≤ D) :
    len (E i ⊓ Z z) = r * i * z

def tri (E Z : ℝ → L) (F t : ℝ) : L :=
  ⨅ i, ⨅ (_ : 0 ≤ i), ⨅ (_ : i ≤ t), E i ⊔ Z (F * (t-i))

variable {E Z : ℝ → L} {r T D F t a : ℝ}

theorem le_tri {X : L} :
    X ≤ tri E Z F t ↔ ∀ i, 0 ≤ i → i ≤ t → X ≤ E i ⊔ Z (F * (t-i)) := by
  simp only [tri, le_iInf_iff]

structure Triangle (E Z : ℝ → L) (r F t : ℝ) : Prop extends AreaGrid E Z r t (F*t) where
  nonneg : 0 ≤ t
  f_nn : 0 ≤ F

theorem AreaGrid.triangle (h : AreaGrid E Z r T D) (hf : 0 ≤ F)
    (ht : 0 ≤ t) (hle : t ≤ T) (hd : F*t ≤ D) :
    Triangle E Z r F t where
  e_mono := h.e_mono
  z_mono := h.z_mono
  e_zero := h.e_zero
  z_zero := h.z_zero
  len_rect hi hit hz hzd := h.len_rect hi (hit.trans hle) hz (hzd.trans hd)
  nonneg := ht
  f_nn := hf

namespace Triangle

variable (h : Triangle E Z r F t)
include h

theorem smaller {s} (hs : 0 ≤ s) (hle : s ≤ t) : Triangle E Z r F s :=
  h.toAreaGrid.triangle h.f_nn hs hle (mul_le_mul_of_nonneg_left hle h.f_nn)

theorem tri_le : tri E Z F t ≤ E t := by
  have ht := le_tri.mp (le_refl (tri E Z F t)) t h.nonneg le_rfl
  rwa [sub_self, mul_zero, h.z_zero, sup_bot_eq] at ht

theorem rect (i : ℝ) : E i ⊓ Z (F * (t-i)) ≤ tri E Z F t := by
  apply le_tri.mpr
  intro j _ _
  rcases le_total i j with hij|hji
  · exact inf_le_left.trans ((h.e_mono hij).trans le_sup_left)
  · exact inf_le_right.trans ((h.z_mono (mul_le_mul_of_nonneg_left
      (sub_le_sub_left hji _) h.f_nn)).trans le_sup_right)

omit h in
private theorem gap_e (X : L) {i j} (he : E i ≤ E j) :
    gap (E j ⊓ X) (E i) = len (E j ⊓ X) - len (E i ⊓ X) := by
  rw [gap_eq, inf_comm _ (E i), ← inf_assoc, inf_eq_left.mpr he]

private theorem gap_rect {i j k} (hi : 0 ≤ i) (hij : i ≤ j) (hjt : j ≤ t)
    (hk : 0 ≤ k) (hkt : k ≤ t) :
    gap (E j ⊓ Z (F * (t-k))) (E i) = r * F * (j-i) * (t-k) := by
  have hz := mul_nonneg h.f_nn (sub_nonneg.mpr hkt)
  have hzd := mul_le_mul_of_nonneg_left (sub_le_self t hk) h.f_nn
  rw [gap_e _ (h.e_mono hij), h.len_rect (hi.trans hij) hjt hz hzd,
    h.len_rect hi (hij.trans hjt) hz hzd]
  ring

private theorem cap_calc {X : L} (hx : X ≤ tri E Z F t)
    (ha : 0 ≤ a) (hat : a ≤ t)
    (hr : ∀ i, 0 ≤ i → i ≤ a → E i ⊓ Z (F * (t-i)) ≤ X) :
    len (X ⊓ E a) = r * F * (t*a - a^2/2) := by
  let f := fun i => len (E i ⊓ X) - r * F * (t*i - i^2/2)
  have hz : f 0 = 0 := by simp [f, h.e_zero]
  rw [inf_comm, ← sub_eq_zero, ← hz]
  change f a = f 0
  apply quadratic f (M := r * F / 2) ha
  intro i j hi hij hja
  have hjt := hja.trans hat
  have hit := hij.trans hjt
  have e := gap_e X (h.e_mono hij)
  rw [abs_le]
  dsimp only [f]
  constructor
  · have m := gap_mono_left (le_inf inf_le_left (hr j (hi.trans hij) hja)) (E i)
    rw [h.gap_rect hi hij hjt (hi.trans hij) hjt, e] at m
    linarith only [m]
  · have hm : E j ⊓ X ≤ E i ⊔ E j ⊓ Z (F * (t-i)) := by
      rw [inf_comm (E j) (Z _), ← sup_inf_assoc_of_le _ (h.e_mono hij)]
      exact le_inf (inf_le_right.trans (le_tri.mp hx i hi hit)) inf_le_left
    have m := gap_mono_left hm (E i)
    rw [e, gap_eq_sup, sup_comm (E i), sup_assoc, sup_idem, ← gap_eq_sup,
      h.gap_rect hi hij hjt hi hit] at m
    linarith only [m]

theorem len_cap (ha : 0 ≤ a) (hat : a ≤ t) :
    len (tri E Z F t ⊓ E a) = r * F * (t*a - a^2/2) :=
  h.cap_calc le_rfl ha hat (fun i _ _ => h.rect i)

theorem len_tri :
    len (tri E Z F t) = r * F * t^2/2 := by
  rw [← inf_eq_left.mpr h.tri_le, h.len_cap h.nonneg le_rfl]
  ring

theorem cap_le (ha : 0 ≤ a) (hat : a ≤ t) {Y : L}
    (hr : ∀ i, 0 < i → i ≤ a → E i ⊓ Z (F * (t-i)) ≤ Y) :
    tri E Z F t ⊓ E a ≤ Y := by
  have he : (tri E Z F t ⊓ Y) ⊓ E a = tri E Z F t ⊓ E a := by
    apply eq_of_len_eq (inf_le_inf inf_le_left le_rfl)
    rw [h.len_cap ha hat]
    apply h.cap_calc inf_le_left ha hat
    intro i hi ia
    rcases hi.eq_or_lt with rfl|hip
    · rw [h.e_zero, bot_inf_eq]; exact bot_le
    · exact le_inf (h.rect i) (hr i hip ia)
  rw [← he]
  exact inf_le_left.trans inf_le_right

theorem generated {Y : L}
    (hr : ∀ i, 0 < i → i ≤ t → E i ⊓ Z (F * (t-i)) ≤ Y) :
    tri E Z F t ≤ Y := by
  rw [← inf_eq_left.mpr h.tri_le]
  exact h.cap_le h.nonneg le_rfl hr

theorem mono {s} (hs : 0 ≤ s) (hst : s ≤ t) :
    tri E Z F s ≤ tri E Z F t :=
  (h.smaller hs hst).generated fun i _ _ =>
    (inf_le_inf le_rfl (h.z_mono
      (mul_le_mul_of_nonneg_left (sub_le_sub hst le_rfl) h.f_nn))).trans (h.rect i)

end Triangle

/-- Recognition of components by lengths. Used with jointly independent
packets `x`, subtriangles `y`, radix triangle `w`. -/
theorem component {ι : Type*} {s : Finset ι} {x y : ι → L} {w : L}
    (hx : len (s.sup x) = ∑ i ∈ s, len (x i))
    (hy : ∀ i ∈ s, y i ≤ w ⊓ x i)
    (hw : len w ≤ ∑ i ∈ s, len (y i))
    {i} (hi : i ∈ s) :
    y i = w ⊓ x i := by
  by_contra hn
  let z := fun i => w ⊓ x i
  have hlt : (∑ i ∈ s, len (y i)) < ∑ i ∈ s, len (z i) :=
    Finset.sum_lt_sum (fun i h => len_mono (hy i h))
      ⟨i, hi, strictMono_len (lt_of_le_of_ne (hy i hi) hn)⟩
  have hm : redundancy s z ≤ redundancy s x :=
    redundancy_mono (fun _ _ => inf_le_right)
  have he := len_mono (show s.sup z ≤ w from Finset.sup_le (fun _ _ => inf_le_left))
  unfold redundancy at hm
  linarith only [hx, hw, hlt, hm, he]

private theorem gap_change {X Y : L} (h : X ≤ Y) (H : L) :
    gap Y H - gap X H = len Y - len (X ⊔ Y ⊓ H) := by
  have e := len_val X (Y ⊓ H)
  rw [← inf_assoc, inf_eq_left.mpr h] at e
  rw [gap_eq, gap_eq]
  linarith

private theorem gap_final {W X B : L} (hw : X ≤ W) (hb : X ≤ B) (H : L) :
    gap W (B ⊔ H) ≤ gap W H - gap X H := by
  rw [gap_eq, gap_change hw H]
  apply sub_le_sub le_rfl
  exact len_mono (sup_le (le_inf hw (hb.trans le_sup_left))
    (inf_le_inf le_rfl le_sup_right))

/-- Two-cap estimate for Hermite overlap. `F` is the minimum frequency
factor; `F'` is a nearby upper bound. Level `t`; cap `E a`; other cut `H`
(used as second cap of age `t-a`). Radix at shift `s`, kernel `K`.
Expose only as much of `E` as needed at each step. Unrecovered length is
bounded by two errors: step size, and frequency oscillation times steps. -/
theorem Triangle.overlap (h : Triangle E Z r F t)
    {F' η s : ℝ} {n : ℕ} {H K : L}
    (hr : 0 ≤ r) (hf : F ≤ F') (hη : 0 < η) (hs : 0 ≤ s)
    (ha : (n+1 : ℝ) * η = a) (ht : s + a - η = t)
    (hcap : gap (tri E Z F t) H ≤ r * F * a^2/2)
    (hker : ∀ y, 0 < y → y ≤ a → len (E y ⊓ K) ≤ r * F' * s * y)
    (hdrop : ∀ x y, 0 ≤ x → y = x + η → s+y ≤ t →
      gap (tri E Z F (s+x) ⊔ tri E Z F (s+y) ⊓ H) K ≤ r * F * x^2/2) :
    gap (tri E Z F t) (E a ⊔ H) ≤
      r * F * a * η + n * (r * (F'-F) * s * a) := by
  let C := fun x => tri E Z F (s+x) ⊓ E x
  let δ := r * (F'-F) * s * a
  have step (x y : ℝ) (hx : 0 ≤ x) (he : y = x + η) (hyt : s+y ≤ t) :
      r * F * y^2/2 - r * F * x^2/2 - δ ≤ gap (C y) H - gap (C x) H := by
    have hxy : x < y := by linarith only [he, hη]
    have hy := hx.trans_lt hxy
    have hya : y ≤ a := by linarith only [hyt, ht, hη]
    have hy' := h.smaller (add_nonneg hs hy.le) hyt
    have hlen : len (C y) = r * F * ((s+y)*y - y^2/2) :=
      hy'.len_cap hy.le (le_add_of_nonneg_left hs)
    have hC : C x ≤ C y :=
      inf_le_inf (hy'.mono (add_nonneg hs hx) (add_le_add le_rfl hxy.le)) (h.e_mono hxy.le)
    rw [gap_change hC, hlen]
    have hg : gap (C x ⊔ C y ⊓ H) K ≤ r * F * x^2/2 :=
      (gap_mono_left (sup_le_sup inf_le_left (inf_le_inf inf_le_left le_rfl)) K).trans
        (hdrop x y hx he hyt)
    rw [gap_eq] at hg
    have hsub : C x ⊔ C y ⊓ H ≤ E y := (sup_le hC inf_le_left).trans inf_le_right
    have hk := (len_mono (inf_le_inf hsub le_rfl)).trans (hker y hy hya)
    have hd : r * (F'-F) * s * y ≤ δ :=
      mul_le_mul_of_nonneg_left hya (mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hf)) hs)
    linarith only [hg, hk, hd]
  have bound (i : ℕ) (hi : s + i*η ≤ t) :
      r * F * (i*η)^2/2 - i*δ ≤ gap (C (i*η)) H := by
    induction i with
    | zero => simpa using gap_nonneg (C 0) H
    | succ i ih =>
      push_cast at hi ⊢
      have hxy := step (i*η) ((i+1)*η) (by positivity) (by ring) hi
      linarith only [hxy, ih (by linarith only [hi, hη])]
  have he : s + n*η = t := by linarith only [ha, ht]
  have hb := bound n he.le
  have hw : C (n*η) ≤ tri E Z F t := by dsimp [C]; rw [he]; exact inf_le_left
  have hl : C (n*η) ≤ E a := inf_le_right.trans (h.e_mono (by linarith only [ha, hη]))
  refine (gap_final hw hl H).trans ((sub_le_sub hcap hb).trans ?_)
  have hnn := mul_nonneg (mul_nonneg hr h.f_nn) (sq_nonneg η)
  dsimp only [δ]
  rw [show (n:ℝ)*η = a - η by linarith only [ha]]
  linarith only [hnn]

end OAI.NumberTheory.BSD.SlotProof
