module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
public import OAI.NumberTheory.BSD.RADCOM.Cat.ForkTensor

/-!
# Crossing rank

The rank from a subobject into a quotient. We use it also when those
objects don't literally need to be constructed. The triangular matrix
formula (*) below is the engine driving the catalyst.

(*) Gain on (a b; 0 d) equals gain on a, plus gain on d, plus the
residual gain on b from kernel left by d into cokernel left by a.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Arr Ob Cut OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Length]

namespace Arr

/-- Rank gained by f from U modulo V. -/
def gain (f : C.Arr) (U V : C.Cut) : ℝ := gap (f.map U) V

theorem gain_cok (f : C.Arr) (U V : C.Cut) :
    f.gain U V = len (f.map U ⊔ V) - len V := by
  rw [gain, gap_eq]
  linarith only [len_val (f.map U) V]

theorem gain_ker (f : C.Arr) {U : C.Cut} (hu : U ≤ f.src.full) (V : C.Cut) :
    f.gain U V = len U - len (U ⊓ f.comap V) := by
  rw [gain, f.gap_map hu, gap_eq]

theorem gain_nonneg (f : C.Arr) (U V : C.Cut) : 0 ≤ f.gain U V :=
  gap_nonneg ..

theorem gain_le_len (f : C.Arr) (U V : C.Cut) : f.gain U V ≤ len U := by
  rw [gain, gap_eq]
  exact (sub_le_self _ (Cut.len_nonneg _)).trans (f.len_map_le U)

theorem gain_le_codom (f : C.Arr) (U : C.Cut) {V : C.Cut} (hv : V ≤ f.tgt.full) :
    f.gain U V ≤ f.tgt.rk - len V := by
  rw [gain_cok]
  exact sub_le_sub (len_mono (sup_le (f.map_le_full _) hv)) le_rfl

theorem zero_gain (X Y : C.Ob) (U V : C.Cut) : (X.zero Y).gain U V = 0 := by
  rw [gain_cok, map_zero_arr, bot_sup_eq, sub_self]

theorem gain_comp (f : C.Arr) (U : C.Cut) {b : C.Arr} (hb : f.tgt = b.src) (V : C.Cut) :
    (b ⊚ f).gain U V = f.gain U (b.comap V) := by
  rwₒ [gain, map_comp, b.gap_map]
  rfl

theorem gain_cross (f a : C.Arr) {b : C.Arr} (hb : f.tgt = b.src) :
    f.gain a.im b.ker = len (b ⊚ f ⊚ a) := by
  rwₒ [gain, ← b.len_map, ← im_comp, ← im_comp]
  rfl

end Arr

namespace Fork

variable (s : C.Fork)

theorem rk_total : s.total.rk = s.left.rk + s.right.rk := by
  simpa only [s.tgt_i0, s.src_i0, s.tgt_p1] using s.shortExact0.rk_eq

theorem len_split {U : C.Cut} (hu : U ≤ s.total.full) :
    len U = len (s.p1.map U) + len (s.i0.comap U) := by
  rwₒ [s.mono_i0.len_comap, s.im_i0, ← s.ker_p1, inf_comm, len_map_add]

theorem len_box {U V : C.Cut} (hu : U ≤ s.left.full) (hv : V ≤ s.right.full) :
    len (s.box U V) = len U + len V := by

  rwₒ [s.len_split, s.map_p1_box, s.comap_i0_box, inf_of_le_left hv, inf_of_le_left hu, add_comm]

theorem gain_tri (t : C.Fork) {a b d : C.Arr}
    (ha : a :ₒ s.left ⟶ t.left) (hb : b :ₒ s.right ⟶ t.left) (hd : d :ₒ s.right ⟶ t.right)
    {U U' V V' : C.Cut} (hu : U ≤ s.left.full) (hu' : U' ≤ s.right.full) :
    (s.mat t a b (s.left.zero t.right) d).gain (s.box U U') (t.box V V') =
      a.gain U V + d.gain U' V' + b.gain (U' ⊓ d.comap V') (a.map U ⊔ V) := by
  let K := s.box U U' ⊓ (s.mat t a b (s.left.zero t.right) d).comap (t.box V V')
  have hk : K ≤ s.total.full := inf_le_left.trans (s.box_le_full ..)
  have zip {x y : C.El} (hx : x ∈ s.left.full) (hy : y ∈ s.right.full) :
      s.zip x y ∈ K ↔ (x ∈ U ∧ y ∈ U') ∧ a x + b y ∈ V ∧ d y ∈ V' := by
    unfold K
    rwₒ [mem_inf, s.zip_mem_box hx hy, mem_comap, src_mat, and_iff_right (s.zip_mem x y),
      mat_zip, zero_apply, zero_add, t.zip_mem_box]
  have fst : s.i0.comap K = U ⊓ a.comap V := by
    apply le_antisymm
    · intro x hx
      obtain ⟨hx, h⟩ := mem_comap.mp hx
      rw [s.src_i0] at hx
      rw [← s.zip_zero_right, zip hx (by wt), map_zero, add_zero] at h
      exact ⟨h.1.1, mem_comap.mpr ⟨by wt, h.2.1⟩⟩

    · intro x hx
      have hx' := hu hx.1
      refine mem_comap.mpr ⟨by wt, ?_⟩
      rw [← s.zip_zero_right, zip hx' (by wt), map_zero, add_zero, map_zero]
      exact ⟨⟨hx.1, by wt⟩, (mem_comap.mp hx.2).2, by wt⟩
  have snd : s.p1.map K = U' ⊓ d.comap V' ⊓ b.comap (a.map U ⊔ V) := by
    apply le_antisymm
    · intro y h0
      obtain ⟨z, hz, rfl⟩ := mem_map.mp h0
      obtain ⟨x, hx, y, hy, rfl⟩ := s.exists_zip (hk hz)
      rw [s.p1_zip, id_apply hy]
      obtain ⟨⟨hx',hy'⟩, hxy, hdy⟩ := (zip hx hy).mp hz
      refine ⟨⟨hy', mem_comap.mpr ⟨by wt, hdy⟩⟩, mem_comap.mpr ⟨by wt, ?_⟩⟩
      exact mem_sup.mpr ⟨_, neg_mem (a.mem_map_of_mem hx'), _, hxy, neg_add_cancel_left ..⟩
    · intro y hy
      have hy' := hu' hy.1.1
      obtain ⟨u,hu0,v,hv,e⟩ := mem_sup.mp (mem_comap.mp hy.2).2
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hu0
      refine mem_map.mpr ⟨s.zip (-x) y, (zip (by wt) hy').mpr
        ⟨⟨neg_mem hx, hy.1.1⟩, ?_, (mem_comap.mp hy.1.2).2⟩, ?_⟩
      · rwa [map_neg, ← e, neg_add_cancel_left]
      · rw [s.p1_zip, id_apply hy']

  rwₒ [gain_ker, s.len_box, gain_ker, gain_ker, gain_ker]
  rw [s.len_split hk, fst, snd]
  ring

end Fork

namespace Arr
variable {U V : C.Cut}

theorem gain_square {f g i j : C.Arr} (h : g ⊚ i = j ⊚ f)
    (t : f.tgt = j.src) (m : j.Mono) (U : C.Cut) (hv : V ≤ j.src.full) :
    g.gain (i.map U) (j.map V) = f.gain U V := by
  rwₒ [gain, ← map_comp, h, map_comp, j.gap_map, m.comap_map hv]
  rfl

variable [C.Tensor]

def boost (X : C.Ob) (f : C.Arr) : C.Arr :=
  (X*X).twice.mat (X*X).twice (f * X.id) (X.swap X)
    ((X*X).twice.left.zero (X*X).twice.right) (f * X.id)

omit [C.Length] in
theorem boost_on (X : C.Ob) (f : C.Arr) :
    boost X f :ₒ X*X*(1 ⊞ 1) ⟶ X*X*(1 ⊞ 1) := by unfold boost; wt

variable [C.Rectangle] [C.ProductLength]

theorem gain_mul (f : C.Arr) (hu : U ≤ f.src.full) (hv : V ≤ f.tgt.full) (X : C.Ob) :
    (f * X.id).gain (U * X.full) (V * X.full) = f.gain U V * X.rk := by
  rwₒ [gain, map_mul_id, gap_mul_right (f.map_le_full _) hv le_rfl]
  rfl

variable [C.PureRects]
variable {X : C.Ob} {f : C.Arr}

theorem gain_swap (hu : U ≤ X.full) (hv : V ≤ X.full) :
    (X.swap X).gain (U * X.full) (V * X.full) = len U * (X.rk - len V) := by
  rwₒ [gain, map_swap_mul, gap_eq, inf_comm, exchange hv hu,
    Cut.len_mul le_rfl hu, Cut.len_mul hv hu, len_full]
  ring

theorem gain_boost (hf : f :ₒ X ⟶ X) (hu : U ≤ X.full) (hv : V ≤ X.full) :
    (boost X f).gain
      (U * X.full * (1 ⊞ 1 : C.Ob).full)
      (V * X.full * (1 ⊞ 1 : C.Ob).full) =
    2 * X.rk * f.gain U V +
      (len U - f.gain U V) * (X.rk - len V - f.gain U V) := by
  have hu' := mul_le_full hu (le_refl X.full)
  have hv' := mul_le_full hv (le_refl X.full)
  have hr : f.comap V ≤ X.full := by wt
  have hz : f.map U ≤ X.full := by wt
  have er : len (U ⊓ f.comap V) = len U - f.gain U V := by
    rwₒ [gain_ker, sub_sub_cancel]
  have ez : len (f.map U ⊔ V) = f.gain U V + len V := by
    rw [gain_cok, sub_add_cancel]
  rwₒ [boost, ← twice_box hu', ← twice_box hv', Fork.gain_tri,
    gain_mul, comap_mul_id, map_mul_id, ← inf_mul_cut hu hr le_rfl, ← sup_mul_cut,
    gain_swap (inf_le_left.trans hu) (sup_le hz hv), er, ez]
  ring

end Arr

namespace Arr

/-- Gain reaches the smaller of source length / target colength,
up to δ times rank of the host. -/
def Adequate (f : C.Arr) (X : C.Ob) (U V : C.Cut) (δ : ℝ) : Prop :=
  min (len U) (X.rk - len V) - f.gain U V ≤ δ * X.rk

def boostRate (n : ℕ) : ℝ := 2 / (n+2 : ℝ)

theorem boostRate_small {δ : ℝ} (h : 0 < δ) : ∃ n, boostRate n ≤ δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ)
  refine ⟨n, (div_le_iff₀ (by positivity : 0 < (n:ℝ)+2)).mpr ?_⟩
  linarith [(div_lt_iff₀ h).mp hn]

variable {X Y : C.Ob} {f : C.Arr} {U V : C.Cut} {δ : ℝ}

theorem adequate_start (f : C.Arr) (X : C.Ob) (U V : C.Cut) :
    f.Adequate X U V (boostRate 0) := by
  unfold Adequate
  rw [show boostRate 0 = 1 by norm_num [boostRate], one_mul]
  exact (sub_le_self _ (gain_nonneg ..)).trans
    ((min_le_right ..).trans (sub_le_self _ V.len_nonneg))

theorem Adequate.mono (h : f.Adequate X U V δ) {ε : ℝ} (k : δ ≤ ε) :
    f.Adequate X U V ε :=
  LE.le.trans h (mul_le_mul_of_nonneg_right k X.rk_nonneg)

theorem Adequate.transport (h : f.Adequate X U V δ)
    (hf : f :ₒ X ⟶ X) (hu : U ≤ X.full) (hv : V ≤ X.full)
    {i g : C.Arr} (hi : i :ₒ X ⟶ Y) (ki : i.Iso) (e : g ⊚ i = i ⊚ f) :
    g.Adequate Y (i.map U) (i.map V) δ := by
  have hr := ki.rk_eq
  rw [hi.src, hi.tgt] at hr
  unfold Adequate
  rwₒ [ki.mono.len_map, ki.mono.len_map, gain_square e _ ki.mono, ← hr]
  exact h

variable [C.Tensor] [C.Rectangle] [C.ProductLength]

private theorem min_scaled (a b c : ℝ) (hc : 0 ≤ c) :
    min (a*c) (b*c) = min a b * c := by
  rcases le_total a b with h|h
  · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_right h hc)]
  · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_right h hc)]

theorem Adequate.mul (h : f.Adequate X U V δ)
    (hf : f :ₒ X ⟶ X) (hu : U ≤ X.full) (hv : V ≤ X.full) (Y : C.Ob) :
    (f * Y.id).Adequate (X * Y) (U * Y.full) (V * Y.full) δ := by
  unfold Adequate
  rwₒ [Cut.len_mul hu le_rfl, Cut.len_mul hv le_rfl, len_full, rk_mul,
    gain_mul, ← sub_mul, min_scaled _ _ _ Y.rk_nonneg, ← sub_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h Y.rk_nonneg

private theorem boost_bound {n : ℕ} {d s t r : ℝ}
    (hd : 0 ≤ d) (hs : d ≤ s) (ht : d ≤ t) (hr : 0 ≤ r)
    (h : d ≤ boostRate n * r) :
    d * (r*2) - s*t ≤ boostRate (n+1) * (r*(r*2)) := by
  rw [boostRate, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
  rw [boostRate, Nat.cast_add, Nat.cast_one, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have k := mul_le_mul hs ht hd (hd.trans hs)
  have k' := mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ (n:ℝ)+3)
  rcases le_total (2*r) (d*((n:ℝ)+3)) with e|e
  · linarith only [k', mul_le_mul_of_nonneg_right e hd, mul_le_mul_of_nonneg_right h hr]
  · linarith only [mul_le_mul_of_nonneg_right e hr, k',
      mul_nonneg (mul_nonneg hd hd) (by positivity : 0 ≤ (n:ℝ)+3)]

theorem Adequate.step [C.PureRects] {n : ℕ}
    (h : f.Adequate X U V (boostRate n))
    (hf : f :ₒ X ⟶ X) (hu : U ≤ X.full) (hv : V ≤ X.full) :
    (boost X f).Adequate (X*X*(1 ⊞ 1))
      (U * X.full * (1 ⊞ 1 : C.Ob).full)
      (V * X.full * (1 ⊞ 1 : C.Ob).full)
      (boostRate (n+1)) := by
  have hd : 0 ≤ min (len U) (X.rk - len V) - f.gain U V := by
    apply sub_nonneg.mpr
    rwₒ [← hf.tgt]

    exact le_min (gain_le_len ..) (gain_le_codom f U (by wt))
  have k := boost_bound hd
    (sub_le_sub (min_le_left ..) le_rfl)
    (sub_le_sub (min_le_right ..) le_rfl)
    X.rk_nonneg h
  unfold Adequate
  have hr := X.rk_nonneg
  rw [gain_boost hf hu hv,
    Cut.len_mul (mul_le_full hu le_rfl) le_rfl,
    Cut.len_mul (mul_le_full hv le_rfl) le_rfl,
    Cut.len_mul hu le_rfl, Cut.len_mul hv le_rfl,
    len_full, len_full, rk_mul, rk_mul, rk_plus, rk_one, one_add_one_eq_two,
    mul_assoc (len U), mul_assoc (len V), mul_assoc X.rk, ← sub_mul,
    min_scaled _ _ _ (by positivity)]
  linarith only [k]

end Arr
end OAI.NumberTheory.BSD.RADCOM.Sheet
