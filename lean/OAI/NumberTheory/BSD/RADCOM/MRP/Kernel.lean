module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Match

/-!
# Cheap kernel projector

1. Basic table API of images, kernels and projectors.
2. For any x, let f match im(x) modulo ker(x) at full rank. Then
   t=fx preserves ker(x) (indeed kills it) and induces an
   automorphism on a complementary summand.
3. Dyadic descent: if t*y*r=y and t,ty are cheap then y cheap.
   We use a two-by-two recursion to reduce the relative rank.
4. For cheap x we can get cheap f after amplification.
   Thus t is cheap, hence the support projector y is cheap by
   dyadic descent. So 1-y is a cheap projector onto the kernel of x.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.MRP
open Sheet Sheet.Arr Sheet.Ob OAI.NumberTheory.HeckeWeil.AR Pack

universe u
variable {C : Sheet} [C.Tensor] {I : Type u}
variable {P : Pack C I} {U V : I → I → C.Cut}

namespace Table

def im (x : Table P) (i j : I) : C.Cut := (x.arr i j).im
def ker (x : Table P) (i j : I) : C.Cut := (x.arr i j).ker

def Project (p : Table P) (U : I → I → C.Cut) : Prop :=
  ∀ i j, (p.arr i j).ProjOn (P.obj i j) (U i j)

theorem project_one (P : Pack C I) : (1 : Table P).Project P.full :=
  fun _ _ => projOn_id _

theorem im_le_full (x : Table P) : x.im ≤ P.full := by
  intro i j; unfold im; wt

theorem ker_le_full (x : Table P) : x.ker ≤ P.full := by
  intro i j; unfold ker; wt

theorem im_mul_le (x y : Table P) : (x*y).im ≤ x.im :=
  fun _ _ => im_comp_le_im _ _

theorem ker_le_ker_mul (x y : Table P) : y.ker ≤ (x*y).ker :=
  fun _ _ => ker_le_ker_comp _ _

theorem arr_rest (p : Table P) (i j : I) : (1-p).arr i j = (p.arr i j).rest := by
  rw [arr_sub, arr_one, rest, src_arr]

variable {x p q : Table P}

theorem Project.le_full (hp : p.Project U) : U ≤ P.full :=
  fun i j => (hp i j).le_full

theorem Project.im (hp : p.Project U) : p.im = U :=
  funext fun i => funext fun j => (hp i j).im

theorem Project.sq (hp : p.Project U) : p*p = p :=
  Table.ext fun i j => (hp i j).idem

theorem Project.mul_eq (hp : p.Project U) (h : x.im ≤ U) : p*x = x :=
  Table.ext fun i j =>
    ((hp i j).toProj.comp_eq_iff (x.tgt_arr i j)).mpr ((h i j).trans (hp i j).im.ge)

theorem Project.eq_mul (hp : p.Project U) (h : p.ker ≤ x.ker) : x*p = x :=
  Table.ext fun i j => ((hp i j).toProj.eq_comp_iff (x.src_arr i j)).mpr (h i j)

theorem Project.rest (hp : p.Project U) : (1-p).Project p.ker := by
  intro i j
  rw [arr_rest]
  exact (hp i j).toProj.rest_ker

theorem Project.mul_of_le (hp : p.Project U) (hq : q.Project V) (h : U ≤ V) :
    (p*q).Project U :=
  fun i j => (hp i j).comp_of_le (hq i j) (h i j)

theorem project_exists (h : U ⊓ V = ⊥) (k : U ⊔ V = P.full) :
    ∃ p : Table P, p.Project U ∧ p.ker = V := by
  have hd (i j) : Disjoint (U i j) (V i j) :=
    disjoint_iff.mpr (congrFun (congrFun h i) j)
  have hs (i j) : U i j ⊔ V i j = (P.obj i j).full :=
    congrFun (congrFun k i) j
  exact ⟨mk (fun i j => (P.obj i j).project (U i j) (V i j)) (by wt),
    fun i j => projOn_project (hd i j) (hs i j),
    funext fun i => funext fun j => ker_project (hd i j) (hs i j)⟩

section
variable [C.Rectangle]

theorem im_rise (Q : Pack C I) (x : Table P) : (rise Q x).im = P.amp Q x.im :=
  funext fun i => funext fun j => im_grow Q (x.on i j)

theorem ker_rise [C.FlatRects] (Q : Pack C I) (x : Table P) :
    (rise Q x).ker = P.amp Q x.ker :=
  funext fun i => funext fun j => ker_grow Q (x.on i j)

theorem Project.rise (hp : p.Project U) (Q : Pack C I) :
    (rise Q p).Project (P.amp Q U) :=
  fun i j => projOn_grow Q (hp i j)
end

variable [C.Length]

theorem balance (x : Table P) (i j : I) :
    len (x.im i j) = (P.obj i j).rk - len (x.ker i j) := by
  rw [← x.src_arr]
  exact eq_sub_of_add_eq ((x.arr i j).len_add_ker)

variable [C.Ranked]

theorem exists_inverse (h : P.full ≤ x.im) : ∃ r, x*r = 1 := by
  refine ⟨mk (fun i j => (x.arr i j).inv) (by wt), ?_⟩
  apply Table.ext
  intro i j
  have e : (x.arr i j).Epi := by
    unfold Epi
    rw [tgt_arr]
    exact le_antisymm (x.im_le_full i j) (h i j)
  rw [arr_mul, arr_mk, (e.iso_of_le (by simp)).comp_inv, tgt_arr, arr_one]

theorem Hit.complement {f : Table P} (h : f.Hit x.im x.ker) :
    (f*x).im ⊓ x.ker = ⊥ ∧ (f*x).im ⊔ x.ker = P.full := by
  constructor
  · funext i j
    have hd := (gain_full_iff (by unfold im; wt)).mp (h i j)
    change (f.arr i j ⊚ x.arr i j).im ⊓ x.ker i j = ⊥
    rw [im_comp, ← map_inf_comap]
    change (f.arr i j).map (x.im i j ⊓ _) = ⊥
    rw [hd.eq_bot, map_bot]
  · funext i j
    apply eq_of_len_eq (sup_le ((f*x).im_le_full i j) (x.ker_le_full i j))
    have hh := h i j
    rw [x.balance, gain_cok, sub_left_inj] at hh
    rw [im, arr_mul, im_comp]
    exact hh

theorem split_support {t : Table P} (h : U ≤ t.ker)
    (hd : t.im ⊓ U = ⊥) (hs : t.im ⊔ U = P.full) :
    ∃ y r : Table P, (1-y).Project U ∧ t*y = t ∧ t*r = y := by
  obtain ⟨y, hy, hk⟩ := project_exists hd hs
  have yt : y*t = t := hy.mul_eq le_rfl
  have ty : t*y = t := hy.eq_mul (hk.le.trans h)
  let z := t + (1-y)
  have yz : y*z = t := by simp [z, mul_add, yt, mul_sub, hy.sq]
  have zy : z*y = t := by simp [z, add_mul, ty, sub_mul, hy.sq]
  have zp : z*(1-y) = 1-y := by
    rw [mul_sub, mul_one, zy, add_sub_cancel_left]
  have hp : (1-y).Project U := hk ▸ hy.rest
  have epi : P.full ≤ z.im := by
    rw [← hs, ← hp.im, ← zp, ← zy]
    exact sup_le (im_mul_le _ _) (im_mul_le _ _)
  obtain ⟨r, hr⟩ := exists_inverse epi
  exact ⟨y, r, hp, ty, by rw [← yz, mul_assoc, hr, mul_one]⟩

theorem Hit.split {f : Table P} (h : f.Hit x.im x.ker) :
    ∃ y r : Table P, (1-y).Project x.ker ∧ f*x*y = f*x ∧ f*x*r = y :=
  split_support (ker_le_ker_mul _ _) h.complement.1 h.complement.2

end Table

/-! ## The dyadic step -/

namespace Table

/-- Dyadic operation, preserving the relation t*y*r=y
if t and r are replaced by (doubled) powers. -/
def foldPair (t y r : Table P) : Table (P*bit) :=
  block y (y*r) (t*y) y

variable {t y r : Table P}

theorem foldPair_relation (h : t*y*r = y) :
    rise bit (t*t) * foldPair t y r * rise bit (r*r) = foldPair t y r := by
  have e : rise bit t * foldPair t y r * rise bit r = foldPair t y r := by
    simp [foldPair, rise_bit, h, ← mul_assoc t y r, mul_assoc t (t*y) r]
  rw [map_mul, map_mul, ← mul_assoc, mul_assoc (rise bit t) (rise bit t),
    mul_assoc (rise bit t) _ (rise bit r), e, e]

theorem foldPair_product (h : t*y*r = y) :
    rise bit (t*t) * foldPair t y r =
      block (t*(t*y)) (t*y) (t*t*(t*y)) (t*(t*y)) := by
  have : t*(y*r) = y := by rw [← mul_assoc, h]
  simp [foldPair, rise_bit, mul_assoc, this]

variable [C.Length] [C.Rectangle] [C.ProductLength]

/-- Folding halves relative rank. -/
theorem SmallRank.foldPair {δ : ℝ} (hy : y.SmallRank δ) (h : t*y*r = y) :
    (foldPair t y r).SmallRank (δ/2) := by
  have e : Table.foldPair t y r = block 1 0 t 1 * (shear y - 1) * block 0 0 1 r := by
    rw [← block_one, shear, block_sub_block]
    simp [Table.foldPair, h]
  intro i j
  rw [e, arr_mul, arr_mul, arr_sub, arr_one, rk_obj_mul, rk_obj_bit]
  apply (len_comp_le_left ..).trans
  apply (len_comp_le_right ..).trans
  rw [len_shear_sub, mul_comm _ 2, ← mul_assoc, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact hy i j

end Table

open Table

def dyadicScale : Scale where
  v n := 1 / 2 ^ n
  c n := 202 ^ n
  small {ε} h := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1/ε) (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, (div_le_iff₀ (by positivity)).mpr ((div_le_iff₀' h).mp hn.le)⟩
  nonneg _ := by positivity

variable [C.Length] [C.Rectangle] [C.ProductLength] [C.Ranked] [Fintype I] {b ε : ℝ}

namespace Fee
variable (F : Fee C I b)
variable {t y r : Table P}

theorem s_foldPair (t y r : Table P) :
    F.s y ≤ F.s (foldPair t y r) + 2 * F.s (t*y) := by
  have e : block y (y*r) 0 y = foldPair t y r - block 0 0 (t*y) 0 := by simp [foldPair]
  apply (F.s_tri y (y*r)).trans
  rw [e]
  exact (F.s_sub ..).trans (add_le_add le_rfl (F.s_entry10 _))

theorem s_foldPair_product (h : t*y*r = y)
    {c : ℝ} (ht : F.s t ≤ c) (hk : F.s (t*y) ≤ c) :
    F.s (rise bit (t*t) * foldPair t y r) ≤ 200 * c := by
  rw [foldPair_product h]
  apply (F.s_block ..).trans
  linarith only [ht, hk, F.s_nonneg t, F.s_mul t t, F.s_mul t (t*y), F.s_mul (t*t) (t*y)]

variable [Nonempty I]

theorem descent (h : t*y*r = y) {δ c : ℝ} (hδ : 0 ≤ δ) (hy : y.SmallRank δ)
    (ht : F.s t ≤ c) (hk : F.s (t*y) ≤ c) (n : ℕ) :
    F.s y ≤ 202 ^ n * c + Real.sqrt (δ / 2 ^ n) := by
  induction n generalizing P δ c with
  | zero =>
    simp only [pow_zero, one_mul, div_one]
    exact (F.s_le_sqrt y hδ hy).trans (le_add_of_nonneg_left ((F.s_nonneg t).trans ht))
  | succ n ih =>
    have hc : 0 ≤ c := (F.s_nonneg t).trans ht
    have ht' : F.s (rise bit (t*t)) ≤ 200*c := by
      rw [F.s_rise live_bit]
      linarith only [ht, hc, F.s_mul t t]
    have k := ih (foldPair_relation h) (by positivity) (hy.foldPair h) ht'
      (F.s_foldPair_product h ht hk)
    apply (F.s_foldPair t y r).trans
    rw [pow_succ, pow_succ', ← div_div]
    have v : c ≤ 202 ^ n * c := le_mul_of_one_le_left hc (one_le_pow₀ (by norm_num))
    linarith only [k, hk, v]

theorem dyadic (hε : 0 < ε) (h : t*y*r = y)
    (ht : F.s t ≤ dyadicScale.cap ε) (hk : F.s (t*y) ≤ dyadicScale.cap ε) :
    F.s y ≤ ε := by
  obtain ⟨n, hn⟩ := dyadicScale.bound hε le_rfl
  exact (F.descent h zero_le_one y.smallRank_one ht hk n).trans hn

end Fee

/-! ## Kernel projector -/

def kernelCap (ε : ℝ) : ℝ :=
  min (matchScale.cap (dyadicScale.cap ε / 12)) (dyadicScale.cap ε / 12)

theorem kernelCap_pos (hε : 0 < ε) : 0 < kernelCap ε := by
  have k : 0 < dyadicScale.cap ε / 12 := div_pos (dyadicScale.cap_pos hε) (by norm_num)
  exact lt_min (matchScale.cap_pos k) k

namespace Fee
variable (F : Fee C I b)

/-- After amplification, can project onto cuts U with shear cost at most ε. -/
def Can (P : Pack C I) (U : I → I → C.Cut) (ε : ℝ) : Prop :=
  ∃ Q : Pack C I, Q.Live ∧
    ∃ p : Table (P*Q), p.Project (P.amp Q U) ∧ F.s p ≤ ε

variable [Nonempty I] [C.PureRects] [C.Ab] [C.Catalytic] [Halves C]

theorem kernel (hε : 0 < ε) (hb : b ≤ kernelCap ε) (hp : P.Live)
    (x : Table P) (hx : F.s x ≤ kernelCap ε) :
    F.Can P x.ker ε := by
  have k : 0 < dyadicScale.cap ε / 12 := div_pos (dyadicScale.cap_pos hε) (by norm_num)
  obtain ⟨Q, hq, f, hf, hs⟩ := F.match_cuts k (le_min_iff.mp hb).1 hp
    x.im_le_full x.ker_le_full x.balance

  rw [← im_rise, ← ker_rise] at hf
  obtain ⟨y, r, hy, hty, htr⟩ := hf.split
  rw [ker_rise] at hy
  refine ⟨Q, hq, 1-y, hy, (F.s_sub ..).trans ?_⟩
  have ht : F.s (f*rise Q x) ≤ dyadicScale.cap ε := by
    apply (F.s_mul ..).trans
    rw [F.s_rise hq]
    linarith only [hs, (le_min_iff.mp hx).2]
  rw [F.s_one, zero_add]
  exact F.dyadic (r := r) hε (by rw [hty, htr]) ht (by rw [hty]; exact ht)

end Fee
end OAI.NumberTheory.BSD.RADCOM.MRP
