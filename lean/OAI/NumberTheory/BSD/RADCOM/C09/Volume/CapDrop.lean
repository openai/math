module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.CapTools
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi

/-!
# Capacity change at a projected layer
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet Ob Cut Arr OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Strict] {A B : W.C.Ob} {x y u v z : W.G.Cut}

/-- Image in the quotient by a first-factor cut. -/
def outMap (W : Coh) (A B : W.C.Ob) (x : W.G.Cut) : W.G.Arr :=
  (W.η.ob A).proj x * (W.η.ob B).id

lemma Reg.out_integral (hx : W.Reg A x) (b : W.Bundle B) :
    W.Integral (A*B) (W.post A x * B) (W.outMap A B x) :=
  hx.integral_proj.mul (W.integral_id b)

omit [W.Strict] in
lemma outMap_rect (W : Coh) {A B : W.C.Ob} {u v : W.G.Cut}
    (x : W.G.Cut) (hu : u ≤ (W.η.ob A).full) (hv : v ≤ (W.η.ob B).full) :
    (W.outMap A B x).map (u*v) = ((W.η.ob A).proj x).map u * v :=
  Arr.map_mul_id (by rwa [Ob.src_proj]) hv

omit [W.Strict] in
lemma Reg.out_ker (hx : W.Reg A x) (B : W.C.Ob) :
    (W.outMap A B x).ker = x * (W.η.ob B).full := by
  rw [outMap, ker_mul_id, Ob.ker_proj hx.le]

variable [W.Metric]

lemma Reg.out_drop (hx : W.Reg A x) (b : W.Bundle B) (z t) :
    W.cap (A*B) z t - W.cap (A*B) (z ⊓ x*(W.η.ob B).full) t ≤
      W.cap (W.post A x*B) ((W.outMap A B x).map z) t := by
  rw [← hx.out_ker, sub_le_iff_le_add']
  exact (hx.out_integral b).cap_le z t

section
variable [W.TiltCompat] [TensorPressureTheory]

/-- Project the layer on the left; on the right use y adjusted by the
rectangle increment. -/
lemma Reg.out_layer (hx : W.Reg A x) (hu : W.Reg A u) (l : x ≤ u) (hy : W.Host B y)
    (h : z ≤ u * (W.η.ob B).full) (r : z ≤ (W.η.ob A).cross (W.η.ob B) x y) (t : ℝ) :
    W.cap (A*B) z t - W.cap (A*B) (z ⊓ x*(W.η.ob B).full) t ≤
      ∫ s, W.cap B y (t+s) ∂(W.slope (W.cell A x u)).μ := by
  have k := le_inf h r
  rw [mul_inf_cross hu.le hx.le le_rfl hy.le,
    inf_eq_right.mpr l, inf_eq_right.mpr hy.le] at k
  have m := (W.outMap A B x).map_mono k
  rw [map_sup, ← hx.out_ker, map_ker, bot_sup_eq, W.outMap_rect x hu.le hy.le] at m
  rw [hx.slope_cell_as_pre hu l,
    ← (hx.integral_proj.reg_map hu).cap_mul_left hy]
  exact (hx.out_drop hy.bundle z t).trans
    ((hx.bundle_post.mul hy.bundle).cap_mono m t)

/-- Clear projection: used in the internal-block comparison. -/
lemma Clear.out_compare (hx : W.Clear A x) (hy : W.Host B y)
    (h : z ≤ (W.η.ob A).full * y) {s t} (l : s ≤ t) :
    W.cap (A*B) z t - W.cap (A*B) (z ⊓ x*(W.η.ob B).full) t ≤
      W.r A * W.cap B y s + (t-s) * (len z - len (z ⊓ x*(W.η.ob B).full)) := by
  let M := (W.outMap A B x).map z
  have m : M ≤ (W.η.ob (W.post A x)).full * y := by
    refine ((W.outMap A B x).map_mono h).trans ?_
    rw [W.outMap_rect x le_rfl hy.le, hx.reg.eta_post]
    exact mul_le_mul' (by wt) le_rfl
  have e : len M = len z - len (z ⊓ x*(W.η.ob B).full) := by
    rw [← hx.reg.out_ker]
    apply Arr.len_map
    rw [(hx.reg.out_integral hy.bundle).on.src, W.η.ob_mulT]
    exact h.trans (mul_le_full le_rfl hy.le)
  refine (hx.reg.out_drop hy.bundle z t).trans ?_
  have b := hx.reg.bundle_post.mul hy.bundle
  have low := b.cap_mono m s
  rw [hx.neutral_post.clear_full.cap_mul hy] at low
  rw [← e]
  have size : len (W.η.ob (W.post A x)).full ≤ W.r A := by
    change W.r _ ≤ _
    rw [hx.reg.r_post]
    exact sub_le_self _ x.len_nonneg
  have high := low.trans (mul_le_mul_of_nonneg_right size (hy.bundle.cap_nonneg ..))
  linarith only [high, b.antitone_sub_cap M l]

end

lemma Reg.cap_image_le (hx : W.Reg A x) (hu : W.Reg A u) (l : x ≤ u) {t c}
    (h : ∀ v, W.Reg A v → x ≤ v → v ≤ u →
      W.deg A v + t * len v ≤ c + (W.deg A x + t * len x)) :
    W.cap (W.post A x) (((W.η.ob A).proj x).map u) t ≤ c := by
  rw [← hx.eta_proj, hx.cap_post_proj hu l, hx.H_cell hu l, sub_le_iff_le_add]
  refine (hx.segment hu l).H_le_iff.mpr ?_
  rintro v ⟨r,vl,vu⟩
  simpa only [Deg.score, D_deg, neg_mul, sub_neg_eq_add] using h v r vl vu

lemma Reg.cap_image (hx : W.Reg A x) (hu : W.Reg A u) (l : x ≤ u) (t) :
    W.cap (W.post A x) (((W.η.ob A).proj x).map u) t ≤
      W.cap A u t - (W.deg A x + t * len x) :=
  hx.cap_image_le hu l fun _ r _ k => by rw [sub_add_cancel]; exact r.le_cap k t

/-- Project modulo an optimizer on the intersection with a clear slot.
The image still has nonpositive slopes. -/
lemma Reg.cap_image_zero (hx : W.Reg A x) (hu : W.Reg A u) (hy : W.Clear A y)
    (l : x ≤ u ⊓ y) {t} (ht : 0 ≤ t)
    (e : W.deg A x + t * len x = W.cap A (u ⊓ y) t) :
    W.cap (W.post A x) (((W.η.ob A).proj x).map u) 0 = 0 := by
  refine le_antisymm (hx.cap_image_le hu (l.trans inf_le_left) ?_)
    (hx.bundle_post.cap_nonneg ..)
  intro v r vl vu
  have a := hy.neutral.le_deg_inf r hy.reg
  rw [hy.eq] at a
  have b := (r.inf hy.reg).le_cap (inf_le_inf vu (le_refl y)) t
  linarith only [a,b,e,mul_le_mul_of_nonneg_left
    (len_mono (le_inf vl (l.trans inf_le_right))) ht]

variable [W.TiltCompat] [TensorPressureTheory]

/-- In a two-rectangle sum, the rectangle with smaller left factor
has zero capacity even after projecting by the clear right slot.
Therefore it does not increase capacity over the other rectangle. -/
lemma cap_two (hu : W.Host A u) (hv : W.Host B v) (hx : W.Host A x) (l : x ≤ u)
    (hy : W.Clear B y)
    (h : z ≤ x*v ⊔ u*(v ⊓ y)) {t}
    (low : W.cap A x t ≤ 0) :
    W.cap (A*B) z t ≤ W.cap (A*B) (u * (v ⊓ y)) t := by
  let f := (W.η.ob A).id * (W.η.ob B).proj y
  have i := (W.integral_id hu.bundle).mul hy.reg.integral_proj
  have k : f.ker = (W.η.ob A).full * y := by rw [ker_id_mul, Ob.ker_proj hy.le]
  have kz : z ⊓ f.ker ≤ u * (v ⊓ y) := by
    refine (inf_le_inf (h.trans (sup_le (mul_le_mul' l le_rfl)
      (mul_le_mul' le_rfl inf_le_left))) le_rfl).trans ?_
    rw [k, mul_inf_mul_cut hu.le le_rfl hv.le hy.le, inf_eq_left.mpr hu.le]
  have z' : z ≤ x*v ⊔ f.ker := by
    rw [k]
    exact h.trans (sup_le_sup le_rfl (mul_le_mul' hu.le inf_le_right))
  have im : f.map z ≤ x * (W.η.ob (W.post B y)).full := by
    refine (f.map_mono z').trans ?_
    rw [map_sup, map_ker, sup_bot_eq, map_id_mul hx.le (by rw [Ob.src_proj]; exact hv.le),
      hy.reg.eta_post]
    exact mul_le_mul' le_rfl (by wt)
  have lim := i.right.cap_mono im t
  have e := hy.neutral_post.clear_full
  rw [e.toHost.cap_swap hx, e.cap_mul hx] at lim
  exact (i.cap_le z t).trans ((add_le_of_nonpos_right
    (lim.trans (mul_nonpos_of_nonneg_of_nonpos (Cut.len_nonneg _) low))).trans
      (i.left.cap_mono kz t))

lemma three_drop (hu : W.Reg A u) (hv : W.Host B v)
    (hx : W.Clear A x) (hy : W.Clear B y)
    (h : z ≤ u*v) (r : z ≤ (W.η.ob A).cross (W.η.ob B) x y) {t} (ht : 0 ≤ t) :
    t * (W.cap (A*B) z t - W.cap (A*B) (z ⊓ x * (W.η.ob B).full) t) ≤
      (W.cap A u t - W.cap A (u ⊓ x) t) * W.cap B (v ⊓ y) t := by
  -- Quotient the first factor by the optimizer, leaving capacity of
  -- the x-restricted image zero. The second projection in cap_two
  -- then provides the bound.
  obtain ⟨o,ro,l,e⟩ := hu.bundle.exists_cap (u ⊓ x) t
  let f := (W.η.ob A).proj o
  let M := (W.outMap A B o).map z
  have hM : M ≤ f.map (u ⊓ x)*v ⊔ f.map u*(v ⊓ y) := by
    refine ((W.outMap A B o).map_mono (le_inf h r)).trans ?_
    rw [mul_inf_cross hu.le hx.le hv.le hy.le, map_sup,
      W.outMap_rect o (inf_le_left.trans hu.le) hv.le,
      W.outMap_rect o hu.le (inf_le_left.trans hv.le)]
  have rj := hu.inf hx.reg
  have low := ro.cap_image rj l t
  rw [e, sub_self] at low
  have ri := ro.integral_proj.reg_map hu
  calc
    _ ≤ t * W.cap (W.post A o * B) M t := by
      apply mul_le_mul_of_nonneg_left _ ht
      refine le_trans (sub_le_sub_left ?_ _) (ro.out_drop hv.bundle z t)
      exact (hu.bundle.mul hv.bundle).cap_mono
        (inf_le_inf le_rfl (mul_le_mul' (l.trans inf_le_right) le_rfl)) t
    _ ≤ t * W.cap (W.post A o * B) (f.map u * (v ⊓ y)) t := by
      apply mul_le_mul_of_nonneg_left _ ht
      exact cap_two ri.toHost hv (ro.integral_proj.reg_map rj).toHost
        (f.map_mono inf_le_left) hy hM low
    _ ≤ W.cap (W.post A o) (f.map u) t * W.cap B (v ⊓ y) t :=
      ri.cap_mul_ratio ⟨hv.bundle, inf_le_left.trans hv.le⟩
        (ro.cap_image_zero hu hx l ht e) (hy.neutral.cap_zero _) ht
    _ ≤ _ := by
      rw [← e]
      exact mul_le_mul_of_nonneg_right
        (ro.cap_image hu (l.trans inf_le_left) t) (hv.bundle.cap_nonneg ..)

end OAI.NumberTheory.BSD.RADCOM.Coh
