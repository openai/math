module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Pixels.Grid


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Pixels

open Set Filter Choir MeasureTheory Center
open scoped Topology

/-- Outer box and its residues. -/
structure Image (ρ : ℂ → ℂ) (W : Set ℂ) where
  poles : Finset ℂ
  correct : (poles : Set ℂ) = W ∩ Function.support ρ
  left (z) : z ∈ poles → z.re ≤ 0

namespace Image

variable {ρ : ℂ → ℂ} {W : Set ℂ} (P : Image ρ W)

lemma subset : (P.poles : Set ℂ) ⊆ W := by
  rw [P.correct]; exact inter_subset_left

def tv : ℝ := ∑ z ∈ P.poles, ‖ρ z‖

lemma tv_nonneg : 0 ≤ P.tv := Finset.sum_nonneg (fun _ _ => norm_nonneg _)

lemma sum_test {V} (hV : V ⊆ W) {K L f} (hf : Test V K L f) :
    ∑' z, ρ z * f z = ∑ z ∈ P.poles, ρ z * f z := by
  apply tsum_eq_sum
  intro z hz
  by_cases h : z ∈ V
  · apply mul_eq_zero_of_left
    exact by_contra (fun ne => hz (by
      rw [← Finset.mem_coe, P.correct]
      exact ⟨hV h, ne⟩))
  · rw [hf.zero z h, mul_zero]

lemma mass {V} (hV : V ⊆ W) :
    massOn ρ V = ∑ z ∈ P.poles, V.indicator ρ z := by
  apply tsum_eq_sum
  intro z hz
  exact indicator_apply_eq_zero.mpr (fun h => by_contra (fun ne => hz (by
    rw [← Finset.mem_coe, P.correct]
    exact ⟨hV h, ne⟩)))

end Image

/-- Hard or soft partition of the outer box, moving each point a
short distance. -/
structure Shift (W : Set ℂ) (r : ℝ) where
  N : Finset ℂ
  weight : ℂ → ℂ → ℝ
  partition (z) : z ∈ W → ∑ u ∈ N, weight z u = 1
  nonneg (z u) : 0 ≤ weight z u
  radius (z u) : z ∈ W → weight z u ≠ 0 → dist z u ≤ r
  left (u) : u ∈ N → u.re ≤ 0

namespace Shift

variable {ρ : ℂ → ℂ} {W : Set ℂ} {r : ℝ} (f : Shift W r)
variable (P : Image ρ W)

def shadow (u : ℂ) := ∑ z ∈ P.poles, ρ z * f.weight z u

lemma tv : ∑ u ∈ f.N, ‖f.shadow P u‖ ≤ P.tv := by
  unfold shadow
  refine (Finset.sum_le_sum (fun _ _ => norm_sum_le ..)).trans ?_
  rw [Finset.sum_comm]
  unfold Image.tv
  refine Finset.sum_le_sum (fun z hz => ?_)
  simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (f.nonneg ..)]
  rw [← Finset.mul_sum, f.partition z (P.subset hz), mul_one]

def read (p : ℂ → ℂ) : Report :=
  fun F => ∑ u ∈ f.N, p u * F u

lemma move {V} (hV : V ⊆ W) {K L F} (hL : 0 ≤ L) (hF : Test V K L F) :
    ‖f.read (f.shadow P) F - ∑' z, ρ z * F z‖ ≤ P.tv * r * L := by
  rw [P.sum_test hV hF]
  unfold read shadow
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib, Image.tv, mul_assoc, Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum (fun z hz => ?_))
  have unit := f.partition z (P.subset hz)
  calc
    _ = ‖∑ u ∈ f.N, ρ z * f.weight z u * (F u - F z)‖ := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        ← Complex.ofReal_sum, unit, Complex.ofReal_one, mul_one]
    _ ≤ ∑ u ∈ f.N, ‖ρ z‖ * f.weight z u * (L*r) := by
      refine (norm_sum_le ..).trans (Finset.sum_le_sum (fun u hu => ?_))
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (f.nonneg ..)]
      by_cases he : f.weight z u = 0
      · rw [he, mul_zero, zero_mul, zero_mul]
      · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (f.nonneg ..))
        refine (hF.lip _ _ (f.left _ hu) (P.left _ hz)).trans ?_
        rw [← dist_eq_norm, dist_comm]
        exact mul_le_mul_of_nonneg_left (f.radius _ _ (P.subset hz) he) hL
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, unit, mul_one, mul_comm L r]

lemma transfer {V} (hV : V ⊆ W) (p : ℂ → ℂ) (E : Finset ℂ) {err : ℝ}
    (he : 0 ≤ err) (hr : 0 ≤ r)
    (h : ∀ u ∈ f.N, u ∈ V → u ∉ E → ‖p u - f.shadow P u‖ ≤ err)
    {k v b : ℝ} (hk : (E.card : ℝ) ≤ k)
    (hv : f.N.card * err ≤ v) (hb : P.tv * r ≤ b) :
    Fits V ρ k v b (f.read p) := by
  classical
  refine ⟨(Nat.cast_nonneg _).trans hk, le_trans (by positivity) hv,
    (mul_nonneg P.tv_nonneg hr).trans hb, ?_, ?_⟩
  · intro I _ F c _
    unfold read
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun _ _ => mul_left_comm ..))
  let S := f.N.filter (fun u => u ∈ V ∧ u ∈ E)
  have sE : S ⊆ E := fun _ hu => (Finset.mem_filter.mp hu).2.2
  let d := p - f.shadow P
  refine ⟨S, d, fun _ hu => (Finset.mem_filter.mp hu).2.1,
    (Nat.cast_le.mpr (Finset.card_le_card sE)).trans hk,
    fun K L hK hL F hF => ?_⟩
  have small : ‖f.read d F - ∑ u ∈ S, d u * F u‖ ≤ f.N.card * err * K := by
    rw [read, Finset.sum_filter, ← Finset.sum_sub_distrib, mul_assoc, ← nsmul_eq_mul,
      ← Finset.sum_const]
    refine (norm_sum_le ..).trans (Finset.sum_le_sum (fun u hu => ?_))
    split
    · rw [sub_self, norm_zero]
      positivity
    next hnot =>
      rw [sub_zero, norm_mul]
      by_cases hm : u ∈ V
      · exact mul_le_mul (h _ hu hm (fun hx => hnot ⟨hm,hx⟩))
          (hF.bound _) (norm_nonneg _) he
      · rw [hF.zero _ hm, norm_zero, mul_zero]
        positivity
  have hL' := hK.trans hL
  have sub : f.read d F = f.read p F - f.read (f.shadow P) F := by
    simp [read, d, sub_mul, Finset.sum_sub_distrib]
  refine le_trans ?_ ((norm_add_le ..).trans (add_le_add
    (small.trans (mul_le_mul_of_nonneg_right hv hK))
    ((f.move P hV hL' hF).trans (mul_le_mul_of_nonneg_right hb hL'))))
  rw [sub]
  exact (congrArg norm (by abel)).le

end Shift

namespace Grid

def softShift (g : Grid) : Shift g.W (2*g.t) where
  N := g.nodes
  weight := g.soft
  partition _ hz := g.partition_soft hz
  nonneg := g.soft_nonneg
  radius _ _ _ hu := g.patch_dist (g.soft_supp hu)
  left _ hu := g.left hu

variable (g : Grid) {ρ : ℂ → ℂ} (P : Image ρ g.W)

def half := box (g.d/2) (g.w/2) g.y

lemma half_sub : g.half ⊆ g.W := by
  rintro z ⟨⟨l,r⟩,hz⟩
  exact ⟨⟨by linarith [g.hd], r⟩, hz.trans (half_le_self g.hw.le)⟩

lemma cluster {τ diam : ℝ} {u : ℂ} (hu : u ∈ g.half)
    (hd : g.t ≤ g.d/2) (hw : g.t ≤ g.w/2) (hdiam : 4*g.t ≤ diam)
    (h : τ < ‖g.softShift.shadow P u‖) :
    Cluster g.W ρ diam (2/g.t) τ (g.patch u) := by
  obtain ⟨⟨l,r⟩,hi⟩ := hu
  have sub : g.patch u ⊆ g.W := by
    rintro z ⟨a,b,c⟩
    rw [abs_le] at b c hi
    exact ⟨⟨by linarith, a⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  refine ⟨rectangle r g.ht g.ht, sub, ?_, ⟨_, g.test u, ?_⟩, ?_⟩
  · intro z hz w hw
    linarith [dist_triangle z u w, g.patch_dist hz, g.patch_dist hw, dist_comm w u]
  · rw [P.sum_test sub (g.test u)]
    exact h.le
  · obtain ⟨V,hV,hp,hm⟩ := g.subrectangle P.left r (p := ρ) h
    exact ⟨V,hV,hp, by rw [P.mass (hp.trans sub)]; exact hm.le⟩

theorem detect {τ diam sep k : ℝ} (hd : g.t ≤ g.d/2) (hw : g.t ≤ g.w/2)
    (hdiam : 4*g.t ≤ diam) (hτ : 0 ≤ τ) (hs : 0 < sep)
    (m : ℕ) (hm : 0 < m) (hsep : sep + 2*g.t ≤ m*g.t)
    (h : ¬ Fits g.half ρ k (g.nodes.card * τ) (P.tv * (2*g.t)) 0) :
    ∃ S : Finset (Set ℂ), k ≤ g.col * (m : ℝ) * S.card ∧
      (S : Set (Set ℂ)).Pairwise
        (fun U V => ∀ z ∈ U, ∀ w ∈ V, sep ≤ |z.im - w.im|) ∧
      ∀ U ∈ S, Cluster g.W ρ diam (2/g.t) τ U := by
  classical
  let T := g.nodes.filter (fun u => u ∈ g.half ∧ τ < ‖g.softShift.shadow P u‖)
  have sub : T ⊆ g.nodes := Finset.filter_subset ..
  have many : k ≤ T.card := by
    by_contra! hsmall
    apply h
    have h0 : g.softShift.read 0 = 0 := by ext1; simp [Shift.read]
    rw [← h0]
    refine g.softShift.transfer P g.half_sub _ T hτ (by linarith [g.ht]) ?_ hsmall.le le_rfl le_rfl
    intro u hu hhalf hn
    rw [Pi.zero_apply, zero_sub, norm_neg]
    exact le_of_not_gt (fun hlt => hn (Finset.mem_filter.mpr ⟨hu,hhalf,hlt⟩))
  let r (U V : Set ℂ) := ∀ z ∈ U, ∀ w ∈ V, sep ≤ |z.im - w.im|
  obtain ⟨S,hS,card,apart⟩ := g.select_image sub g.patch r m hm
    (by
      intro u hu hr
      have pu : u ∈ g.patch u :=
        ⟨g.left (sub hu), by simpa using g.ht.le, by simpa using g.ht.le⟩
      exact hs.not_ge (by simpa using hr u pu u pu))
    (by
      intro u _ v _ far z hz w hw
      have bz := abs_le.mp hz.2.2
      have bw := abs_le.mp hw.2.2
      rw [le_abs] at far ⊢
      rcases far with l | l
      · left; linarith
      · right; linarith)
  refine ⟨S, many.trans card, apart, fun U hU => ?_⟩
  obtain ⟨u,hu,rfl⟩ := hS hU
  obtain ⟨hu,h⟩ := (Finset.mem_filter.mp hu).2
  exact g.cluster P hu hd hw hdiam h

end Grid

/-- Finite alphabet: square lattice truncated to radius H+1. -/
structure Alphabet where
  H : ℝ
  s : ℝ
  hH : 0 < H
  hs : 0 < s
  fine : s ≤ 1

namespace Alphabet

variable (A : Alphabet)

def point (i : ℤ × ℤ) : ℂ := ⟨i.1*A.s,i.2*A.s⟩

def indices := Finset.Icc (-⌈(A.H+1)/A.s⌉) ⌈(A.H+1)/A.s⌉

def letters := ((A.indices ×ˢ A.indices).image A.point).filter (fun z => ‖z‖ ≤ A.H+1)

lemma mem_indices {i : ℤ} (hi : |i*A.s| ≤ A.H+1) : i ∈ A.indices := by
  rw [abs_mul, abs_of_pos A.hs] at hi
  refine Finset.mem_Icc.mpr (abs_le.mp ?_)
  exact_mod_cast ((le_div_iff₀ A.hs).mpr hi).trans (Int.le_ceil _)

lemma letter {i} (hi : ‖A.point i‖ ≤ A.H+1) : A.point i ∈ A.letters := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_product.mpr ?_,rfl⟩,hi⟩
  exact ⟨A.mem_indices ((Complex.abs_re_le_norm _).trans hi),
    A.mem_indices ((Complex.abs_im_le_norm _).trans hi)⟩

lemma zero : 0 ∈ A.letters := by
  have e : A.point (0,0) = 0 := by apply Complex.ext <;> simp [point]
  rw [← e]
  apply A.letter
  rw [e, norm_zero]
  linarith [A.hH]

lemma small_int {i : ℤ} (hi : |i*A.s| < A.s) : i = 0 := by
  by_contra ne
  rw [abs_mul, abs_of_pos A.hs] at hi
  exact hi.not_ge (le_mul_of_one_le_left A.hs.le (by exact_mod_cast Int.one_le_abs ne))

lemma small {z} (hz : ‖z‖ ≤ A.s/2) : Rounded A.letters z 0 := by
  refine ⟨A.zero, fun u hu => ?_⟩
  by_contra! h
  have l : ‖u‖ < A.s := by
    have t := dist_triangle 0 z u
    rw [dist_zero_left, dist_zero_left] at t
    rw [dist_zero_right] at h
    linarith
  obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu).1
  have lr := A.small_int ((Complex.abs_re_le_norm _).trans_lt l)
  have li := A.small_int ((Complex.abs_im_le_norm _).trans_lt l)
  exact h.ne (by rw [show A.point i = 0 by apply Complex.ext <;> simp [point, lr, li]])

lemma round_bound (x : ℝ) : |x - round (x/A.s)*A.s| ≤ A.s/2 := by
  have h := mul_le_mul_of_nonneg_right (abs_sub_round (x/A.s)) A.hs.le
  rw [one_div_mul_eq_div, ← abs_of_pos A.hs, ← abs_mul, abs_of_pos A.hs, sub_mul,
    div_mul_cancel₀ _ A.hs.ne'] at h
  exact h

lemma close {z u} (hz : ‖z‖ ≤ A.H) (hu : Rounded A.letters z u) :
    dist z u ≤ A.s := by
  let i := (round (z.re/A.s), round (z.im/A.s))
  have h : dist z (A.point i) ≤ A.s :=
    (Grid.dist_le (A.round_bound _) (A.round_bound _)).trans (by rw [add_halves])
  refine (hu.2 _ (A.letter ?_)).trans h
  have t := dist_triangle 0 z (A.point i)
  rw [dist_zero_left, dist_zero_left] at t
  linarith [A.fine]

end Alphabet

namespace Screen

variable {W : Set ℂ} {mesh size : ℝ} (g : Screen W mesh size)
variable (hW : ∀ z ∈ W, z.re ≤ 0) {ρ : ℂ → ℂ} (P : Image ρ W)

include hW

def shift : Shift W (2*mesh) where
  N := g.nodes
  weight z u := if g.label z = u then 1 else 0
  partition z hz := by simp [g.assigned z hz]
  nonneg z u := by split <;> simp
  radius z u hz hu := by
    have : g.label z = u := by simpa using hu
    subst u
    exact g.close z hz
  left u hu := hW u (g.subset hu)

lemma mass_eq (u) : (g.shift hW).shadow P u = g.mass ρ u := by
  rw [mass, P.mass inter_subset_left]
  refine Finset.sum_congr rfl (fun z hz => ?_)
  simp [shift, indicator, P.subset hz, apply_ite Complex.ofReal, mul_ite]

theorem rounded (A : Alphabet) (hm : 0 ≤ mesh) {p r}
    (hp : g.Reads ρ A.letters r p)
    {k v b} (hk : P.tv / A.H + r ≤ k) (hv : g.nodes.card * A.s ≤ v)
    (hb : P.tv * (2*mesh) ≤ b) :
    Fits W ρ k v b (g.observation p) := by
  obtain ⟨E,hE,round⟩ := hp
  let S := g.nodes.filter (fun u => A.H < ‖g.mass ρ u‖)
  have hS : (S.card : ℝ) ≤ P.tv / A.H := by
    apply (le_div_iff₀ A.hH).mpr
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    have ht := (g.shift hW).tv P
    simp_rw [mass_eq] at ht
    exact (Finset.sum_le_sum (fun u hu => (Finset.mem_filter.mp hu).2.le)).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        (fun _ _ _ => norm_nonneg _)).trans ht)
  refine (g.shift hW).transfer P subset_rfl p (S ∪ E) A.hs.le (by positivity) ?_ ?_ hv hb
  · intro u hu _ hn
    simp only [S, Finset.mem_union, Finset.mem_filter, not_or] at hn
    rw [mass_eq, ← dist_eq_norm, dist_comm]
    exact A.close (le_of_not_gt (fun h => hn.1 ⟨hu,h⟩)) (round u hu hn.2)
  · refine le_trans ?_ ((add_le_add hS hE).trans hk)
    exact_mod_cast Finset.card_union_le _ _

omit hW

theorem erase (A : Alphabet) {r : ℝ} (h : ¬ g.Reads ρ A.letters r 0)
    {τ : ℝ} (hτ : τ ≤ A.s/2) :
    r ≤ (g.nodes.filter fun u => τ ≤ ‖g.mass ρ u‖).card := by
  by_contra! hsmall
  refine h ⟨_, hsmall.le, fun u hu hn => A.small ?_⟩
  exact le_trans (le_of_not_ge (fun h => hn (Finset.mem_filter.mpr ⟨hu,h⟩))) hτ

end Screen

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Pixels
