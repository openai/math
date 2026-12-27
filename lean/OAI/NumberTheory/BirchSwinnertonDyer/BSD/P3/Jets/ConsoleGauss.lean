module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Survey
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Screen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Console
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Run.RunAPI
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.MassAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.GaussAPI

/-!
# Literal size for simultaneous tests

First compute each test in its own basis (diagonal flags for shifted
monomials). Then take their intersection in the Laurent object; still
a bounded cut. In the literal lattice this intersection is again diagonal
in some integral basis simultaneous with the depth filtration.
It gives the same sizes as in Cp; in particular, discrete valuation
rounding is accounted for by `LatBall`.

-/

@[expose] public section
noncomputable section

/-!
## Blend recursion

Fold scaled jet flags into the depth flag, by flag convolution.
At durations covering the price this already computes on finite slots.
Contains also naturality of this computation and its behavior on
families of slots.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Jets

variable {ι : Type*} {L M : Type*} [CompleteLattice L] [CompleteLattice M]

/-- Blend J and t, folding over the list. -/
def blend (r : ι → ℝ) (J : ι → ℝ → L) (t : ℝ → L) :
    List ι → ℝ → L
  | [], a => t a
  | i :: l, a => ⨅ s, J i s ⊔ blend r J t l (a-r i*s)

@[simp] theorem blend_nil (r : ι → ℝ) (J : ι → ℝ → L) (t) :
    blend r J t [] = t := funext fun _ => by rw [blend]

theorem blend_map {κ : Type*} (e : κ → ι) (r : ι → ℝ) (J : ι → ℝ → L) (t l) :
    blend r J t (l.map e) = blend (r ∘ e) (J ∘ e) t l := by
  induction l with
  | nil => simp
  | cons i l ih =>
    funext a
    rw [List.map_cons, blend, blend, ih]
    rfl

theorem blend_cons {r : ι → ℝ} (J : ι → ℝ → L) (t) {i} (hr : 0 < r i) (l) :
    blend r J t (i :: l) =
    combine (fun s => J i ((r i)⁻¹ * s)) (blend r J t l) := by
  funext a
  rw [blend]
  refine le_antisymm (le_combine_iff.mpr fun s => ?_) (le_iInf fun s => ?_)
  · exact iInf_le_of_le ((r i)⁻¹ * s) (by rw [mul_inv_cancel_left₀ hr.ne'])
  · simpa [inv_mul_cancel_left₀ hr.ne'] using combine_le
      (fun s => J i ((r i)⁻¹ * s)) (blend r J t l) a (r i*s)

theorem Correspondence.blend_flags (C : Correspondence L M)
    {r : ι → ℝ} {J : ι → ℝ → L} {K : ι → ℝ → M} {t t'}
    (hJ : ∀ i, C.flags (J i) (K i))
    (ht : C.flags t t') {l} (hr : ∀ i ∈ l, 0 < r i) :
    C.flags (blend r J t l) (blend r K t' l) := by
  induction l with
  | nil => simpa using ht
  | cons i l ih =>
    rw [List.forall_mem_cons] at hr
    rw [blend_cons _ _ hr.1, blend_cons _ _ hr.1]
    exact C.conv (C.scale (hJ i) (inv_pos.mpr hr.1)) (ih hr.2)

open _root_.CategoryTheory CategoryTheory Limits SharedCat
open Subobject

universe v w
variable {C : Type w} [Category.{v} C] [Abelian C] [Length C]
    [Length.Complete C]

section
variable {r : ι → ℝ} {X Y : C}
variable {J : ι → ℝ → Subobject X} {t : ℝ → Subobject X}

theorem push_blend (f : X ⟶ Y) (K : ι → ℝ → Subobject Y) (t')
    (hJ : ∀ i s, (J i s).push f ≤ K i s)
    (ht : ∀ s, (t s).push f ≤ t' s) (l a) :
    (blend r J t l a).push f ≤ blend r K t' l a := by
  induction l generalizing a with
  | nil => simp only [blend_nil]; exact ht _
  | cons i l ih =>
    rw [blend, blend]
    refine le_iInf fun s => (push_mono _ (iInf_le _ s)).trans ?_
    rw [push_sup]
    exact sup_le_sup (hJ i s) (ih _)

variable {κ : Type*} [Fintype κ] {Z : κ → C} {f : ∀ k, X ⟶ Z k}

theorem impose_blend (hf : Survey f)
    (K : ∀ k, ι → ℝ → Subobject (Z k)) (t' : ∀ k, ℝ → Subobject (Z k))
    (hJ : ∀ i s, impose f (fun k => K k i s) = J i s)
    (ht : ∀ s, impose f (fun k => t' k s) = t s)
    (l a) :
    impose f (fun k => blend r (K k) (t' k) l a) = blend r J t l a := by
  induction l generalizing a with
  | nil => simp only [blend_nil, ht]
  | cons i l ih =>
    simp only [blend]
    rw [impose_iInf]
    exact iInf_congr fun s => by rw [hf.impose_sup, hJ, ih]

end

namespace Run

variable {P : ProCompletion C} {R : Run P} {r : ι → ℝ}
variable {h : ℝ} {J : ι → ℝ → Subobject (R.L h)}
variable (ht : ∀ i {s}, s ≤ 0 → J i s = ⊤)
include ht

omit [Length.Complete C] in
theorem tail_blend {l} (hr : ∀ i ∈ l, 0 < r i) (a) :
    R.tail h a ≤ blend r J (R.tail h) l a := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih =>
    rw [List.forall_mem_cons] at hr
    rw [blend]
    refine le_iInf fun s => ?_
    rcases le_total s 0 with hs|hs
    · rw [ht i hs, top_sup_eq]; exact le_top
    · exact (R.tail_anti _ (sub_le_self _ (mul_nonneg hr.1.le hs))).trans
        ((ih hr.2 _).trans le_sup_right)

theorem image_blend {l} (hr : ∀ i ∈ l, 0 < r i) {a d} (hd : a ≤ d) :
    R.image d (blend r J (R.tail h) l a) =
      blend r (fun i s => R.image d (J i s)) (fun t => R.image d (R.tail h t)) l a := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih =>
    rw [List.forall_mem_cons] at hr
    have step {s} (hs : 0 ≤ s) : a - r i * s ≤ d :=
      (sub_le_self _ (mul_nonneg hr.1.le hs)).trans hd
    rw [blend, blend, R.image_iInf_of_le]
    · refine iInf_congr fun s => ?_
      rw [R.image_sup]
      rcases le_total s 0 with hs|hs
      · rw [ht i hs, R.image_top, top_sup_eq, top_sup_eq]
      · rw [ih hr.2 (step hs)]
    · intro s
      rcases le_total s 0 with hs|hs
      · rw [ht i hs, top_sup_eq]; exact le_top
      · exact (R.tail_anti _ (step hs)).trans ((tail_blend ht hr.2 _).trans le_sup_right)

end Run

/-- Any order, positive weights. -/
structure Queue (r : ι → ℝ) (l : List ι) : Prop where
  nodup : l.Nodup
  mem (i) : i ∈ l ↔ 0 < r i

namespace Queue

variable {r : ι → ℝ} {l : List ι}

theorem pos (h : Queue r l) : ∀ i ∈ l, 0 < r i :=
  fun i => (h.mem i).mp

theorem sum [Fintype ι] (h : Queue r l) (f : ι → ℝ)
    (hf : ∀ i, r i ≤ 0 → f i = 0) :
    (l.map f).sum = ∑ i, f i := by
  classical
  rw [← List.sum_toFinset _ h.nodup]
  refine Finset.sum_subset l.toFinset.subset_univ fun i _ hi => hf i ?_
  simpa [h.mem] using hi

end Queue
end BSD.P3.Jets

/-! ## Literal size for simultaneous tests -/

namespace BSD.P3.Jets

open P2 Count Marker Jump SharedCat Common.Hodge
open Filter Topology _root_.CategoryTheory CategoryTheory

variable {p : Nat.Primes} {ι : Type}

/-- Global units. -/
def radius (g : Gauss p ι) (i : ι) : ℝ := lapse p (g.disc i).r

theorem radius_nonneg (g : Gauss p ι) (i) :
    0 ≤ radius g i :=
  mul_nonneg (g.disc i).nn (log_pos p).le

/-- Test, with choices of lift and queue. -/
structure Stamp (p : Nat.Primes) (ι : Type) where
  g : Gauss p ι
  l : List ι
  c : ι → Qbar
  queue : Queue (radius g) l

def Stamp.ori (s : Stamp p ι) (a : ι → Ori) (i : ι) : Ori := facing (a i) (s.g.rev i)

def Stamp.cost (s : Stamp p ι) (a : ι → Ori) :=
  lapse p (s.g.b + ∑ᶠ i, (a i).aperture * (s.g.disc i).e)

theorem Stamp.cost_price (s : Stamp p ι) [Fintype ι] (a : ι → Ori) :
    s.cost a = lapse p (s.g.price a) := by rw [cost, finsum_eq_sum_of_fintype]; rfl

theorem val_lapse {K : Type} [NormedField K] [IsUltrametricDist K] {x : K} {t : ℝ} :
    ↑t ≤ valp p x ↔ ‖x‖ ≤ Real.exp (-(lapse p t)) := by
  by_cases hx : x = 0
  · simp [hx, Real.exp_nonneg]
  rw [valp_of_ne_zero p hx, WithTop.coe_le_coe, le_div_iff₀ (log_pos p),
    ← Real.log_le_iff_le_exp (norm_pos_iff.mpr hx), lapse]
  constructor <;> intro <;> linarith

/-- Ultrafilter on k. -/
def scales (u : Factorial) : Ultrafilter ℕ := u.u.map Nat.factorial

theorem scales_top (u) : (scales u : Filter ℕ) ≤ atTop := u.tendsto_factorial

theorem scales_dvd (u) (n : ℕ) (hn : 0 < n) : ∀ᶠ k in (scales u : Filter ℕ), n ∣ k := by
  change ∀ᶠ m in u.f, n ∣ m.factorial
  exact u.toFilter_le ((eventually_ge_atTop n).mono fun _ hm => Nat.dvd_factorial hn hm)

namespace Console
variable [Fintype ι] [DecidableEq ι] (S : Console ι)

def wts (g : Gauss p ι) (l : List ι) : Frame.Wts S.c :=
  fun n j => (l.map fun i => radius g i * S.freq i n j).sum

lemma wts_nonneg (g : Gauss p ι) (l n j) :
    0 ≤ S.wts g l n j :=
  List.sum_nonneg (by
    intro x hx; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (radius_nonneg g i) (S.freq_nonneg ..))

lemma k_wts (g : Gauss p ι) {l} (hl : Queue (radius g) l) (n j) :
    n.factorial * S.wts g l n j = lapse p (g.weight (S.num n) j) := by
  rw [wts, hl.sum _ (fun i hi => by rw [le_antisymm hi (radius_nonneg _ _), zero_mul]),
    lapse, Gauss.weight, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := k_pos n
  rw [freq, radius, lapse]
  field_simp

theorem blend_eq (g : Gauss p ι) {c} (v : S.Valid g.rev c) (h)
    {l} (hr : ∀ i ∈ l, 0 < radius g i) :
    blend (radius g) (fun i => (v.jet i).van h) (S.run.tail h) l =
      v.basis.flag h (S.wts g l) := by
  induction l with
  | nil =>
    rw [blend_nil, show S.wts g [] = 0 from rfl, Frame.flag_zero]
  | cons i l ih =>
    funext t
    rw [List.forall_mem_cons] at hr
    rw [blend, ih hr.2]
    have he := v.basis.conv (.of_forall (S.wts_nonneg g l)) (S.freq_mem i) hr.1 h t
    simp_rw [v.face_freq] at he
    exact he.symm

abbrev Fits (s : Stamp p ι) := S.Valid s.g.rev s.c

def cut (h) (s : Stamp p ι) (v : S.Fits s) :=
  blend (radius s.g) (fun i => (v.jet i).van h) (S.run.tail h) s.l (s.cost S.a)

def box (s : Stamp p ι) (v : S.Fits s) :=
  v.basis.box (fun n j => s.cost S.a - S.wts s.g s.l n j)

theorem cut_box (h) (s : Stamp p ι) (v : S.Fits s) :
    S.cut h s v = coat h (S.box s v) := by
  rw [cut, S.blend_eq s.g v h s.queue.pos]; rfl

theorem box_fat (s : Stamp p ι) (v : S.Fits s) : Fat (S.box s v) :=
  v.basis.box_fat (.of_forall fun _ _ => sub_le_self _ (S.wts_nonneg ..))

omit [DecidableEq ι] in
lemma rad (n : ℕ) (t) : S.σ.rad n (-t) = Real.exp (-(n.factorial * t)) := by
  rw [Scale.rad, mul_neg]; rfl

theorem mem_box (s : Stamp p ι) (v : S.Fits s) {n x} :
    x ∈ S.box s v n ↔ s.g.Feasible S.a n.factorial (S.num n) (S.loc s.c) x := by
  rw [box, Frame.mem_box, Gauss.Feasible]
  refine forall_congr' fun j => ?_
  rw [S.rad, mul_sub, S.k_wts _ s.queue, val_lapse, s.cost_price,
    show ↑n.factorial * lapse p _ - lapse p _ = lapse p (_ - _) from ?_]
  · rfl
  · simp [lapse, sub_mul, mul_assoc]

variable {α : Type} [Finite α]
variable (e : S.v.Completion →+* Cp p) (he : ∀ x, ‖e x‖ = ‖x‖)
variable (s : α → Stamp p ι) (v : ∀ t, S.Fits (s t))
variable (hc : ∀ t i, ((s t).g.disc i).Near (e (S.loc (s t).c i)))

local notation "lat" => gaussLat (fun t => Stamp.g (s t))

include he hc

theorem exists_frame :
    ∃ (A : Frame S.c S.F S.v) (w : Frame.Wts S.c), ∀ᶠ n in S.σ.f,
      (∀ j, 0 ≤ w n j) ∧
      (∀ x, (∀ j, ‖x j‖ ≤ 1) →
        ((∀ t, (s t).g.Feasible S.a n.factorial (S.num n) (S.loc (s t).c) x) ↔
          ∀ j, ↑(w n j) ≤ valp p ((A.read n).mulVec x j))) ∧
      ∀ d, mass S.a d n.factorial (lat n.factorial) =
        (∑ j, max (n.factorial * d - w n j) 0) / (n.factorial * boxCount S.a n.factorial) := by
  classical
  choose A B w hi ha hb hw heq hm using fun (n : ℕ) (h : (S.num n).Exact S.a n.factorial) =>
    gauss_diagonal e he h _ _ hc
  let read n := if h : _ then A n h else 1
  let write n := if h : _ then B n h else 1
  have h1 n i j : ‖(1 : Matrix (S.c n) (S.c n) S.v.Completion) i j‖ ≤ 1 := by
    rw [Matrix.one_apply]; split <;> simp
  refine ⟨Frame.ofMat read write ?_ ?_ ?_, (fun n => if h : _ then w n h else 0), ?_⟩
  · intro n; dsimp [read]; split; exact ha n _; exact h1 n
  · intro n; dsimp [write]; split; exact hb n _; exact h1 n
  · intro n; dsimp [read, write]; split; exact hi n _; exact one_mul _
  · filter_upwards [S.exact_num] with n hn
    simp only [Frame.ofMat, read, _root_.dite_eq_left hn]
    exact ⟨hw n hn, heq n hn, hm n hn⟩

omit he hc in
private lemma pos_calc (n : ℕ) (d w : ℝ) (hw : 0 ≤ w) :
    (lapse p d - (lapse p w / n.factorial)⁺)⁺ =
    max (n.factorial * d - w) 0 * (Real.log p.val / n.factorial) := by
  have hk := k_pos n
  have hp := log_pos p
  simp only [lapse]
  have mono : Monotone (· * (Real.log p.val / n.factorial)) :=
    fun _ _ h => mul_le_mul_of_nonneg_right h (by positivity)
  rw [mono.map_max, zero_mul, posPart_eq_self.mpr (show 0 ≤ w * _ / _ by positivity)]
  rw [posPart_def]
  congr 1
  field_simp

theorem size_cut (h d) :
    size (S.run.image (lapse p d) (⨅ t, S.cut h (s t) (v t))) =
      limitMass (scales S.u) S.a d lat * (Real.log p.val * S.run.weight) := by
  obtain ⟨A, w, hw⟩ := S.exists_frame e he s hc
  let t n j := lapse p (w n j) / n.factorial
  let U := ⨅ b, S.box (s b) (v b)
  have heq : ∀ᶠ n in S.σ.f, ∀ x, (∀ j, ‖x j‖ ≤ 1) →
      (x ∈ U n ↔ x ∈ A.box t n) := by
    filter_upwards [hw] with n hw x hx
    rw [show U n = _ from iInf_apply .., AddSubgroup.mem_iInf]
    simp_rw [S.mem_box]
    rw [hw.2.1 x hx, A.mem_box]
    refine forall_congr' fun j => ?_
    rw [val_lapse, S.rad, show n.factorial * t n j = _ from mul_div_cancel₀ _ (k_pos n).ne']
  have he' : coat h U = coat h (A.box t) :=
    le_antisymm
      (coat_le (heq.mono fun _ hn x hx => (hn x (mem_latDepth_zero.mp hx.1)).mp hx.2))
      (coat_le (heq.mono fun _ hn x hx => (hn x (mem_latDepth_zero.mp hx.1)).mpr hx.2))
  simp_rw [S.cut_box]
  rw [← coat_iInf (fun b => S.box_fat (s b) (v b)), he']
  have hm : Tendsto (fun n => Jump.mass S.a d n.factorial (lat n.factorial)) S.σ.f
      (𝓝 (limitMass (scales S.u) S.a d lat)) :=
    (tendsto_mass (scales S.u) S.a d lat).comp (show Tendsto Nat.factorial _ _ from le_rfl)
  have ew : S.run.weight = S.c.volume * S.v.localDegree := rfl
  rw [ew]
  refine tendsto_nhds_unique_of_eventuallyEq (A.tendsto_box h (lapse p d) t)
    (hm.mul ((S.c.tendsto.mul_const _).const_mul _)) ?_
  filter_upwards [hw, S.exact_num] with n hn hex
  rw [hn.2.2 d, S.card_num hex]
  rw [Finset.sum_congr rfl (fun i _ => pos_calc (p := p) n d _ (hn.1 i)), ← Finset.sum_mul,
    show ((S.prog.canvas S.u S.F).scale ι).k n = n.factorial from rfl]
  have hk := k_pos n
  have hb := boxCount_pos S.a n.factorial
  field_simp

end Console
end BSD.P3.Jets

end OAI.NumberTheory.BirchSwinnertonDyer
