module

public import OAI.NumberTheory.Langlands.OC.Space.SpaceRank
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Pascal.Bounds
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Pascal.Realize

/-!
# Rates of Pascal blocks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Pascal

open OC Filter Real _root_.NumberField
open scoped Topology

variable {s : Scale} {F : LField} {k m l : ℝ}

def tick (s : Scale) (k : ℝ) (i : s.ι) : ℕ := ⌊k * s.K i⌋₊

abbrev cube (s : Scale) (k : ℝ) : Space s where
  grade := 1
  basis i := Fin (tick s k i)
  bound := by
    obtain ⟨n,h⟩ := exists_nat_gt k
    refine ⟨n,Eventually.of_forall fun i => ?_⟩
    rw [Fintype.card_fin,pow_one,tick]
    apply (Nat.floor_mono (mul_le_mul_of_nonneg_right h.le (s.cast_K_pos i).le)).trans
    rw [← Nat.cast_mul,Nat.floor_natCast]

def ScaleTo (f : s.ι → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun i => f i / s.K i) s.U (𝓝 x)

namespace ScaleTo

variable {f g : s.ι → ℝ} {x y : ℝ}

lemma add (h : ScaleTo f x) (g' : ScaleTo g y) :
    ScaleTo (fun i => f i + g i) (x+y) := by simpa [ScaleTo,add_div] using Tendsto.add h g'

lemma sub (h : ScaleTo f x) (g' : ScaleTo g y) :
    ScaleTo (fun i => f i - g i) (x-y) := by simpa [ScaleTo,sub_div] using Tendsto.sub h g'

lemma left (h : ScaleTo f x) (c : ℝ) : ScaleTo (fun i => c * f i) (c*x) :=
  by simpa [ScaleTo,mul_div_assoc] using Tendsto.const_mul c h

lemma right (h : ScaleTo f x) (c : ℝ) : ScaleTo (fun i => f i * c) (x*c) :=
  by simpa only [mul_comm c] using h.left c

lemma const (s : Scale) (x : ℝ) : ScaleTo (s := s) (fun _ => x) 0 :=
  tendsto_const_nhds.div_atTop s.grows_cast_K

lemma rate (s : Scale) (hk : 0 ≤ k) : ScaleTo (fun i => tick s k i) k := by
  have h := Tendsto.const_sub k (const s 1)
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun i => ?_) (fun i => ?_)
  · rw [sub_le_iff_le_add,←add_div,le_div_iff₀ (s.cast_K_pos i)]
    exact (Nat.lt_floor_add_one _).le
  · exact (div_le_iff₀ (s.cast_K_pos i)).mpr (Nat.floor_le (mul_nonneg hk (s.cast_K_pos i).le))

lemma cap (h : ScaleTo f x) {X Y : Space s} {M : Mat X Y F} {v : Place F}
    (bd : ∀ i y z, v.abv (M i y z) ≤ exp (f i)) :
    (M.atPlace v).AtMost x := by
  intro b hb
  filter_upwards [Tendsto.eventually h (gt_mem_nhds hb)] with i hi y z
  rw [Mat.norm_atPlace]
  exact (bd ..).trans (exp_le_exp.mpr ((div_lt_iff₀ (s.cast_K_pos i)).mp hi).le)

end ScaleTo

lemma rank (s : Scale) (hk : 0 ≤ k) : (cube s k).rank = k :=
  tendsto_nhds_unique (cube s k).tendsto_rank (by
    simp only [cube,Fintype.card_fin,pow_one]
    exact ScaleTo.rate s hk)

section
variable (s k m l)

def lower (x : F) : Mat (cube s k) (cube s m) F :=
  fun i => low (tick s l i) (tick s k i) (tick s m i) x

def upper (x : F) : Mat (cube s m) (cube s k) F :=
  fun i => high (tick s l i) (tick s k i) (tick s m i) x

def core (x : F) : Mat (cube s k) (cube s k) F :=
  fun i => block (tick s l i) (tick s k i) x

lemma normal : core s k l (0 : F) = Mat.id _ := by
  classical
  funext i
  dsimp [core]
  rw [block_zero]
  ext t r
  simp [Mat.id,Mat.ofFn,Matrix.one_apply,eq_comm]

end

variable (hk : 0 ≤ k) (hm : 0 ≤ m) (hl : 0 ≤ l) {x : F} {v : Place F} {a b c : ℝ}
include hk hl

open ScaleTo

lemma charge (tax : Tax v.abv c) (h : v.abv (1+x)⁻¹ ≤ exp a) (hab : a ≤ b) (hb : 0 ≤ b) :
    ((core s k l x).atPlace v).AtMost ((2*l+6*k)*c + l*a + 2*k*b) := by
  conv_rhs => enter [1,2,1]; rw [← add_zero l]
  exact ((((rate s hl |>.left 2).add (rate s hk |>.left 6)).right c |>.add
    (((rate s hl).add (const s 1)).right a)).add (((rate s hk).left 2).right b)).cap
      (fun _ => tax.charge h hab hb)

omit hl in
lemma compressed (u : FinPlace F) (x y : F) (ha : a < 0)
    (h : u.toPlace.abv (x+y) ≤ exp a) (km : k ≤ m) :
    ((core s k l (x+y) - (lower s k m l x).seq (upper s k m l y)).atPlace u).AtMost
      ((m-k)*a) := by
  apply (((rate s (hk.trans km)).sub (rate s hk)).right a).cap
  intro i
  exact compression u.isNonarchimedean ha x y h (Nat.floor_mono
    (mul_le_mul_of_nonneg_right km (s.cast_K_pos i).le))

omit hk hl in
private lemma auxiliary {X Y : Space s} {M : Mat X Y F} (g : X.grade = Y.grade)
    (arch : ∀ z : Place F, ∃ a, (M.atPlace z).AtMost a)
    (integ : ∀ z : FinPlace F, ∀ i t r, z.toPlace.abv (M i t r) ≤ 1)
    (u : FinPlace F) :
    LocalCost u.toPlace 0 M := by
  classical
  choose f hf using arch
  constructor
  · let A := Finset.univ.image (Place.infinite (K := (F : Type)))
    refine (Mat.budget_sum_single g A f (fun z _ => hf z)
      (Eventually.of_forall fun i z hz => ?_)).admissible
    cases z with
    | infinite v => exact (hz (Finset.mem_image_of_mem _ (Finset.mem_univ v))).elim
    | finite v => exact integ v i
  exact (const s 0).cap fun i t r => (integ u i t r).trans (by simp)

include hm

lemma cost_lower (hx : ∀ z : FinPlace F, z.toPlace.abv x ≤ 1) (u : FinPlace F) :
    LocalCost u.toPlace 0 (lower s k m l x) := by
  refine auxiliary (by rfl) (fun z => ?_) (fun z i t r => ?_) u
  · have tax : Tax z.abv 1 := Or.inl rfl
    have tl := (rate s hl).add (rate s hk)
    have tl := (tl.add ((rate s hm).left 3)).right 1
    exact ⟨_,(tl.add ((rate s hm).right (z.abv x))).cap fun _ =>
      tax.low_bound (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _))
        (z.abv.nonneg _)⟩
  · have tax : Tax z.toPlace.abv 0 := Or.inr ⟨rfl,z.isNonarchimedean⟩
    have hz : z.toPlace.abv x ≤ exp 0 := by rw [exp_zero]; exact hx z
    exact (tax.low_bound hz le_rfl t r).trans (by simp)

lemma cost_upper (hx : ∀ z : FinPlace F, z.toPlace.abv x ≤ 1) (u : FinPlace F) :
    LocalCost u.toPlace 0 (upper s k m l x) := by
  refine auxiliary (by rfl) (fun z => ?_) (fun z i t r => ?_) u
  · have tax : Tax z.abv 1 := Or.inl rfl
    have tl := (rate s hl).add ((rate s hk).left 4)
    have tl := (tl.add (rate s hm)).right 1
    exact ⟨_,(tl.add ((rate s hm).right (z.abv x))).cap fun _ =>
      tax.high_bound (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _))
        (z.abv.nonneg _)⟩
  · have tax : Tax z.toPlace.abv 0 := Or.inr ⟨rfl,z.isNonarchimedean⟩
    have hz : z.toPlace.abv x ≤ exp 0 := by rw [exp_zero]; exact hx z
    exact (tax.high_bound hz le_rfl t r).trans (by simp)

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Pascal
