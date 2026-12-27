module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Concrete
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth

namespace BSD.P3.Vol.Bit.Vane
open Filter

section Bad
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {r h : ℝ}

def Bad (f : X ⟶ Y) (r h : ℝ) : Prop :=
  ENNReal.ofReal (Real.exp (-h)) < ocost f r

lemma not_bad : ¬ Bad f r h ↔ ocost f r ≤ ENNReal.ofReal (Real.exp (-h)) :=
  not_lt

lemma eventually_good (f : X ⟶ Y) (h : ℝ) : ∀ᶠ a in atTop, ¬ Bad f a h :=
  ((ocost_tendsto f).eventually (ge_mem_nhds (by positivity))).mono fun _ => not_bad.mpr

lemma Bad.comp (H : Bad (f ≫ g) r h) :
    ∃ a b, r ≤ a + b + 1 ∧ Bad f a (h+1) ∧ Bad g b (h+1) := by
  have hf (a b : ℝ) (hab : a+b = r) (hb : ¬ Bad g b (h+1)) : Bad f a (h+1) := by
    subst r
    by_contra ha
    apply H.not_ge
    refine (ocost_comp ..).trans ((add_le_add (not_bad.mp ha) (not_bad.mp hb)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← two_mul]
    calc
      _ ≤ Real.exp 1 * _ := by gcongr; linarith [Real.add_one_le_exp 1]
      _ = _ := by rw [← Real.exp_add]; ring_nf
  by_contra! hn
  obtain ⟨b,hb⟩ := (eventually_good g (h+1)).exists
  obtain ⟨n,hf'⟩ := ((tendsto_atTop_add_const_left _ (r-b) tendsto_natCast_atTop_atTop).eventually
    (eventually_good f (h+1))).exists
  apply hf'
  clear hf'
  induction n with
  | zero => exact hf _ _ (by push_cast; ring) hb
  | succ n ih =>
    exact hf _ _ (by push_cast; ring)
      (hn _ (b - n - 1) (by linarith) ih)

lemma Bad.tsum {J : Type*} {f : J → (X ⟶ Y)} {a : J → ℝ}
    (H : Bad (∑' j, f j) r h) (ha : ∀ s : Finset J, ∑ j ∈ s, Real.exp (-a j) ≤ 1) :
    ∃ j, Bad (f j) (r - 1 - a j) (h + a j) := by
  by_contra! hn
  simp only [not_bad, neg_add, ← sub_eq_add_neg] at hn
  obtain ⟨hs, hc⟩ := split_budget ha hn
  exact H.not_ge (ocost_le_of_tendsto hs.hasSum (sub_lt_self _ zero_lt_one)
    (Eventually.of_forall hc))

end Bad

/-- Depth propagation including gain from an excursion. -/
def gain (l : Label) (x y M : ℝ) : ℝ :=
  l.phi x y - (M - max |x| |y|)/l.K

lemma gain_step {l : Label} (ha : l.a = 0) (hb : l.b = 0)
    {x y z M N : ℝ} (hM : max |x| |z| ≤ M) (hN : max |z| |y| ≤ N) :
    gain l x z M + gain l z y N ≤ gain l x y (max M N) := by
  simp only [gain, Label.phi, Label.s, ha, hb, neg_zero, Real.exp_zero, one_mul, max_self,
    sub_eq_add_neg, ← neg_div, ← add_div]
  apply div_le_div_of_nonneg_right _ l.pos.le
  let d := max (x + -z) 0 + max (z + -y) 0 - max (x + -y) 0
  have h1 := le_max_left (x + -z) 0
  have h2 := le_max_left (z + -y) 0
  have h3 := le_max_right (x + -z) 0
  have h4 := le_max_right (z + -y) 0
  have hd : 0 ≤ d := sub_nonneg.mpr (max_le (by linarith) (by linarith))
  have hz : |z| ≤ max |x| |y| + d := by
    dsimp [d]
    obtain ⟨_,_⟩ := abs_le.mp (le_max_left |x| |y|)
    obtain ⟨_,_⟩ := abs_le.mp (le_max_right |x| |y|)
    rcases max_choice (x + -y) 0 with h | h <;> rw [h] <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hm := le_add_of_nonneg_right (a := max |x| |y|) hd
  rcases max_choice M N with h | h <;> rw [h]
  · have := max_le ((le_max_left ..).trans hm) hz
    unfold d at this
    linarith only [this,hN]
  · have := max_le hz ((le_max_right ..).trans hm)
    unfold d at this
    linarith only [this,hM]

def Alloc (Φ : Growth) (u : ℝ) (S : Shape) :=
  ∀ s : Finset S.ι, ∑ z ∈ s, Real.exp (-(Φ (|u| + ell (S.d z)))) ≤ 1

variable {I : Type*} {u : I → ℝ}

lemma alloc {S : I → Shape} (h : Format u S) :
    ∃ Φ, ∀ i, Alloc Φ (u i) (S i) := by
  let G : Grading u (fun i => (S i).ι) :=
    ⟨fun i z => ((S i).d z).natAbs, fun i => (S i).finite, h⟩
  obtain ⟨a,⟨Φ,hΦ⟩,_,ha⟩ := G.allocation
  refine ⟨Φ, fun i s => le_trans (Finset.sum_le_sum fun z _ =>
    Real.exp_le_exp.mpr (neg_le_neg ?_)) (ha i s)⟩
  specialize hΦ ⟨i,z⟩
  dsimp [Grading.param, G] at hΦ
  refine (le_abs_self _).trans (hΦ.trans (Φ.mono ?_))
  rw [abs_of_nonneg (by positivity)]
  simp

lemma height_exists {k : I → ℕ} (hk : Moderate u (fun i => k i)) :
    ∃ D : I → ℕ, Poly u (fun i => D i) ∧ ∀ i, k i < 2 ^ D i := by
  let a i := ell (k i) * (Real.log 2)⁻¹
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : Poly u a := hk.ell.mul (.const ..)
  refine ⟨fun i => ⌈a i⌉₊, (ha.add (.const _ 1)).of_le' (fun i => by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact (Nat.ceil_lt_add_one (by dsimp [a]; positivity)).le), ?_⟩
  intro i
  have h := Nat.le_ceil (a i)
  unfold a at h
  have hz := Real.exp_le_exp.mpr ((mul_inv_le_iff₀ hp).mp h)
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num), exp_ell] at hz
  exact_mod_cast lt_of_lt_of_le (show (k i : ℝ) < 1 + |(k i : ℝ)| by simp) hz

structure Desk where
  P : Growth
  Φ : Growth
  δ : ℝ
  v : ℝ
  m : ℕ
  l : Label

def allocAt (T : Desk) (M : ℝ) := T.Φ (|T.v| + ell M)
def width (T : Desk) := ell ((T.m : ℝ) + 2)
def margin (T : Desk) (M : ℝ) := allocAt T M + width T + 2

def budget (T : Desk) (M h : ℝ) (D : ℕ) :=
  T.P (|T.v| + ell M + ell M + (h + D * margin T M)) + D * margin T M

def fee (δ : ℝ) (s : Finset ℕ) (H : ℝ) := ∑ j ∈ s, (H - δ * j)

lemma width_nn (T : Desk) : 0 ≤ width T := ell_nonneg _
lemma margin_nn (T : Desk) (M) : 0 ≤ margin T M := by
  unfold margin allocAt width
  positivity

lemma alloc_mono (T : Desk) {M N : ℝ} (h : |M| ≤ N) : allocAt T M ≤ allocAt T N :=
  T.Φ.mono (add_le_add le_rfl (ell_le_iff.mpr (h.trans (le_abs_self _))))

lemma fee_step (T : Desk) {s : Finset ℕ} {D : ℕ} {M N h h' : ℝ}
    (hs : s.Nonempty) (hM : |M| ≤ N) (hh : h' ≤ h + margin T N) :
    fee T.δ s (budget T M h' D) + margin T N ≤ fee T.δ s (budget T N h (D+1)) := by
  have he := ell_le_iff.mpr (hM.trans (le_abs_self _))
  have hm := margin_nn T N
  have hle : margin T M ≤ margin T N :=
    add_le_add (add_le_add (alloc_mono T hM) le_rfl) le_rfl
  have hb : budget T M h' D + margin T N ≤ budget T N h (D+1) := by
    have he' := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) D)
    unfold budget
    rw [add_assoc]
    push_cast
    exact add_le_add (T.P.mono (by linarith only [he,he',hh])) (by linarith only [he'])
  obtain ⟨j,hj⟩ := hs
  unfold fee
  rw [← s.add_sum_erase _ hj, ← s.add_sum_erase (fun j => budget T N _ _ - T.δ * j) hj,
    add_right_comm]
  exact add_le_add (by linarith only [hb]) (Finset.sum_le_sum fun _ _ => by linarith only [hb,hm])

variable {𝒞 : Type*} [Category* 𝒞] [Preadditive 𝒞] [CostCat 𝒞] {A : PropCat 𝒞}

def dep (A : PropCat 𝒞) (x : A.toShape.ι) : ℝ := A.toShape.d x

structure Sparse (a b : ℕ) (last : Bool) (s : Finset ℕ) : Prop where
  ne : s.Nonempty
  sub : s ⊆ Finset.Ico a b
  stop : last → b-1 ∈ s

/-- Witness estimate for at most d remaining gates. -/
def Fast (T : Desk) (a b : ℕ) (last : Bool) (d : ℕ) (F : End A) : Prop :=
  ∀ D, d ≤ D → ∀ x y r h, 1 ≤ h → Bad (F.asHom.mat y x) r h →
    ∃ M, max |dep A x| |dep A y| ≤ M ∧ ∃ s, Sparse a b last s ∧
      r < gain T.l (dep A x) (dep A y) M + fee T.δ s (budget T M h D)

namespace Fast

variable {T : Desk} {a b c d : ℕ} {last : Bool} {F G : End A}

lemma mono {d' : ℕ} (hf : Fast T a b last d F) (hle : d ≤ d') : Fast T a b last d' F :=
  fun _ h => hf _ (hle.trans h)

lemma zero : Fast T a b last d (0 : End A) := by
  intro _ _ _ _ _ _ _ h
  exact False.elim (not_bad.mpr (show ocost 0 _ ≤ _ by simp) h)

lemma left (hf : Fast T a c false d F) (h : c ≤ b) : Fast T a b false d F := by
  intro D hD x y r h' hh hb
  obtain ⟨M,hM,s,hs,hb⟩ := hf D hD x y r h' hh hb
  exact ⟨M,hM,s,⟨hs.ne,hs.sub.trans (Finset.Ico_subset_Ico le_rfl h), by simp⟩,hb⟩

lemma right (hf : Fast T c b last d F) (h : a ≤ c) : Fast T a b last d F := by
  intro D hD x y r h' hh hb
  obtain ⟨M,hM,s,hs,hb⟩ := hf D hD x y r h' hh hb
  exact ⟨M,hM,s,⟨hs.ne,hs.sub.trans (Finset.Ico_subset_Ico h le_rfl), hs.stop⟩,hb⟩

lemma sum {J : Type*} [Fintype J] {L : J → End A}
    (hcard : Fintype.card J ≤ T.m + 2)
    (h : ∀ j, Fast T a b last d (L j)) :
    Fast T a b last (d+1) (∑ j, L j) := by
  intro D hD x y r h' hh hb
  cases D with
  | zero => omega
  | succ D =>
    change Bad ((∑ j, (L j).asHom).mat y x) _ _ at hb
    rw [MatSystem.mat_sum, Mat.sum_apply, ← tsum_fintype (L := .unconditional _)] at hb
    have hsum (s : Finset J) : ∑ _ ∈ s, Real.exp (-width T) ≤ 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _),
        one_mul, width, exp_ell]
      have : (s.card : ℝ) ≤ (T.m:ℝ)+2 := by exact_mod_cast s.card_le_univ.trans hcard
      linarith [le_abs_self ((T.m:ℝ)+2)]
    obtain ⟨j,hb⟩ := hb.tsum (a := fun _ => width T) hsum
    obtain ⟨M,hM,s,hs,hb⟩ := h j D (by omega) x y _ _
      (hh.trans (le_add_of_nonneg_right (width_nn T))) hb
    refine ⟨M,hM,s,hs,?_⟩
    have hm : width T + 1 ≤ margin T M := by
      have : 0 ≤ allocAt T M := T.Φ.nonneg _
      unfold margin
      linarith
    have hn : 0 ≤ M := le_trans (by positivity) hM
    linarith only [hb,hm, fee_step T (D := D) hs.ne (le_of_eq (abs_of_nonneg hn))
      (show h' + width T ≤ h' + margin T M by linarith)]

lemma add (hf : Fast T a b last d F) (hg : Fast T a b last d G) :
    Fast T a b last (d+1) (F+G) := by
  have h := sum (L := fun t : Bool => if t then F else G)
    (T := T) (a := a) (b := b) (d := d) (last := last)
    (by simp) (fun _ => by split <;> assumption)
  simpa using h

lemma mul (h₁ : T.l.a = 0) (h₂ : T.l.b = 0) (hal : Alloc T.Φ T.v A.toShape)
    (hf : Fast T a c false d F) (hg : Fast T c b last d G)
    (ha : a ≤ c) (hc : c ≤ b) :
    Fast T a b last (d+1) (G*F) := by
  intro D hD x y r h hh hb
  cases D with
  | zero => omega
  | succ D =>
    change Bad ((F.asHom.mat.comp G.asHom.mat) y x) _ _ at hb
    rw [Mat.comp_apply] at hb
    obtain ⟨z,hb⟩ := hb.tsum (a := fun z => allocAt T (dep A z)) hal
    obtain ⟨r₁,r₂,hr,hf',hg'⟩ := hb.comp
    let k := allocAt T (dep A z)
    have hk : 0 ≤ k := T.Φ.nonneg _
    have hh' : 1 ≤ h + k + 1 := by linarith only [hk,hh]
    have hd : d ≤ D := by omega
    obtain ⟨M,hM,s,hs,hf'⟩ := hf D hd x z _ _ hh' hf'
    obtain ⟨N,hN,t,ht,hg'⟩ := hg D hd z y _ _ hh' hg'
    refine ⟨max M N, max_le
      (le_max_of_le_left ((le_max_left ..).trans hM))
      (le_max_of_le_right ((le_max_right ..).trans hN)), s ∪ t,
      ⟨hs.ne.mono Finset.subset_union_left, Finset.union_subset
       (hs.sub.trans (Finset.Ico_subset_Ico le_rfl hc))
       (ht.sub.trans (Finset.Ico_subset_Ico ha le_rfl)),
       fun h => Finset.mem_union_right _ (ht.stop h)⟩, ?_⟩
    have hst : Disjoint s t := Finset.disjoint_left.mpr fun _ h₁ h₂ => by
      exact (Finset.mem_Ico.mp (hs.sub h₁)).2.not_ge (Finset.mem_Ico.mp (ht.sub h₂)).1
    have hfee (H) : fee T.δ (s ∪ t) H = fee T.δ s H + fee T.δ t H := Finset.sum_union hst
    rw [hfee]
    have hp : k ≤ allocAt T (max M N) :=
      alloc_mono T (le_max_of_le_left ((le_max_right ..).trans hM))
    have hk' : k+2 ≤ margin T (max M N) := by
      unfold margin; linarith only [hp,width_nn T]
    have hm : h+k+1 ≤ h + margin T (max M N) := by linarith only [hk']
    have hM' : |M| ≤ max M N := by
      rw [abs_of_nonneg (le_trans (by positivity) hM)]
      exact le_max_left ..
    have hN' : |N| ≤ max M N := by
      rw [abs_of_nonneg (le_trans (by positivity) hN)]
      exact le_max_right ..
    change r - 1 - k ≤ _ at hr
    linarith only [hr,hf',hg',hk',hk,gain_step h₁ h₂ hM hN,
      fee_step T (D := D) hs.ne hM' hm, fee_step T (D := D) ht.ne hN' hm]
end Fast
end BSD.P3.Vol.Bit.Vane

end OAI.NumberTheory.BirchSwinnertonDyer
