module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Random.Eval
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Product.Multiply
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-!
# Prefix inclusion

Apply multiplication of sections to evaluations after random tests.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Grid.IsProd
open Sheet SectCode C11EC OAI.NumberTheory.HeckeWeil.AR Rand OAI.NumberTheory.RankCircuits.Mean Filter Topology

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
  {V₁ V₂ V : C.Ob}
variable [C.ProductLength]

private lemma gap_bound {f : C.Arr} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    {U : Ω ι → C.Cut} {W : Ω κ → C.Cut} {Z : Ω μ → C.Cut}
    (hu : ∀ b, U b ≤ V₁.full) (hw : ∀ b, W b ≤ V₂.full) (hz : ∀ b, Z b ≤ V.full)
    {P Q R} (hp : P ≤ V₁.full) (hq : Q ≤ V₂.full)
    {δ}
    (pu : 𝖤 (fun b ↦ gap P (U b)) ≤ δ)
    (qw : 𝖤 (fun b ↦ gap Q (W b)) ≤ δ)
    (zr : 𝖤 (fun b ↦ gap (Z b) R) ≤ δ)
    (i : ι → μ) (j : κ → μ)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (le : ∀ b, f.map (U (b ∘ i) * W (b ∘ j)) ≤ Z b) :
    gap (f.map (P * Q)) R ≤ (len V₂.full + len V₁.full + 1) * δ := by
  calc
    _ = 𝖤 (fun _ : Ω μ ↦ gap (f.map (P * Q)) R) := (law.const _).symm
    _ ≤ 𝖤 (fun b ↦ len V₂.full * gap P (U (b ∘ i)) +
        len V₁.full * gap Q (W (b ∘ j)) + gap (Z b) R) := by
      refine law.mono (.const _) (.add (.add ((bdd_gap fun _ ↦ hp).const_mul _)
        ((bdd_gap fun _ ↦ hq).const_mul _)) (bdd_gap hz)) fun b ↦ ?_
      refine (gap_triangle ..).trans (add_le_add ?_ le_rfl)
      refine (gap_anti_right _ (le b)).trans ((f.gap_map_le ..).trans ?_)
      refine (gap_triangle _ (U (b ∘ i) * Q) _).trans ?_
      rw [Cut.gap_mul_right hp (hu _) hq, Cut.gap_mul_left (hu _) hq (hw _), mul_comm]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (len_mono hq) (gap_nonneg ..))
        (mul_le_mul_of_nonneg_right (len_mono (hu _)) (gap_nonneg ..))
    _ ≤ _ := by
      rw [law.add, law.add, law.const_mul, law.const_mul,
        avg_restrict (fun b ↦ gap P (U b)) i hi, avg_restrict (fun b ↦ gap Q (W b)) j hj,
        add_mul, add_mul, one_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left pu (Cut.len_nonneg _))
        (mul_le_mul_of_nonneg_left qw (Cut.len_nonneg _))) zr

variable [C.Linear KB]
  {I₁ I₂ I Λ₁ Λ₂ Λ : Type} [Fintype I₁] [Fintype I₂] [Fintype I]
  {g₁ : Grid V₁ I₁ Λ₁} {g₂ : Grid V₂ I₂ Λ₂} {g : Grid V I Λ}
  {e : I₁ ⊕ I₂ ≃ I} {l : Λ ≃ Λ₁ × Λ₂} {f : C.Arr}
  (hg : g.IsProd g₁ g₂ e l f)
  {A₁ : Atlas I₁ Λ₁} {A₂ : Atlas I₂ Λ₂} {A : Atlas I Λ}
  (hA : A = A₁.prod A₂ e l)
  (x : I → ℤ)

local notation "x₁" => (x ∘ e ∘ Sum.inl)
local notation "x₂" => (x ∘ e ∘ Sum.inr)

variable [Fintype Λ₁] [Fintype Λ₂] [Fintype Λ] [C.Reg] [C.Complete] [CodeFacts]

include hg hA

omit [C.ProductLength] in
private lemma seen_product {ι κ μ : Type}
    (F : ι → C.Cut) (G : κ → C.Cut) (J : μ → C.Cut)
    (b : Ω ι) (c : Ω κ) (d : Ω μ)
    (h : ∀ m, (∃ i, d m = b i ∧ J m = f.map (F i * V₂.full)) ∨
      (∃ j, d m = c j ∧ J m = f.map (V₁.full * G j)))
    (H K : Twist) (z) :
    f.map (g₁.seen A₁ x₁ F H b z * g₂.seen A₂ x₂ G K c z) ≤
      g.seen A x J (H + K) d z := by
  let s₁ := g₁.sec A₁ x₁ H
  let s₂ := g₂.sec A₂ x₂ K
  let s := g.sec A x (H + K)
  obtain ⟨a,ha,ev⟩ := hg.multiply hA x H.isTwist K.isTwist
  change a :ₒ s₁.obj * s₂.obj ⟶ s.obj at ha
  change ∀ t, s.ev t ⊚ a = f ⊚ (s₁.ev t * s₂.ev t) at ev
  let X := a.map (s₁.tests b F * s₂.tests c G)
  have ex t : (s.ev t).map X =
      f.map (g₁.seen A₁ x₁ F H b t * g₂.seen A₂ x₂ G K c t) := by
    rw [← Arr.map_comp, ev, Arr.map_comp, Arr.map_mul_cut (by wt) (by wt)]
    rfl
  rw [← ex]
  refine (s.ev z).map_mono (show X ≤ s.tests d J from (le_tests_iff ..).mpr ⟨by wt, ?_⟩)
  intro m
  rw [ex]
  rcases h m with ⟨i,u,v⟩ | ⟨j,u,v⟩ <;> rw [u,v]
  · exact f.map_mono (mul_le_mul' (seen_sample ..) (seen_le_full ..))
  · exact f.map_mono (mul_le_mul' (seen_le_full ..) (seen_sample ..))

variable [Clamp]
  {ι κ : Type} [Fintype ι] [Fintype κ]
  (F : ι → C.Cut) (G : κ → C.Cut)
  {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)

include ha hb

local notation "d₁" => Deg.addCuts (g₁.delta A₁ x₁) F a
local notation "d₂" => Deg.addCuts (g₂.delta A₂ x₂) G b

private lemma below
    {s t s' t' : ℝ} (hs : s' < s) (ht : t' < t) :
    let c := Sum.elim a b
    let J := Sum.elim (fun i ↦ f.map (F i * V₂.full)) (fun j ↦ f.map (V₁.full * G j))
    f.map ((d₁).hi s * (d₂).hi t) ≤ ((g.delta A x).addCuts J c).hi (s' + t') := by
  intro c J
  rw [← gap_eq_zero]
  refine le_antisymm ?_ (gap_nonneg ..)
  have lim : Tendsto (fun δ ↦ (len V₂.full + len V₁.full + 1) * δ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using! (tendsto_nhdsWithin_of_tendsto_nhds (a := 0) (s := Set.Ioi 0)
      (tendsto_id.const_mul (len V₂.full + len V₁.full + 1)))
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  have hc (k) : 0 ≤ c k := by cases k; exact ha _; exact hb _
  have mass_eq : Rand.mass c = Rand.mass a + Rand.mass b := by
    simp [Rand.mass, c, Fintype.sum_sum_type]
  obtain ⟨n,h₁,h₂,h⟩ := ((g₁.eventually_seen_low A₁ x₁ F ha hs hδ).and
    ((g₂.eventually_seen_low A₂ x₂ G hb ht hδ).and
    (g.eventually_seen_high A x J hc (s'+t') hδ))).exists
  let H := Twist.std ⌈(Rand.mass a - s') * vol n⌉
  let K := Twist.std ⌈(Rand.mass b - t') * vol n⌉
  specialize h₁ (H := H) (Int.le_ceil _) 0
  specialize h₂ (H := K) (Int.le_ceil _) 0
  specialize h (H := H+K) (by
    simp only [H, K, Twist.deg_add, Twist.deg_std, Int.cast_add, mass_eq]
    linarith only [Int.ceil_lt_add_one ((Rand.mass a - s') * vol n),
      Int.ceil_lt_add_one ((Rand.mass b - t') * vol n)]) 0
  let i (k : Batch a n) : Batch c n := ⟨.inl k.1,k.2⟩
  let j (k : Batch b n) : Batch c n := ⟨.inr k.1,k.2⟩
  have p := Clamp.addCuts (g₁.delta_fullOn A₁ x₁) F ha
  have q := Clamp.addCuts (g₂.delta_fullOn A₂ x₂) G hb
  refine gap_bound (V := V) ?_ ?_ ?_ (p.le (p.hi_reg s)) (q.le (q.hi_reg t))
    h₁ h₂ h i j ?_ ?_ ?_
  · exact fun _ ↦ seen_le_full ..
  · exact fun _ ↦ seen_le_full ..
  · exact fun _ ↦ seen_le_full ..
  · rintro ⟨_,_⟩ ⟨_,_⟩ e; cases e; rfl
  · rintro ⟨_,_⟩ ⟨_,_⟩ e; cases e; rfl
  intro d
  refine hg.seen_product hA (amp n • x) _ _ _ (d ∘ i) (d ∘ j) d ?_ H K 0
  rintro ⟨k|k,r⟩
  · exact .inl ⟨⟨k,r⟩,rfl,rfl⟩
  · exact .inr ⟨⟨k,r⟩,rfl,rfl⟩

lemma inclusion (s t : ℝ) :
    f.map ((d₁).hi s * (d₂).hi t) ≤
      ((g.delta A x).addCuts
        (Sum.elim (fun i ↦ f.map (F i * V₂.full)) (fun j ↦ f.map (V₁.full * G j)))
        (Sum.elim a b)).hi (s+t) := by
  have hc (k) : 0 ≤ Sum.elim a b k := by cases k; exact ha _; exact hb _
  apply ge_of_tendsto ((Clamp.addCuts (g.delta_fullOn A x) _ hc).hi_left (s+t))
  filter_upwards [self_mem_nhdsWithin] with u (hu : u < s + t)
  obtain ⟨s',hs',hs⟩ := exists_between (sub_lt_iff_lt_add.mpr hu)
  rw [← add_sub_cancel s' u]
  exact hg.below hA x F G ha hb hs (by linarith only [hs'])

end OAI.NumberTheory.BSD.RADCOM.C11.Grid.IsProd
