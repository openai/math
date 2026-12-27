module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Stretched


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology
open Real (exp)
open CategoryTheory

namespace BSD.Bound

variable {I J : Type*} {u v N M z x y : I → ℝ}

def Relief (u N z : I → ℝ) : Prop :=
  ∃ p : Growth, ∀ i, z i ≤ exp (-N i + p |u i|)

namespace Relief

lemma pointwise (h : Poly u x) (e : ∀ i, z i ≤ exp (-N i + x i)) :
    Relief u N z := by
  obtain ⟨p,h⟩ := h
  refine ⟨p, fun i => (e i).trans (Real.exp_le_exp.mpr ?_)⟩
  exact add_le_add le_rfl ((le_abs_self _).trans (h i))

lemma of_exp (h : ∀ i, z i ≤ exp (-N i)) : Relief u N z :=
  ⟨0, by simpa⟩

lemma zero (u N : I → ℝ) : Relief u N (fun _ => 0) :=
  of_exp fun _ => (Real.exp_pos _).le

lemma of_le (h : Relief u N x) (e : ∀ i, y i ≤ x i) : Relief u N y :=
  h.imp fun _ h i => (e i).trans (h i)

lemma congr (h : Relief u N x) (e : ∀ i, x i = y i) : Relief u N y :=
  funext e ▸ h

lemma mono (h : Relief u N z) (e : Poly v u) : Relief v N z :=
  let ⟨p, hp⟩ := h
  pointwise (e.abs.growth p) hp

lemma comp (h : Relief u N z) (r : J → I) :
    Relief (fun j => u (r j)) (fun j => N (r j)) (fun j => z (r j)) :=
  h.imp fun _ hp j => hp (r j)

lemma reindex (h : Relief u N z) {w : J → ℝ} (r : J → I)
    (e : Poly w (fun j => u (r j))) :
    Relief w (fun j => N (r j)) (fun j => z (r j)) :=
  (h.comp r).mono e

lemma shift (h : Relief u N z) (e : ∀ i, M i ≤ N i) : Relief u M z := by
  obtain ⟨p,h⟩ := h
  refine ⟨p, fun i => (h i).trans ?_⟩
  gcongr
  exact e i

lemma worse (h : Relief u N z) (b : Poly u x) (e : ∀ i, M i ≤ N i + x i) :
    Relief u M z := by
  obtain ⟨p,h⟩ := h
  refine pointwise (b.add ((Poly.refl u).abs.growth p)) fun i =>
    (h i).trans (Real.exp_le_exp.mpr ?_)
  linarith [e i]

lemma add (h : Relief u N x) (k : Relief u N y) :
    Relief u N (fun i => x i + y i) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,k⟩ := k
  refine ⟨p+q+1, fun i => ?_⟩
  rw [Growth.add_apply, Growth.one_apply, Growth.add_apply, ← add_assoc, Real.exp_add _ 1]
  calc
    _ ≤ exp (-N i + (p |u i| + q |u i|)) * 2 := by
      rw [mul_two]
      apply add_le_add
      · exact (h i).trans (Real.exp_le_exp.mpr
          (by linarith [q.nonneg |u i|]))
      · exact (k i).trans (Real.exp_le_exp.mpr
          (by linarith [p.nonneg |u i|]))
    _ ≤ _ := by
      gcongr
      linarith [Real.add_one_le_exp 1]

lemma product (h : Relief u N x) (k : Relief u M y) (p : ∀ i, 0 ≤ y i) :
    Relief u (fun i => N i + M i) (fun i => x i * y i) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,k⟩ := k
  refine ⟨a+b, fun i =>
    (mul_le_mul (h i) (k i) (p i) (Real.exp_pos _).le).trans ?_⟩
  rw [← Real.exp_add, Growth.add_apply]
  exact Real.exp_le_exp.mpr (by linarith)

lemma of_moderate (h : Moderate u x) : Relief u (fun _ => 0) x := by
  obtain ⟨p,h⟩ := h.bound
  exact ⟨p, fun i => by simpa using (le_abs_self _).trans (h i)⟩

lemma mul (h : Relief u N x) (k : Moderate u y) (p : ∀ i, 0 ≤ y i) :
    Relief u N (fun i => x i * y i) := by
  simpa only [add_zero] using h.product (of_moderate k) p

lemma sum {A : I → Type*} {s : ∀ i, Finset (A i)} {f : ∀ i, A i → ℝ}
    (h : Relief (fun p : Σ i, (s i) => u p.1) (fun p => N p.1) (fun p => f p.1 p.2))
    (m : Moderate u (fun i => (s i).card)) :
    Relief u N (fun i => ∑ a ∈ s i, f i a) := by
  obtain ⟨p,h⟩ := h
  have hp : Relief u N (fun i => exp (-N i + p |u i|)) := ⟨p, fun _ => le_rfl⟩
  refine (hp.mul m fun _ => by positivity).of_le fun i => ?_
  rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun a ha => h ⟨i,a,ha⟩

lemma univ {A : I → Type*} [∀ i, Fintype (A i)] {f : ∀ i, A i → ℝ}
    (h : Relief (fun p : Σ i, A i => u p.1) (fun p => N p.1) (fun p => f p.1 p.2))
    (m : Moderate u (fun i => Nat.card (A i))) :
    Relief u N (fun i => ∑ a, f i a) := by
  refine sum ?_ (by simpa only [Finset.card_univ, Nat.card_eq_fintype_card] using m)
  exact h.comp (fun p : Σ i, ↥(Finset.univ (α := A i)) => ⟨p.1,p.2⟩)

lemma cases (s : I → Prop)
    (h : Relief (fun i : Subtype s => u i) (fun i => N i) (fun i => z i))
    (k : Relief (fun i : {i // ¬ s i} => u i) (fun i => N i) (fun i => z i)) :
    Relief u N z := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,k⟩ := k
  refine ⟨p+q, fun i => ?_⟩
  rw [Growth.add_apply]
  by_cases hi : s i
  · exact (h ⟨i,hi⟩).trans (Real.exp_le_exp.mpr
      (add_le_add le_rfl (le_add_of_nonneg_right (q.nonneg _))))
  · exact (k ⟨i,hi⟩).trans (Real.exp_le_exp.mpr
      (add_le_add le_rfl (le_add_of_nonneg_left (p.nonneg _))))

/-- Absorb a log-precision allowance. -/
lemma absorb (p : Growth) :
    ∃ q : Growth, ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, 0 ≤ x → p (t + ell x) ≤ q t + x/2 := by
  obtain ⟨r,hr⟩ := (p+p).threshold
  refine ⟨p.comp (Growth.id + r), fun t ht x hx => ?_⟩
  rw [Growth.comp_apply, Growth.add_apply, Growth.id_apply, max_eq_right ht]
  rcases le_total x (r t) with h|h
  · exact (p.mono (add_le_add le_rfl ((ell_le x).trans
      (by simpa [abs_of_nonneg hx])))).trans (le_add_of_nonneg_right (by positivity))
  · have h := hr t ht x h
    rw [Growth.add_apply] at h
    linarith [p.nonneg (t + r t)]

lemma tendsto_zero (h : Relief u N z) (hz : ∀ i, 0 ≤ z i)
    (hu : Poly (fun i => ell (N i)) u) {l : Filter I} (hl : Tendsto N l atTop) :
    Tendsto z l (𝓝 0) := by
  obtain ⟨p,h⟩ := h.mono hu
  obtain ⟨q,b⟩ := absorb p
  have e : Tendsto (fun i => exp (-(N i / 2) + q 0)) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <|
      tendsto_atBot_add_const_right _ _ <|
      tendsto_neg_atTop_atBot.comp (hl.atTop_div_const (by norm_num))
  refine squeeze_zero' (Eventually.of_forall hz) ?_ e
  filter_upwards [hl.eventually (eventually_ge_atTop 0)] with i hi
  refine (h i).trans (Real.exp_le_exp.mpr ?_)
  specialize b 0 le_rfl _ hi
  rw [zero_add] at b
  rw [abs_of_nonneg (ell_nonneg _)]
  linarith

lemma tendsto {A : Type*} [PseudoMetricSpace A] {f : I → A} {a : A}
    (h : Relief u N (fun i => dist (f i) a)) (hu : Poly (fun i => ell (N i)) u)
    {l : Filter I} (hl : Tendsto N l atTop) :
    Tendsto f l (𝓝 a) :=
  tendsto_iff_dist_tendsto_zero.mpr <| h.tendsto_zero (fun _ => dist_nonneg) hu hl

noncomputable abbrev cost (u : I → ℝ) (p : I × ℕ) : ℝ := |u p.1| + ell p.2

abbrev step (p : I × ℕ) : ℝ := p.2

/-- Successive bounds give a bound to any later term. -/
lemma tail {A : I → Type*} [∀ i, PseudoMetricSpace (A i)] {f : ∀ i, ℕ → A i}
    (h : Relief (cost u) step (fun p => dist (f p.1 (p.2+1)) (f p.1 p.2))) :
    ∃ p : Growth, ∀ i (n m : ℕ), n ≤ m →
      dist (f i n) (f i m) ≤ exp (-↑n + p (cost u (i,n))) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,b⟩ := absorb p
  let r := exp (-(1/2))
  let c := (1-r)⁻¹
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hs : HasSum (fun n : ℕ => r^n) c :=
    hasSum_geometric_of_lt_one hr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨q + Growth.const c, fun i n m nm => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le nm
  let C := exp (-↑n + q (cost u (i,n)))
  calc
    _ ≤ ∑ j ∈ Finset.range k, dist (f i (n+j)) (f i (n+(j+1))) := by
      exact dist_le_range_sum_dist (fun j => f i (n+j)) k
    _ ≤ ∑ j ∈ Finset.range k, C * r^j := Finset.sum_le_sum fun j _ => by
      rw [← add_assoc, dist_comm]
      refine (h (i,n+j)).trans ?_
      dsimp [C,r,cost,step]
      rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_add, Real.exp_le_exp]
      specialize b (|u i| + ell n) (by positivity) j (by positivity)
      have : |(|u i|) + ell (↑n+↑j)| ≤ |u i| + ell n + ell j := by
        rw [abs_of_nonneg (by positivity : 0 ≤ |u i| + ell (↑n+↑j))]
        linarith [ell_add n j]
      linarith [p.mono this]
    _ ≤ C * c := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [← hs.tsum_eq]
      exact hs.summable.sum_le_tsum _ (fun _ _ => pow_nonneg hr _)
    _ ≤ _ := by
      rw [Growth.add_apply, Growth.const_apply, ← add_assoc, Real.exp_add _ |c|]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      linarith [le_abs_self c, Real.add_one_le_exp |c|]

open Depth Depth.RankCat

variable {C : Type*} [Category* C] [Preadditive C] [RankCat C]

/-- Tame completion under relief bounds on successive differences.
Tameness of approximants can use the precision as an extra parameter;
the error bound has only its log. -/
theorem complete {T : TameSys C} [T.Law] [T.RankComplete]
    {D : Type} {u : D → ℝ} {X Y : D → C} {f : ∀ i, ℕ → (X i ⟶ Y i)}
    (hX : T.GoodObj u X) (hY : T.GoodObj u Y)
    (hf : T.GoodMap (fun p : D × ℕ => |u p.1| + p.2) (fun p => f p.1 p.2))
    (e : Relief (cost u) step (fun p => rk (f p.1 (p.2+1) - f p.1 p.2))) :
    ∃ g, T.GoodMap u g ∧ (∀ i, Tendsto (f i) atTop (𝓝 (g i))) ∧
      Relief (cost u) step (fun p => rk (f p.1 p.2 - g p.1)) := by
  obtain ⟨p,b⟩ := tail (f := f) e
  obtain ⟨q,bq⟩ := absorb p
  let s (i : D) (n : ℕ) := ⌈2 * q |u i|⌉₊ + n + n
  obtain ⟨g,hg,t⟩ := TameSys.RankComplete.complete
    (f := fun i n => f i (s i n)) hX hY (by
      let w (p : D × ℕ) := |u p.1| + ↑p.2
      refine (hf.reindex (fun p : D × ℕ => (p.1,s p.1 p.2))).mono ?_
      have pu : Poly w (fun p => u p.1) := (Poly.refl w).of_le' fun i =>
        le_add_of_nonneg_right (Nat.cast_nonneg _)
      refine ((((Poly.const w 2).mul (pu.abs.growth q)).add (Poly.const _ 1)).add
        ((Poly.refl w).add (Poly.refl w))).of_le' ?_
      rintro ⟨i,n⟩
      dsimp [s,w]
      rw [abs_of_nonneg (by positivity)]
      push_cast
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * q |u i|), abs_nonneg (u i)])
    (by
      intro i n
      rw [← dist_eq_rk, dist_comm]
      refine (b i (s i n) _ (by dsimp [s]; omega)).trans (Real.exp_le_exp.mpr ?_)
      specialize bq |u i| (abs_nonneg _) (s i n) (by positivity)
      dsimp [cost,s] at bq ⊢
      push_cast at bq ⊢
      linarith [Nat.le_ceil (2 * q |u i|)])
  have h : Relief (cost u) step (fun p => dist (f p.1 p.2) (g p.1)) := by
    refine ⟨p, ?_⟩
    rintro ⟨i,n⟩
    refine le_of_tendsto (tendsto_const_nhds.dist (t i)) ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [abs_of_nonneg (by unfold cost; positivity)]
    exact b _ _ _ (by dsimp [s]; omega)
  refine ⟨g,hg,fun i => ?_,h⟩
  exact (h.comp (fun n : ℕ => (i,n))).tendsto
    ((Poly.const _ |u i|).add (Poly.refl _)) tendsto_natCast_atTop_atTop

variable {U V W X : I → C}

lemma rankAdd {f g : ∀ i, U i ⟶ V i}
    (h : Relief u N (fun i => rk (f i))) (k : Relief u N (fun i => rk (g i))) :
    Relief u N (fun i => rk (f i + g i)) :=
  (h.add k).of_le fun _ => rk_add_le ..

lemma rankPost {f : ∀ i, U i ⟶ V i}
    (h : Relief u N (fun i => rk (f i))) (g : ∀ i, V i ⟶ W i) :
    Relief u N (fun i => rk (f i ≫ g i)) :=
  h.of_le fun _ => rk_comp_le_left ..

lemma rankPre {f : ∀ i, U i ⟶ V i}
    (h : Relief u N (fun i => rk (f i))) (g : ∀ i, W i ⟶ U i) :
    Relief u N (fun i => rk (g i ≫ f i)) :=
  h.of_le fun _ => rk_comp_le_right ..

lemma rankThrough {f : ∀ i, U i ⟶ V i}
    (h : Relief u N (fun i => rk (f i)))
    (a : ∀ i, W i ⟶ U i) (b : ∀ i, V i ⟶ X i) :
    Relief u N (fun i => rk (a i ≫ f i ≫ b i)) :=
  (h.rankPost b).rankPre a

lemma rankSum {A : I → Type*} {s : ∀ i, Finset (A i)} {f : ∀ i, A i → (U i ⟶ V i)}
    (h : Relief (fun p : Σ i, (s i) => u p.1) (fun p => N p.1)
      (fun p => rk (f p.1 p.2)))
    (m : Moderate u (fun i => (s i).card)) :
    Relief u N (fun i => rk (∑ a ∈ s i, f i a)) :=
  (sum (f := fun i a => rk (f i a)) h m).of_le fun i => norm_sum_le (s i) (f i)

/-- Two arrows equal up to an error. -/
abbrev Near (u N : I → ℝ) (f g : ∀ i, U i ⟶ V i) : Prop :=
  Relief u N (fun i => rk (f i - g i))

namespace Near

variable {f g k l : ∀ i, U i ⟶ V i}

lemma of_eq (e : ∀ i, f i = g i) : Near u N f g :=
  (zero u N).of_le fun i => by simp [e]

lemma refl (u N : I → ℝ) (f : ∀ i, U i ⟶ V i) : Near u N f f :=
  of_eq fun _ => rfl

lemma symm (h : Near u N f g) : Near u N g f :=
  h.congr fun _ => rk_sub_comm ..

lemma trans (h : Near u N f g) (d : Near u N g k) : Near u N f k :=
  (h.add d).of_le fun i => dist_triangle (f i) (g i) (k i)

lemma mono (h : Near u N f g) (e : Poly v u) : Near v N f g :=
  Relief.mono h e

lemma shift (h : Near u N f g) (e : ∀ i, M i ≤ N i) : Near u M f g :=
  Relief.shift h e

lemma congr (h : Near u N f g) (a : ∀ i, f i = k i) (b : ∀ i, g i = l i) :
    Near u N k l :=
  funext a ▸ funext b ▸ h

lemma reindex (h : Near u N f g) {w : J → ℝ} (r : J → I)
    (e : Poly w (fun j => u (r j))) :
    Near w (fun j => N (r j)) (fun j => f (r j)) (fun j => g (r j)) :=
  Relief.reindex h r e

lemma add (h : Near u N f g) (d : Near u N k l) :
    Near u N (fun i => f i + k i) (fun i => g i + l i) :=
  (h.rankAdd d).congr fun _ => congrArg rk (sub_add_sub_comm ..)

lemma comp {a b : ∀ i, V i ⟶ W i}
    (h : Near u N f g) (d : Near u N a b) :
    Near u N (fun i => f i ≫ a i) (fun i => g i ≫ b i) :=
  (Relief.add h d).of_le fun _ => rk_sub_comp ..

lemma pre (h : Near u N f g) (a : ∀ i, W i ⟶ U i) :
    Near u N (fun i => a i ≫ f i) (fun i => a i ≫ g i) :=
  (refl _ _ a).comp h

lemma post (h : Near u N f g) (b : ∀ i, V i ⟶ W i) :
    Near u N (fun i => f i ≫ b i) (fun i => g i ≫ b i) :=
  h.comp (refl _ _ b)

lemma sum {A : I → Type*} {s : ∀ i, Finset (A i)} {f g : ∀ i, A i → (U i ⟶ V i)}
    (h : Near (fun p : Σ i, (s i) => u p.1) (fun p => N p.1)
      (fun p => f p.1 p.2) (fun p => g p.1 p.2))
    (m : Moderate u (fun i => (s i).card)) :
    Near u N (fun i => ∑ a ∈ s i, f i a) (fun i => ∑ a ∈ s i, g i a) :=
  (rankSum (f := fun i a => f i a - g i a) h m).congr fun _ =>
    congrArg rk (Finset.sum_sub_distrib ..)

lemma univ {A : I → Type*} [∀ i, Fintype (A i)] {f g : ∀ i, A i → (U i ⟶ V i)}
    (h : Near (fun p : Σ i, A i => u p.1) (fun p => N p.1)
      (fun p => f p.1 p.2) (fun p => g p.1 p.2))
    (m : Moderate u (fun i => Nat.card (A i))) :
    Near u N (fun i => ∑ a, f i a) (fun i => ∑ a, g i a) := by
  refine sum ?_ (by simpa only [Finset.card_univ, Nat.card_eq_fintype_card] using m)
  exact Relief.comp h (fun p : Σ i, ↥(Finset.univ (α := A i)) => ⟨p.1,p.2⟩)

end Near

end Relief
end BSD.Bound

end OAI.NumberTheory.BirchSwinnertonDyer
