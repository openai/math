module
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Order.PiLex

/-!
# Positive orthant optimization

A lower-extreme point principle for our optimization on states.
Only require compactness when a countable sequence of control prices
stays bounded; may have uncountably many other prices.
-/

open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Optimization

variable {I : Type}

@[expose] public section

/-- Lower extreme point of an attainable set of price vectors.
Not only is there no point strictly smaller in the product order,
but not even a nontrivial segment meeting the lower orthant from there. -/
structure Extreme (S : Set (I → ℝ)) (x : I → ℝ) : Prop where
  mem : x ∈ S
  test {y z : I → ℝ} {a b : ℝ} :
    y ∈ S → z ∈ S → 0 < a → 0 < b → a + b = 1 →
    a • y + b • z ≤ x → y = x

/-- If controls bounded, ultralimit yields point with prices at most limit prices. -/
def Compact (c : ℕ → I) (S : Set (I → ℝ)) : Prop :=
  ∀ ⦃J : Type⦄ (U : Ultrafilter J) [FreeUl U] (x : J → I → ℝ),
    (∀ j, x j ∈ S) → (∀ n, ∃ r, ∀ᶠ j in (U : Filter J), x j (c n) ≤ r) →
    ∃ y ∈ S, ∀ i r, (∀ᶠ j in (U : Filter J), x j i ≤ r) → y i ≤ r

end

variable {c : ℕ → I} {S : Set (I → ℝ)}

/-- Work with arbitrary filters on small types and all monotone continuous tests. -/
private theorem cluster (hc : Compact c S) {J : Type} (l : Filter J) [l.NeBot]
    (x : J → I → ℝ) (hx : ∀ j, x j ∈ S)
    (hc' : ∀ n, ∃ r, ∀ᶠ j in l, x j (c n) ≤ r) :
    ∃ y ∈ S, ∀ g : (I → ℝ) → ℝ, Monotone g → Continuous g →
      ∀ r, (∀ᶠ j in l, g (x j) ≤ r) → g y ≤ r := by
  let U := Ultrafilter.of (l ×ˢ (atTop : Filter ℕ))
  have : FreeUl U := ⟨Prod.snd, tendsto_snd.mono_left (Ultrafilter.of_le _)⟩
  have h : Tendsto (@Prod.fst J ℕ) (U : Filter _) l :=
    tendsto_fst.mono_left (Ultrafilter.of_le (l ×ˢ (atTop : Filter ℕ)))
  obtain ⟨y,hy,hly⟩ := hc U (fun p => x p.1) (fun p => hx _) fun n =>
    let ⟨r,hr⟩ := hc' n
    ⟨r,h.eventually hr⟩
  refine ⟨y,hy,?_⟩
  have t : Tendsto (fun p : J × ℕ => y ⊓ x p.1) U (𝓝 y) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_order.2 ⟨?_,?_⟩
    · intro r hr
      have a : ∀ᶠ p in (U : Filter (J × ℕ)), r < x p.1 i := by
        by_contra! he
        exact hr.not_ge (hly i r he)
      exact a.mono fun p hp => lt_min hr hp
    · intro r hr
      exact Eventually.of_forall fun p => lt_of_le_of_lt (min_le_left _ _) hr
  intro g hg hcg r hr
  exact le_of_tendsto (hcg.continuousAt.tendsto.comp t)
    ((h.eventually hr).mono fun _ hp => (hg inf_le_right).trans hp)

/-- Lexicographic minimum in a compact lower face. -/
private theorem extreme_of_face {F : Set (I → ℝ)} (hne : F.Nonempty)
    (hsub : F ⊆ S)
    (cluster' : ∀ {J : Type} (l : Filter J) [l.NeBot] (x : J → I → ℝ), (∀ j, x j ∈ F) →
      ∃ y ∈ F, ∀ i r, (∀ᶠ j in l, x j i ≤ r) → y i ≤ r)
    (face : ∀ ⦃x y z : I → ℝ⦄ ⦃a b : ℝ⦄,
      x ∈ F → y ∈ S → z ∈ S → 0 < a → 0 < b → a + b = 1 →
      a • y + b • z ≤ x → y ∈ F) :
    ∃ x ∈ F, Extreme S x := by
  obtain ⟨ord,wf⟩ := exists_wellFoundedLT I
  let J := {x : Lex (I → ℝ) // ofLex x ∈ F}
  let f (w : J) : I → ℝ := ofLex w.val
  have : Nonempty J := ⟨⟨toLex _,hne.some_mem⟩⟩
  obtain ⟨x,hx,hcx⟩ := cluster' atBot f fun w => w.property
  have min' (i : I) : ∀ y ∈ F, (∀ j < i, x j = y j) → x i ≤ y i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro y hy he
      apply hcx
      filter_upwards [eventually_le_atBot (⟨toLex y,hy⟩ : J)] with w hw
      change toLex (f w) ≤ toLex y at hw
      rcases hw.eq_or_lt with hw | ⟨j,he',hlt⟩
      · exact (congrFun (toLex.injective hw) i).le
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact (he' i hij).le
      · exact hlt.le
      · have h := ih j hji (f w) w.property fun k hk =>
          (he k (hk.trans hji)).trans (he' k hk).symm
        exact (hlt.not_ge ((he j hji).symm.le.trans h)).elim
  refine ⟨x,hx,hsub hx,?_⟩
  intro y z a b hy hz ha hb hab h
  have hy' := face hx hy hz ha hb hab h
  have hz' := face hx hz hy hb ha ((add_comm ..).trans hab) ((add_comm ..).le.trans h)
  have eq (i : I) : x i = y i ∧ x i = z i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have yi := min' i y hy' fun j hj => (ih j hj).1
      have zi := min' i z hz' fun j hj => (ih j hj).2
      have hh : a * y i + b * z i ≤ a * x i + b * x i := by
        rw [← add_mul, hab, one_mul]
        exact h i
      constructor
      · refine yi.eq_of_not_lt ?_
        exact fun lt => hh.not_gt (add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left lt ha) (mul_le_mul_of_nonneg_left zi hb.le))
      · refine zi.eq_of_not_lt ?_
        exact fun lt => hh.not_gt (add_lt_add_of_le_of_lt
          (mul_le_mul_of_nonneg_left yi ha.le) (mul_lt_mul_of_pos_left lt hb))
  exact funext fun i => (eq i).1.symm

/-- Minimize a coercive cost, an increasing limit of monotone continuous
linear costs. Obtain also extremality for all prices. -/
private theorem extreme_of_coercive (hc : Compact c S)
    (p : ℕ → (I → ℝ) →L[ℝ] ℝ) (mp : ∀ n, Monotone (p n))
    (inc : ∀ x ∈ S, Monotone (fun n => p n x))
    {s : ℝ} (hne : ∃ x ∈ S, ∀ n, p n x ≤ s)
    (coer : ∀ k, ∃ r, ∀ x ∈ S, (∀ n, p n x ≤ s) → x (c k) ≤ r) :
    ∃ x, Extreme S x ∧ ∀ n, p n x ≤ s := by
  let R := {t | ∃ x ∈ S, ∀ n, p n x ≤ t}
  have hs : s ∈ R := hne
  have : Nonempty R := ⟨⟨s,hs⟩⟩
  let a := sInf R
  let F := {x | x ∈ S ∧ ∀ n, p n x ≤ a}
  -- minimum attained
  choose y ym yp using fun t : R => t.property
  obtain ⟨x,xm,hx⟩ := cluster hc atBot y ym fun k =>
    let ⟨r,rp⟩ := coer k
    ⟨r,(eventually_le_atBot (⟨s,hs⟩ : R)).mono fun t ht =>
      rp _ (ym t) (fun n => (yp t n).trans ht)⟩
  have xl (n : ℕ) : p n x ∈ lowerBounds R := fun t ht =>
    hx _ (mp n) (p n).continuous t
      ((eventually_le_atBot (⟨t,ht⟩ : R)).mono fun u hu => (yp u n).trans hu)
  have ha : ∀ t ∈ R, a ≤ t := fun _ => csInf_le ⟨_,xl 0⟩
  have fne : F.Nonempty := ⟨x,xm,fun n => le_csInf ⟨s,hs⟩ (@xl n)⟩
  suffices h : ∃ z ∈ F, Extreme S z by
    obtain ⟨z,⟨-,hz⟩,hex⟩ := h
    exact ⟨z,hex,fun n => (hz n).trans (ha s hs)⟩
  apply extreme_of_face fne (fun _ h => h.1)
  · -- Compactness on the face
    intro J l _ x' hx'
    obtain ⟨z,zm,hz⟩ := cluster hc l x' (fun j => (hx' j).1) fun k =>
      let ⟨r,rp⟩ := coer k
      ⟨r,Eventually.of_forall fun j =>
        rp _ (hx' j).1 fun n => ((hx' j).2 n).trans (ha s hs)⟩
    refine ⟨z,⟨zm,fun n => hz _ (mp n) (p n).continuous _ ?_⟩,?_⟩
    · exact Eventually.of_forall fun j => (hx' j).2 n
    · exact fun i => hz (· i) (fun _ _ h => h i) (continuous_apply i)
  · -- Minimum property passes to pieces of convex mixtures under a minimizer
    rintro x' y' z' b d ⟨-,hx'⟩ hm hn hb hd hbd h
    refine ⟨hm,fun n => ?_⟩
    have memR : (a - b * p n y') / d ∈ R := by
      refine ⟨z',hn,fun m => (le_div_iff₀' hd).mpr (le_sub_iff_add_le'.mpr ?_)⟩
      calc
        _ ≤ b * p (max n m) y' + d * p (max n m) z' :=
          add_le_add (mul_le_mul_of_nonneg_left (inc y' hm (le_max_left ..)) hb.le)
            (mul_le_mul_of_nonneg_left (inc z' hn (le_max_right ..)) hd.le)
        _ = p (max n m) (b • y' + d • z') := by rw [map_add, map_smul, map_smul]; rfl
        _ ≤ _ := (mp _ h).trans (hx' _)
    refine le_of_mul_le_mul_left ?_ hb
    calc
      b * p n y' ≤ a - d * a := by
        rw [le_sub_comm]
        exact (le_div_iff₀' hd).mp (ha _ memR)
      _ = _ := by rw [sub_eq_iff_eq_add, ← add_mul, hbd, one_mul]

/-- For a monotone continuous linear cost, almost as good performance
can always be had on an extreme point. Add small coercive regularization. -/
private theorem extreme_near (hc : Compact c S) (nn : ∀ x ∈ S, 0 ≤ x)
    (φ : (I → ℝ) →L[ℝ] ℝ) (mono : Monotone φ)
    {x : I → ℝ} (hx : x ∈ S) {s : ℝ} (hs : φ x < s) :
    ∃ y, Extreme S y ∧ φ y ≤ s := by
  obtain ⟨ε,hε,hε'⟩ := (Set.countable_univ (α := ℕ)).exists_pos_forall_sum_le
    (sub_pos.mpr hs)
  let w (k : ℕ) := ε k / (1 + x (c k))
  have xp (k) : 0 < 1 + x (c k) := add_pos_of_pos_of_nonneg zero_lt_one (nn _ hx _)
  have wp (k) : 0 < w k := div_pos (hε k) (xp k)
  let p (n : ℕ) : (I → ℝ) →L[ℝ] ℝ := φ +
    ∑ k ∈ Finset.range n, w k • ContinuousLinearMap.proj (c k)
  have pe (n y) : p n y = φ y + ∑ k ∈ Finset.range n, w k * y (c k) := by simp [p]
  have mp (n) : Monotone (p n) := by
    intro y z le
    rw [pe, pe]
    exact add_le_add (mono le) (Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (le _) (wp k).le)
  have inc : ∀ y ∈ S, Monotone (fun n => p n y) := by
    intro y hy
    refine monotone_nat_of_le_succ fun n => ?_
    rw [pe, pe, Finset.sum_range_succ, ← add_assoc]
    exact le_add_of_nonneg_right (mul_nonneg (wp n).le (nn y hy _))
  have bound (n) : p n x ≤ s := by
    rw [pe, ← le_sub_iff_add_le']
    refine le_trans (Finset.sum_le_sum ?_) (hε' _ (Set.subset_univ _))
    intro k _
    rw [show w k = _ from rfl, div_mul_eq_mul_div, div_le_iff₀ (xp k)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (hε k).le
  have coer : ∀ k, ∃ r, ∀ y ∈ S, (∀ n, p n y ≤ s) → y (c k) ≤ r := by
    intro k
    refine ⟨s / w k, ?_⟩
    intro y hy h
    rw [le_div_iff₀' (wp k)]
    apply le_trans _ (h (k+1))
    rw [pe, Finset.sum_range_succ, ← add_assoc, ← pe]
    exact le_add_of_nonneg_left ((map_zero (p k)).symm.le.trans (mp k (nn y hy)))
  obtain ⟨y,ye,yb⟩ := extreme_of_coercive hc p mp inc ⟨x,hx,bound⟩ coer
  exact ⟨y,ye,by simpa [pe] using yb 0⟩

/-- Extreme-point generation, lower version. An attainable set `S` of
nonnegative price vectors, and a convex competitor `G`, both compact for
limits with control prices bounded. If `G` dominates (i.e., achieves at
least as low prices as) every extreme point of `S`, then it dominates `S`. -/
public theorem dominates (hc : Compact c S) (nn : ∀ x ∈ S, 0 ≤ x)
    {G : Set (I → ℝ)} (hg : Compact c G)
    (conv : ∀ ⦃y z : I → ℝ⦄ ⦃a b : ℝ⦄, y ∈ G → z ∈ G → 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • y + b • z ∈ G)
    (dom : ∀ x, Extreme S x → ∃ y ∈ G, y ≤ x) :
    ∀ x ∈ S, ∃ y ∈ G, y ≤ x := by
  let t := {x | ∃ y ∈ G, y ≤ x}
  have cv : Convex ℝ t := by
    rintro x ⟨x',hx,le⟩ y ⟨y',hy,le'⟩ a b ha hb hab
    exact ⟨_,conv hx hy ha hb hab, fun i => add_le_add
      (mul_le_mul_of_nonneg_left (le i) ha) (mul_le_mul_of_nonneg_left (le' i) hb)⟩
  have cl : IsClosed t := by
    apply isClosed_of_closure_subset
    intro x hx
    choose y ym yle using fun z : t => z.property
    let l := comap (Subtype.val : t → _) (𝓝 x)
    have : l.NeBot := mem_closure_iff_comap_neBot.mp hx
    have bd (i : I) (r) (hr : x i < r) : ∀ᶠ z in l, y z i ≤ r :=
      have tend : Tendsto (fun z : t => z.val i) l (𝓝 (x i)) :=
        tendsto_pi_nhds.mp tendsto_comap i
      (tend.eventually (ge_mem_nhds hr)).mono fun z h => (yle z i).trans h
    obtain ⟨w,wm,hw⟩ := cluster hg l y ym fun n =>
      ⟨_,bd (c n) _ (lt_add_one _)⟩
    exact ⟨w,wm,fun i => le_of_forall_gt_imp_ge_of_dense fun r hr =>
      hw (· i) (fun _ _ h => h i) (continuous_apply i) r (bd i r hr)⟩
  intro x hx
  by_contra h
  obtain ⟨φ,s,hs,lb⟩ := geometric_hahn_banach_point_closed cv cl h
  have mono : Monotone φ := by
    obtain ⟨z,hz,-⟩ := extreme_near hc nn 0 (fun _ _ _ => le_rfl) hx (lt_add_one _)
    obtain ⟨w,wm,wle⟩ := dom z hz
    intro y y' hy
    by_contra! hy'
    have less := lb z ⟨w,wm,wle⟩
    let a := (φ z - s) / (φ y - φ y')
    have pos : 0 < a := div_pos (sub_pos.mpr less) (sub_pos.mpr hy')
    have hloc : s < φ (z - a • (y - y')) :=
      lb _ ⟨w,wm,wle.trans (fun i => le_sub_iff_add_le.mpr <| add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos pos.le (sub_nonpos.mpr (hy i))))⟩
    rw [map_sub, map_smul, map_sub, smul_eq_mul, show a = _ from rfl,
      div_mul_cancel₀ _ (sub_pos.mpr hy').ne', sub_sub_cancel] at hloc
    exact lt_irrefl _ hloc
  obtain ⟨y,hy,le⟩ := extreme_near hc nn φ mono hx hs
  exact le.not_gt (lb y (dom y hy))

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Optimization
