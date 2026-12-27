module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.Project
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace Walk

open CAT _root_.Filter Filter Topology

/-! Elementary lemmas for the path construction. The scalar heat estimate is
`gain` and the abstract extension step is `ladder`. -/

section smooth
open Set

private lemma speeds {h : ℕ → ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hp : ∀ n, 0 < h n) (hz : Tendsto h atTop (𝓝 0))
    (hf : Continuous f) (hf0 : f 0 = 0)
    (add : ∀ s t, f (s + t) ≤ f s + f t)
    (hb : ∀ n, f (h n) ≤ c * h n) {t : ℝ} (ht : 0 ≤ t) :
    f t ≤ c * t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [hf0]
  rw [← div_le_iff₀ ht]
  refine le_of_forall_gt_imp_ge_of_dense fun d hd => (div_le_iff₀ ht).mpr ?_
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le)
    (hf.sub (continuous_const (y := d) |>.mul continuous_id')).continuousOn
  have hmx (r) (hr : r ∈ Icc 0 t) : f r - d*r ≤ f s - d*s := hmax hr
  rcases hs.1.eq_or_lt with he | hs0
  · simpa [← he, hf0] using hmx t ⟨ht.le, le_rfl⟩
  obtain ⟨n, hn : h n < s⟩ := (hz.eventually (gt_mem_nhds hs0)).exists
  have h1 := hmx (s - h n) ⟨sub_nonneg.mpr hn.le, by linarith [hp n, hs.2]⟩
  have h2 := add (s - h n) (h n)
  rw [sub_add_cancel] at h2
  exfalso
  linarith [mul_lt_mul_of_pos_right hd (hp n), hb n]

/-- Smooth the point by an orbit segment, to speed ≤ secant slope. -/
theorem smooth {X : Type*} [MetricSpace X] [CompleteSpace X] [CAT0 X]
    (g : ℝ → X → X) (h0 : ∀ x, g 0 x = x)
    (ha : ∀ s t x, g (s+t) x = g s (g t x))
    (hi : ∀ t, Isometry (g t)) (hc : ∀ x, Continuous (fun t => g t x))
    (x : X) {c k : ℝ} (hk : 0 < k) (hd : dist (g k x) x ≤ c*k) :
    ∃ y ∈ mixHull ((fun t => g t x) '' Icc 0 k),
      ∀ t, dist (g t y) y ≤ c * |t| := by
  let h (n : ℕ) := k / 2^n
  have hp (n : ℕ) : 0 < h n := by unfold h; positivity
  have hz : Tendsto h atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hs (n : ℕ) : h (n+1) + h (n+1) = h n := by
    unfold h
    rw [pow_succ, ← div_div]
    ring
  have add (z : X) (s t : ℝ) :
      dist (g (s+t) z) z ≤ dist (g s z) z + dist (g t z) z := by
    simpa only [add_comm s t, ha, (hi t).dist_eq] using
      dist_triangle (g (s+t) z) (g t z) z
  let S := mixHull ((fun t => g t x) '' Icc 0 k)
  have cv : MixClosed S := inferInstanceAs (MixClosed (mixHull _))
  let V n := { z : X | dist (g (h n) z) z ≤ c * h n }
  have ex (n : ℕ) : ∃ z ∈ V n, ∀ t ∈ Icc 0 (h n), g t z ∈ S := by
    induction n with
    | zero =>
      exact ⟨x, by simpa [V, h] using hd, fun t ht => subset_mixHull _
        (mem_image_of_mem _ (by simpa [h] using ht))⟩
    | succ n ih =>
      obtain ⟨z, zd : dist (g (h n) z) z ≤ c * h n, zu⟩ := ih
      let z' := g (h (n+1)) z
      refine ⟨mid z z', ?_, ?_⟩
      · change dist _ _ ≤ _
        rw [(hi _).catMid, mid_comm z z']
        refine (dist_mid_mid_le z' _ z' z).trans ?_
        unfold z'
        rw [dist_self, ← ha, hs]
        linarith only [zd, congrArg (fun t => c*t) (hs n)]
      · intro t ht
        dsimp [z']
        rw [(hi _).catMid, ← ha]
        exact cv.mid_mem (zu _ ⟨ht.1, ht.2.trans (by linarith [hs n, hp (n+1)])⟩)
          (zu _ ⟨add_nonneg ht.1 (hp _).le, (add_le_add_left ht.2 _).trans (hs n).le⟩)
  have reg (n : ℕ) : Region (S ∩ V n) := by
    refine ⟨(closed_mixHull _).inter
      (isClosed_le ((hi _).continuous.dist continuous_id') continuous_const), cv.inter ?_, ?_⟩
    · constructor
      intro t ht z z' a b
      change dist _ _ ≤ _
      rw [(hi _).catMix]
      refine (dist_mix_mix_le ht ..).trans ?_
      exact (add_le_add (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left b ht.1)).trans (by ring_nf; exact le_rfl)
    · obtain ⟨z,a,b⟩ := ex n
      exact ⟨z, by simpa [h0] using b 0 ⟨le_rfl, (hp n).le⟩, a⟩
  have dir : Antitone (fun n => S ∩ V n) := by
    refine antitone_nat_of_succ_le fun n z zm => ⟨zm.1, ?_⟩
    change dist _ _ ≤ _
    rw [← hs n, mul_add]
    exact (add ..).trans (add_le_add zm.2 zm.2)
  have bound : Bornology.IsBounded S :=
    bounded_mixHull (isCompact_Icc.image (hc x)).isBounded
  obtain ⟨y, hy⟩ := (Region.iInter dir.directed_ge reg
    ⟨0, bound.subset inter_subset_left⟩).nonempty
  rw [mem_iInter] at hy
  refine ⟨y, (hy 0).1, ?_⟩
  have hn (t) (ht : 0 ≤ t) : dist (g t y) y ≤ c*t :=
    speeds hp hz ((hc y).dist continuous_const) (by simp [h0]) (add y)
      (fun n => (hy n).2) ht
  intro t
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    exact hn t ht
  · rw [abs_of_nonpos ht, ← (hi (-t)).dist_eq, ← ha, neg_add_cancel,
      h0, dist_comm]
    exact hn _ (neg_nonneg.mpr ht)

end smooth

section saturation

variable {ι : Type*} {u : Filter ι} {k : ι → ℕ}
variable {X : ι → Type*}

private lemma closed_limits (hk : Tendsto k u atTop)
    {A : Type*} [PseudoMetricSpace A] (f : ∀ i, X i → A) :
    IsClosed {z | ∃ x : ∀ i, X i, Tendsto (fun i => f i (x i)) u (𝓝 z)} := by
  refine closure_subset_iff_isClosed.mp ?_
  intro z hz
  rw [Metric.mem_closure_iff] at hz
  have free (i) : Nonempty (X i) := by
    obtain ⟨_, ⟨x,_⟩, _⟩ := hz 1 one_pos
    exact ⟨x i⟩
  let d i t := dist (f i t) z
  have pick (i) : ∃ t, d i t < (⨅ t, d i t) + 1/((k i:ℝ)+1) :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (by positivity))
  choose x hx using pick
  refine ⟨x, Metric.tendsto_nhds.mpr (fun ε hε => ?_)⟩
  have h3 : 0 < ε/3 := by positivity
  obtain ⟨w, ⟨y,hy⟩, hw⟩ := hz (ε/3) h3
  filter_upwards [Metric.tendsto_nhds.mp hy _ h3,
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk).eventually
      (gt_mem_nhds h3)] with i h1 h2
  have h2' : 1/((k i:ℝ)+1) < ε/3 := h2
  have h3 : (⨅ t, d i t) ≤ d i (y i) :=
    ciInf_le ⟨0, by rintro _ ⟨_,rfl⟩; exact dist_nonneg⟩ (y i)
  refine (hx i).trans ((add_lt_add_of_le_of_lt (h3.trans (dist_triangle _ w z)) h2').trans ?_)
  rw [dist_comm z w] at hw
  linarith

/-- Saturation as constrained minimum existence; `s` is the set of feasible costs. -/
theorem min_sat {s : Set ℝ} {J : Type*} [Finite J]
    (hk : Tendsto k u atTop) (c : ∀ i, X i → ℝ) (p : ∀ i, X i → J → ℝ)
    (ok : ∀ a, a ∈ s ↔ ∃ x : ∀ i, X i,
      Tendsto (fun i => c i (x i)) u (𝓝 a) ∧ ∀ j, Tendsto (fun i => p i (x i) j) u (𝓝 0))
    (hne : s.Nonempty) (hbb : BddBelow s) :
    ∃ a, IsLeast s a := by
  let := Fintype.ofFinite J
  have cl : IsClosed s := by
    let f i t : ℝ × (J → ℝ) := (c i t, p i t)
    let S := {z | ∃ x : ∀ i, X i, Tendsto (fun i => f i (x i)) u (𝓝 z)}
    have e : s = (fun a => (a,0)) ⁻¹' S := by
      ext a
      rw [ok]
      constructor
      · rintro ⟨x,h₁,h₂⟩
        exact ⟨x, h₁.prodMk_nhds (tendsto_pi_nhds.mpr h₂)⟩
      · rintro ⟨x,h⟩
        rw [nhds_prod_eq] at h
        exact ⟨x, h.fst, tendsto_pi_nhds.mp h.snd⟩
    rw [e]
    exact (closed_limits hk f).preimage (continuous_id'.prodMk continuous_const)
  exact ⟨_, cl.csInf_mem hne hbb, fun _ ha => csInf_le hbb ha⟩

end saturation

section ladder

variable {X D : Type*} [LE D]

/-- Edges indexed from `-n` to `m` incl.; vertices `-n` to `m+1`. -/
def Chain (E : X → X → Prop) (n m : ℤ) (x : ℤ → X) : Prop :=
  ∀ j, -n ≤ j → j ≤ m → E (x j) (x (j+1))

/-- Propagate an equivalence across adjacent integers. -/
theorem spread {P : ℤ → Prop} {n m : ℤ} (hn : 0 ≤ n) (hm : 0 ≤ m) (base : P 0)
    (edge : ∀ j, -n ≤ j → j ≤ m-1 → (P j ↔ P (j+1))) :
    ∀ j, -n ≤ j → j ≤ m → P j := by
  intro j
  induction j using Int.induction_on with
  | zero => exact fun _ _ => base
  | succ j ih =>
    intro _ _
    exact (edge j (by omega) (by omega)).mp (ih (by omega) (by omega))
  | pred j ih =>
    intro _ _
    apply (edge _ (by omega) (by omega)).mpr
    simpa using ih (by omega) (by omega)

private lemma reach {E : X → X → Prop} {n m : ℤ} {x : ℤ → X} {P : X → Prop}
    (hn : 0 ≤ n) (hm : 0 ≤ m) (chain : Chain E n m x) (base : P (x 0))
    (edge : ∀ a b, E a b → P a → P b) : P (x (m+1)) := by
  suffices ∀ j, 0 ≤ j → j ≤ m+1 → P (x j) from this _ (by omega) le_rfl
  intro j hj
  induction j, hj using Int.leInduction with
  | base => exact fun _ => base
  | succ i hi ih =>
    intro h
    exact edge _ _ (chain _ (by omega) (by omega)) (ih (by omega))

/-- Extension ladder (combinatorial core).

Here `E` an edge relation, `P` desired pivot predicate at index 0,
`B` boundedness. `R` is the rung operation preserving column edges
and producing horizontal edges on bounded inputs.
`c` is a cost; we need a minimum principle on path spaces,
and the pivot preservation `drop` in absence of strict cost descent. -/
theorem ladder (E : X → X → Prop) (P B : X → Prop) (c : X → D)
    (σ : X → X) (R : X → X → X × X)
    (seed : ∃ a b, E a b ∧ P a)
    (pb : ∀ a, P a → B a)
    (eb : ∀ a b, E a b → B a → B b)
    (ep : ∀ a b, E a b → P a → P (σ b))
    (conj : ∀ a b, E a b → E (σ b) (σ a))
    (horiz : ∀ a b, B a → B b → E (R a b).1 (R a b).2)
    (column : ∀ a b a' b', E a a' → E b b' →
      E (R a b).1 (R a' b').1 ∧ E (R a b).2 (R a' b').2)
    (drop : ∀ a b, P a → B b → c b ≤ c (R a b).2 → P (R a b).1)
    (mini : ∀ n m x, Chain E n m x → B (x 0) →
      ∃ y, Chain E n m y ∧ B (y 0) ∧ ∀ q, Chain E n m q → c (y 0) ≤ c (q 0))
    {N M : ℤ} (hN : 0 ≤ N) (hM : 0 ≤ M) :
    ∃ x, Chain E N M x ∧ P (x 0) := by
  let L n m := ∃ x, Chain E n m x ∧ P (x 0)
  have step {n m : ℤ} (hn : 0 ≤ n) (hm : 0 ≤ m) : L n m → L n (m+1) := by
    rintro ⟨x,hx,x0⟩
    obtain ⟨y,hy,y0,best⟩ := mini _ _ _ hx (pb _ x0)
    let p i := (R (x i) (y i)).1
    let q i := (R (x i) (y i)).2
    have cp : Chain E n m p := fun i s t =>
      (column _ _ _ _ (hx i s t) (hy i s t)).1
    have cq : Chain E n m q := fun i s t =>
      (column _ _ _ _ (hx i s t) (hy i s t)).2
    have p0 : P (p 0) := drop _ _ x0 y0 (best q cq)
    refine ⟨fun i => if i ≤ m+1 then p i else q (m+1), ?_, by simpa [show 0 ≤ m+1 by omega]⟩
    intro j s t
    simp only [_root_.ite_eq_left t]
    split
    · exact cp j s (by omega)
    · have : j = m+1 := by omega
      subst j
      exact horiz _ _ (reach hn hm hx (pb _ x0) eb) (reach hn hm hy y0 eb)
  have init : L 0 0 := by
    obtain ⟨a,b,h,p⟩ := seed
    refine ⟨fun i => if i=0 then a else b, ?_, by simpa⟩
    intro j s t
    have : j=0 := by omega
    subst j
    simpa
  have ups {n} (hn : 0 ≤ n) (init : L n 0) : ∀ m, 0 ≤ m → L n m := by
    intro m hm
    induction m, hm using Int.leInduction with
    | base => exact init
    | succ i hi ih => exact step hn hi ih
  refine ups hN ?_ M hM
  obtain ⟨x,hx,x0⟩ := ups le_rfl init N hN
  refine ⟨fun i => σ (x (1-i)), ?_, by simpa using ep _ _ (hx 0 (by omega) hN) x0⟩
  intro j s t
  have e := hx (1-(j+1)) (by omega) (by omega)
  rw [show 1-(j+1)+1 = 1-j by omega] at e
  exact conj _ _ e

end ladder

section heat

/-- Heat for a bit longer than k, but still much shorter than k*r. -/
def steps (k : ℕ) (r : ℝ) : ℕ :=
  k * ⌈Real.sqrt r⌉₊

variable {ι : Type*} {u : Filter ι} {k : ι → ℕ} {r : ι → ℝ}

/-- Scalar estimate using the seed. On inputs at bounded normalized distance² (`a`),
gives output of low energy (`h`). On zero-distance inputs also bounds motion (`b`). -/
lemma gain {a b h : ι → ℝ} {A C : ℝ} (hk : ∀ i, 0 < (k i : ℝ))
    (hr : Tendsto r u atTop) (hb : ∀ i, 0 ≤ b i) (hh : ∀ i, 0 ≤ h i)
    (ha : Tendsto (fun i => a i / r i) u (𝓝 A))
    (est : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u,
      b i + steps (k i) (r i) * h i ≤
        ε * r i + C * (steps (k i) (r i) / (k i : ℝ) + a i)) :
    Tendsto (fun i => h i * k i / r i) u (𝓝 0) ∧
      (A=0 → Tendsto (fun i => b i / r i) u (𝓝 0)) := by
  let t i := (⌈Real.sqrt (r i)⌉₊ : ℝ)
  have rp : ∀ᶠ i in u, 0 < r i := hr.eventually (eventually_gt_atTop _)
  have sr := Real.tendsto_sqrt_atTop.comp hr
  have tl : Tendsto t u atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_nat_ceil_atTop.comp sr)
  have tr : Tendsto (fun i => t i / r i) u (𝓝 0) := by
    have hlim : Tendsto (fun i => 1 / Real.sqrt (r i) + 1 / r i) u (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).div_atTop sr
        |>.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hr)
    refine squeeze_zero' (rp.mono (fun i hi => div_nonneg (Nat.cast_nonneg _) hi.le)) ?_ hlim
    filter_upwards [rp] with i hi
    have e : Real.sqrt (r i) / r i = 1 / Real.sqrt (r i) := by
      field_simp
      exact Real.sq_sqrt hi.le
    rw [← e, ← add_div]
    exact div_le_div_of_nonneg_right
      (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le hi.le
  have bnd (d : ℝ) (hd : C*A < d) : ∀ᶠ i in u,
      b i / r i + t i * (h i * k i / r i) < d := by
    obtain ⟨ε, ep, he⟩ : ∃ ε > 0, ε + C*(0+A) < d :=
      ⟨(d-C*A)/2, by linarith, by linarith⟩
    filter_upwards [est _ ep, rp, (((tr.add ha).const_mul C).const_add ε).eventually
      (gt_mem_nhds he)] with i est' hi hd'
    change ε + C * (t i / r i + a i / r i) < d at hd'
    rw [steps, Nat.cast_mul, mul_div_cancel_left₀ _ (hk i).ne'] at est'
    refine lt_of_le_of_lt ?_ hd'
    rw [← add_div, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    rw [div_le_iff₀ hi, add_mul, div_mul_cancel₀ _ hi.ne']
    rwa [mul_comm (h i), ← mul_assoc, mul_comm (t i)]
  have low : ∀ᶠ i in u, 0 ≤ h i * k i / r i := rp.mono fun i hi =>
    div_nonneg (mul_nonneg (hh i) (hk i).le) hi.le
  constructor
  · obtain ⟨d, hd⟩ := exists_gt (C*A)
    refine squeeze_zero' low ?_ ((tendsto_const_nhds (x := d)).div_atTop tl)
    filter_upwards [bnd d hd, rp, tl.eventually (eventually_gt_atTop 0)] with i hi ri ti
    rw [le_div_iff₀ ti, mul_comm]
    exact (le_add_of_nonneg_left (div_nonneg (hb i) ri.le)).trans hi.le
  · rintro rfl
    rw [Metric.tendsto_nhds]
    intro ε ep
    filter_upwards [bnd ε (by simpa), rp, low] with i hi ri hi'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hb i) ri.le)]
    exact lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hi')) hi

lemma low_of_le {a b : ι → ℝ} {C : ℝ} (hk : ∀ i, 0 < (k i : ℝ))
    (hr : Tendsto r u atTop)
    (ha : Tendsto (fun i => a i * k i / r i) u (𝓝 0))
    (hb : ∀ᶠ i in u, 0 ≤ b i ∧ b i ≤ a i + C / k i) :
    Tendsto (fun i => b i * k i / r i) u (𝓝 0) := by
  have h := ha.add ((tendsto_const_nhds (x := C)).div_atTop hr)
  rw [add_zero] at h
  have rp : ∀ᶠ i in u, 0 ≤ r i := hr.eventually (eventually_ge_atTop _)
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [hb,rp] with i hi ri
    exact div_nonneg (mul_nonneg hi.1 (hk i).le) ri
  · filter_upwards [hb,rp] with i hi ri
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by
      simpa only [add_mul, div_mul_cancel₀ _ (hk i).ne'] using
        mul_le_mul_of_nonneg_right hi.2 (hk i).le) ri

end heat


section chain_min

variable {I : Type} {e : Macro I} {X : I → Type*}

theorem chain_min {E : (∀ i, X i) → (∀ i, X i) → Prop}
    {c : (∀ i, X i) → Dim e.full.u}
    (w : ∀ i, X i → X i → ℝ)
    (hw : ∀ x y, E x y ↔ Tendsto (fun i => w i (x i) (y i)) e.filter (𝓝 0))
    (v : ∀ i, X i → ℝ) (hv : ∀ x, c x = e.dense (fun i => v i (x i)))
    (hc : ∀ x, 0 ≤ c x)
    {n m : ℤ} {x : ℤ → ∀ i, X i}
    (hx : Chain E n m x) (h0 : (c (x 0)).Small) :
    ∃ y, Chain E n m y ∧ (c (y 0)).Small ∧ ∀ q, Chain E n m q → c (y 0) ≤ c (q 0) := by
  let s := {a : ℝ | ∃ y, Chain E n m y ∧ c (y 0) = ↑a}
  have ne : s.Nonempty := ⟨_, x, hx, h0.ofReal_real.symm⟩
  have bb : BddBelow s := by
    refine ⟨0, ?_⟩
    rintro a ⟨y,-,hy⟩
    simpa using (hc _).trans_eq hy
  let l i (p : ℤ → X i) := v i (p 0) / (e.s i).r
  let r i (p : ℤ → X i) (j : Set.Icc (-n) m) := w i (p j) (p (j+1:ℤ))
  suffices ∃ a, IsLeast s a by
    obtain ⟨a,⟨y,hy,hc'⟩,least⟩ := this
    refine ⟨y,hy,hc'.symm ▸ Dim.small_ofReal a, fun q hq => ?_⟩
    rw [hc']
    rcases le_total (Dim.ofReal _ a) (c (q 0)) with h | h
    · exact h
    have sm := (Dim.small_ofReal a).of_nonneg_le (hc _) h
    have hb : (c (q 0)).real ∈ s := ⟨q,hq,sm.ofReal_real.symm⟩
    rw [← sm.ofReal_real]
    simpa using least hb
  refine min_sat e.large l r ?_ ne bb
  · intro a
    constructor
    · rintro ⟨y,hy,hc'⟩
      rw [hv, e.dense_eq_ofReal] at hc'
      exact ⟨fun i j => y j i, hc', fun j => (hw _ _).mp (hy j j.property.1 j.property.2)⟩
    · rintro ⟨p,lm,rm⟩
      refine ⟨fun j i => p i j, fun j lo hi => (hw _ _).mpr (rm ⟨j,lo,hi⟩), ?_⟩
      rw [hv, e.dense_eq_ofReal]
      exact lm

end chain_min

end Walk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
