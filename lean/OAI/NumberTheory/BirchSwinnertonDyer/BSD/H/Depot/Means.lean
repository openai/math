module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mean
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Order.Filter.AtTopBot.Archimedean

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Depot

open Filter Topology
open scoped Classical

/-! Tools with means: positive separation on a semigroup, ultraproduct,
and commuting for equicontinuous families. -/

variable {X Y I : Type*} (m : Mean X) (n : Mean Y)

lemma dom_sum {f : I → X → ℝ} (s : Finset I) (hf : ∀ i, Dom (f i)) :
    Dom (fun x => ∑ i ∈ s, f i x) := by
  simp only [← Finset.sum_apply]
  exact (bounded X).sum_mem (fun i _ => hf i)

lemma m_sum (s : Finset I) (f : X → I → ℝ) :
    m (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, m (fun x => f x i) := by
  rw [← map_sum]
  congr 1
  ext; rw [Finset.sum_apply]

lemma m_mul (a : ℝ) (f : X → ℝ) :
    m (fun x => a * f x) = a * m f := map_smul m a f

lemma m_add (f g : X → ℝ) :
    m (fun x => f x + g x) = m f + m g := map_add m f g

lemma m_sub (f g : X → ℝ) :
    m (fun x => f x - g x) = m f - m g := map_sub m f g

lemma abs_diff {f g : X → ℝ} {c : ℝ} (h : ∀ x, |f x-g x| ≤ c) :
    |m f-m g| ≤ c := by rw [← map_sub]; exact m.abs_le_of h

/-- Simultaneous pricing for a semigroup of constraints. -/
theorem positive (f : I → X → ℝ) [Nonempty X]
    (d : ∀ i, Dom (f i))
    (ha : ∀ i j, ∃ k, f k ≤ f i + f j)
    (h : ∀ i ε, 0 < ε → ∃ x, -ε ≤ f i x) :
    ∃ m : Mean X, ∀ i, 0 ≤ m (f i) := by
  let m : AddSubmonoid (X → ℝ) := ⟨⟨{g | g = 0 ∨ ∃ i, f i ≤ g}, by
    rintro a b (rfl | ⟨i,hi⟩) hb
    · rwa [zero_add]
    rcases hb with rfl | ⟨j,hj⟩
    · rw [add_zero]; exact .inr ⟨i,hi⟩
    obtain ⟨k,hk⟩ := ha i j
    exact .inr ⟨k,hk.trans (add_le_add hi hj)⟩⟩, .inl rfl⟩
  refine Mean.exists_ge f (fun _ => 0) d ?_
  intro A _ g p hp r hr
  simp only [sub_zero] at hr
  choose C hC using d
  by_contra! hneg
  obtain ⟨n,hn⟩ := exists_nat_gt ((1 + ∑ i, C (g i)) / -r)
  let k i := ⌊(n:ℝ) * p i⌋₊
  have mm : (∑ i, k i • f (g i)) ∈ m :=
    m.sum_mem (fun i _ => m.nsmul_mem (.inr ⟨_,le_rfl⟩) _)
  obtain ⟨x,hx⟩ : ∃ x, -1 ≤ (∑ i, k i • f (g i)) x := by
    rcases mm with mm | ⟨j,hj⟩
    · rw [mm]
      exact ⟨Classical.ofNonempty, neg_nonpos.mpr zero_le_one⟩
    obtain ⟨x,hx⟩ := h j _ zero_lt_one
    exact ⟨x,hx.trans (hj x)⟩
  have h1 : -1 ≤ (n:ℝ) * r + ∑ i, C (g i) := by
    refine hx.trans (le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left (hr x)
      (Nat.cast_nonneg n)) _))
    rw [Finset.sum_apply,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Pi.smul_apply,nsmul_eq_mul]
    have e : |(k i:ℝ) - n * p i| ≤ 1 := by
      rw [abs_le]
      have : 0 ≤ (n:ℝ) * p i := mul_nonneg (Nat.cast_nonneg n) (hp i)
      dsimp [k]
      constructor <;> linarith [Nat.floor_le this,Nat.lt_floor_add_one ((n:ℝ)*p i)]
    rw [← sub_le_iff_le_add', ← mul_assoc, ← sub_mul]
    exact (le_abs_self _).trans (by
      rw [abs_mul]; exact (mul_le_mul e (hC _ x) (abs_nonneg _) zero_le_one).trans
        (one_mul _).le)
  rw [div_lt_iff₀ (by linarith)] at hn
  linarith

lemma real_lim (u : Ultrafilter I) (f : I → ℝ) {C : ℝ}
    (h : ∀ᶠ i in u, |f i| ≤ C) : ∃ r, Tendsto f u (𝓝 r) := by
  obtain ⟨x,-,g⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (u.map f)
    (le_principal_iff.mpr (h.mono fun i hi => abs_le.mp hi))
  exact ⟨x,g⟩

/-- Mean on sequences compatible with uniformly bounded ultralimits. -/
theorem ultra_mean (u : Ultrafilter I) {X : I → Type*} (m : ∀ i, Mean (X i)) :
    ∃ n : Mean (∀ i, X i), ∀ (f : (∀ i, X i) → ℝ) (a : ∀ i, X i → ℝ),
      (∀ x, Tendsto (fun i => a i (x i)) u (𝓝 (f x))) →
      (∃ C, ∀ᶠ i in u, ∀ x, |a i x| ≤ C) →
      Tendsto (fun i => m i (a i)) u (𝓝 (n f)) := by
  have : ∀ i, Nonempty (X i) := fun i => (m i).nonempty
  let good (f : (∀ i, X i) → ℝ) := Dom f ∧ ∃ a : ∀ i, X i → ℝ,
    (∀ᶠ i in u, Dom (a i)) ∧
    (∀ x, Tendsto (fun i => a i (x i)) u (𝓝 (f x))) ∧
    Tendsto (fun i => m i (a i)) u (𝓝 0)
  obtain ⟨n,hn⟩ := positive (fun x : Subtype good => x.val) (fun x => x.2.1)
    (by
      rintro ⟨f,d,a,d₁,t₁,t⟩ ⟨g,e,b,d₂,t₂,s⟩
      exact ⟨⟨f+g,d.add e,fun i => a i + b i,
        (d₁.and d₂).mono fun _ h => h.1.add h.2,fun x => (t₁ x).add (t₂ x),
        by simpa using t.add s⟩,le_rfl⟩)
    (by
      rintro ⟨f,-,a,d,t,s⟩ ε hε
      have h : ∀ᶠ i in u, ∃ x, -ε ≤ a i x := by
        filter_upwards [d,s.eventually (lt_mem_nhds (neg_neg_of_pos hε))] with i d hi
        by_contra! H
        exact hi.not_ge ((m i).le d fun _ => (H _).le)
      choose! x hx using (show ∀ i, (∃ x, -ε ≤ a i x) → ∃ x, -ε ≤ a i x from fun _ => id)
      exact ⟨x,ge_of_tendsto (t x) (h.mono hx)⟩)
  refine ⟨n, ?_⟩
  rintro f a t ⟨C,d⟩
  obtain ⟨r,s⟩ := real_lim u _ (d.mono fun i hi => (m i).abs_le_of hi)
  have d₁ : Dom f := ⟨C,fun x => le_of_tendsto (t x).abs (d.mono fun i hi => hi _)⟩
  have d₂ : ∀ᶠ i in u, Dom (a i) := d.mono fun _ hi => ⟨_,hi⟩
  suffices n f = r by rwa [this]
  apply le_antisymm
  · simpa using hn ⟨_,(Dom.const r).sub d₁, fun i => (fun _ => r) - a i,
      d₂.mono (fun _ hi => (Dom.const r).sub hi), fun x => tendsto_const_nhds.sub (t x),
      by simpa using s.const_sub r⟩
  · simpa using hn ⟨_,d₁.sub (Dom.const r), fun i => a i - (fun _ => r),
      d₂.mono (fun _ hi => hi.sub (Dom.const r)), fun x => (t x).sub tendsto_const_nhds,
      by simpa using s.sub_const r⟩

lemma m_mul' (f : X → ℝ) (a : ℝ) :
    m (fun x => f x * a) = m f * a := by
  simpa only [mul_comm _ a] using m_mul m a f

theorem m_comm [TopologicalSpace X] [CompactSpace X] (f : X → Y → ℝ)
    (h : ∀ x ε, 0 < ε → ∀ᶠ z in 𝓝 x, ∀ y, |f z y - f x y| ≤ ε) :
    m (fun x => n (fun y => f x y)) = n (fun y => m (fun x => f x y)) := by
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s,-,hs⟩ := isCompact_univ.elim_nhds_subcover
    (fun x => {z | ∀ y, |f z y - f x y| ≤ ε/2}) (fun x _ => h x _ (half_pos hε))
  simp only [Set.subset_def,Set.mem_univ,true_implies, Set.mem_iUnion,_root_.Set.mem_ofPred_eq,
    exists_prop] at hs
  choose c hc hdist using hs
  let g x y := ∑ i ∈ s, (if c x = i then 1 else 0) * f i y
  have hg x y : |f x y - g x y| ≤ ε/2 := by
    simpa [g,hc] using hdist x y
  have he : m (fun x => n (fun y => g x y)) = n (fun y => m (fun x => g x y)) := by
    simp only [g,m_sum,m_mul,m_mul']
  refine (abs_sub_le _ (m (fun x => n (fun y => g x y))) _).trans ?_
  refine (add_le_add (abs_diff m (fun x => abs_diff n (hg x)))
    (show _ ≤ ε/2 from ?_)).trans (by linarith)
  rw [he,abs_sub_comm]
  exact abs_diff n (fun y => abs_diff m (fun x => hg x y))

/-! ## Concentration on repeated product -/

lemma dom_avg {f : X → Y → ℝ} (d : Dom (Function.uncurry f)) :
    Dom (fun x => n (f x)) := by
  obtain ⟨C,d⟩ := d
  exact ⟨C, fun x => n.abs_le_of fun y => d (x,y)⟩

def prod : Mean (X × Y) where
  toFun f := m (fun x => n (fun y => f (x,y)))
  map_add' _ _ := by simp only [Pi.add_apply,m_add]
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, m_mul, RingHom.id_apply]
  one' := by simp
  nonneg' d h := m.nonneg (dom_avg n d)
    (fun x => n.nonneg (d.comp (x,·)) fun y => h (x,y))

def spins : (k : ℕ) → Mean (Fin k → X)
  | 0 => .eval Fin.elim0
  | k+1 => (prod m (spins k)).map (fun p => Fin.cons p.1 p.2)

lemma spins_succ {k} (f : (Fin (k+1) → X) → ℝ) :
    spins m _ f = m (fun x => spins m k (fun y => f (Fin.cons x y))) := by rw [spins]; rfl
def variance (f : X → ℝ) : ℝ := m (fun x => (f x - m f)^2)

lemma centered (f : X → ℝ) (a : ℝ) :
    m (fun x => (f x - a)^2) = variance m f + (m f - a)^2 := by
  simp only [variance, sub_sq, m_add, m_sub, m_mul', m_mul, Mean.const]
  ring

lemma dom_sq {f : X → ℝ} (d : Dom f) : Dom (fun x => f x ^ 2) := by
  simp only [sq]
  exact d.mul d

lemma variance_nonneg {f : X → ℝ} (d : Dom f) : 0 ≤ variance m f :=
  m.nonneg (dom_sq (d.sub (Dom.const _))) (fun _ => sq_nonneg _)

lemma variance_close {f g : X → ℝ} (d : Dom f) (e : Dom g)
    {ε : ℝ} (h : ∀ x, |f x-g x| ≤ ε) :
    variance m f ≤ 2 * variance m g + 2 * ε^2 := by
  calc variance m f ≤ m (fun x => (f x - m g)^2) := by
        rw [centered]; exact le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ m (fun x => 2 * (g x-m g)^2 + 2 * ε^2) := by
        refine m.mono (dom_sq (d.sub (Dom.const _)))
          (((dom_sq (e.sub (Dom.const _))).smul _).add (Dom.const _)) fun x => ?_
        nlinarith only [sq_le_sq' (abs_le.mp (h x)).1 (abs_le.mp (h x)).2,
          sq_nonneg (f x-g x - (g x-m g))]
    _ = _ := by rw [m_add,m_mul,Mean.const]; rfl
def changes {k} (x y : Fin k → X) : ℝ := ∑ i, if x i = y i then 0 else 1

lemma changes_self {k} (x : Fin k → X) : changes x x = 0 := by simp [changes]

lemma changes_comm {k} (x y : Fin k → X) : changes x y = changes y x := by simp [changes, eq_comm]

lemma changes_nonneg {k} (x y : Fin k → X) : 0 ≤ changes x y :=
  Finset.sum_nonneg (fun _ _ => by split <;> norm_num)

lemma changes_triangle {k} (x y z : Fin k → X) : changes x z ≤ changes x y + changes y z := by
  unfold changes
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => by split_ifs <;> grind

lemma variance_bound {k} {f : (Fin k → X) → ℝ} (d : Dom f) {L : ℝ} (hL : 0 ≤ L)
    (lip : ∀ x y, |f x-f y| ≤ L * changes x y) :
    variance (spins m k) f ≤ k * L^2 := by
  induction k with
  | zero =>
    change (f Fin.elim0-f Fin.elim0)^2 ≤ _
    simp
  | succ k ih =>
    let z := spins m (k+1) f
    unfold variance
    change spins m (k+1) (fun x => (f x-z)^2) ≤ _
    rw [spins_succ]
    refine m.le (dom_avg _ ((dom_sq (d.sub (Dom.const z))).comp
      (fun p : X × (Fin k → X) => Fin.cons p.1 p.2))) fun x => ?_
    let g (a : X) (b : Fin k → X) := f (Fin.cons a b)
    rw [centered (f := g x), Nat.cast_succ, add_mul, one_mul]
    refine add_le_add (ih (d.comp (Fin.cons x)) fun b c => ?_) ?_
    · simpa [changes, Fin.sum_univ_succ] using lip (Fin.cons x b) (Fin.cons x c)
    rw [sq_le_sq,abs_of_nonneg hL]
    change |spins m k (g x) - m (fun a => spins m k (g a))| ≤ _
    rw [← m.const (spins m k (g x))]
    refine abs_diff m (fun a => abs_diff _ fun y => (lip (Fin.cons x y) (Fin.cons a y)).trans ?_)
    simp [changes, Fin.sum_univ_succ]
    split <;> simp [hL]

lemma variance_rough {k} (hk : k ≠ 0) {f : (Fin k → X) → ℝ} (d : Dom f)
    {C : ℝ} (modulus : ∀ x y, |f x-f y| ≤ C * √(changes x y / k))
    {ε : ℝ} (he : 0 < ε) :
    variance (spins m k) f ≤ 2 * ((C^2 / ε)^2 / k) + 2 * ε^2 := by
  have := m.nonempty
  let L := C^2 / ε / k
  have hL : 0 ≤ L := by unfold L; positivity
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  let a x y := f y + L * changes x y
  let g x := ⨅ y, a x y
  have lo x y : f x - ε ≤ a x y := by
    unfold a
    rw [sub_le_iff_le_add, add_assoc, ← sub_le_iff_le_add']
    let r := √(changes x y / k)
    refine (abs_le.mp (modulus x y)).2.trans ?_
    rw [show L * changes x y = (C * r)^2/ε by
      rw [mul_pow,Real.sq_sqrt (div_nonneg (changes_nonneg ..) (Nat.cast_nonneg _))]
      unfold L; ring]
    rw [← sub_le_iff_le_add,le_div_iff₀ he]
    change (C*r - ε)*ε ≤ _
    nlinarith only [sq_nonneg (C*r-ε),sq_nonneg (C*r),sq_nonneg ε]
  have hi x y : g x ≤ a x y :=
    ciInf_le ⟨_,Set.forall_mem_range.mpr (lo x)⟩ y
  have low x : f x - ε ≤ g x := le_ciInf (lo x)
  have high x : g x ≤ f x := by simpa [a,changes_self] using hi x x
  have dg : Dom g := (d.sub (Dom.const ε)).sandwich d low high
  refine (variance_close _ d dg (fun x =>
    show |f x - g x| ≤ ε by rw [abs_le]; constructor <;> linarith [low x, high x])).trans ?_
  rw [show (C^2 / ε)^2 / k = k * L^2 by unfold L; field_simp]
  gcongr
  have lip x y : g x - g y ≤ L * changes x y := by
    rw [sub_le_comm]
    refine le_ciInf fun z => ?_
    rw [sub_le_iff_le_add]
    refine (hi x z).trans ?_
    unfold a
    rw [add_assoc, ← mul_add, add_comm (changes y z)]
    gcongr
    exact changes_triangle ..
  exact variance_bound _ dg hL (fun x y => abs_sub_le_iff.mpr
    ⟨lip x y, by rw [changes_comm]; exact lip y x⟩)

theorem vanish {f : ∀ k, (Fin (k+1) → X) → ℝ}
    (d : ∀ k, Dom (f k))
    {C : ℝ} (modulus : ∀ k x y, |f k x-f k y| ≤ C * √(changes x y / ↑(k+1 : ℕ))) :
    Tendsto (fun k => variance (spins m _) (f k)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun k =>
    hb.trans_le (variance_nonneg _ (d k)), fun b hb => ?_⟩
  let ε := √(b/4)
  have he : 0 < ε := by unfold ε; positivity
  have t : Tendsto (fun k : ℕ => (C^2/ε)^2 / ↑(k+1 : ℕ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  filter_upwards [t.eventually (gt_mem_nhds (show 0 < b/4 by positivity))] with k hk
  refine (variance_rough m (Nat.succ_ne_zero k) (d k) (modulus k) he).trans_lt ?_
  rw [Real.sq_sqrt (by positivity : 0 ≤ b / 4)]
  linarith

lemma compact_abs {T : Type*} [TopologicalSpace T] {s : Set T} (hs : IsCompact s)
    {f : T → ℝ} (c : Continuous f) : ∃ C, ∀ x ∈ s, |f x| ≤ C := by
  obtain ⟨C,h⟩ := (hs.image c.abs).bddAbove
  exact ⟨C,fun x hx => h ⟨x,hx,rfl⟩⟩

lemma continuous_dom [TopologicalSpace X] [CompactSpace X] {f : X → ℝ} (c : Continuous f) :
    Dom f := by simpa [Dom] using compact_abs isCompact_univ c

/-- Vanishing variance gives a limiting point realizing all mean coordinates.

The maps need only land in a fixed compact set on a tail. -/
theorem concentrate {T : Type*} [TopologicalSpace T] {s : Set T} (hs : IsCompact s)
    {coord : I → T → ℝ} (cont : ∀ i, Continuous (coord i))
    {Y : ℕ → Type*} (m : ∀ k, Mean (Y k)) (f : ∀ k, Y k → T) (u : Ultrafilter ℕ)
    (into : ∀ᶠ k in u, ∀ y, f k y ∈ s)
    (hv : ∀ i, Tendsto (fun k => variance (m k) (coord i ∘ f k)) u (𝓝 0)) :
    ∃ t ∈ s, ∀ i, Tendsto (fun k => m k (coord i ∘ f k)) u (𝓝 (coord i t)) := by
  choose C hC using (fun i => compact_abs hs (cont i))
  choose a ha using (fun i => real_lim u (fun k => m k (coord i ∘ f k))
    (into.mono fun k hk => (m k).abs_le_of fun y => hC i _ (hk y)))
  suffices ∃ t ∈ s, ∀ i, coord i t = a i by
    obtain ⟨t,ht,h⟩ := this
    exact ⟨t,ht,fun i => h i ▸ ha i⟩
  by_contra! hn
  obtain ⟨p,hp⟩ := hs.elim_finite_subcover (fun i => {t | coord i t ≠ a i})
    (fun i => isOpen_ne_fun (cont i) continuous_const)
    (fun t ht => Set.mem_iUnion.mpr (hn t ht))
  let g t := ∑ i ∈ p, (coord i t-a i)^2
  have cg : Continuous g := by unfold g; fun_prop
  obtain ⟨k,hk⟩ := into.exists
  obtain ⟨t,ht,h⟩ := hs.exists_isMinOn ⟨_,hk (m k).nonempty.some⟩ cg.continuousOn
  have pos : 0 < g t := by
    obtain ⟨i,hi,ne⟩ := Set.mem_iUnion₂.mp (hp ht)
    exact (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg (coord j t - a j)) hi)
  have lim : Tendsto (fun k => m k (fun y => g (f k y))) u (𝓝 0) := by
    simp only [g,m_sum,centered]
    rw [show (0:ℝ) = ∑ _i ∈ p, (0:ℝ) by simp]
    refine tendsto_finsetSum p (fun i _ => ?_)
    simpa [Function.comp_def] using (hv i).add (((ha i).sub_const (a i)).pow 2)
  obtain ⟨B,b⟩ := compact_abs hs cg
  exact pos.not_ge (ge_of_tendsto lim (into.mono fun j hj =>
    (m j).ge ⟨B,fun y => b _ (hj y)⟩ fun y => h (hj y)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Depot
