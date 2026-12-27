module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LatTerm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeComplete

/-!
# Rank data for a lattice configuration

Statistics: sizes of finite lattice terms on a family of subobjects.

* `stats` as a function on terms. `select` for changing alphabet.
* `Hull` is closed joint lattice span. Thus statistics determine sizes
  also for arbitrary meets (complete gap).
* `StatsNear` for approximation at given cost per letter.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect

open SharedCat LatTerm

variable {ι κ σ : Type*}

abbrev Stats (ι : Type*) := LatTerm ι → ℝ

def select (p : ι → κ) (d : Stats κ) : Stats ι :=
  d ∘ LatTerm.map p

@[simp] theorem select_smul (p : ι → κ) (c : ℝ) (d : Stats κ) :
    select p (c • d) = c • select p d := rfl

theorem term_map2 (p : ι → κ) (q : κ → σ) (t : LatTerm ι) :
    (t.map p).map q = t.map (q ∘ p) := by
  rw [LatTerm.map,subst,eval_map]
  rfl

theorem term_map_id (t : LatTerm ι) : t.map id = t := by
  induction t <;> simp_all [LatTerm.map,subst] <;> rfl

@[simp] theorem select_id (d : Stats ι) : select id d = d := by
  funext t; exact congrArg d (term_map_id t)

theorem select_select (p : ι → κ) (q : κ → σ) (d : Stats σ) :
    select p (select q d) = select (q ∘ p) d := by
  funext t; exact congrArg d (term_map2 p q t)

theorem term_finite_support (t : LatTerm ι) :
    ∃ s : Finset ι, ∀ u : Finset ι, s ⊆ u → ∃ v : LatTerm u, v.map Subtype.val = t := by
  classical
  induction t with
  | atom i => exact ⟨{i},fun u h => ⟨.atom ⟨i,h (by simp)⟩,rfl⟩⟩
  | inf a b ha hb =>
    obtain ⟨s,h⟩ := ha
    obtain ⟨t,k⟩ := hb
    refine ⟨s ∪ t,fun u hst => ?_⟩
    obtain ⟨hs,ht⟩ := Finset.union_subset_iff.mp hst
    obtain ⟨x,rfl⟩ := h u hs
    obtain ⟨y,rfl⟩ := k u ht
    exact ⟨x ⊓ y,rfl⟩
  | sup a b ha hb =>
    obtain ⟨s,h⟩ := ha
    obtain ⟨t,k⟩ := hb
    refine ⟨s ∪ t,fun u hst => ?_⟩
    obtain ⟨hs,ht⟩ := Finset.union_subset_iff.mp hst
    obtain ⟨x,rfl⟩ := h u hs
    obtain ⟨y,rfl⟩ := k u ht
    exact ⟨x ⊔ y,rfl⟩

theorem stats_ext {d e : Stats ι} (h : ∀ s : Finset ι,
    select ((↑) : s → ι) d = select ((↑) : s → ι) e) : d = e := by
  funext t
  obtain ⟨s,k⟩ := term_finite_support t
  obtain ⟨x,rfl⟩ := k s (by rfl)
  exact congrFun (h s) x


@[simp] def cost : LatTerm ι → ℝ
  | .atom _ => 1
  | .inf a b | .sup a b => cost a + cost b

theorem cost_pos (t : LatTerm ι) : 0 < cost t := by
  induction t <;> simp only [cost] <;> positivity

@[simp] theorem cost_map (p : ι → κ) (t : LatTerm ι) :
    cost (t.map p) = cost t := by
  induction t with
  | atom => rfl
  | inf _ _ h k | sup _ _ h k => exact congrArg₂ (· + ·) h k

def StatsNear (c : ℝ) (d e : Stats ι) : Prop :=
  ∀ t, |d t - e t| ≤ c * cost t

namespace StatsNear

variable {d e f : Stats ι} {c c' : ℝ}

theorem rfl : StatsNear 0 d d := fun t => by simp

theorem symm (h : StatsNear c d e) : StatsNear c e d := by
  intro t; rw [abs_sub_comm]; exact h t

theorem mono (h : StatsNear c d e) (le : c ≤ c') : StatsNear c' d e :=
  fun t => (h t).trans (mul_le_mul_of_nonneg_right le (cost_pos t).le)

theorem trans (h : StatsNear c d e) (k : StatsNear c' e f) :
    StatsNear (c+c') d f := by
  intro t; rw [add_mul]; exact (abs_sub_le ..).trans (add_le_add (h t) (k t))

theorem select (h : StatsNear c d e) (p : κ → ι) :
    StatsNear c (select p d) (select p e) := by
  intro t
  rw [← cost_map p t]
  exact h _

theorem scale (h : StatsNear c d e) {a} (ha : 0 ≤ a) :
    StatsNear (a*c) (a • d) (a • e) := by
  intro t
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← mul_sub,
    abs_mul,abs_of_nonneg ha,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h t) ha

theorem cancel {a} (ha : 0 < a) (h : StatsNear (a*c) (a • d) (a • e)) :
    StatsNear c d e := by
  intro t
  have g := h t
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← mul_sub,
    abs_mul,abs_of_nonneg ha.le,mul_assoc] at g
  exact le_of_mul_le_mul_left g ha

theorem eq (h : StatsNear 0 d e) : d = e := by
  funext t
  simpa [sub_eq_zero] using h t

open Filter Topology

theorem limit {α : Type*} {l : Filter α} [l.NeBot] {a : α → ℝ}
    (lim : Tendsto a l (𝓝 c)) (h : ∀ᶠ i in l, StatsNear (a i) d e) :
    StatsNear c d e :=
  fun t => ge_of_tendsto (lim.mul_const (cost t)) (h.mono fun _ g => g t)

end StatsNear


theorem term_rel {L M : Type*} [Min L] [Max L] [Min M] [Max M]
    (R : L → M → Prop)
    (hi : ∀ {a b x y}, R a x → R b y → R (a ⊓ b) (x ⊓ y))
    (hs : ∀ {a b x y}, R a x → R b y → R (a ⊔ b) (x ⊔ y))
    {f : ι → L} {g : ι → M} (h : ∀ i, R (f i) (g i)) (t : LatTerm ι) :
    R (t.eval f) (t.eval g) := by
  induction t with
  | atom => exact h _
  | inf _ _ a b => exact hi a b
  | sup _ _ a b => exact hs a b

variable {L M : Type*}

section Bounded

variable [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L]
  [Lattice M] [BoundedOrder M] [MetricSpace M] [LengthLattice M]

def stats (f : ι → L) : Stats ι := fun t => size (t.eval f)

@[simp] theorem select_stats (f : ι → L) (p : κ → ι) :
    select p (stats f) = stats (f ∘ p) := by
  funext t; simp [select,stats,Function.comp_def]

theorem dirDist_eval {f g : ι → L} {c : ℝ}
    (h : ∀ i, dirDist (f i) (g i) ≤ c) (t : LatTerm ι) :
    dirDist (t.eval f) (t.eval g) ≤ c * cost t := by
  induction t with
  | atom => rw [cost,mul_one]; exact h _
  | inf _ _ a b =>
    rw [cost,mul_add]; exact (dirDist_inf_le ..).trans (add_le_add a b)
  | sup _ _ a b =>
    rw [cost,mul_add]; exact (dirDist_sup_le ..).trans (add_le_add a b)

theorem stats_sub {f g : ι → L} {c : ℝ}
    (h : ∀ i, dirDist (f i) (g i) ≤ c) (t : LatTerm ι) :
    stats f t - stats g t ≤ c * cost t :=
  (sub_le_iff_le_add.mpr (size_le_dirDist_add_size ..)).trans (dirDist_eval h t)

theorem stats_near {f g : ι → L} {c : ℝ}
    (h : ∀ i, dirDist (f i) (g i) ≤ c)
    (k : ∀ i, dirDist (g i) (f i) ≤ c) :
    StatsNear c (stats f) (stats g) := by
  intro t; exact abs_sub_le_iff.mpr ⟨stats_sub h t,stats_sub k t⟩


variable {f : ι → L} {g : ι → M}

theorem stats_map (m : L → M)
    (hi : ∀ a b, m (a ⊓ b) = m a ⊓ m b)
    (hs : ∀ a b, m (a ⊔ b) = m a ⊔ m b)
    (sz : ∀ a, size (m a) = size a)
    (h : ∀ i, m (f i) = g i) :
    stats f = stats g := by
  funext t
  rw [stats,stats,← sz,map_eval m hi hs,funext h]

structure Hull (f : ι → L) (g : ι → M) (a : L) (x : M) : Prop where
  mem : (a,x) ∈ closure (Set.range fun t : LatTerm ι => (t.eval f, t.eval g))

namespace Hull

variable {a b : L} {x y : M} {c : ℝ}

omit [BoundedOrder L] [LengthLattice L] [BoundedOrder M] [LengthLattice M] in
theorem atom (f : ι → L) (g : ι → M) (i) : Hull f g (f i) (g i) :=
  ⟨subset_closure ⟨.atom i,rfl⟩⟩

theorem inf (ha : Hull f g a x) (hb : Hull f g b y) :
    Hull f g (a ⊓ b) (x ⊓ y) := by
  refine ⟨map_mem_closure₂ (f := (· ⊓ ·)) ?_ ha.mem hb.mem ?_⟩
  · exact (continuous_fst.fst.inf continuous_snd.fst).prodMk
      (continuous_fst.snd.inf continuous_snd.snd)
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
  exact ⟨s ⊓ t,rfl⟩

theorem sup (ha : Hull f g a x) (hb : Hull f g b y) :
    Hull f g (a ⊔ b) (x ⊔ y) := by
  refine ⟨map_mem_closure₂ (f := (· ⊔ ·)) ?_ ha.mem hb.mem ?_⟩
  · exact (continuous_fst.fst.sup continuous_snd.fst).prodMk
      (continuous_fst.snd.sup continuous_snd.snd)
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
  exact ⟨s ⊔ t,rfl⟩

theorem scale (ha : Hull f g a x) (h : stats g = c • stats f) :
    size x = c * size a := by
  have k : IsClosed {p : L × M | size p.2 = c * size p.1} :=
    isClosed_eq (continuous_size.comp continuous_snd)
      (continuous_const.mul (continuous_size.comp continuous_fst))
  refine closure_minimal ?_ k ha.mem
  rintro _ ⟨t,rfl⟩; exact congrFun h t

theorem equal (ha : Hull f g a x) (h : stats f = stats g) :
    size a = size x := by
  rw [ha.scale (by rw [one_smul,h]),one_mul]

theorem le (ha : Hull f g a x) (hb : Hull f g b y)
    (h : stats g = c • stats f) (le : a ≤ b) :
    x ≤ y := by
  rw [← dirDist_eq_zero,dirDist,ha.scale h,(ha.inf hb).scale h,inf_eq_left.mpr le,sub_self]

variable {f' : κ → L} {g' : κ → M}

theorem eval (h : ∀ i, Hull f g (f' i) (g' i)) (t : LatTerm κ) :
    Hull f g (t.eval f') (t.eval g') :=
  term_rel _ inf sup h t

theorem stats_scale (e : stats g = c • stats f) (h : ∀ i, Hull f g (f' i) (g' i)) :
    stats g' = c • stats f' :=
  funext fun t => (eval h t).scale e

theorem stats_eq (e : stats f = stats g) (h : ∀ i, Hull f g (f' i) (g' i)) :
    stats f' = stats g' :=
  funext fun t => (eval h t).equal e

end Hull

end Bounded


namespace Hull

variable [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
  [CompleteLattice M] [MetricSpace M] [LengthLattice M] [CompleteSpace M]

variable {f : ι → L} {g : ι → M}

theorem iInf {α : Sort*} (top : Hull f g ⊤ ⊤)
    {a : α → L} {x : α → M}
    (h : ∀ i, Hull f g (a i) (x i)) :
    Hull f g (⨅ i, a i) (⨅ i, x i) := by
  classical
  rw [← Equiv.plift.iInf_comp (g := a), ← Equiv.plift.iInf_comp (g := x)]
  refine ⟨isClosed_closure.mem_of_tendsto ((tendsto_finset_inf _).prodMk_nhds
    (tendsto_finset_inf _)) (Filter.Eventually.of_forall ?_)⟩
  intro s
  induction s using Finset.induction with
  | empty => simpa using top.mem
  | insert i s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert]
    exact (inf (h _) ⟨ih⟩).mem

end Hull

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect
