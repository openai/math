module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tilt.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Grade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Term
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Continuity

/-!
# Full grading calculus: finite product lattice

This lets us do the tilt estimates without needing a category
until the very end.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tilt

open Score SharedCat Filter Topology

variable {I : Type}

def Bundle (L : I → LL) := ∀ i, (L i).T

namespace Bundle

variable {L : I → LL}

instance : CoeFun (Bundle L) (fun _ => ∀ i, (L i).T) := ⟨fun x => x⟩
instance : CompleteLattice (Bundle L) :=
  inferInstanceAs (CompleteLattice (∀ i, (L i).T))

def pack (x : ∀ i, (L i).T) : Bundle L := x

@[ext] lemma ext {x y : Bundle L} (h : ∀ i, x i = y i) : x = y := funext h

variable [Fintype I]


lemma isSize : IsSize (fun x : Bundle L => ∑ i, size (x i)) where
  bot := Finset.sum_eq_zero (fun _ _ => size_bot)
  strictMono := by
    intro x y h
    obtain ⟨le,i,h⟩ := Pi.lt_def.mp h
    exact Finset.sum_lt_sum (fun j _ => size_strictMono.monotone (le j))
      ⟨i,Finset.mem_univ _,size_strictMono h⟩
  modular x y := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => size_inf_add_size_sup (x i) (y i)

instance : MetricSpace (Bundle L) := isSize.metricSpace
instance : LengthLattice (Bundle L) := isSize.lengthLattice

lemma size_eq (x : Bundle L) : size x = ∑ i, size (x i) := rfl

lemma dist_eq (x y : Bundle L) : dist x y = ∑ i, dist (x i) (y i) := by
  simp only [LengthLattice.dist_eq, size_eq, Finset.sum_sub_distrib]
  rfl

lemma lip (i) : LipschitzWith 1 (fun x : Bundle L => x i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq x y]
  exact Finset.single_le_sum (fun _ _ => dist_nonneg) (Finset.mem_univ i)

lemma tendsto {α : Type*} {u : α → Bundle L} {x : Bundle L} {F : Filter α}
    (h : ∀ i, Tendsto (fun t => u t i) F (𝓝 (x i))) : Tendsto u F (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq]
  simpa using tendsto_finsetSum Finset.univ (fun i _ => tendsto_iff_dist_tendsto_zero.mp (h i))

instance : CompleteSpace (Bundle L) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u h
  choose x hx using fun i => cauchySeq_tendsto_of_complete ((lip i).cauchySeq_comp h)
  exact ⟨pack x,tendsto hx⟩
end Bundle

abbrev prod [Fintype I] (L : I → LL) : LL := .of (Bundle L)

namespace Bundle

variable [Fintype I] {L : I → LL}

lemma isMap_eval (i) : IsMap fun x : Bundle L => x i :=
  .of_continuous (fun _ _ h => h _) (lip i).continuous rfl rfl

def part (i) (f : Score (Bundle L)) : Score (L i) := f.map _ (isMap_eval i)

@[simp] lemma level_part (i) (f : Score (Bundle L)) (t) :
    (part i f).level t = f.level t i := rfl

lemma part_bounded (i) {f : Score (Bundle L)} (b : f.Bounded) :
    (part i f).Bounded := b.map _

lemma part_le {f g : Score (Bundle L)} : f ≤ g ↔ ∀ i, part i f ≤ part i g :=
  ⟨fun h i t => h t i,fun h t i => h i t⟩

lemma by_part {f g : Score (Bundle L)} (h : ∀ i, part i f = part i g) : f = g :=
  le_antisymm (part_le.mpr fun i => (h i).le) (part_le.mpr fun i => (h i).ge)

section
variable (i : I) (f g : Score (Bundle L))

@[simp] lemma part_add : part i (f + g) = part i f + part i g :=
  map_add_of _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl)


@[simp] lemma part_scale (c) : part i (f.scale c) = (part i f).scale c := map_scale ..
@[simp] lemma part_shift (c) : part i (f.shift c) = (part i f).shift c := map_shift ..
@[simp] lemma part_const (c) : part i (const c : Score (Bundle L)) = const c := map_const ..

lemma part_term {α : Type*} (e : Term α) (v : α → Score (Bundle L)) :
    part i (e.eval v) = e.eval (fun a => part i (v a)) :=
  e.map_eval _ _ _ (fun _ _ => rfl) (fun _ _ => rfl)
end

def sum (f : ∀ i, Score (L i)) : Score (Bundle L) :=
  ofValid (fun t => pack (fun i => (f i).level t)) (valid_of_limits
    (fun _ _ h i => (f i).antitone h)
    (fun t => tendsto (fun i => (f i).tendsto_level_left t))
    (tendsto (fun i => (f i).tendsto_level_atBot))
    (tendsto (fun i => (f i).tendsto_level_atTop)))

@[simp] lemma part_sum (i) (f : ∀ i, Score (L i)) :
    part i (sum f) = f i := Score.ext fun _ => rfl

lemma bounded {f : Score (Bundle L)} (h : ∀ i, (part i f).Bounded) : f.Bounded := by
  choose a b ha hb using h
  obtain ⟨lo,hlo⟩ := (Set.finite_range a).bddBelow
  obtain ⟨hi,hhi⟩ := (Set.finite_range b).bddAbove
  refine ⟨lo,hi,part_le.mpr fun i => ?_,part_le.mpr fun i => ?_⟩ <;> rw [part_const]
  · exact (const_mono (hlo ⟨_,rfl⟩)).trans (ha i)
  · exact (hb i).trans (const_mono (hhi ⟨_,rfl⟩))


end Bundle

variable {L : LL}

/--
Finite grading scheme. Each cell `i` lies wholly on one side
of the split `a`. Full filtering is used during the tilt proof;
the telescoping identity is also recorded for the upper side.
-/
structure Mesh (Z : B L) (a : ℝ) where
  Idx : Type
  [ft : Fintype Idx]
  mesh : ℝ
  nn : 0 ≤ mesh
  lo : Idx → ℝ
  hi : Idx → ℝ
  side : Idx → Bool
  le : ∀ i, lo i ≤ hi i
  short : ∀ i, hi i ≤ lo i + mesh
  regular : ∀ i, ContinuousAt Z.val.level (hi i)
  above : ∀ i, side i = true → a ≤ lo i
  below : ∀ i, side i = false → hi i ≤ a
  sum_all (f : L → ℝ) :
    ∑ i, (f (Z.val.level (lo i)) - f (Z.val.level (hi i))) = f ⊤ - f ⊥
  sum_above (f : L → ℝ) :
    ∑ i with side i = true, (f (Z.val.level (lo i)) - f (Z.val.level (hi i))) =
      f (Z.val.level a) - f ⊥

attribute [instance] Mesh.ft


namespace Mesh

variable {Z : B L} {a : ℝ}
variable (G : Mesh Z a)

def P (i : G.Idx) : L := Z.val.level (G.hi i)
def Q (i : G.Idx) : L := Z.val.level (G.lo i)
instance fact (i) : Fact (G.P i ≤ G.Q i) := ⟨Z.val.antitone (G.le i)⟩
abbrev Cell (i : G.Idx) : LL := .of (Set.Icc (G.P i) (G.Q i))
abbrev All := prod G.Cell

def cut (x : L) : Bundle G.Cell :=
  Bundle.pack (fun i => gradeMap (G.P i) (G.Q i) x)


lemma size_cell (i) (x : L) :
    size (gradeMap (G.P i) (G.Q i) x) = size (x ⊓ G.Q i) - size (x ⊓ G.P i) := by
  have e := size_inf_add_size_sup (x ⊓ G.Q i) (G.P i)
  rw [inf_assoc, inf_eq_right.mpr (G.fact i).out] at e
  rw [size_Icc, coe_gradeMap]
  linarith

lemma size_cut (x : L) : size (G.cut x) = size x := by
  rw [Bundle.size_eq]
  calc
    _ = ∑ i, (size (x ⊓ G.Q i) - size (x ⊓ G.P i)) :=
      Finset.sum_congr rfl (fun i _ => G.size_cell i x)
    _ = size x := by simpa [P,Q] using G.sum_all (fun y => size (x ⊓ y))

lemma isMap_cut : IsMap G.cut := by
  refine .of_continuous (fun _ _ h i => (isMap_grade _ _).mono h) ?_
    (Bundle.ext fun i => (isMap_grade _ _).bot) (Bundle.ext fun i => (isMap_grade _ _).top)
  rw [continuous_iff_continuousAt]
  intro x
  apply Bundle.tendsto
  intro i
  have : Continuous (gradeMap (G.P i) (G.Q i)) :=
    ((continuous_id'.inf continuous_const).sup continuous_const).subtype_mk _
  exact this.tendsto x

lemma mass : G.All.mass = L.mass := by
  simpa only [G.isMap_cut.top] using G.size_cut ⊤


/-- Full grading. -/
def D : Action L G.All where
  apply f := ⟨_, f.b.map G.isMap_cut⟩
  mono := fun _ _ h => map_mono _ G.isMap_cut h
  shift _ _ := rfl
  diff f g := by
    dsimp only
    rw [trace_sub (f.b.map G.isMap_cut).l1 (g.b.map G.isMap_cut).l1,
      trace_sub f.l1 g.l1]
    simp only [level_map, G.size_cut]

lemma Dval (f : B L) : (G.D f).val = f.val.map _ G.isMap_cut := rfl

lemma level (f : B L) (t) : (G.D f).val.level t = G.cut (f.val.level t) := rfl

lemma part (f : B L) (i) :
    Bundle.part i (G.D f).val = f.val.grade (G.P i) (G.Q i) :=
  Score.ext fun _ => rfl

@[simp] lemma zero : G.D 0 = 0 := B.ext (Score.map_zero _ G.isMap_cut)

lemma add (r : ℝ) (f : B L) : G.D (Z.scale r + f) = G.D (Z.scale r) + G.D f := by
  apply B.ext
  apply Bundle.by_part
  intro i
  rw [B.val_add, Bundle.part_add, part, part, part]
  exact AlignedAt.grade_add (x:=G.P i) (y:=G.Q i)
    ((Z.val.alignedAt_level _).scale _) ((Z.val.alignedAt_level _).scale _) _

lemma scaled {r : ℝ} (hr : 0 < r) (t) :
    (Z.scale r).val.level (r*t) = Z.val.level t := by
  rw [B.val_scale, level_scale _ hr, mul_div_cancel_left₀ _ hr.ne']


lemma lower {r : ℝ} (hr : 0 < r) (i) :
    const (r * G.lo i) ≤ Bundle.part i (G.D (Z.scale r)).val := by
  rw [part]
  apply grade_ge_of_level
  rw [scaled hr]; exact le_rfl

lemma upper {r : ℝ} (hr : 0 < r) (i) :
    Bundle.part i (G.D (Z.scale r)).val ≤ const (r * G.hi i) := by
  rw [part]
  apply grade_le_of_strict
  exact (strict_le_level ..).trans (scaled hr _).le

def plus (r : ℝ) := Action.plus (G.D (Z.scale r))

structure Partition (S : Set ℝ) (δ a b : ℝ) where
  Idx : Type
  [ft : Fintype Idx]
  lo : Idx → ℝ
  hi : Idx → ℝ
  le : ∀ i, lo i ≤ hi i
  short : ∀ i, hi i ≤ lo i + δ
  good : ∀ i, hi i ∈ S
  lower : ∀ i, a ≤ lo i
  upper : ∀ i, hi i ≤ b
  telescopes : ∀ f : ℝ → ℝ, ∑ i, (f (lo i) - f (hi i)) = f a - f b

attribute [instance] Partition.ft


lemma partition {S : Set ℝ} (h : Dense S) {δ a b : ℝ} (pos : 0 < δ)
    (le : a ≤ b) (hb : b ∈ S) : Nonempty (Partition S δ a b) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/(δ/2))
  rw [div_lt_iff₀ (half_pos pos)] at hn
  induction n generalizing b with
  | zero => simp only [Nat.cast_zero, zero_mul] at hn; linarith
  | succ n ih =>
    rcases le_or_gt b (a+δ) with hle|hlt
    · exact ⟨⟨Unit,fun _ => a,fun _ => b,fun _ => le,fun _ => hle,fun _ => hb,
        fun _ => le_rfl,fun _ => le_rfl,fun _ => by simp⟩⟩
    obtain ⟨c,hc,c₁,c₂⟩ := h.exists_between (show b-δ < b-δ/2 by linarith)
    have ac : a ≤ c := by linarith
    have cb : c ≤ b := by linarith
    rw [Nat.cast_succ] at hn
    obtain ⟨p⟩ := ih ac hc (by linarith)
    refine ⟨⟨p.Idx ⊕ Unit,Sum.elim p.lo (fun _ => c),Sum.elim p.hi (fun _ => b),
      ?_,?_,?_,?_,?_,?_⟩⟩
    · rintro (i|i); exact p.le i; exact cb
    · rintro (i|i); exact p.short i; simp; linarith
    · rintro (i|i); exact p.good i; exact hb
    · rintro (i|i); exact p.lower i; exact ac
    · rintro (i|i); exact (p.upper i).trans cb; exact le_rfl
    · intro f
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, p.telescopes]
      simp

lemma exists_mesh (ha : ContinuousAt Z.val.level a) {δ : ℝ} (pos : 0 < δ) :
    ∃ G : Mesh Z a, G.mesh = δ := by
  obtain ⟨l,u,hl,hu⟩ := Z.b
  obtain ⟨b,hb,hb',-⟩ := (Z.val.dense_regular).exists_between (lt_add_one (max a u))
  obtain ⟨m⟩ := partition (Z.val.dense_regular) pos (min_le_right l a) ha
  obtain ⟨p⟩ := partition (Z.val.dense_regular) pos ((le_max_left ..).trans hb'.le) hb
  have el := level_top_of_le hl (min_le_left l a)
  have eu := level_bot_of_lt hu ((le_max_right ..).trans_lt hb')
  refine ⟨⟨m.Idx ⊕ p.Idx, δ, pos.le, Sum.elim m.lo p.lo, Sum.elim m.hi p.hi,
    Sum.elim (fun _ => false) (fun _ => true), ?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · rintro (i|i); exact m.le i; exact p.le i
  · rintro (i|i); exact m.short i; exact p.short i
  · rintro (i|i); exact m.good i; exact p.good i
  · rintro (i|i) h; contradiction; exact p.lower i
  · rintro (i|i) h; exact m.upper i; contradiction
  · intro f
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [m.telescopes (fun x => f (Z.val.level x)),
      p.telescopes (fun x => f (Z.val.level x)), el, eu]
    abel
  · intro f
    simpa [Finset.sum_filter, Fintype.sum_sum_type, eu] using
      p.telescopes (fun x => f (Z.val.level x))


/-- From a coarse mesh G to finer H, each cell sits inside a coarse
one; telescoping per coarse cell. -/
structure Refinement (H : Mesh Z a) where
  parent : H.Idx → G.Idx
  side j : H.side j = G.side (parent j)
  lo j : G.P (parent j) ≤ H.P j
  hi j : H.Q j ≤ G.Q (parent j)
  tess (f : G.Idx → L → ℝ) :
    ∑ j, (f (parent j) (H.Q j) - f (parent j) (H.P j)) =
      ∑ i, (f i (G.Q i) - f i (G.P i))

lemma subdivide {δ : ℝ} (pos : 0 < δ) :
    ∃ H, H.mesh = δ ∧ Nonempty (G.Refinement H) := by
  let p (i) := (partition (Z.val.dense_regular) pos (G.le i) (G.regular i)).some
  have e (i) (f : L → ℝ) :
      ∑ j, (f (Z.val.level ((p i).lo j)) - f (Z.val.level ((p i).hi j))) =
        f (Z.val.level (G.lo i)) - f (Z.val.level (G.hi i)) :=
    (p i).telescopes (f ∘ Z.val.level)
  let H : Mesh Z a := {
    Idx := Σ i, (p i).Idx
    mesh := δ
    nn := pos.le
    lo := fun ⟨i,j⟩ => (p i).lo j
    hi := fun ⟨i,j⟩ => (p i).hi j
    side := fun x => G.side x.1
    le := fun ⟨i,j⟩ => (p i).le j
    short := fun ⟨i,j⟩ => (p i).short j
    regular := fun ⟨i,j⟩ => (p i).good j
    above := fun ⟨i,j⟩ h => (G.above i h).trans ((p i).lower j)
    below := fun ⟨i,j⟩ h => ((p i).upper j).trans (G.below i h)
    sum_all := fun _ => by rw [Fintype.sum_sigma]; simp only [e, G.sum_all]
    sum_above := fun f => by
      rw [Finset.sum_filter, Fintype.sum_sigma, ← G.sum_above f, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      cases z : G.side i <;> simp [z,e]
  }
  refine ⟨H,rfl,⟨⟨Sigma.fst, fun _ => rfl, fun ⟨i,j⟩ => Z.val.antitone ((p i).upper j),
    fun ⟨i,j⟩ => Z.val.antitone ((p i).lower j), fun f => ?_⟩⟩⟩
  simp only [H, Q, P, Fintype.sum_sigma, e]

namespace Refinement
variable {G} {H : Mesh Z a} (r : G.Refinement H)

def self (G : Mesh Z a) : G.Refinement G :=
  ⟨id,fun _ => rfl,fun _ => le_rfl,fun _ => le_rfl,fun _ => rfl⟩

def trans {K} (s : H.Refinement K) : G.Refinement K where
  parent := r.parent ∘ s.parent
  side j := (s.side j).trans (r.side _)
  lo j := (r.lo _).trans (s.lo j)
  hi j := (s.hi j).trans (r.hi _)
  tess f := (s.tess (f ∘ r.parent)).trans (r.tess f)

def finer (x : Bundle G.Cell) : Bundle H.Cell :=
  Bundle.pack (fun j => gradeMap (H.P j) (H.Q j) (x (r.parent j)).val)

lemma refines (x : L) : r.finer (G.cut x) = H.cut x := by
  apply Bundle.ext
  intro j
  let i := r.parent j
  apply Subtype.ext
  change ((x ⊓ G.Q i ⊔ G.P i) ⊓ H.Q j) ⊔ H.P j = x ⊓ H.Q j ⊔ H.P j
  rw [inf_comm, ← inf_sup_assoc_of_le _ ((r.lo j).trans (H.fact j).out),
    sup_assoc, sup_eq_right.mpr (r.lo j)]
  rw [inf_left_comm, inf_eq_left.mpr (r.hi j)]

lemma finer_size (x : Bundle G.Cell) : size (r.finer x) = size x := by
  rw [Bundle.size_eq, Bundle.size_eq]
  refine (Finset.sum_congr rfl fun _ _ => H.size_cell _ _).trans ?_
  rw [r.tess (fun i a => size ((x i).val ⊓ a))]

  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inf_eq_left.mpr (x i).property.2, inf_eq_right.mpr (x i).property.1, size_Icc]

lemma isMap : IsMap r.finer := by
  apply IsMap.of_continuous
  · exact fun _ _ h j => (isMap_grade _ _).mono (h _)
  · rw [continuous_iff_continuousAt]
    intro x
    apply Bundle.tendsto
    intro j
    have e : Continuous (gradeMap (H.P j) (H.Q j)) :=
      ((continuous_id'.inf continuous_const).sup continuous_const).subtype_mk _
    exact (e.comp (continuous_subtype_val.comp (Bundle.lip (r.parent j)).continuous)).tendsto x
  · simpa [G.isMap_cut.bot, H.isMap_cut.bot] using r.refines ⊥
  · simpa [G.isMap_cut.top, H.isMap_cut.top] using r.refines ⊤

def arrow : Action G.All H.All where
  apply f := ⟨_, f.b.map r.isMap⟩
  mono := fun _ _ h => map_mono _ r.isMap h
  shift _ _ := rfl
  diff f g := by
    dsimp only
    rw [trace_sub (f.b.map r.isMap).l1 (g.b.map r.isMap).l1, trace_sub f.l1 g.l1]
    simp only [level_map, finer_size]

lemma arrow_D (x : B L) : r.arrow (G.D x) = H.D x :=
  B.ext (Score.ext fun _ => r.refines _)
end Refinement

def V (r : ℝ) : B G.All :=
  ⟨Bundle.sum (fun i => const (r*G.lo i)), Bundle.bounded (by simp)⟩

lemma part_V (r : ℝ) (i) : Bundle.part i (G.V r).val = const (r*G.lo i) := Bundle.part_sum ..

def shift (r : ℝ) := Action.plus (G.V r)

lemma shift_shift (r : ℝ) (x : B G.All) : G.shift r (G.shift (-r) x) = x := by
  apply B.ext
  apply Bundle.by_part
  intro i
  simp only [shift,Action.plus,B.val_add,Bundle.part_add,part_V,const_add,neg_mul]
  exact Score.ext fun _ => by simp

lemma near_V {r : ℝ} (hr : 0 < r) : Near (G.D (Z.scale r)) (G.V r) (r*G.mesh) := by
  constructor
  · apply Bundle.part_le.mpr
    intro i
    refine (G.upper hr i).trans ?_
    rw [B.val_shift, Bundle.part_shift, part_V, shift_const, ← mul_add]
    exact const_mono (mul_le_mul_of_nonneg_left (G.short i) hr.le)
  · apply Bundle.part_le.mpr
    intro i
    rw [B.val_shift, Bundle.part_shift, part_V]
    exact (G.lower hr i).trans (by
      simpa using shift_mono le_rfl (mul_nonneg hr.le G.nn))

lemma close_V {r : ℝ} (hr : 0 < r) (x : B G.All) :
    dist (G.shift (-r) (G.D (Z.scale r) + x)) x ≤ r * G.mesh * √L.mass := by
  nth_rw 2 [← G.shift_shift (-r) x]
  rw [neg_neg]
  refine (Action.contract ..).trans ?_

  refine (d₂_add (B.l2 _) (B.l2 _) x.l2).trans ?_
  rw [← G.mass]
  exact (G.near_V hr).bound (mul_nonneg hr.le G.nn)
end Mesh

structure Scheme (Z : B L) (a : ℝ) where
  G : ℕ → Mesh Z a
  step : ∀ k, (G k).Refinement (G (k+1))
  fine : Tendsto (fun k => (G k).mesh) atTop (𝓝 0)
  regular : ContinuousAt Z.val.level a

variable {Z : B L} {a : ℝ}

def Scheme.refine (S : Scheme Z a) {j k} (h : j ≤ k) : (S.G j).Refinement (S.G k) := by
  induction h using Nat.leRec with
  | refl => exact .self _
  | @le_succ_of_le k _ r => exact r.trans (S.step k)

lemma scheme (ha : ContinuousAt Z.val.level a) : Nonempty (Scheme Z a) := by
  let At (k : ℕ) := {G : Mesh Z a // G.mesh = 1 / (k+1)}
  obtain ⟨G,h⟩ := Mesh.exists_mesh ha
    (show (0:ℝ) < 1 / (((0 : ℕ) : ℝ)+1) by positivity)
  have next (k) (J : At k) : ∃ H : At (k+1), Nonempty (J.val.Refinement H.val) := by
    obtain ⟨H,g,w⟩ := J.val.subdivide (show (0:ℝ) < 1 / (((k+1 : ℕ) : ℝ)+1) by positivity)
    exact ⟨⟨H,g⟩,w⟩
  choose f r using next
  let F : ∀ k, At k := Nat.rec ⟨G,h⟩ f
  exact ⟨⟨fun k => (F k).val, fun k => (r k (F k)).some,
    tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun k => (F k).property.symm), ha⟩⟩
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tilt
