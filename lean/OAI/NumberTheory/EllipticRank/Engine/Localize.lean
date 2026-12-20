module
public import OAI.NumberTheory.EllipticRank.Engine.Claim

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

variable {s : AlphabetH} {a b : Target s}

/-- Uses variables in the given region only. -/
@[internal] def Expr.On (x : Expr a) (U : Region s) :=
  ∀ (k : Tag s) (t : ℝˢ) (i : Store s), i ∉ U → x.row k t i = 0

/-- Uses variables in the given region only. -/
@[internal] def Guard.On (g : Guard s) (U : Region s) :=
  ∀ c : Claim s, c ∈ g → c.expr.On U

variable {U V : Region s} {x y : Expr a} {g h : Guard s}

namespace Expr

theorem On.mono (hx : x.On U) (l : U ⊆ V) : x.On V :=
  fun k t i hi => hx k t i (fun h => hi (l h))

theorem On.map (hx : x.On U) (w : WireMap a b) : (w.map x).On U := by
  intro k t i hi; simp [hx _ _ _ hi]

theorem On.add (hx : x.On U) (hy : y.On U) : (x+y).On U := by
  intro k t i hi; simp [hx _ _ _ hi,hy _ _ _ hi]

theorem On.neg (hx : x.On U) : (-x).On U := by
  intro k t i hi; simp [hx _ _ _ hi]

theorem On.sub (hx : x.On U) (hy : y.On U) : (x-y).On U := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

@[simp] theorem on_zero : (0 : Expr a).On U := by intro k t i _; simp

theorem On.cut_eq (hx : x.On U) : cut U ⋆ₑ x = x := by
  ext k t i
  rw [row_cut]
  split
  · rfl
  · exact (hx _ _ _ ‹_›).symm

theorem on_cut : (cut U ⋆ₑ x).On U := by
  intro k t i hi; simp [row_cut,hi]

theorem On.cut_zero (hx : x.On Uᶜ) : cut U ⋆ₑ x = 0 := by
  ext k t i; rw [row_cut,row_zero]
  split
  · apply hx; simpa
  · rfl

theorem On.peek_zero {f : Socket s} (hx : x.On f.rangeᶜ) : peek f ⋆ₑ x = 0 := by
  ext k t i; rw [row_peek,row_zero]
  exact hx _ _ _ (by simp)

theorem on_post (x : Expr a) (f : Socket s) (d : ℝˢ) :
    (post f d ⋆ₑ x).On f.range :=
  fun _ _ _ hi => row_post_off _ _ _ _ _ _ hi

theorem On.posted (hx : x.On U) (f : Socket s) (d : ℝˢ)
    (l : ∀ i ∈ U, f i ∈ V) : (post f d ⋆ₑ x).On V := by
  intro k t i hi
  by_cases h : i ∈ f.range
  · obtain ⟨j,rfl⟩ := f.mem_range.mp h
    rw [row_post]
    exact hx _ _ _ (fun h => hi (l _ h))
  · exact row_post_off _ _ _ _ _ _ h

theorem On.post_congr (hx : x.On U) (f i : Socket s) (d : ℝˢ)
    (h : ∀ j ∈ U, f j = i j) :
    post f d ⋆ₑ x = post i d ⋆ₑ x := by
  ext k t j
  by_cases b : ∃ u ∈ U, f u = j
  · obtain ⟨u,hu,rfl⟩ := b
    rw [row_post,h u hu,row_post]
  have e (w : Socket s) (l : ∀ u ∈ U, f u = w u) :
      (post w d ⋆ₑ x).row k t j = 0 := by
    by_cases m : j ∈ w.range
    · obtain ⟨u,rfl⟩ := w.mem_range.mp m
      rw [row_post]
      exact hx _ _ _ fun hu => b ⟨u,hu,l _ hu⟩
    · exact row_post_off _ _ _ _ _ _ m
  rw [e f (fun _ _ => rfl),e i h]

end Expr
namespace Guard

@[simp] theorem on_bot : (⊥ : Guard s).On U := by simp [On]

@[simp] theorem on_only (c : Claim s) : ({c} : Guard s).On U ↔ c.expr.On U := by simp [On]

@[simp] theorem expr_see_on (r : Sensor a) (d x) :
    (see r d x).expr.On U ↔ x.On U :=
  Claim.has_see (P := fun _ _ _ y => y.On U)

@[simp] theorem on_sup : (g ⊔ h).On U ↔ g.On U ∧ h.On U := by simp [On,or_imp,forall_and]

theorem On.mono (hg : g.On U) (l : U ⊆ V) : g.On V := fun c m => (hg c m).mono l

theorem On.down (hg : g.On U) (l : h ≤ g) : h.On U := fun c m => hg c (l m)

theorem On.transform (hg : g.On U) (u : Op s)
    (r : ∀ a (x : Expr a), x.On U → (u ⋆ₑ x).On V) :
    (u ▷ g).On V := by
  intro _ m'
  obtain ⟨c,m,rfl⟩ := u.mem_load.mp m'
  obtain ⟨_,_,_,x,rfl⟩ := Claim.form c
  rw [Op.run_see, expr_see_on]
  exact r _ x (by simpa using hg _ m)

theorem On.congr (hg : g.On U) {u v : Op s}
    (h : ∀ a (x : Expr a), x.On U → u ⋆ₑ x = v ⋆ₑ x) : u ▷ g = v ▷ g := by
  apply Op.load_congr
  intro c m
  obtain ⟨_,_,_,x,rfl⟩ := Claim.form c
  rw [Op.run_see,Op.run_see,h _ x (by simpa using hg _ m)]

theorem On.cut_eq (hg : g.On U) : cut U ▷ g = g :=
  (hg.congr (v := 1) (fun _ _ hx => by rw [hx.cut_eq,Op.one_act])).trans (Op.one_load g)

theorem On.shift (hg : g.On U) (d) : (g.shift d).On U := by
  intro _ m'
  obtain ⟨c,m,rfl⟩ := (g.mem_shift d).mp m'
  obtain ⟨_,_,_,x,rfl⟩ := Claim.form c
  rw [shift_see, expr_see_on]; simpa using hg _ m

theorem on_post (g : Guard s) (f : Socket s) (d : ℝˢ) :
    (post f d ▷ g).On f.range := by
  intro _ m'
  obtain ⟨c,m,rfl⟩ := (post f d).mem_load.mp m'
  obtain ⟨_,_,_,x,rfl⟩ := Claim.form c
  rw [Op.run_see, expr_see_on]; exact x.on_post f d

theorem On.posted (hg : g.On U) (f : Socket s) (d : ℝˢ) (l : ∀ i ∈ U, f i ∈ V) :
    (post f d ▷ g).On V :=
  hg.transform _ fun _ _ hx => hx.posted _ _ l

theorem On.post_congr (hg : g.On U) (f i : Socket s) (d : ℝˢ)
    (h : ∀ j ∈ U, f j = i j) :
    post f d ▷ g = post i d ▷ g :=
  hg.congr fun _ _ hx => hx.post_congr _ _ _ h

end Guard
