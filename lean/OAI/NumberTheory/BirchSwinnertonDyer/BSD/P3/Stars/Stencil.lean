module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Awning
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Bounds


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

/-- Initial bounds for a plateau mesh. -/
structure Stencil where
  r : ℝ
  h : ℝ
  rp : 0 < r
  hp : 0 < h

namespace Stencil

variable (S : Stencil)

/-- The tile at this scale. -/
def bar : Bar :=
  ⟨-(S.r/2), S.r/2, S.h, by linarith [S.rp], S.hp⟩

lemma area : S.bar.area = S.r * S.h := by simp [Bar.area,bar]

lemma bar_large {ℓ bw} (h : S.r < ℓ) (a : bw < S.bar.area) : S.bar.large ℓ bw :=
  ⟨by simp only [bar]; linarith, a⟩

/-- The plateau at this scale. -/
def canopy : Awning where
  lo := -S.r
  hi := S.r
  lt := by linarith [S.rp]
  height := S.h + Real.exp S.r * S.h + 1
  pos := by have := S.hp; positivity
  rim := S.r
  rim_pos := S.rp

lemma height : S.h ≤ S.canopy.height := by
  simp only [canopy]
  linarith [mul_pos (Real.exp_pos S.r) S.hp]

lemma span : S.canopy.span = 4*S.r := by simp only [Awning.span,canopy]; ring

def next : Stencil :=
  ⟨4*S.r, Real.exp (2*S.r) * S.canopy.height,
    mul_pos (by norm_num) S.rp, mul_pos (Real.exp_pos _) S.canopy.pos⟩

lemma wind_bound : S.canopy.window.Bounded (2*S.r) S.canopy.height := by
  intro t ht
  obtain ⟨l,u⟩ := S.canopy.pos_iff.mp ht
  simp only [canopy] at l u
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩, S.canopy.bound _⟩

def up : ℕ → Stencil
  | 0 => S
  | n+1 => (up n).next

lemma up_r (n) : (S.up n).r = 4^n * S.r := by
  induction n with
  | zero => simp [up]
  | succ n ih => simp only [up,next,ih,pow_succ]; ring

lemma mono_r : Monotone (fun n => (S.up n).r) := by
  refine monotone_nat_of_le_succ ?_
  intro n
  change _ ≤ 4*(S.up n).r
  linarith [(S.up n).rp]

lemma mono_h : Monotone (fun n => (S.up n).h) := by
  refine monotone_nat_of_le_succ ?_
  intro n
  exact (S.up n).height.trans
    (le_mul_of_one_le_left (S.up n).canopy.pos.le
      (Real.one_le_exp (by have := (S.up n).rp; positivity)))

variable {ι G : Type}

def star (G : Type) (s : Finset ι) (i : ι) (hi : i ∈ s) : Aster ι G :=
  ⟨s,i,hi,fun _ _ => S.canopy.window⟩

lemma valid {b : Base ι G} {s : Finset ι} {i hi}
    (h : (↑s : Set ι) ⊆ b.axes) : b.Valid (S.star G s i hi) :=
  ⟨h, fun _ => b.palette.const _⟩

variable [Group G]

lemma bounded (s : Finset ι) (i hi) :
    (S.star G s i hi).Bounded S.next.r S.next.h := by
  have ht : 0 ≤ 2*S.r := by have := S.rp; positivity
  have h := Aster.bounded_of_wind (A:=S.star G s i hi) ht S.canopy.pos.le
    (fun _ _ _ => S.wind_bound)
  exact h.mono (by simp only [next]; linarith) le_rfl

lemma fits {s : Finset ι} {i hi} {x : Box ι G}
    (pos : x.Pos s) (tight : x.Tight s S.r) (low : x.Low s S.h) :
    x ∈ (S.star G s i hi).mask := by
  refine ⟨pos, fun j hj => ?_⟩
  change x.a j + Real.exp (x.t i - x.t j) * x.a i < S.canopy.window (x.t j - x.t i)
  rw [S.canopy.core (abs_le.mp (tight j hj.1 i hi))]
  refine lt_of_le_of_lt (add_le_add (low j hj.1 i hi hj.2)
    (mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp (tight i hi j hj.1)).2)
      (low i hi j hj.1 hj.2.symm) (pos i hi).le (Real.exp_pos _).le)) ?_
  exact lt_add_one _

variable {J : Finset ι} {n : ℕ}

/-- Mesh with at most `n` vertices, with prescribed roots. -/
def mesh (G : Type) [Group G] (h : J.card ≤ n) (root : ∀ s : FaceIx J, s.val) :
    Mesh J G where
  star s := (S.up (n-s.val.card)).star G s.val (root s) (root s).property
  face _ := rfl
  mono := by
    intro s t le
    rcases eq_or_ne s t with rfl | ne
    · exact le_rfl
    have hn : n-t.val.card+1 ≤ n-s.val.card := by
      have ss : s.val ⊂ t.val := lt_of_le_of_ne le (fun e => ne (Subtype.ext e))
      have := Finset.card_lt_card ss
      have := Finset.card_le_card t.property.1
      omega
    refine ⟨le, fun x hx => ?_⟩
    obtain ⟨a,b⟩ := (S.up (n-t.val.card)).bounded _ _ _ x hx
    exact (S.up _).fits (fun i hi => hx.1 i (le hi))
      ((a.sub le).mono (S.mono_r hn)) ((b.sub le).mono (S.mono_h hn))

variable (h : J.card ≤ n) (root : ∀ s : FaceIx J, s.val)

lemma mesh_valid {b : Base ι G} (hj : (↑J : Set ι) ⊆ b.axes) :
    (S.mesh G h root).Within b.Valid :=
  fun s => (S.up _).valid (fun _ hi => hj (s.property.1 hi))

lemma mesh_wind (s i g) :
    ((S.mesh G h root).star s).wind i g =
      (S.up (n-s.val.card)).canopy.window := rfl

lemma mesh_root (s) :
    ((S.mesh G h root).star s).root = root s := rfl

lemma mesh_fits {s} {x : Box ι G} (p : x.Pos s.val)
    (t : x.Tight s.val S.r) (u : x.Low s.val S.h) :
    x ∈ ((S.mesh G h root).star s).mask :=
  (S.up _).fits p (t.mono (S.mono_r (Nat.zero_le _))) (u.mono (S.mono_h (Nat.zero_le _)))

lemma mesh_tile {ℓ bw}
    (l : S.r < ℓ) (k : ∀ i ∈ J, bw i < S.bar.area) :
    (S.mesh G h root).HasTile ℓ bw (fun _ => S.bar) := by
  refine ⟨fun i hi => S.bar_large l (k i hi), fun s x hx => ?_⟩
  refine S.mesh_fits h root (fun i hi => (hx i hi).2.1) ?_ (fun i hi _ _ _ => (hx i hi).2.2.le)
  intro i hi j hj
  obtain ⟨il,iu⟩ := (hx i hi).1
  obtain ⟨jl,ju⟩ := (hx j hj).1
  simp only [bar] at il iu jl ju
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma mesh_dominates (s : FaceIx J) {A : Aster ι G} (le : s.val ⊆ A.face)
    (bound : A.Bounded S.r S.h) : (S.mesh G h root).star s ≤ A :=
  ⟨le, fun x hx => S.mesh_fits h root
    (fun _ hi => hx.1 _ (le hi)) ((bound x hx).1.sub le) ((bound x hx).2.sub le)⟩

/-- This controls span, time differences, and tile times on all
meshes with at most `n` vertices. -/
def width (n : ℕ) := (S.up (n+1)).r

lemma le_width (n) : S.r ≤ S.width n := S.mono_r (Nat.zero_le _)

lemma span_le_width (n m) : (S.up (n-m)).canopy.span ≤ S.width n := by
  rw [span]
  exact S.mono_r (show n-m+1 ≤ n+1 by omega)

lemma mesh_short {b : Base ι G} (hj : (↑J : Set ι) ⊆ b.axes) {ℓ}
    (l : S.width n < ℓ) : (S.mesh G h root).Within (b.Short ℓ) :=
  fun s => ⟨S.mesh_valid h root hj s,
    fun _ _ => (S.up _).canopy.short G ((S.span_le_width ..).trans_lt l)⟩

lemma bar_small {n ε} (l : S.width n < ε) :
    S.bar.times ⊆ Set.Ioo (-ε) ε := by
  intro t ht
  obtain ⟨a,b⟩ := ht
  simp only [bar] at a b
  constructor <;> linarith [S.le_width n,S.rp]

lemma mesh_tight (s) (x) (hx : x ∈ ((S.mesh G h root).star s).mask) :
    x.Tight s.val (S.width n) :=
  ((S.up (n-s.val.card)).bounded _ _ _ x hx).1.mono
    (S.mono_r (show n-s.val.card+1 ≤ n+1 by omega))

lemma window_bound (n m t) (p : 0 < (S.up (n-m)).canopy.window t) :
    |t| ≤ S.width n := by
  have a := S.span_le_width n m
  rw [span] at a
  exact ((S.up (n-m)).wind_bound _ p).1.trans
    (by linarith [(S.up (n-m)).rp])

lemma canopy_covers (n t) (h : |t| ≤ S.r) :
    S.bar.height ≤ (S.up n).canopy.window t := by
  have hr : S.r ≤ (S.up n).r := S.mono_r (Nat.zero_le _)
  have hh : S.h ≤ (S.up n).h := S.mono_h (Nat.zero_le _)
  rw [(S.up n).canopy.core (abs_le.mp (h.trans hr))]
  exact hh.trans (S.up n).height

lemma window_super (G : Type) (m) {ℓ bw} (l : S.width n < ℓ) (a : bw < S.bar.area) :
    Super ℓ bw (fun _ : G => (S.up (n-m)).canopy.window) := by
  refine ⟨Awning.short _ G ((S.span_le_width ..).trans_lt l), S.bar,
    S.bar_large ((S.le_width n).trans_lt l) a, fun _ t ht => S.canopy_covers _ _ ?_⟩
  obtain ⟨lt,ut⟩ := ht
  simp only [bar] at lt ut
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Stencils exist with arbitrarily small width and arbitrarily large tile. -/
lemma exists_small (n : ℕ) {ε : ℝ} (hp : 0 < ε) (H : ℝ) :
    ∃ S : Stencil, S.width n < ε ∧ H < S.bar.area := by
  let r := (ε/2) / 4^(n+1)
  have rp : 0 < r := by unfold r; positivity
  refine ⟨⟨r,(|H|+1)/r,rp,by positivity⟩, ?_, ?_⟩
  · rw [width,up_r]
    change 4^(n+1) * r < ε
    unfold r
    rw [mul_comm,div_mul_cancel₀ _ (by positivity)]
    exact half_lt_self hp
  · rw [area]
    change H < r * ((|H|+1)/r)
    rw [mul_comm, div_mul_cancel₀ _ rp.ne']
    linarith [le_abs_self H]

lemma exists_small_finite (n : ℕ) {ε : ℝ} (hp : 0 < ε)
    (J : Finset ι) (bw : ι → ℝ) :
    ∃ S : Stencil, S.width n < ε ∧ ∀ i ∈ J, bw i < S.bar.area := by
  obtain ⟨H,hH⟩ := (J.finite_toSet.image bw).bddAbove
  obtain ⟨S,hS,a⟩ := exists_small n hp H
  exact ⟨S,hS,fun i hi => lt_of_le_of_lt (hH ⟨i,hi,rfl⟩) a⟩

end Stencil

/-- Existence of a short firm mesh; for the more precise form with prescribed
roots and small tile times and time differences, use
`Stencil.exists_small_finite`, `Stencil.mesh`, `Stencil.mesh_tile`,
`Stencil.mesh_tight` etc. -/
theorem exists_firm {ι G : Type} [Group G] (b : Base ι G)
    (J : Finset ι) (hj : (↑J : Set ι) ⊆ b.axes) {ℓ : ℝ} (hp : 0 < ℓ) (bw : ι → ℝ) :
    ∃ M : Mesh J G, M.Within (b.Short ℓ) ∧ M.Firm ℓ bw := by
  obtain ⟨S,s,k⟩ := Stencil.exists_small_finite J.card hp J bw
  let root (s : FaceIx J) : s.val := ⟨_,s.property.2.choose_spec⟩
  exact ⟨S.mesh G le_rfl root, S.mesh_short _ _ hj s,
    _, S.mesh_tile _ _ ((S.le_width _).trans_lt s) k⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
