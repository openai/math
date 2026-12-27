module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.PadTiny

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Band systems on several wires

Cofinality and the elementary interval algebra of `Labels.Split`.
A seam is a function assigning an integer position per wire. Splits
have unique reassociation; labels agree exactly. Grades of states won't
be assumed associative.
-/

open Filter

variable {α β : Type*}

namespace Labels
variable {a b c d e : α → Band}

lemma order (b : α → Band) : lo b ≤ hi b := fun i ↦ (b i).le

lemma le_iff : b ≤ c ↔ lo c ≤ lo b ∧ hi b ≤ hi c :=
  forall_and

lemma band_ext (hl : lo b = lo c) (hu : hi b = hi c) : b = c :=
  funext fun i ↦ Band.ext (congrFun hl i) (congrFun hu i)

lemma split_iff :
    Split b c d ↔ lo b = lo c ∧ hi c = lo d ∧ hi b = hi d :=
  ⟨fun h ↦ ⟨funext fun i ↦ (h i).lo, funext fun i ↦ (h i).seam, funext fun i ↦ (h i).hi⟩,
   fun ⟨hl,hk,hu⟩ i ↦ ⟨congrFun hl i,congrFun hk i,congrFun hu i⟩⟩

def make (l u : α → ℤ) (h : l ≤ u) (i : α) : Band :=
  ⟨l i,u i,h i⟩

@[simp] lemma lo_make (l u : α → ℤ) (h : l ≤ u) : lo (make l u h) = l := rfl
@[simp] lemma hi_make (l u : α → ℤ) (h : l ≤ u) : hi (make l u h) = u := rfl

def nil (l : α → ℤ) := make l l le_rfl

instance (l : α → ℤ) : Subsingleton (Labels (nil l)) :=
  subsingleton _ (fun _ ↦ rfl)

@[simp] lemma lo_nil (l : α → ℤ) : lo (nil l) = l := rfl
@[simp] lemma hi_nil (l : α → ℤ) : hi (nil l) = l := rfl

lemma split_nil (b : α → Band) : Split b (nil (lo b)) b :=
  split_iff.mpr ⟨rfl,rfl,rfl⟩

lemma split_nil' (b : α → Band) : Split b b (nil (hi b)) :=
  split_iff.mpr ⟨rfl,rfl,rfl⟩

lemma split_of_seam (h : hi c = lo d) : ∃ b, Split b c d :=
  ⟨make (lo c) (hi d) ((order c).trans (h.le.trans (order d))),
   split_iff.mpr ⟨rfl,h,rfl⟩⟩

lemma split_at (k : α → ℤ) (hl : lo b ≤ k) (hu : k ≤ hi b) :
    ∃ c d, Split b c d ∧ lo d = k :=
  ⟨make _ _ hl, make _ _ hu, split_iff.mpr ⟨rfl,rfl,rfl⟩, rfl⟩

namespace Split
variable (h : Split b c d)
include h

lemma bottom : lo b = lo c := (split_iff.mp h).1
lemma seam : hi c = lo d := (split_iff.mp h).2.1
lemma top : hi b = hi d := (split_iff.mp h).2.2

lemma left_unique (g : Split b e d) : c = e :=
  band_ext (h.bottom.symm.trans g.bottom) (h.seam.trans g.seam.symm)

lemma right_unique (g : Split b c e) : d = e :=
  band_ext (h.seam.symm.trans g.seam) (h.top.symm.trans g.top)

lemma assoc (g : Split c a e) :
    ∃ f, Split b a f ∧ Split f e d := by
  obtain ⟨f,g'⟩ := split_of_seam (g.top.symm.trans h.seam)
  exact ⟨f, split_iff.mpr ⟨h.bottom.trans g.bottom, g.seam.trans g'.bottom.symm,
    h.top.trans g'.top.symm⟩, g'⟩

lemma assoc' (g : Split d a e) :
    ∃ f, Split b f e ∧ Split f c a := by
  obtain ⟨f,g'⟩ := split_of_seam (h.seam.trans g.bottom)
  exact ⟨f, split_iff.mpr ⟨h.bottom.trans g'.bottom.symm, g'.top.trans g.seam,
    h.top.trans g.top⟩, g'⟩

lemma equiv_assoc {f} (g : Split c a e) (h' : Split b a f) (g' : Split f e d)
    (x : Labels a) (y : Labels e) (z : Labels d) :
    h.equiv.symm (g.equiv.symm (x,y), z) = h'.equiv.symm (x, g'.equiv.symm (y,z)) := by
  generalize hw : h.equiv.symm _ = w
  rw [Equiv.symm_apply_eq, equiv_apply, Prod.mk.injEq, Equiv.symm_apply_eq, equiv_apply,
    extract_comp g.left, extract_comp g.right, Prod.mk.injEq] at hw
  rw [Equiv.eq_symm_apply, equiv_apply, Prod.mk.injEq, Equiv.eq_symm_apply, equiv_apply,
    extract_comp g'.left, extract_comp g'.right, Prod.mk.injEq]
  exact ⟨hw.1.1.symm,hw.1.2.symm,hw.2.symm⟩

lemma comp (p : β → α) : Split (b ∘ p) (c ∘ p) (d ∘ p) := fun i ↦ h (p i)

end Split

lemma split_inner (h : a ≤ b) :
    ∃ c d e, Split b c e ∧ Split e a d := by
  obtain ⟨hl,hu⟩ := le_iff.mp h
  use make _ _ hl, make _ _ hu, make _ _ ((order a).trans hu)
  exact ⟨split_iff.mpr ⟨rfl,rfl,rfl⟩,split_iff.mpr ⟨rfl,rfl,rfl⟩⟩

lemma split_inner_unique {c' d' e'}
    (g : Split b c e) (h : Split e a d)
    (g' : Split b c' e') (h' : Split e' a d') :
    c = c' ∧ d = d' ∧ e = e' := by
  obtain rfl : e = e' := band_ext (h.bottom.trans h'.bottom.symm)
    (g.top.symm.trans g'.top)
  exact ⟨g.left_unique g',h.right_unique h',rfl⟩

variable {ι : Type*} {l : Filter ι}

lemma tendsto_bands [Finite α] {B : ι → α → Band} :
    Tendsto B l atTop ↔ ∀ n, ∀ᶠ i in l, window α n ≤ B i := by
  refine tendsto_atTop.trans ⟨fun h n ↦ h _,fun h b ↦ ?_⟩
  obtain ⟨n,hn⟩ := ((tendsto_window α).eventually (eventually_ge_atTop b)).exists
  filter_upwards [h n] with _ hb using hn.trans hb

lemma tendsto_comp {B : ι → α → Band} (h : Tendsto B l atTop)
    [Finite β] (p : β → α) : Tendsto (fun i ↦ B i ∘ p) l atTop := by
  refine tendsto_bands.mpr fun n ↦ ?_
  filter_upwards [h.eventually (eventually_ge_atTop (window α n))] with _ hi using fun j ↦ hi (p j)

lemma tendsto_sum {A : ι → α → Band} {B : ι → β → Band}
    (ha : Tendsto A l atTop) (hb : Tendsto B l atTop) :
    Tendsto (fun i ↦ Sum.elim (A i) (B i)) l atTop := by
  refine tendsto_atTop.mpr fun b ↦ ?_
  filter_upwards [ha.eventually (eventually_ge_atTop (b ∘ Sum.inl)),
    hb.eventually (eventually_ge_atTop (b ∘ Sum.inr))] with i ha hb
  rintro (j|j)
  · exact ha j
  · exact hb j

/-- Bands staggered by wire-specific offsets. -/
def stagger (r : α → ℤ) (n : ℕ) (i : α) : Band :=
  ⟨r i + -n, r i + n, by omega⟩

@[simp] lemma lo_stagger (r : α → ℤ) (n : ℕ) :
    lo (stagger r n) = fun i ↦ r i + -n := rfl
@[simp] lemma hi_stagger (r : α → ℤ) (n : ℕ) :
    hi (stagger r n) = fun i ↦ r i + n := rfl

lemma stagger_zero (n : ℕ) : stagger (0 : α → ℤ) n = window α n := by
  funext i; exact Band.ext (zero_add _) (zero_add _)

lemma tendsto_stagger [Finite α] (r : α → ℤ) : Tendsto (stagger r) atTop atTop := by
  refine tendsto_bands.mpr fun m ↦ ?_
  change ∀ᶠ n in atTop, ∀ i, Band.symm m ≤ stagger r n i
  refine eventually_all.mpr fun i ↦ ?_
  filter_upwards [eventually_ge_atTop (m + (r i).natAbs)] with n hn
  change r i + -n ≤ -(m:ℤ) ∧ (m:ℤ) ≤ r i + n
  omega

end Labels

open Labels

section
variable {f : Matrix β α ℝ}

lemma GridMap.stagger {r s} (h : GridMap f r s) (n : ℕ) :
    PassBands f (stagger r n) (stagger s n) := ⟨h.shift _, h.shift _⟩

lemma GridMap.zeros (k : ℤ) :
    GridMap f (fun _ ↦ k) (fun _ ↦ k) ↔ ∀ i j, f i j ∈ dyGrid 0 := by
  simp [GridMap]

lemma dyGrid_zero {x : ℝ} : x ∈ dyGrid 0 ↔ ∃ n : ℤ, n = x := by
  simp [mem_dyGrid,eq_comm]

lemma GridMap.zero_zero :
    GridMap f 0 0 ↔ ∀ i j, ∃ n : ℤ, n = f i j := by
  simp [GridMap,dyGrid_zero]

lemma GridMap.common (h : GridMap f 0 0) (k : ℤ) :
    GridMap f (fun _ ↦ k) (fun _ ↦ k) := by
  simpa using h.shift k

lemma GridMap.int_matrix (h : GridMap f 0 0) :
    ∃ g : Matrix β α ℤ, g.map (Int.castRingHom ℝ) = f := by
  choose n hn using zero_zero.mp h
  exact ⟨Matrix.of n, Matrix.ext fun i j ↦ hn i j⟩

end

section
variable [Fintype α] [DecidableEq α]
variable {g : Matrix α α ℝ}

lemma GridIso.stagger {r s} (h : GridIso g r s) (n : ℕ) :
    FitsBands g (stagger r n) (stagger s n) := ⟨h.shift _, h.shift _⟩

lemma GridIso.common (h : GridIso g 0 0) (k : ℤ) :
    GridIso g (fun _ ↦ k) (fun _ ↦ k) := by
  simpa using h.shift k

lemma GridIso.fits (h : GridIso g 0 0) (b : Band) :
    FitsBands g (fun _ ↦ b) (fun _ ↦ b) := ⟨h.common _, h.common _⟩

lemma GridIso.abs_det_eq_one {r} (h : GridIso g r r) : |g.det| = 1 := by
  simp [h.abs_det]

lemma GridMap.unimodular_matrix (h : GridMap g 0 0) (hd : |g.det| = 1) :
    ∃ M : Matrix α α ℤ, IsUnit M.det ∧ M.map (Int.castRingHom ℝ) = g := by
  obtain ⟨M,rfl⟩ := h.int_matrix
  change |((Int.castRingHom ℝ).mapMatrix M).det| = 1 at hd
  rw [← RingHom.map_det, Int.coe_castRingHom] at hd
  change |(M.det : ℝ)| = 1 at hd
  exact ⟨M, Int.isUnit_iff_abs_eq.mpr (by exact_mod_cast hd), rfl⟩

lemma GridIso.zero_zero : GridIso g 0 0 ↔ GridMap g 0 0 ∧ |g.det| = 1 :=
  ⟨fun h ↦ ⟨h.fwd,h.abs_det_eq_one⟩,by
    rintro ⟨h,hd⟩
    obtain ⟨M,hM,rfl⟩ := h.unimodular_matrix hd
    exact GridIso.unimodular M hM 0⟩

end

open Matrix

section
variable [DecidableEq α]

lemma GridMap.perm (e : α ≃ α) (s : α → ℤ) :
    GridMap ((1 : Matrix α α ℝ).submatrix id e) (s ∘ e) s := by
  intro i j
  simp only [submatrix_apply,id_eq,one_apply]
  split_ifs with h
  · subst i
    rw [Function.comp_apply, sub_self]
    exact dyGrid_zero.mpr ⟨1,by norm_num⟩
  · exact AddSubgroup.zero_mem _

variable [Fintype α]

lemma GridIso.perm (e : α ≃ α) (s : α → ℤ) :
    GridIso ((1 : Matrix α α ℝ).submatrix id e) (s ∘ e) s := by
  apply GridIso.ofLeftInv (GridMap.perm _ _)
    (g' := (1 : Matrix α α ℝ).submatrix id e.symm)
  · convert GridMap.perm e.symm (s ∘ e) using 1
    ext; simp
  · ext i j
    simp [Matrix.mul_apply,one_apply]

lemma FitsBands.perm (e : α ≃ α) (b : α → Band) :
    FitsBands ((1 : Matrix α α ℝ).submatrix id e) (b ∘ e) b :=
  ⟨GridIso.perm e (lo b),GridIso.perm e (hi b)⟩

lemma Labels.run_perm (e : α ≃ α) (b : α → Band) (x : Labels (b ∘ e)) :
    run (b ∘ e) b ((1 : Matrix α α ℝ).submatrix id e) x = relabel e b x := by
  rw [run,submatrix_mulVec_equiv,one_mulVec,Function.comp_id,← relabel_encode, encode_decode]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
