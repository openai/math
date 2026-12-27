module
import Mathlib.Algebra.Module.Submodule.Union
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Switch.Eliminate

/-!
# Effective index lemma for a twist

From a proper nonempty closed Z with bounded equations, construct a
nonempty finite set, stable under all twisted symmetries preserving Z,
of cardinal polynomial in the degree.

Induct on dimension. The difference set D of Z has polynomially bounded
equations by elimination. For y in D we could cut Z against Z-y. Top
dimension strictly drops except at finitely many y by simplicity
(packaged in `CutFacts`). Slice D rationally, avoiding those, until we
have a nonempty finite set of polynomially many possible y. Pick one,
recurse for the cut and take the orbit under symmetries of Z.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2

namespace Seed.Switch

open MvPolynomial

variable {X : Surface} {Z : Set X.Pt} {d : ℕ}

def sectionOf (Z : Set X.Pt) (f : Poly X.I) :=
  {x ∈ Z | f.eval (X.coords x) = 0}

lemma cut_section (hc : Cut X d Z) (hd : 0 < d)
    {f} (hf : IsHomogeneous f 1) :
    Cut X d (sectionOf Z f) := by
  apply cut_inter hc
  refine cut_mono (d := 1) ⟨{f}, by simpa, fun x _ hz => ?_⟩ hd
  change f.eval (X.coords x) = 0 ↔ _
  simpa using eval_coords_iff hf (X.coords_spec x) hz

lemma invariant_section {f} (hf : IsHomogeneous f 1)
    (hb : Based X.K.toIntermediateField f) (σ)
    (h : Set.MapsTo (X.act σ) Z Z) :
    Set.MapsTo (X.act σ) (sectionOf Z f) (sectionOf Z f) := by
  intro x hx
  refine ⟨h hx.1, (eval_coords_iff hf ((X.coords_spec x).act σ) (X.coords_spec _)).mp ?_⟩
  rw [hb.eval_map σ, hx.2, map_zero]

lemma nonempty_section (hc : Cut X d Z) (hi : Z.Infinite)
    {f} (hf : IsHomogeneous f 1) : (sectionOf Z f).Nonempty := by
  by_contra h
  exact hi (cut_finite hc _ hf fun x hx he => h ⟨x,hx,he⟩)

lemma hyperplane_avoid {B : Set X.Pt} (hB : B.Finite) :
    ∃ f : Poly X.I, f.IsHomogeneous 1 ∧ Based X.K.toIntermediateField f ∧
      ∀ x ∈ B, f.eval (X.coords x) ≠ 0 := by
  let l (x : B) : (X.I → ℚ) →ₗ[ℚ] Qbar :=
    { toFun := fun v => ∑ i, (v i : Qbar) * X.coords x i
      map_add' := by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by simp [mul_assoc, Finset.mul_sum, Rat.smul_def] }
  have hk (x : B) : (l x).ker ≠ ⊤ := by
    intro he
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (X.coords_spec x).ne_zero
    have : l x (fun j => if j = i then 1 else 0) = 0 :=
      LinearMap.mem_ker.mp (by rw [he]; trivial)
    apply hi
    simpa [l, apply_ite, ite_mul] using this
  have := hB.fintype
  obtain ⟨v,hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hk
  refine ⟨∑ i, C (v i : Qbar) * MvPolynomial.X i,
    .sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X ..),
    Based.mk ?_, fun x hx => ?_⟩
  · intro σ
    simp
  · simpa [l] using (show l ⟨x,hx⟩ v ≠ 0 from hv ⟨x,hx⟩)

lemma finite_slice (s : Finset X.I) (hd : 0 < d)
    (hc : Cut X d Z) (hne : Z.Nonempty)
    (hs : ∀ x ∈ Z, ∀ i ∉ s, X.coords x i = 0) :
    ∃ y ∈ Z, ∃ T : Set X.Pt, Cut X d T ∧ T.Finite ∧
      ∀ σ, Set.MapsTo (X.act σ) Z Z → X.act σ y ∈ T := by
  induction s using Finset.induction_on generalizing Z with
  | empty =>
    obtain ⟨x,hx⟩ := hne
    exact ((X.coords_spec x).ne_zero (funext fun i => hs x hx i (by simp))).elim
  | @insert i s hi ih =>
    rcases Z.finite_or_infinite with h|h
    · obtain ⟨x,hx⟩ := hne
      exact ⟨_,hx,_,hc,h,fun _ he => he hx⟩
    have hf := isHomogeneous_X Qbar i
    obtain ⟨y,hy,T,hT,ht,hσ⟩ := ih (cut_section hc hd hf) (nonempty_section hc h hf)
      (fun x hx j hj => by
        by_cases he : j = i
        · simpa [he] using hx.2
        · exact hs x hx.1 j (by simp [he,hj]))
    exact ⟨y,hy.1,T,hT,ht,fun σ ha => hσ σ
      (invariant_section hf (Based.mk (by simp)) σ ha)⟩

lemma slice_avoid (hd : 0 < d) (hc : Cut X d Z) (hi : Z.Infinite)
    {B : Set X.Pt} (hB : B.Finite) :
    ∃ y ∈ Z, y ∉ B ∧ ∃ T : Set X.Pt, Cut X d T ∧ T.Finite ∧
      ∀ σ, Set.MapsTo (X.act σ) Z Z → X.act σ y ∈ T := by
  obtain ⟨_,hf,hb,he⟩ := hyperplane_avoid hB
  obtain ⟨y,hy,T,hT,ht,hσ⟩ := finite_slice Finset.univ hd
    (cut_section hc hd hf) (nonempty_section hc hi hf) (by simp)
  exact ⟨y,hy.1,fun h => he y h hy.2,T,hT,ht,
    fun σ ha => hσ σ (invariant_section hf hb σ ha)⟩

lemma diff_infinite (hi : Z.Infinite) : (diffSet Z).Infinite := by
  obtain ⟨x,hx⟩ := hi.nonempty
  refine (hi.image (f := fun y => -x+y) (fun _ _ _ _ => add_left_cancel)).mono ?_
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨x,hx,by simpa⟩

structure Twist (X : Surface) where
  c : Gal X.K → X.Pt
  mul (σ τ) : c (σ*τ) = X.act σ (c τ) + c σ

namespace Twist

variable (t : Twist X)

def go (σ) (x : X.Pt) := X.act σ x + t.c σ

lemma go_mul (σ τ x) : t.go (σ*τ) x = t.go σ (t.go τ x) := by
  rw [go, go, go, t.mul, X.act_mul, map_add, add_assoc]

lemma c_one : t.c 1 = 0 := by simpa using t.mul 1 1

@[simp] lemma go_one (x) : t.go 1 x = x := by simp [go, c_one]

@[simp] lemma go_inv_go (σ x) : t.go σ⁻¹ (t.go σ x) = x := by
  rw [← go_mul, inv_mul_cancel, go_one]

@[simp] lemma go_go_inv (σ x) : t.go σ (t.go σ⁻¹ x) = x := by
  rw [← go_mul, mul_inv_cancel, go_one]

lemma go_add (σ x y) : t.go σ (x+y) = t.go σ x + X.act σ y := by
  rw [go, go, map_add, add_right_comm]

def Stable (Z : Set X.Pt) (σ : Gal X.K) : Prop :=
  ∀ x, t.go σ x ∈ Z ↔ x ∈ Z

/-- There is a point with a small orbit under those preserving Z. -/
def Tiny (Z : Set X.Pt) (N : ℕ) : Prop :=
  ∃ x, ∃ T : Set X.Pt, T.Finite ∧ T.ncard ≤ N ∧
    ∀ σ, t.Stable Z σ → t.go σ x ∈ T

variable {t} {σ τ : Gal X.K}

lemma Stable.mul (hσ : t.Stable Z σ) (hτ : t.Stable Z τ) :
    t.Stable Z (σ*τ) := by intro x; rw [go_mul, hσ, hτ]

lemma Stable.inv (hσ : t.Stable Z σ) : t.Stable Z σ⁻¹ := by
  intro x
  rw [← hσ, go_go_inv]

lemma Stable.diff (hσ : t.Stable Z σ) :
    Set.MapsTo (X.act σ) (diffSet Z) (diffSet Z) := by
  rintro y ⟨x,hx,hxy⟩
  exact ⟨_, (hσ _).mpr hx, by rw [← go_add, hσ]; exact hxy⟩

variable {y : X.Pt}

lemma Stable.fiber_stable (hσ : t.Stable Z σ) (hy : X.act σ y = y) :
    t.Stable (fiber Z y) σ := by
  intro x
  have he := t.go_add σ x y
  rw [hy] at he
  simp only [fiber, _root_.Set.mem_ofPred_eq, ← he, hσ _]

lemma Tiny.mono {N M} (h : t.Tiny Z N) (hle : N ≤ M) : t.Tiny Z M :=
  let ⟨x,T,hT,hn,hσ⟩ := h
  ⟨x,T,hT,hn.trans hle,hσ⟩

lemma tiny_step {N} (h : t.Tiny (fiber Z y) N)
    {Y} (hY : Set.Finite Y) (hy : ∀ σ, t.Stable Z σ → X.act σ y ∈ Y) :
    t.Tiny Z (Y.ncard*N) := by
  obtain ⟨x,T,hT,hn,hx⟩ := h
  have hr (z : X.Pt) : ∃ τ, (∃ σ, t.Stable Z σ ∧ X.act σ y = z) →
      t.Stable Z τ ∧ X.act τ y = z := by
    by_cases hz : ∃ σ, t.Stable Z σ ∧ X.act σ y = z
    · obtain ⟨σ,hσ⟩ := hz
      exact ⟨σ,fun _ => hσ⟩
    · exact ⟨1,fun hh => (hz hh).elim⟩
  choose r hr using hr
  let f : X.Pt × X.Pt → X.Pt := fun (z,w) => t.go (r z) w
  have hf := hY.prod hT
  refine ⟨x, _, hf.image f, ?_, fun σ hσ => ?_⟩
  · apply (Set.ncard_image_le hf).trans
    rw [Set.ncard_prod]
    exact Nat.mul_le_mul_left _ hn
  · obtain ⟨hr₁,hr₂⟩ := hr _ ⟨σ,hσ,rfl⟩
    have he : X.act ((r (X.act σ y))⁻¹ * σ) y = y := by
      rw [X.act_mul]
      exact (congrArg (X.act _) hr₂.symm).trans (X.act_inv_act ..)
    have hτ := (hr₁.inv.mul hσ).fiber_stable he
    exact ⟨(X.act σ y, t.go ((r (X.act σ y))⁻¹ * σ) x), ⟨hy σ hσ, hx _ hτ⟩, by simp [f, ← go_mul]⟩

lemma Tiny.finish {N} (h : t.Tiny Z N) :
    ∃ T : Set X.Pt, T.Finite ∧ T.Nonempty ∧ T.ncard ≤ N ∧
      ∀ σ, t.Stable Z σ → ∀ x ∈ T, t.go σ x ∈ T := by
  obtain ⟨x,Y,hY,hn,hx⟩ := h
  let T := {y | ∃ σ, t.Stable Z σ ∧ t.go σ x = y}
  have hT : T ⊆ Y := by rintro _ ⟨_,hσ,rfl⟩; exact hx _ hσ
  refine ⟨T,hY.subset hT,⟨_,1,fun _ => by rw [go_one],rfl⟩,
    (Set.ncard_le_ncard hT hY).trans hn, ?_⟩
  rintro σ hσ _ ⟨τ,hτ,rfl⟩
  exact ⟨_,hσ.mul hτ,t.go_mul σ τ x⟩

end Twist

/-- Polynomially bounded. -/
def Slow (f : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ d, f d ≤ (d+2)^c

namespace Slow

variable {f g : ℕ → ℕ}

lemma const (v : ℕ) : Slow (fun _ => v) := by
  refine ⟨v, fun d => (Nat.lt_two_pow_self (n := v)).le.trans ?_⟩
  gcongr; omega

lemma self : Slow (fun d => d) := ⟨1, fun d => by simp⟩

lemma mul (hf : Slow f) (hg : Slow g) : Slow (fun d => f d * g d) :=
  let ⟨a,ha⟩ := hf
  let ⟨b,hb⟩ := hg
  ⟨a+b, fun d => by rw [pow_add]; exact Nat.mul_le_mul (ha d) (hb d)⟩

lemma add (hf : Slow f) (hg : Slow g) : Slow (fun d => f d + g d) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b+1, fun d => ?_⟩
  calc
    _ ≤ (d+2)^a + (d+2)^b := Nat.add_le_add (ha d) (hb d)
    _ ≤ (d+2)^(a+b) * 2 := by rw [mul_two]; gcongr <;> omega
    _ ≤ _ := by rw [pow_succ]; gcongr; omega

lemma pow (hf : Slow f) (n : ℕ) : Slow (fun d => f d ^ n) :=
  let ⟨a,ha⟩ := hf
  ⟨a*n, fun d => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha d) n⟩

lemma diff (E : Equations X) (L : Laws X) : Slow (diffDeg E L) := by
  have h₁ := (const E.d).add ((const L.d).mul self)
  have h₂ := ((const (Fintype.card X.I)).mul h₁).add (const 1)
  exact ((h₂.pow _).mul ((const L.e).mul self)).add (const 1)

end Slow

lemma tiny_index (E : Equations X) (L : Laws X) (F : CutFacts X) (n : ℕ) :
    ∃ c : ℕ, ∀ (t : Twist X) {d}, 0 < d → ∀ Z, Cut X d Z → Z ≠ Set.univ → Z.Nonempty →
      F.dim Z < n → t.Tiny Z ((d+2)^c) := by
  induction n with
  | zero => exact ⟨0,fun _ _ _ _ _ _ _ hn => (Nat.not_lt_zero _ hn).elim⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨C,hC⟩ := cut_size X
    let b (d : ℕ) := C*(d+1)^X.g
    have sb {f} (h : Slow f) : Slow (fun d => b (f d)) :=
      .mul (.const C) ((h.add (.const 1)).pow _)
    obtain ⟨c,hc⟩ : Slow (fun d =>
        b d + b (diffDeg E L d)*(L.d*d+2)^a) :=
      .add (sb .self) (.mul (sb (.diff ..))
        (.pow (.add (.mul (.const _) .self) (.const _)) _))
    refine ⟨c,?_⟩
    intro t d hd Z hZ hp hnon hdim
    apply Twist.Tiny.mono _ (hc d)
    rcases Z.finite_or_infinite with hf|hi
    · obtain ⟨x,hx⟩ := hnon
      exact ⟨x,Z,hf,(hC _ _ hZ hf).trans (Nat.le_add_right ..),fun _ hσ => (hσ x).mpr hx⟩
    · obtain ⟨y,hy,hdim',Y,hY,hfin,hact⟩ :=
        slice_avoid (by unfold diffDeg; omega) (cut_diffSet E L hd hZ)
          (diff_infinite hi) (F.drop hZ hp hi)
      have hp' : fiber Z y ≠ Set.univ := by
        intro he
        apply hp
        exact Set.eq_univ_of_forall fun x => (show x ∈ fiber Z y from he.symm ▸ Set.mem_univ x).1
      have hn : F.dim (fiber Z y) < n :=
        (lt_of_not_ge hdim').trans_le (Nat.lt_succ_iff.mp hdim)
      have ht := ha t (Nat.mul_pos L.dpos hd) _ (cut_fiber L hd hZ y) hp' hy hn
      exact (Twist.tiny_step ht hfin (fun σ h => hact σ h.diff)).mono
        ((Nat.mul_le_mul_right _ (hC _ _ hY hfin)).trans (Nat.le_add_left ..))

def IndexLemma (X : Surface) (c : ℕ) : Prop :=
  ∀ (t : Twist X) {d}, 0 < d → ∀ Z, Cut X d Z → Z ≠ Set.univ → Z.Nonempty →
    ∃ T : Set X.Pt, T.Finite ∧ T.Nonempty ∧ T.ncard ≤ (d+2)^c ∧
      ∀ σ, t.Stable Z σ → ∀ x ∈ T, t.go σ x ∈ T

theorem index_lemma (E : Equations X) (L : Laws X) (F : CutFacts X) :
    ∃ c, IndexLemma X c := by
  obtain ⟨n,hn⟩ := F.bound
  obtain ⟨c,hc⟩ := tiny_index E L F (n+1)
  refine ⟨c,?_⟩
  intro t d hd Z hZ hp hnon
  exact (hc t hd _ hZ hp hnon (Nat.lt_succ_iff.mpr (hn Z))).finish

end Seed.Switch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
