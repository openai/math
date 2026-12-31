module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Cable.Circuit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Approx
public import OAI.NumberTheory.Langlands.Fr.Span
public import OAI.NumberTheory.Langlands.Fr.FramedAPI

/-!
Application to framed digits. A panel is a fixed uniform common display
of a family by columns polynomial modulo bounded depth.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open Digit Matrix Fr LatticeModifications.Period

variable {p : ℕ} [Fact p.Prime] {Z : Type*} {T : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "A" => AinfC p
local notation "R" => FrameC p

namespace Panel

section

variable {R' : Type*} [CommRing R']

private lemma range_vec (m : Matrix ι ι R') :
    LinearMap.range (Matrix.mulVecLin m) = Submodule.span R' (Set.range m.col) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    have e : Matrix.mulVecLin m x = ∑ j, x j • m.col j := by
      ext i
      simp [mulVec, dotProduct,mul_comm]
    rw [e]
    exact Submodule.sum_mem _ (fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩))
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨Pi.single j 1,by simp⟩

private lemma pre_push {M N : Type*} [AddCommGroup M] [Module R' M]
    [AddCommGroup N] [Module R' N]
    (f : M →ₗ[R'] N) (U : Submodule R' M) (V : Submodule R' N) :
    (U.map f ⊔ V).comap f = U ⊔ V.comap f := by
  apply le_antisymm _ (sup_le ?_ (Submodule.comap_mono le_sup_right))
  · intro x hx
    obtain ⟨_,⟨y,hy,rfl⟩,z,hz,e⟩ := Submodule.mem_sup.mp hx
    apply Submodule.mem_sup.mpr
    refine ⟨y,hy,x-y,?_,add_sub_cancel ..⟩
    rwa [Submodule.mem_comap,map_sub,← e,add_sub_cancel_left]
  · exact Submodule.map_le_iff_le_comap.mp le_sup_left

end

lemma raw_write [Fr.API p] (g b : GL ι ℚ_[p]) (x : Fr p ι) {d} (hd : 0 ≤ d)
    (n : Matrix ι ι A)
    (h : ∀ i j, ((rat g)⁻¹ * x).val i j - algebraMap A R (n i j) ∈ ideal p d) :
    raw g b x d = Submodule.span A (Set.range (fun j => dp g b (n.col j))) ⊔
      shift d (std p _) := by
  rw [← shape_deep g b hd,raw,span_lift n h,shape,pre_push,Submodule.map_sup,
    range_vec, Submodule.map_span, ← Set.range_comp]
  rfl

end Panel

/-- Polynomial display using a single root function (per digit thickness). -/
structure Panel (r : ℕ → Z → A) (g b : GL ι ℚ_[p]) (M : Z → ℝ → Fr p ι) (T : ℝ) : Prop where
  bounds : ∀ z, Bounds g b (M z) T
  same : ∀ z z', height (M z) = height (M z')
  columns : ∀ m : ℕ, ∃ (n : ℕ) (s : Finset ℕ) (c : ℕ → ℝ → Matrix ι ι A),
    (∀ k, StepOn (c k) (slit p)) ∧
    ∀ z u, u ∈ slit p → ∀ i j,
      Match (T * Real.exp (-u)) m (((rat g)⁻¹ * M z u).val i j)
        (∑ k ∈ s, r n z ^ k * c k u i j)

namespace Panel

open LatticeModifications

variable {r : ℕ → Z → AinfC p} {g b : GL ι ℚ_[p]} {M : Z → ℝ → Fr p ι} {t : ℝ}

lemma shared [Fr.API p] (P : Panel r g b M T) (ht : t ∈ Set.Icc 0 T) :
    Cable.Shared (fun z => path g b (M z) t) := by
  intro z z'
  rw [(path_ray (P.bounds z)).cost ht,(path_ray (P.bounds z')).cost ht]
  unfold rate
  rw [P.same z z']

private lemma dpc (s : Finset ℕ) (d : ℕ → A) (c : ℕ → Matrix ι ι A)
    (e : Matrix ι ι A) {m : ℕ}
    (hm : ∀ x : DA p (Period.Rel g b), p ^ m • x = 0) (j : ι) :
    dp g b (((∑ k ∈ s, d k • c k) + (p : A)^m • e).col j) =
    inc p _ (∑ k ∈ s, d k • present g b ((c k).col j)) := by
  have he : ((∑ k ∈ s, d k • c k) + (p : A)^m • e).col j =
      (∑ k ∈ s, d k • (c k).col j) + (p : A)^m • e.col j := by
    funext x; simp [Matrix.sum_apply]
  rw [he,dp,LinearMap.comp_apply,map_add,map_smul,← Nat.cast_pow,Nat.cast_smul_eq_nsmul,
    hm,add_zero,map_sum]
  simp_rw [map_smul]

lemma raw_poly [Fr.API p] {x : Fr p ι} {d} (hd : 0 ≤ d)
    (s : Finset ℕ) (w : A) (c : ℕ → Matrix ι ι A) {m : ℕ}
    (hm : ∀ y : DA p (Period.Rel g b), p ^ m • y = 0)
    (h : ∀ i j, Match d m (((rat g)⁻¹ * x).val i j) (∑ k ∈ s, w ^ k * c k i j)) :
    raw g b x d =
      Submodule.span A (Set.range (fun j =>
        inc p _ (∑ k ∈ s, w ^ k • present g b ((c k).col j)))) ⊔ shift d (std p _) := by
  choose e he using h
  rw [raw_write g b _ hd ((∑ k ∈ s, w ^ k • c k) + (p : A)^m • Matrix.of e)]
  · simp_rw [dpc s (fun k => w ^ k) c _ hm]
  · intro i j
    simpa only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply] using he i j

/-- Transmission of framed digits. -/
lemma send [Fr.API p] [ShellAPI] [PPower p (Period.Rel g b)]
    {C : Cable p Z t} (ht : t ≤ T)
    (P : Panel r g b M T)
    (hr : ∀ n m : ℕ, 0 < m →
      C.Linked (fun z _ => Cable.scale p (Cable.Cell p m) (r n z))) :
    C.Good (fun z => path g b (M z) t) := by
  obtain ⟨m,kill⟩ :=
    PPower.exists_kill (p := p) (D := DA p (Period.Rel g b))
  obtain ⟨n,s,c,step,hcol⟩ := P.columns m
  let col (j : ι) k u := present g b ((c k u).col j)
  have hc (j : ι) (k : ℕ) : StepOn (col j k) (slit p) :=
    (step k).map (fun x => present g b (x.col j))
  apply Cable.polynomial (hr n) s hc (P.shared ⟨C.time,ht⟩)
  intro z u hu
  exact raw_poly (mul_nonneg C.time (Real.exp_pos _).le) s (r n z)
    (fun k => c k u) kill (fun i j =>
      (hcol z u hu i j).weaken (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le))

lemma lower (P : Panel r g b M T) (h : t ≤ T) : Panel r g b M t where
  bounds z := (P.bounds z).mono h
  same := P.same
  columns m := by
    obtain ⟨n,s,c,hc,e⟩ := P.columns m
    exact ⟨n,s,c,hc,fun z u hu i j =>
      (e z u hu i j).weaken (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)⟩

private lemma lift_g {g'} (h : lat g ≤ lat g') :
    ∃ a : Matrix ι ι A, ∀ i j, algebraMap A R (a i j) =
      ((rat g')⁻¹ * rat g).val i j := by
  let z (i j) : ℤ_[p] := ⟨_,entries_of_lat_le h i j⟩
  refine ⟨Matrix.of (fun i j => algebraMap _ A (z i j)), ?_⟩
  intro i j
  rw [Matrix.of_apply, algebraMap_padic, ← map_inv, ← map_mul]
  rfl

omit [DecidableEq ι] in
private lemma sum_mat (s : Finset ℕ) (r : A) (a : Matrix ι ι A)
    (c : ℕ → Matrix ι ι A) (i j) :
    ∑ k ∈ s, r^k * (a * c k) i j =
      ∑ l, a i l * ∑ k ∈ s, r^k * c k l j := by
  simp_rw [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma widen (P : Panel r g b M T) {g' b'} (hg : lat g ≤ lat g') (hb : lat b' ≤ lat b) :
    Panel r g' b' M T where
  bounds z := (P.bounds z).widen hg hb
  same := P.same
  columns m := by
    obtain ⟨n,s,c,hc,e⟩ := P.columns m
    obtain ⟨a,ha⟩ := lift_g hg
    refine ⟨n,s,fun k u => a * c k u, fun k => (hc k).map (a * ·),?_⟩
    intro z u hu i j
    have he : (rat g')⁻¹ * M z u = ((rat g')⁻¹ * rat g) * ((rat g)⁻¹ * M z u) := by
      rw [mul_assoc,mul_inv_cancel_left]
    rw [he, Units.val_mul, Matrix.mul_apply, sum_mat s (r n z) a (fun k => c k u)]
    apply Match.total
    intro l
    rw [← ha]
    exact (e z u hu l j).times _

/-- Replacing the family by a subfamily or repeating parameters. -/
lemma pull (P : Panel r g b M T) {Z' : Type*} (f : Z' → Z) :
    Panel (fun n => r n ∘ f) g b (M ∘ f) T where
  bounds z := P.bounds _
  same _ _ := P.same _ _
  columns m := by
    obtain ⟨n,s,c,hc,e⟩ := P.columns m
    exact ⟨n,s,c,hc,fun z => e (f z)⟩

end Panel
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
