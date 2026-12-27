module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.WideIdeal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pivot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Topology
import Mathlib.RingTheory.Nilpotent.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Laws

/-!
# Dyadic torsion: laws on the full domain

See also Core (which has unconditional transport laws).
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Dyad
open Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]

open Paired

section Determinant

variable {X Y Z : Ban 𝕜 P}

theorem L_comp_trim {f g : X ⟶ X} [IsIso f] [IsIso g]
    (hf : Trim (f - 𝟙 _)) (hg : Trim (g - 𝟙 _)) :
    L (f ≫ g) = L f + L g := by
  exact Internal.L_comp hf hg

theorem L_nilpotent_trim {f : X ⟶ X} (hf : Trim (f - 𝟙 _))
    (h : IsNilpotent (show End X from f - 𝟙 _)) : L f = 0 := by
  exact Internal.L_nilpotent hf h

theorem L_map_trim (s : BinSum X Y)
    {f : X ⟶ X} {g : Y ⟶ Y} [IsIso f] [IsIso g]
    (hf : Trim (f - 𝟙 _)) (hg : Trim (g - 𝟙 _)) :
    L (s.map s f g) = L f + L g := by
  exact Internal.L_map s hf hg

theorem L_inv_trim {f : X ⟶ X} [IsIso f] (hf : Trim (f - 𝟙 _)) :
    L (inv f) = -L f := by
  rw [eq_neg_iff_add_eq_zero, ← L_comp_trim hf.inv_sub_id hf]
  simp

theorem L_sq_trim {f : X ⟶ X} (hf : Trim (f - 𝟙 _))
    (h : (f - 𝟙 _) ≫ (f - 𝟙 _) = 0) : L f = 0 :=
  L_nilpotent_trim hf ⟨2, by rw [pow_two]; exact h⟩

theorem L_mat_upper_trim (s : BinSum X Y)
    (a : X ⟶ X) (b : Y ⟶ X) (d : Y ⟶ Y) [IsIso a] [IsIso d]
    (h : Trim (s.mat s a b 0 d - 𝟙 _)) :
    L (s.mat s a b 0 d) = L a + L d := by
  obtain ⟨ha,hb,_,hd⟩ := (trim_mat_sub_id_iff s).mp h
  let u := s.mat s (𝟙 _) (b ≫ inv a) 0 (𝟙 _)
  have e : u ≫ s.map s a d = s.mat s a b 0 d := by simp [u, BinSum.mat_map]
  have hu : Trim (u - 𝟙 _) :=
    (trim_mat_sub_id_iff s).mpr ⟨Trim.refl _, hb.comp_right _, Trim.zero, Trim.refl _⟩
  have hm : Trim (s.map s a d - 𝟙 _) :=
    (trim_mat_sub_id_iff s).mpr ⟨ha, Trim.zero, Trim.zero, hd⟩
  have : IsIso u := s.isIso_mat_upper ..
  rw [← e, L_comp_trim hu hm, L_map_trim s ha hd, L_sq_trim hu, zero_add]
  unfold u
  rw [← s.mat_id, ← BinSum.mat_sub, BinSum.mat_mat]
  simp

theorem L_triangular_trim (s : SumFrame X Y Z)
    (a : X ⟶ X) (d : Y ⟶ Y) [IsIso a] [IsIso d]
    {u : Z ⟶ Z} (h : Trim (u - 𝟙 _))
    (ha : s.inl ≫ u = a ≫ s.inl) (hd : u ≫ s.snd = s.snd ≫ d) :
    L u = L a + L d := by
  have e := s.triangular s a d ha hd
  rw [e, L_mat_upper_trim]
  rw [← e]; exact h

theorem L_mat_lower_trim (s : BinSum X Y)
    (a : X ⟶ X) (c : X ⟶ Y) (d : Y ⟶ Y) [IsIso a] [IsIso d]
    (h : Trim (s.mat s a 0 c d - 𝟙 _)) :
    L (s.mat s a 0 c d) = L a + L d := by
  rw [L_triangular_trim s.fixed.swap d a h, add_comm]
  · change s.inr ≫ _ = _ ≫ s.inr
    simp
  · change _ ≫ s.fst = s.fst ≫ _
    simp

end Determinant

section
variable {X Y Z : Pair (Ban 𝕜 P) (ZMod 2)} {R : ZMod 2 → Ban 𝕜 P}

theorem τ_triangular_trim
    (s : ∀ i, SumFrame (X.R i) (Z.R i) (Y.R i))
    (hs : Paired.Inter X.blocks Y.blocks (fun i => (s i).inl))
    (ht : Paired.Inter Y.blocks Z.blocks (fun i => (s i).snd))
    (hf : TrimPair Y) (hx : Acyclic X) (hz : Acyclic Z) :
    τ Y = τ X + τ Z := by
  exact Internal.τ_triangular s hs ht hf hx hz

theorem τ_change_trim {x y : Blocks R} {hx : IsDiff x} {hy : IsDiff y}
    (s : Sums R)
    (u : ∀ i, (s i).pt ⟶ (s i).pt)
    (hu : ∀ i, IsIso (u i))
    (hu' : ∀ i, Trim (u i - 𝟙 _))
    (e : ∀ i, u i ≫ y.d s i = x.d s i ≫ u (i+1))
    (hf : TrimPair (Pair.mk R x hx))
    (h : Acyclic (Pair.mk R x hx)) :
    τ (Pair.mk R y hy) - τ (Pair.mk R x hx) = L (u 0) - L (u 1) := by
  exact Internal.τ_change (hx := hx) (hy := hy) s u hu hu' e hf h

@[simp] theorem trimPair_flip_iff : TrimPair X.flip ↔ TrimPair X := by
  rw [trimPair_iff, trimPair_iff]
  constructor
  · intro h i
    rcases either2 i with rfl | rfl
    · exact h 1
    · exact h 0
  · exact fun h i => h (i+1)

@[simp] theorem trimPair_flipNeg_iff : TrimPair X.flipNeg ↔ TrimPair X := by
  rw [trimPair_iso X.flipNegIso, trimPair_flip_iff]

theorem τ_basis_trim (X : Pair (Ban 𝕜 P) (ZMod 2))
    (s : Sums X.R) (f : ∀ i, X.R i ⟶ (s i).pt)
    (hi : ∀ i, IsIso (X.basis s f i))
    (hf : ∀ i, Trim (X.basis s f i - 𝟙 _)) :
    τ X = L (X.basis s f 0) - L (X.basis s f 1) := by
  rw [← sub_zero (τ X), ← τ_reference X.R]
  exact τ_change_trim (hy := X.isDiff) s _ hi hf (X.basis_comm s f)
    (trimPair_reference _) (acyclic_reference _)

theorem TrimPair.pivot (h : TrimPair X) (s : Sums X.R) (i : ZMod 2) :
    Trim (X.pivot s i - 𝟙 _) := by
  rw [Pair.pivot_eq, trim_mat_sub_id_iff]
  exact ⟨h.p _, Trim.zero, (h.c _).comp_right _, Trim.refl _⟩

theorem L_pivot_trim (h : TrimPair X) (s : Sums X.R)
    (i : ZMod 2) [IsIso (X.blocks.p (i-1))] :
    L (X.pivot s i) = L (X.blocks.p (i-1)) := by
  rw [Pair.pivot_eq, L_mat_lower_trim, L_id, add_zero]
  rw [← Pair.pivot_eq]
  exact h.pivot ..

theorem τ_pivot_trim (X : Pair (Ban 𝕜 P) (ZMod 2)) (h : TrimPair X)
    (hp : ∀ i, IsIso (X.blocks.p i)) :
    τ X = L (X.blocks.p 1) - L (X.blocks.p 0) := by
  let s : Sums X.R := Ban.sums _
  calc
    _ = L (X.pivot s 0) - L (X.pivot s 1) := τ_basis_trim X s _
        (fun _ => inferInstanceAs (IsIso (X.pivot s _))) (h.pivot s)
    _ = _ := by rw [L_pivot_trim h, L_pivot_trim h]; rfl

end

/-! ## Sequential continuity -/

theorem τ_sub_tendsto_tamed
    {R : ℕ → ZMod 2 → Ban 𝕜 P}
    (x y : ∀ n, Blocks (R n))
    (hx : ∀ n, IsDiff (x n)) (hy : ∀ n, IsDiff (y n))
    (rx : TamedPair (fun n => Pair.mk _ _ (hx n)))
    (ry : TamedPair (fun n => Pair.mk _ _ (hy n)))
    (fx : TightFill (fun n => Pair.mk _ _ (hx n)))
    (fy : TightFill (fun n => Pair.mk _ _ (hy n)))
    (h : ∀ t i a, Tendsto (fun n => ocost ((x n).get t i - (y n).get t i) a) atTop (𝓝 0)) :
    Tendsto (fun n => τ (Pair.mk _ _ (hx n)) - τ (Pair.mk _ _ (hy n))) atTop (𝓝 0) := by
  exact Internal.τ_sub_tendsto x y hx hy rx ry fx fy h

theorem L_sub_tendsto_tamed
    {X : ℕ → Ban 𝕜 P}
    (f g : ∀ n, X n ⟶ X n) [∀ n, IsIso (f n)] [∀ n, IsIso (g n)]
    (rf : Tamed (fun n => f n - 𝟙 _)) (rg : Tamed (fun n => g n - 𝟙 _))
    (tf : Tight (fun n => inv (f n))) (tg : Tight (fun n => inv (g n)))
    (h : ∀ a, Tendsto (fun n => ocost (f n - g n) a) atTop (𝓝 0)) :
    Tendsto (fun n => L (f n) - L (g n)) atTop (𝓝 0) := by
  exact Internal.L_sub_tendsto f g rf rg tf tg h

theorem τ_tendsto_tamed (X : Pair (Ban 𝕜 P) (ZMod 2))
    (x : ℕ → Blocks X.R) (hx : ∀ n, IsDiff (x n))
    (rx : TamedPair (fun n => Pair.mk _ _ (hx n)))
    (fx : TightFill (fun n => Pair.mk _ _ (hx n)))
    (rX : TrimPair X) (hX : Acyclic X)
    (h : ∀ t i, Tendsto (fun n => (x n).get t i) atTop (𝓝 (X.blocks.get t i))) :
    Tendsto (fun n => τ (Pair.mk _ _ (hx n))) atTop (𝓝 (τ X)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  exact τ_sub_tendsto_tamed x (fun _ => X.blocks) hx (fun _ => X.isDiff)
    rx rX.tamedPair fx hX.tightFill (fun t i => tendsto_iff_ocost.mp (h t i))

theorem L_tendsto_tamed {X : Ban 𝕜 P}
    (f : ℕ → (X ⟶ X)) (g : X ⟶ X) [∀ n, IsIso (f n)] [IsIso g]
    (rf : Tamed (fun n => f n - 𝟙 _)) (tf : Tight (fun n => inv (f n)))
    (rg : Trim (g - 𝟙 _))
    (h : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n => L (f n)) atTop (𝓝 (L g)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  exact L_sub_tendsto_tamed f (fun _ => g) rf rg.tamed tf (Tight.const _) (tendsto_iff_ocost.mp h)


/-! ## Prefix unipotence -/



private theorem nil_swap {R : Type*} [MonoidWithZero R] (x y : R) (h : IsNilpotent (y*x)) :
    IsNilpotent (x*y) := by
  have w (n : ℕ) : (x*y)^n * x = x * (y*x)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, mul_assoc, mul_assoc, ← mul_assoc _ x, ih, mul_assoc]
  obtain ⟨n,hn⟩ := h
  exact ⟨n+1, by rw [pow_succ, ← mul_assoc, w, hn, mul_zero, zero_mul]⟩

theorem Tight.comp_tendsto_zero {X Y Z : Ban 𝕜 P}
    {f : ℕ → (X ⟶ Y)} (hf : Tight f) {g : ℕ → (Y ⟶ Z)}
    (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun n => f n ≫ g n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_ocost] at *
  intro t
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have h : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨s,hs⟩ := hf.exists h
  filter_upwards [(hg (t-s)).eventually (ge_mem_nhds h)] with n hn
  simpa only [add_sub_cancel, add_sub_cancel_right, ENNReal.add_halves] using
    (ocost_comp _ _ _ _).trans (add_le_add (hs n) hn)


theorem L_zero_of_approxNilpot_trim
    {X : Ban 𝕜 P} (A : X ⟶ X) (hiso : IsIso (𝟙 X + A)) (hA : Trim A)
    (p : ℕ → (X ⟶ X)) (hp : Tight p)
    (htri : ∀ n, p n ≫ A ≫ p n = A ≫ p n)
    (hnil : ∀ n, IsNilpotent (show End X from A ≫ p n))
    (h : Tendsto (fun n => A ≫ p n) atTop (𝓝 A)) :
    L (𝟙 X + A) = 0 := by
  let q := fun n => 𝟙 X - p n
  let t := fun n => 𝟙 X + q n ≫ A
  let s := fun n => 𝟙 X + p n ≫ A
  have tail (n) : q n ≫ A ≫ p n = 0 := by simp [q,Preadditive.sub_comp,htri]
  have factor (n) : t n ≫ s n = 𝟙 X + A := by
    dsimp only [t,s]
    rw [Preadditive.add_comp, Category.id_comp, Preadditive.comp_add,
      Category.comp_id, ← Category.assoc, Category.assoc (q n), tail, zero_comp]
    simp [q, Preadditive.sub_comp]
  have nil (n) : IsNilpotent (show End X from p n ≫ A) := nil_swap _ _ (hnil n)
  have si (n) : IsIso (s n) := (isUnit_iff_isIso _).mp (nil n).isUnit_one_add
  have ti (n) : IsIso (t n) := by
    have : IsIso (t n ≫ s n) := by rwa [factor]
    exact IsIso.of_isIso_comp_right _ (s n)


  have hq : Tight q := (Tight.const _).sub hp
  have small : Tendsto t atTop (𝓝 (𝟙 X)) := by
    have z : Tendsto (fun n => A - A ≫ p n) atTop (𝓝 0) := by simpa using h.const_sub A
    simpa [t, Preadditive.comp_sub, tail] using
      (hq.comp_tendsto_zero z).const_add (𝟙 X)
  have rt : Tamed (fun n => t n - 𝟙 _) := by
    simpa [t] using hA.tamed.comp_left hq
  have tt : Tight (fun n => inv (t n)) := by
    have e (n) : inv (t n) = s n ≫ inv (𝟙 X + A) := by
      apply IsIso.inv_eq_of_hom_inv_id
      rw [← Category.assoc, factor, IsIso.hom_inv_id]
    simp only [e]
    exact ((Tight.const _).add (hp.comp (Tight.const _))).comp (Tight.const _)
  have value (n) : L (t n) = L (𝟙 X + A) := by
    have e : s n - 𝟙 _ = p n ≫ A := by simp [s]
    have rs : Trim (s n - 𝟙 _) := e.symm ▸ hA.comp_left _
    rw [← factor n, L_comp_trim (rt.trim n) rs, L_nilpotent_trim rs, add_zero]
    exact (congrArg (IsNilpotent (R := End X)) e).mpr (nil n)
  have lim := L_tendsto_tamed t _ rt tt (.refl _) small
  simp only [value, L_id] at lim
  exact tendsto_nhds_unique tendsto_const_nhds lim


/-! ## Reading τ from supports -/

variable {J : Type*} {X : J → Pair (Ban 𝕜 P) (ZMod 2)}

/-- Three-box proxy from common supports converges to torsion uniformly. -/
theorem Net.Good.tendstoUniformly {A : Net X} (h : Net.Good A)
    (r : TamedPair X) (f : TightFill X) :
    TendstoUniformly A.proxy (fun j => τ (X j)) atTop := by
  exact (Internal.family_result r f).2 A h

theorem τ_bounded (r : TamedPair X) (f : TightFill X) :
    ∃ C : ℝ, ∀ j, |τ (X j)| ≤ C := by
  exact (Internal.family_result r f).1

end BSD.P3.Dyad

end OAI.NumberTheory.BirchSwinnertonDyer
