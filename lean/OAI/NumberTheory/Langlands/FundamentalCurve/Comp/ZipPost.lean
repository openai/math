module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Gusset
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic

/-! Core with deposits over an arbitrary finite binary grid of monomials. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Toric Shutter
open scoped Ac

variable {B : Base} {L : ℝ} {G : Type} {Y : Yard B L} [Full B.R]

section
variable {C : Ac} [Abel C] {X : C}

def side (a : Shutter X) (k : Bool) := if k then a.lit else a.dim
end

namespace Shirt

variable (s : Shirt Y G) (N : ℝ)

def Opens (A : Y.Core) (I) (w) (X : (Y.bolt.S I w).Cut) (v : G → ℝ) :=
  ∀ (i) {a b : ℝ}, a ≤ b →
    b - a ≤ I.band.lower * (v i - I.age * logPrime s.ray.r) →
    ((s.ray.v i).reduce a b |>.map (Y.bolt.ev I w)).push
      ((s.ray.v i).canSpec.sp a b _ X) ≤
    (s.ray.v i).canSpec.sp a b _ (A w)

variable {s} [∀ i, (s.ray.v i).canSpec.Good]

omit [Full B.R] in
lemma opens_through {A D : Y.Core} {I w v} {X : (Y.bolt.S I w).Cut}
    {t : Shutter (Y.bolt.T w).gen}
    (int : (Y.bolt.T w).Integral (Y.bolt.T w) t.iris)
    (k : t.castOn (A w) ≤ D w)
    (l : (Y.bolt.evG I w).push X ≤ t.lit)
    (h : s.Opens A I w X v) : s.Opens D I w X v := by
  obtain ⟨f,e⟩ := int
  intro i a b r p
  let m := (s.ray.v i).canSpec

  have j := m.push_sp_le a b (Y.bolt.T w) (Y.bolt.T w) f (X := A w) (Y := D w)
    (by rw [e]; exact k)
  have z := m.push_sp_le a b (Y.bolt.S I w) (Y.bolt.T w)
    (Y.bolt.ev I w ≫ₐ (f - aid _)) (X := X) (Y := ⊥) (by
      rw [Bundle.map_seq _ (Y.bolt.T w),Bundle.map_sub,Bundle.map_aid,e,
        Mor.seq_push,Mor.push_le_iff,Mor.pull_bot]
      intro u hu
      rw [Mor.mem_ker]
      simp [t.iris_self.mpr (l hu)])
  rw [AF.map_seq,Mor.seq_push,AF.map_sub,AF.map_aid,
    Specialization.sp_bot,Mor.push_le_iff,Mor.pull_bot] at z
  exact fun u hu => j ⟨_,h i r p hu, by simpa [sub_eq_zero] using Mor.mem_ker.mp (z hu)⟩

lemma opens_zip {A D : Y.Core} {I w v} {X : (Y.bolt.S I w).Cut}
    {z : Zip} {b : Bool} (n : 0 ≤ w) (l : X ≤ side (z.blade Y I w) b)
    (h : s.Opens (if b then A else D) I w X v) :
    s.Opens (zip z A D) I w X v := by
  cases b
  · refine opens_through (integral_compl ((z.arm Y).integral n)) le_sup_right ?_ h
    rintro _ ⟨u,x,rfl⟩
    rw [lit_compl,←iris_zero,←Mor.seq_apply,←(z.arm Y).ev I n,
      Mor.seq_apply,((z.blade Y I w).iris_zero).mpr (l x)]
    simp
  · refine opens_through ((z.arm Y).integral n) le_sup_left ?_ h
    rintro _ ⟨u,x,rfl⟩
    rw [←iris_self,←Mor.seq_apply,←(z.arm Y).ev I n,Mor.seq_apply,((z.blade Y I w).iris_self).mpr (l x)]

variable [Fintype G] {N} {τ : Type}

structure Gate (s : Shirt Y G) (z : τ → Zip) (v : (τ → Bool) → G → ℝ)
    (N : ℝ) (A : Y.Core) : Prop extends s.Insert N A where
  nn : 0 ≤ N
  pos k : 0 ≤ v k
  opens {w} : N ≤ w → ∀ {I} (X : (Y.bolt.S I w).Cut) k,
    X ≤ s.active I w → (∀ j, X ≤ side ((z j).blade Y I w) (k j)) →
    s.Opens A I w X (v k)

lemma Valid.gate [ETape.RankAPI] [Fintype τ] (d : s.Valid) (n : 0 ≤ N)
    (z : τ → Zip) (v : (τ → Bool) → G → ℝ)
    (nn : ∀ k, 0 ≤ v k) (mean : ∀ k, (∑ i, v k i) = s.g * N) :
    ∃ A, s.Gate z v N A := by
  classical
  suffices key : ∀ t : Finset τ, ∀ c : τ → Bool, ∃ A, s.Insert N A ∧
      ∀ w, N ≤ w → ∀ I (X : (Y.bolt.S I w).Cut), X ≤ s.active I w →
        ∀ k, (∀ j, X ≤ side ((z j).blade Y I w) (k j)) →
        (∀ j ∉ t, k j = c j) → s.Opens A I w X (v k) by
    obtain ⟨A,g,o⟩ := key Finset.univ (fun _ => false)
    exact ⟨A,g,n,nn, fun {_} r {_} X k h l => o _ r _ X h k l (by simp)⟩
  intro t
  induction t using Finset.induction with
  | empty =>
    intro c
    obtain ⟨A,g⟩ := d.clearance (nn c) (mean c)
    refine ⟨A,g.insert d n, ?_⟩
    intro _ r _ X x k _ e
    rw [show k = c by ext j; exact e _ (by simp)]
    intro i a b l m
    exact le_trans (Mor.push_mono _ (Specialization.sp_mono _ _ _ _ x))
      (g.deposit _ _ r l m)
  | @insert j t _ ih =>
    intro c
    obtain ⟨A,g,o⟩ := ih (Function.update c j true)
    obtain ⟨D,h,p⟩ := ih (Function.update c j false)
    refine ⟨_,g.zip d n (z j) h,?_⟩
    intro w r I X x k l e
    apply opens_zip (n.trans r) (l j)
    have eq i (a : i ∉ t) : k i = Function.update c j (k j) i := by
      by_cases b : i = j
      · simp [b]
      · rw [Function.update_of_ne b,e i (by simp [a,b])]
    cases hb : k j
    · rw [hb] at eq
      exact p w r I X x k l eq
    · rw [hb] at eq
      exact o w r I X x k l eq

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Shirt
