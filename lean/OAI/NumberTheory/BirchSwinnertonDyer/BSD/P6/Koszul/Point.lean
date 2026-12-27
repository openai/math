module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul.Setup
import OAI.NumberTheory.BirchSwinnertonDyer.FMExact
import Mathlib.Tactic.Abel


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul
open _root_.CategoryTheory CategoryTheory Limits
open SharedCat FM
open Filter
open scoped Topology ENNReal

variable {C : Type*} [Category C] [Abelian C]

section

variable {X Y Z W : C}

lemma square {f : X ⟶ Y} {g : Y ⟶ W} {h : X ⟶ Z} {k : Z ⟶ W}
    (eq : f ≫ g = h ≫ k) (x : El X) :
    ap g (ap f x) = ap k (ap h x) := by
  rw [← ap_comp, eq, ap_comp]

lemma miss_square {P : X ⟶ X} {Q : Y ⟶ Y} {f : X ⟶ Y}
    (eq : P ≫ f = f ≫ Q) :
    miss P ≫ f = f ≫ miss Q := by
  rw [miss, miss, Preadditive.sub_comp, Preadditive.comp_sub,
    Category.id_comp, Category.comp_id, eq]

lemma ap_miss (f : X ⟶ X) (x : El X) :
    ap (miss f) x = x - ap f x := by
  rw [miss, ap_sub, ap_id]

/-- The tail used for trimming. Truncate on inputs, so we can conveniently
work on the original object. -/
lemma ap_tail (P m : X ⟶ X) (x : El X) :
    ap (miss (miss m ≫ P)) x =
      ap (miss P) (ap (miss m) x) + ap m x := by
  rw [ap_miss, ap_comp, ap_miss P, ap_miss]
  abel

lemma miss_comp (P T : X ⟶ X) (x : El X) :
    ap (miss (P ≫ T)) x =
      ap (miss T) x + ap T (ap (miss P) x) := by
  rw [ap_miss, ap_comp, ap_miss, ap_miss, map_sub, sub_add_sub_cancel]

lemma joint {P T : X ⟶ X} (mono : Mono (miss (P ≫ T))) {x y : El X}
    (h₁ : ap (miss T) x = ap (miss T) y) (h₂ : ap (miss P) x = ap (miss P) y) :
    x = y :=
  injective_ap (miss (P ≫ T)) (by rw [miss_comp, miss_comp, h₁, h₂])

/-- Solving both equations by solving one tail equation. Writing Q=1−T,
J=1−P, we have A=1−TP(1−n)=Q+T(J+Pn). The datum y (solution on a finite block)
predicts n(z) if z solves the Q equation; thus we can guess the needed
right hand side for A. -/
lemma solve_joint {P T n : X ⟶ X}
    (mono : Mono (miss (miss n ≫ P ≫ T)))
    (cPT : P ≫ T = T ≫ P) (cnT : n ≫ T = T ≫ n)
    {u v y z : El X} (hv : ap (miss T) v = ap (miss P) u)
    (hy : ap (miss T) y = ap n u)
    (uniq : ∀ x, ap (miss T) x = u → ap n x = y)
    (hz : ap (miss (miss n ≫ P ≫ T)) z = u + ap T (v + ap P y)) :
    ap (miss T) z = u ∧ ap (miss P) z = v := by
  let A := miss (miss n ≫ P ≫ T)
  have expansion (x : El X) :
      ap A x = ap (miss T) x + ap T (ap (miss P) x + ap P (ap n x)) := by
    rw [show A = miss ((miss n ≫ P) ≫ T) by rw [Category.assoc],
      miss_comp]
    rw [ap_miss (miss n ≫ P), ap_comp, ap_miss n, map_sub (ap P),
      ← sub_add, ap_miss P]

  have cAT : A ≫ T = T ≫ A := miss_square (by
    rw [Category.assoc, ← Category.assoc T, ← miss_square cnT,
      Category.assoc (miss n), ← Category.assoc T, ← cPT])
  change ap A z = _ at hz
  have hz' : ap (miss T) z = u := by
    apply (FM.mono_iff_injective A).mp mono
    rw [square (miss_square cAT.symm), hz, map_add, expansion,
      ← square (miss_square (P := T) (f := T) (Q := T) rfl),
      map_add (ap (miss T)), ← square (miss_square cPT.symm), hy, hv]
  refine ⟨hz', ?_⟩
  rw [expansion, uniq z hz', hz', add_right_inj, map_add, map_add,
    add_left_inj] at hz
  rw [← hz', square (miss_square (miss_square cPT).symm),
    ap_miss T, ap_miss T, hz] at hv
  exact (sub_left_inj.mp hv).symm

end

namespace Test

variable (X : Test C)

lemma ap_e_d (x : El X.X₁) : ap X.e (ap X.d x) = 0 := by
  rw [← ap_comp, X.zero, ap_zero]

lemma ap_e_P₂ {x : El X.X₂} (hx : ap X.e x = 0) :
    ap X.e (ap X.P₂ x) = 0 := by
  rw [← square X.comm_e, hx, map_zero]

/-- The idempotence witness. -/
lemma ap_idem {x : El X.X₂} (hx : ap X.e x = 0) :
    ap (miss X.P₂) (ap X.P₂ x) = ap X.d (-ap X.H x) := by
  have hi := ap_congr X.idem x
  rw [ap_sub, ap_add, ap_comp, ap_comp, ap_comp, hx, map_zero, add_zero] at hi
  rw [ap_miss, map_neg, ← hi, neg_sub]

lemma ap_proj {x : El X.X₂} {b : El X.X₁}
    (h : ap (miss X.P₂) x = ap X.d b) :
    ap (cokernel.π X.d) (ap X.P₂ x) = ap (cokernel.π X.d) x := by
  symm
  rw [← sub_eq_zero, ← map_sub, ← ap_miss, h, ap_cokernel_π]

lemma ap_trim {x : El X.X₂} {m : X.X₁ ⟶ X.X₁} {c : El X.X₁}
    (hx : ap X.e x = 0)
    (hc : ap (miss (miss m ≫ X.P₁)) c = -ap X.H x) :
    ap (miss X.P₂) (ap X.P₂ x - ap X.d (ap (miss m) c)) = ap X.d (ap m c) := by
  rw [map_sub, X.ap_idem hx, ← hc, ap_tail, map_add, square (miss_square X.comm_d.symm),
    add_sub_cancel_left]

end Test

variable {X Y : Test C}

/-- After trimming b, we can solve on that datum. Here x has been adjusted
by a boundary during the trim. -/
structure Ready (s : Scanner X) (q : X.Hom Y)
    (x : El X.X₂) (b : El X.X₁) (b' : El s.S.X₁) : Prop where
  cycle : ap X.e x = 0
  ker : ap q.f₂ x = 0
  fix : ap (miss X.P₂) x = ap X.d b
  allowed : ap s.p.f₁ b = b
  solution : ap (miss s.T.f₁) b' = ap s.h.f₁ b
  delta : ap s.Δ.f₁ b' = ap s.α.f₁ b

variable {s : Scanner X}

lemma Scanner.Certified.ap {x : El X.X₂} {z : El s.S.X₂}
    (h : s.Certified) (hx : ap X.e x = 0) (hz : ap s.S.e z = 0)
    (heq : ap s.Δ.f₂ z = ap s.α.f₂ x) :
    ap (cokernel.π X.d) (ap X.P₂ (ap s.p.f₂ x)) = 0 := by
  obtain ⟨r, H, K, L, M, hr, hs⟩ := h
  have hr' := ap_congr hr x
  have hs' := ap_congr hs z
  simp only [ap_sub, ap_comp, ap_add, hx, hz, map_zero, add_zero] at hr' hs'
  rw [← heq, hs', sub_eq_iff_eq_add'] at hr'
  rw [eq_sub_of_add_eq hr'.symm, map_sub, ap_cokernel_π, ap_cokernel_π, sub_zero]

namespace Setup

variable {L : Len C ℝ≥0∞} {q : X.Hom Y} (a : Setup L s q)
variable {x : El X.X₂} {b : El X.X₁} {b' : El s.S.X₁}

include a in
lemma solved (hx : Ready s q x b b') {z : El s.S.X₂}
    (ht : ap (miss s.T.f₂) z = ap s.h.f₂ x)
    (hp : ap (miss s.S.P₂) z = ap s.S.d b') :
    ap (cokernel.π X.d) x = 0 := by
  have he : ap s.S.e z = 0 := by
    apply joint a.mono_S
    · rw [map_zero, ← square (miss_square s.T.naturality_e.symm),
        ht, ← square s.h.naturality_e, hx.cycle, map_zero]
    · rw [map_zero, ← square (miss_square s.S.comm_e.symm),
        hp, Test.ap_e_d]
  have hd : ap s.Δ.f₂ z = ap s.α.f₂ x := by
    apply joint a.mono_R
    · rw [← square (miss_square s.comm), ht, square s.delta_h]
    · rw [← square (miss_square s.Δ.naturality_P₂), hp,
        ← square (miss_square s.α.naturality_P₂), hx.fix,
        square s.Δ.naturality_d, square s.α.naturality_d, hx.delta]
  have hpx : ap s.p.f₂ x = x := by
    apply (FM.mono_iff_injective _).mp a.mono_X
    rw [← square (miss_square s.p.naturality_P₂), hx.fix,
      square s.p.naturality_d, hx.allowed]
  have h := a.certified.ap hx.cycle he hd
  rwa [hpx, X.ap_proj hx.fix] at h

lemma solved_tail (hx : Ready s q x b b') {l : ℕ} {y z : El s.S.X₂}
    (hy : ap (miss s.T.f₂) y = ap (a.n l) (ap s.h.f₂ x) ∧
      ∀ w, ap (miss s.T.f₂) w = ap s.h.f₂ x → ap (a.n l) w = y)
    (hz : ap (miss (miss (a.n l) ≫ s.S.P₂ ≫ s.T.f₂)) z =
      ap s.h.f₂ x + ap s.T.f₂ (ap s.S.d b' + ap s.S.P₂ y)) :
    ap (cokernel.π X.d) x = 0 := by
  have hv : ap (miss s.T.f₂) (ap s.S.d b') =
      ap (miss s.S.P₂) (ap s.h.f₂ x) := by
    rw [← square (miss_square s.T.naturality_d.symm), hx.solution,
      ← square (miss_square s.h.naturality_P₂), hx.fix,
      square s.h.naturality_d]
  have j := solve_joint (a.mono_n l) s.T.naturality_P₂
    (a.comm_n l) hv hy.1 hy.2 hz
  exact a.solved hx j.1 j.2

/-- The solution on a tail used in trimming b still lies in
the kernel: the tail operator is injective on the quotient too. -/
lemma ker_tail (hx : ap q.f₂ x = 0) {l : ℕ} {c : El X.X₁}
    (hc : ap (miss (miss (a.m l) ≫ X.P₁)) c = -ap X.H x) :
    ap q.f₁ c = 0 := by
  have sq : (miss (a.m l) ≫ X.P₁) ≫ q.f₁ =
      q.f₁ ≫ miss (a.m' l) ≫ Y.P₁ := by
    rw [Category.assoc, q.naturality_P₁, ← Category.assoc,
      miss_square (a.naturality_m l), Category.assoc]
  apply (FM.mono_iff_injective _).mp (a.mono_m' l)
  rw [← square (miss_square sq), hc, map_neg, square q.naturality_H,
    hx, map_zero, neg_zero, map_zero]

lemma ker_trim (hx : ap q.f₂ x = 0) (l : ℕ) {c : El X.X₁}
    (hc : ap q.f₁ c = 0) :
    ap q.f₂ (ap X.P₂ x - ap X.d (ap (miss (a.m l)) c)) = 0 := by
  rw [map_sub, square q.naturality_P₂, hx, map_zero, square q.naturality_d,
    square (miss_square (a.naturality_m l)), hc, map_zero, map_zero, sub_zero]

end Setup

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul
