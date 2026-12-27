module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Ornament
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Anchor


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT _root_.Filter Filter Topology CategoryTheory MonoidalCategory
open P2.Count (Scale)

variable {P : Places} {G H : Rig} {σ : Scale}

/-- Comparison from pre-anchor data to an anchored system. -/
structure Journey (B : PRE P G σ) (C : Anchored P H σ) where
  obeys (j : Option P) (L : Law) : (B.site j).Obeys L → (C.site j).Obeys L
  outDense (A : H) : Dense {x : C.gen.pt A | C.h x ≠ ⊤}
  /-- Continuation at any site, along the corresponding anchor ray. -/
  pi (j : Option P) {A : Label σ} : B.st j A → C.st j A
  pi_zero (j A) : pi j (0 : B.st j A) = 0
  dist_le (j) {A} (x y : B.st j A) : dist (pi j x) (pi j y) ≤ dist x y
  dist_limit (j) {A} (x y : B.st j A) :
    Tendsto (fun t => dist ((B.hot j A).flow x t) ((B.hot j A).flow y t))
      atTop (𝓝 (dist (pi j x) (pi j y)))
  centered (j) {A} {x : B.st j A} : Centered x → Centered (pi j x)
  pi_act (j) {A A'} (e : A ≅ A') (x : B.st j A) :
    pi j (B.act e x) = C.act e (pi j x)
  pi_ten (j) {A A'} (x : B.st j A) (y : B.st j A') :
    pi j (B.ten x y) = C.ten (pi j x) (pi j y)
  pi_flow (j) {A} (x : B.st j A) {t} (ht : 0 ≤ t) :
    pi j ((B.hot j A).flow x t) = (C.spin j A).shift t (pi j x)
  pi_scale {A} (s) (x : B.st none A) :
    pi none (scale s x) = scale s (pi none x)
  norm {A} (x : B.st none A) : dist 0 (pi none x) = dist 0 x
  height {A} (x : B.st none A) : C.h (pi none x) ≤ B.h x
  /-- Norm criterion for compatibility of specialization and continuation. -/
  pi_special {A} (x : B.st none A) (v : P)
    (h : ∀ t : ℝ, 0 < t →
      dist 0 (pi (some v) (B.R v (scale t x))) = dist 0 (B.R v (scale t x))) :
    pi (some v) (B.R v x) = C.R v (pi none x)

structure Recenter (B : PRE P G σ) (C : Anchored P H σ) extends Journey B C where
  old : B.toHSystem.Embedding C.toHSystem 1

namespace Recenter

variable {B : PRE P G σ} {C : Anchored P H σ} (F : Recenter B C)

lemma pi_anchor (j) (A : Label σ) {t} (ht : 0 ≤ t) :
    F.pi j (B.c j t A) = C.c j t A := by
  rw [← B.hot_flow _ ht, F.pi_flow _ _ ht, F.pi_zero, C.spin_zero]

include F in
lemma ornament (o : Ornament P) (h : o.On B.toHSystem) : o.On C.toHSystem :=
  ⟨o.embed F.old h.1,fun L hL => F.obeys none L (h.2 L hL)⟩

end Recenter
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
