module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.NestTariff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Shrink.Epic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Sys
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lambda


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays

open _root_.CategoryTheory CategoryTheory Depth RankCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Time Ribbon Wide Log

variable {C : Context} {x : Ribbon}

/-- Distinguishing tests for rank approximants. -/
structure Glyph (s t : Set ℝ) (ε : ℝ) {A B : Raw C.R.A} (f g : A ⟶ B) : Prop where
  neg : s ⊆ tᶜ → dist f 0 ≤ ε
  pos : s ⊆ t → dist f g ≤ ε

/-- Effect of cut after any restriction to a spoke subwindow;
other spokes can shrink too. -/
def Trial (hx : x.Valid C) (j : ℝ) (s : Set ℝ) (ε : ℝ)
    {a b} (ha : (x.wide C).High a) (ab : a ≤ b)
    (H : (x.wide C).E a ⟶ (x.wide C).E b) : Prop :=
  ∀ {y} (hy : y.Valid C) (r : x.Shrink y)
    {c} (hc : (y.wide C).High c) (bc : b ≤ c),
    Glyph (y.star.spoke j).times s ε
      (H ≫ (res C _ _).onE (ha.mono ab) hc ((r.restrict.fits hx hy).le bc))
      ((res C _ _).onE ha hc ((r.restrict.fits hx hy).le (ab.trans bc)))

variable {I : Type}

/-- Budget at all precisions. -/
abbrev daytime (u : I → ℝ) (p : I × ℝ) : ℝ := |u p.1| + |p.2|

def Vanishes (u : I → ℝ) (ε : I → ℝ → ℝ) : Prop :=
  (∀ i n, 0 ≤ ε i n) ∧ ∃ z, Poly u z ∧ ∀ i n, ε i n ≤ Real.exp (z i - |n|)

/-- Nested approximants. -/
structure Brood (u : I → ℝ) {X : I → Ribbon} (hx : ∀ i, (X i).Valid C)
    (j : I → ℝ) (s : I → Set ℝ)
    {a : I → Pole (Place ℚ)} (ha : ∀ i, ((X i).wide C).High (a i))
    (b : I → ℝ → Pole (Place ℚ))
    (ε : I → ℝ → ℝ)
    (H : ∀ i n, ((X i).wide C).E (a i) ⟶ ((X i).wide C).E (b i n)) : Prop where
  le (i n) : a i ≤ b i n
  mono (i) {n m} : |n| ≤ |m| → b i n ≤ b i m
  vanishes : Vanishes u ε
  tame : C.tame.GoodMap (daytime u) (fun p => H p.1 p.2)
  over (i n) : (H i n).over (C.inBlock ((X i).axes C))
  trial (i n) : Trial (hx i) (j i) (s i) (ε i n) (ha i) (le i n) (H i n)
  gap (i) {n m} (nm : |n| ≤ |m|) :
    dist (H i n ≫ ((X i).wide C).inc ((ha i).mono (le _ _)) (mono i nm))
      (H i m) ≤ ε i n

/-- Solve the nesting problem, with displacement, charging at places R. -/
def Nest {u v : I → ℝ} {X : I → Ribbon} (hx : Speed C u v X)
    (j : I → ℝ) (g : I → Ticks) (R : I → Finset (Place ℚ)) : Prop :=
  ∀ a, SmallPole Place.sizeR u a →
  ∀ ha, ∃ c ε H, Brood u hx.valid (a := a) j (fun i => (g i).stripe) ha
    (fun i n => a i + tariff (.infinite ()) (R i) (v i) c
      (displacement (X i) (j i) (g i)) n) ε H

lemma times_replace {X : Ribbon} {i : ℝ} (hi : i ∈ X.leaves) (ne : X.times.Nonempty)
    {s : Set ℝ} (h : X.times ⊆ {t | t i - t X.star.root ∈ s}) :
    (X.star.spoke i).times ⊆ s := by
  intro x e
  obtain ⟨t,ht⟩ := ne
  have hn := (X.mem_leaves.mp hi).2.symm
  let u := Function.update t i (x + t X.star.root)
  have ui : u i - u X.star.root = x := by simp [u, hn]
  have q : u ∈ X.times := by
    apply X.mem_times.mpr
    intro j hj
    rcases eq_or_ne j i with rfl|n
    · rwa [ui]
    simpa [u, n, hn] using X.mem_times.mp ht j hj
  exact ui ▸ (show u i - u X.star.root ∈ s from h q)

lemma daytime_fst (u : I → ℝ) : Poly (daytime u) (fun p => u p.1) :=
  (Poly.refl _).of_le' fun _ => le_add_of_nonneg_right (abs_nonneg _)

lemma daytime_snd (u : I → ℝ) : Poly (daytime u) Prod.snd :=
  (Poly.refl _).of_le' fun _ => le_add_of_nonneg_left (abs_nonneg _)

variable {u : I → ℝ}

namespace Vanishes

variable {ε : I → ℝ → ℝ}

lemma mul (h : Vanishes u ε) {z} (m : Moderate u z) (k : ∀ i, 0 ≤ z i) :
    Vanishes u (fun i n => z i * ε i n) := by
  obtain ⟨p,r,g,e⟩ := h
  refine ⟨fun i n => mul_nonneg (k i) (p i n), _, m.ell.add g, fun i n => ?_⟩
  rw [add_sub_assoc,Real.exp_add,exp_ell]
  exact mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
    (e i n) (p i n) (by positivity)

end Vanishes

namespace Glyph

lemma post_le {A B D : Raw C.R.A} (f g : A ⟶ B) (k : B ⟶ D) :
    dist (f ≫ k) (g ≫ k) ≤ dist f g := by
  rw [dist_eq_rk, ← Preadditive.sub_comp]
  exact rk_comp_le_left ..

lemma post {s t ε} {A B D : Raw C.R.A} {f g : A ⟶ B}
    (h : Glyph s t ε f g) (k : B ⟶ D) :
    Glyph s t ε (f ≫ k) (g ≫ k) where
  neg e := by rw [← Limits.zero_comp (f := k)]; exact (post_le ..).trans (h.neg e)
  pos e := (post_le ..).trans (h.pos e)

lemma pre_le {A B D : Raw C.R.A} (f g : B ⟶ D) (k : A ⟶ B) :
    dist (k ≫ f) (k ≫ g) ≤ dist f g := by
  rw [dist_eq_rk, ← Preadditive.comp_sub]
  exact rk_comp_le_right ..

lemma pre {s t ε} {A B D : Raw C.R.A} {f g : B ⟶ D}
    (h : Glyph s t ε f g) (k : A ⟶ B) :
    Glyph s t ε (k ≫ f) (k ≫ g) where
  neg e := by rw [← Limits.comp_zero (f := k)]; exact (pre_le ..).trans (h.neg e)
  pos e := (pre_le ..).trans (h.pos e)

end Glyph

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays
