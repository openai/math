module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Knob.SelectorRun
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Boost

@[expose] public section
noncomputable section

/-!
# Selector on large wires

Apply digit boosting twice using bilinearity of the kernel. Width
overhead is now independent of archimedean input size.
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Knob

open Filter

namespace Selects
variable {R : Type} [CommRing R] [Spectra R] {k : Knob}
variable {x x' y y' z z' : R}

lemma add_left (h : k.Selects x y z) (h' : k.Selects x' y z') :
    k.Selects (x+x') y (z+z') := by
  intro I hi
  filter_upwards [h I hi,h' I hi] with c a b
  rw [(k.lace I c).add_left,map_add,map_add,a,b]

lemma add_right (h : k.Selects x y z) (h' : k.Selects x y' z') :
    k.Selects x (y+y') (z+z') := by
  intro I hi
  filter_upwards [h I hi,h' I hi] with c a b
  rw [(k.lace I c).add_right,map_add,map_add,a,b]

lemma scale_left (h : k.Selects x y z) (n : ℕ) :
    k.Selects ((n:R)*x) y ((n:R)*z) := by
  induction n with
  | zero =>
    intro I _
    exact Eventually.of_forall fun c => by simp [(k.lace I c).zero_left]
  | succ n ih => simpa [add_mul] using ih.add_left h

lemma scale_right (h : k.Selects x y z) (n : ℕ) :
    k.Selects x ((n:R)*y) ((n:R)*z) := by
  induction n with
  | zero =>
    intro I _
    exact Eventually.of_forall fun c => by simp [(k.lace I c).zero_right]
  | succ n ih => simpa [add_mul] using ih.add_right h

end Selects

variable (k : Knob) {W : Type} [CommRing W] [Shop W]
variable {N B C : ℝ} {x y : W}

def headExp : ℕ := 100^14

lemma offer_head (hN : base W ≤ N) (hk : 1/N ≤ k.h)
    (hx : Small x (base W)) (hy : Small y (base W)) :
    Offers N (N^headExp) (fun t z => k.Selects (t x) (t y) (t z)) := by
  let M := Clock.start N hN
  have p : M 0 = N := Clock.start_zero ..
  have nom : M.Nom 0 1 := ⟨le_rfl, by simpa using M.nn 0⟩
  have a : base W ≤ 1 * M 0 := by rwa [p,one_mul]
  have run := k.run (M := M) (d := 0) (by rwa [p])
    ⟨nom,hx.mono a⟩ ⟨nom,hy.mono a⟩
  have b := run.buys
  rw [p,one_mul] at b
  refine b.map ?_
  rintro u ⟨z,f,d⟩
  have s := f.small
  rw [one_mul] at s
  exact ⟨z,s,d⟩

variable [Digits W]

lemma offer_right (hN : base W ≤ N) (hk : 1/N ≤ k.h)
    (hx : Small x (base W)) (hC : 1 ≤ C) (hy : Small y C) :
    Offers N (C*N^(Boost.bump headExp)) (fun t z => k.Selects (t x) (t y) (t z)) := by
  rw [← mul_one C]
  refine Boost.scale _ hN zero_le_one (fun y t z => k.Selects (t x) (t y) (t z)) ?_ ?_ hC hy
  · intro n t _ _ _ _ h h'
    simpa using (h.scale_right n).add_right h'
  · intro M hm _ hs
    rw [one_mul]
    have pos : 0 < N := lt_of_lt_of_le (by norm_num) (Shop.base_ge.trans hN)
    exact k.offer_head (hN.trans hm) ((one_div_le_one_div_of_le pos hm).trans hk) hx hs

def exponent := Boost.bump (Boost.bump headExp)

theorem offer (hN : base W ≤ N) (hk : 1/N ≤ k.h)
    (hB : 1 ≤ B) (hx : Small x B)
    (hC : 1 ≤ C) (hy : Small y C) :
    Offers N (B*C*N^exponent) (fun t z => k.Selects (t x) (t y) (t z)) := by
  refine Boost.scale _ hN (zero_le_one.trans hC)
    (fun x t z => k.Selects (t x) (t y) (t z)) ?_ ?_ hB hx
  · intro n t _ _ _ _ h h'
    simpa using (h.scale_left n).add_left h'
  · intro M hm _ hs
    have pos : 0 < N := lt_of_lt_of_le (by norm_num) (Shop.base_ge.trans hN)
    exact k.offer_right (hN.trans hm) ((one_div_le_one_div_of_le pos hm).trans hk)
      hs hC hy

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Knob
