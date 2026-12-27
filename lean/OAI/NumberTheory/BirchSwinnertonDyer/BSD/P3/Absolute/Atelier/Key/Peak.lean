module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Atelier
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Bounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.WindowOps

/-!
# Large fitting stars

For lifting and comparing fitted coordinates we use windows
peaking arbitrarily high on all direct labels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set CategoryTheory Limits

namespace BSD.P3.Absolute

open P2 SharedCat Stars Raw Mobile Phase
open scoped Classical

universe v u
variable {p : Nat.Primes} {W V : Coloring} {J : Finset ℝ} {s t : Faces J}
variable {a b : ℝ → Tile p W} {i j : ℝ}


namespace Atelier.Key

variable {U : Atelier J p} {A B : U.Key s} {r R : ℝ}

/-- Make a key of valid short width. -/
lemma make (a : ℝ → Tile p W) (hr : 2*r < period p)
    (w : ℝ → G → Window)
    (hue : ∀ i, U.n.Hue (w i))
    (aim : ∀ i, Outer s i → ∀ z : TimeAxis, 0 < w i z.g z.t →
      z ∈ (a i).window (a (prong s)) r) :
    ∃ A : U.Key s, A.Aim r a ∧ A.wind = w := by
  have ok : U.n.Ok U.live (form s w) :=
    U.stage.short_le _ ⟨⟨U.alive_on s,hue⟩,fun i hi =>
      wind_short hr (fun g t k => (aim i hi ⟨t,g⟩ k).1)⟩
  exact ⟨⟨w,ok⟩,fun i hi z hz => aim i hi z (pos_of hz),rfl⟩

lemma of_wind (h : B.wind ≤ A.wind) : A.star ≤ B.star :=
  Aster.le_root le_rfl rfl (fun i _ => h i)

/-- Two fitting keys admit a common fitting sender (not necessarily tiny). -/
lemma Fit.pair (h : A.Fit a) (k : B.Fit a) :
    ∃ D : U.Key s, D.Fit a ∧ D.star ≤ A.star ∧ D.star ≤ B.star := by
  obtain ⟨D,hd,e⟩ := make (s := s) a (r := 64 * Tile.span p)
    (by rw [Tile.period_eq]; linarith [Tile.span_pos p])
    (fun i g => A.wind i g + B.wind i g)
    (fun i => (A.hue i).zip (B.hue i) (·+·)) (by
      intro i hi z hz
      rw [Window.add_apply] at hz
      by_cases u : 0 < A.wind i z.g z.t
      · exact h i hi (mem_of u)
      · exact k i hi (mem_of (by linarith)))
  refine ⟨D,hd,of_wind ?_,of_wind ?_⟩ <;> rw [e] <;> intro i g
  · exact le_add_of_nonneg_right (Window.zero_le _)
  · exact le_add_of_nonneg_left (Window.zero_le _)

private lemma peak_one (hw : U.Allows W) (X Y : Tile p W)
    (hr : r < R) (k : ℝ) :
    ∃ w : G → Window, U.n.Hue w ∧
      (∀ z : TimeAxis, 0 < w z.g z.t → z ∈ X.window Y R) ∧
      (∀ z ∈ X.window Y r, k < w z.g z.t) := by
  obtain ⟨w,l,u⟩ := Window.exists_dominant (X.lo-Y.lo-r) (X.lo-Y.lo+r)
    (sub_pos.mpr hr) (k+1)
  refine ⟨_,hw.map (fun c => if c = X.color / Y.color then w else 0),?_,?_⟩
  · intro z
    split
    · rename_i hc
      intro hz
      obtain ⟨l',u'⟩ := u _ hz
      exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,hc⟩
    · simp
  · intro z hz
    rw [_root_.ite_eq_left (show W.paint z.g = _ from hz.2)]
    obtain ⟨l',u'⟩ := abs_le.mp hz.1
    exact (lt_add_one k).trans_le (l _ ⟨by linarith,by linarith⟩)

lemma peak (hw : U.Allows W) (s : Faces J) (a : ℝ → Tile p W)
    (hr : r < R) (hR : 2 * R < period p) (k : ℝ → ℝ) :
    ∃ A : U.Key s, A.Aim R a ∧
      ∀ i, ∀ z ∈ (a i).window (a (prong s)) r, k i < A.wind i z.g z.t := by
  choose w hue aim high using fun i => peak_one hw (a i) (a (prong s)) hr (k i)
  obtain ⟨A,h,e⟩ := make a hR w hue (s := s) (fun i _ => aim i)
  exact ⟨A,h,e.symm ▸ high⟩

/-- Centered tests can force arbitrarily high absolute thickness on lifts. -/
lemma centered (hw : U.Allows W) (s : Faces J) (a : ℝ → Tile p W)
    (k : ℝ → ℝ) :
    ∃ A : U.Key s, A.Center a ∧
      ∀ i, Thick (a i) (a (prong s)) univ univ (k i) (A.edge i) := by
  have hp := Tile.span_pos p
  obtain ⟨A,h,v⟩ := peak hw s a (show Tile.span p < 2 * Tile.span p by linarith)
    (by rw [Tile.period_eq]; linarith) (fun i => k i / Real.exp (a i).lo)
  refine ⟨A,h,?_⟩
  intro i x hx y hy
  change k i < x.R * A.edge i (x/y)
  rw [edge_val]
  exact ((div_lt_iff₀' (Real.exp_pos _)).mp
    (v i _ (Tile.direct_window hx.1 hy.1))).trans_le
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx.1.1.1) ((A.wind i _).nonneg _))

lemma rel_self (x : Box ℝ G) (i) : rel x i i = 1 := by
  ext <;> simp [rel]

lemma rel_chain (x : Box ℝ G) (i j k) :
    rel x i k * (rel x j k)⁻¹ = rel x i j := by
  ext <;> simp [rel,mul_assoc]

lemma Aim.rel_mem (h : A.Aim r a) (hr : 0 ≤ r)
    {x} (hx : x ∈ A.star.mask) (hi : i ∈ s.val) (hj : j ∈ s.val) :
    rel x i j ∈ (a i).window (a j) (r+r) := by
  have at_root (i) (hi : i ∈ s.val) :
      rel x i (prong s) ∈ (a i).window (a (prong s)) r := by
    obtain rfl|n := eq_or_ne i (prong s)
    · rw [rel_self]
      exact Tile.window_mono hr Tile.one_window
    · exact h i ⟨hi,n⟩ (mask_mem hx ⟨hi,n⟩)
  rw [← rel_chain x _ _ (prong s)]
  exact Tile.window_mul (at_root i hi) (Tile.window_inv (at_root j hj))

lemma budget (A : U.Key s) :
    ∃ k, ∀ x ∈ A.star.mask, ∀ i ∈ s.val, ∀ j ∈ s.val, i ≠ j →
      x.a i + Real.exp (x.t j - x.t i) * x.a j ≤ k := by
  obtain ⟨R,h⟩ := A.ok.valid.eventually_bounded.exists
  refine ⟨R + Real.exp R * R, ?_⟩
  intro x hx i hi j hj n
  obtain ⟨ht,hl⟩ := h x hx
  exact add_le_add (hl i hi j hj n)
    (mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp (ht j hj i hi)).2)
      (hl j hj i hi n.symm) (hx.1 j hj).le (Real.exp_pos _).le)

/-- For any incidence of lifts (even across levels and across faces),
a centered target receives from some tiny fitting sender. -/
lemma Center.sender {B : U.Key t} {b : ℝ → Tile p V}
    (h : B.Center b) (hw : U.Allows W)
    (u : s ≤ t) (f : V.Push W) (w : WeilGroup p)
    (g : Same s a (fun i => ((b i).push f).shift w)) :
    ∃ A : U.Key s, A.Tiny W ∧ A.Fit a ∧ A.star ≤ B.star := by
  have hp := Tile.span_pos p
  obtain ⟨k,v⟩ := B.budget
  obtain ⟨A,c,z⟩ := peak hw s a (r := 2 * Tile.span p + 2 * Tile.span p)
    (R := 6 * Tile.span p) (by linarith) (by rw [Tile.period_eq]; linarith) (fun _ => k)
  refine ⟨A,c.tiny (by linarith),c.mono (by linarith),u,?_⟩
  intro x hx
  refine ⟨fun i hi => hx.1 i (u hi), fun i hi => ?_⟩
  refine (v x hx i (u hi.1) _ (u (prong_mem s)) hi.2).trans_lt
    (z i (rel x i (prong s)) ?_)
  rw [g i hi.1,g _ (prong_mem s),Tile.shift_window]
  exact Tile.push_window f (h.rel_mem (by linarith) hx (u hi.1) (u (prong_mem s)))

end Atelier.Key
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
