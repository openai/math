module

public import OAI.NumberTheory.BSD.C14.Separate.Challenges

/-!
# Single midpoint update, subtracting by an opposite instead of grading
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14.Separate
open ShaFiniteness HeckeWeil.AR

variable {σ : Type*} {B : Bank σ}

def step (g : Gate) (p n x : B.X) : B.X :=
  cadd (chord (cadd x p) (B.act g (cadd x p)) halfTime) n

variable {g : Gate} {p n x : B.X}

lemma step_mono : Monotone (step g p n) := by
  intro a b h
  have h' := cadd_mono h (le_refl p)
  exact cadd_mono (chord_mono h' (B.act_mono _ h') _) le_rfl

lemma step_len (opp : cadd p n = 0) : len (step g p n x) = len x := by
  have := len_cadd p n
  rw [opp, len_zero] at this
  rw [step, len_cadd, len_chord, B.len_act, len_cadd, coe_halfTime]
  linarith only [this]

lemma step_shift (t : ℝ) : step g p n (shift x t) = shift (step g p n x) t := by
  rw [step, step, cadd_shift_left, B.act_shift, chord_shift, cadd_shift_left]
  congr 1; ring

lemma step_anchor (h : B.act g p = p) (opp : cadd p n = 0) (t : ℝ) :
    step g p n (anchor t) = anchor t := by
  rw [anchor, step_shift, step, zero_cadd, h, chord_same, opp]

lemma step_boxed (h : B.act g p = p) (opp : cadd p n = 0) (hx : Boxed x) :
    Boxed (step g p n x) := by
  constructor
  · rw [← step_anchor h opp]; exact step_mono hx.1
  · rw [← step_anchor h opp]; exact step_mono hx.2

lemma step_call (opp : cadd p n = 0) (x y : B.X) (t : ℝ) :
    call (step g p n x) (step g p n y) t ≤ call x y t := by
  rw [call, call, ← step_shift, gap, gap, step_len opp]
  refine sub_le_sub le_rfl ?_
  rw [← step_len (g := g) opp]
  exact len_mono (le_inf (step_mono inf_le_left) (step_mono inf_le_right))

lemma act_step {g' : Gate} (hg : Commute g' g)
    (hp : B.act g' p = p) (hn : B.act g' n = n) :
    B.act g' (step g p n x) = step g p n (B.act g' x) := by
  rw [step, B.act_cadd, B.act_chord, ← B.act_mul, hg.eq, B.act_mul, B.act_cadd, hp, hn, step]

lemma dist_add_le (x y z : B.X) : dist (cadd x z) (cadd y z) ≤ dist x y := by
  simpa using dist_cadd_le x z y z

lemma step_energy (h : B.act g p = p) (opp : cadd p n = 0) :
    dist 0 (step g p n x) ^ 2 ≤ dist 0 x ^ 2 -
      dist (cadd x p) (B.act g (cadd x p)) ^ 2 / 4 := by
  set a := cadd x p
  have ha : dist p a ^ 2 ≤ dist 0 x ^ 2 := by
    gcongr
    simpa using dist_add_le 0 x p
  have ha' : dist p (B.act g a) = dist p a := by
    simpa [h] using B.dist_act g p a
  calc
    _ ≤ dist p (chord a (B.act g a) halfTime) ^ 2 := by
      gcongr
      rw [← opp]
      exact dist_add_le ..
    _ ≤ _ := by
      have := cn a (B.act g a) halfTime p
      rw [coe_halfTime, ha'] at this
      linarith only [this,ha]

variable {S T : Finset (Addr σ)} {z : B.X}

/-- Last argument external. -/
lemma ext_swap (hd : Disjoint S T) (hx : B.On S x) (hp : B.On S p) (hz : B.On T z) :
    cadd (cadd x p) z = cadd (cadd x z) p := by
  simpa using (B.interchange hd hx hz hp (B.on_zero _)).symm

/-- First argument external. -/
lemma ext_assoc (hd : Disjoint S T) (hx : B.On S x) (hp : B.On T p) (hn : B.On T n) :
    cadd (cadd x p) n = cadd x (cadd p n) := by
  simpa using B.interchange hd hx hp (B.on_zero _) hn

lemma ext_step {I : Finset ℕ} (hd : Disjoint (bits I) T)
    (hx : B.On (bits I) x) (hp : B.On (bits I) p)
    (hn : B.On (bits I) n) (hg : g.On I) (hz : B.On T z) :
    cadd (step g p n x) z = step g p n (cadd x z) := by
  have ha := hx.cadd hp
  have hb := ha.act_bits hg
  rw [step, ext_swap hd (ha.chord hb _) hn hz, step,
    ← ext_swap hd hx hp hz, B.act_cadd g _ z, hz.act_fix hg hd, B.chord_add hd ha hz hb hz,
    chord_same]

lemma step_dist (hd : Disjoint S T) (hz : B.On S z)
    (hp : B.On T p) (hn : B.On T n) (opp : cadd p n = 0)
    {r : ℝ} (h : dist x z ≤ r)
    (h' : dist (cadd x p) (B.act g⁻¹ (cadd z p)) ≤ r) :
    dist (step g p n x) z ≤ r := by
  rw [← B.dist_act g, B.act_act_inv] at h'
  calc
    _ = dist (step g p n x) (cadd (cadd z p) n) := by rw [ext_assoc hd hz hp hn, opp, cadd_zero]
    _ ≤ _ := by
      unfold step
      refine (dist_add_le ..).trans ?_
      have := dist_chord_le (cadd x p) (B.act g (cadd x p)) (cadd z p) (cadd z p) halfTime
      rw [coe_halfTime, chord_same] at this
      linarith only [this, dist_add_le x z p, h, h']

end OAI.NumberTheory.BSD.C14.Separate
