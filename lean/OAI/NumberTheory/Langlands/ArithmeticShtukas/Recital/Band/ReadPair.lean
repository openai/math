module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Echo

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Slide
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Cable

/-! Sliding and lag bounds for a pair of observed states. A band fixed
for `q` works just as well for the echo at any other prime. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
open Cyc Digit Fr LatticeModifications.Period EN Lab ArithmeticIntersections.Meters

variable {p : Nat.Primes} {G : Geo finiteKit} {m : ℕ}


open _root_.NumberField
attribute [local instance] meshPPower

variable {q : Nat.Primes} {E : GField} {ι : E →+* Cp p}
    (β : Band (q:ℕ))
    {M : PhysicalModel p G} {t s s' w : ℝ}
    {X X' : State G (leaf q m)}
    {c c' : 𝓞 E}

namespace Band

open ArithmeticGeometry.Langlands

lemma range (p : Nat.Primes) (s : ℝ) (ht : 0 ≤ t) :
    Digit.Band p (β.lo s) (β.hi s) t where
  pos := β.lo_pos _
  lt := β.lo_lt _
  nonneg := ht
  fits := (β.hi_le _).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast p.2.two_le) (β.lo_pos _).le)

private abbrev label (p : Nat.Primes) (l : ℕ) : ALab finiteKit :=
  .ofFinite (Notes p l)

private def tap (p : Nat.Primes) (l : ℕ) (x : leaf q m) : label p l :=
  digit 1 _ (key p (lx x) (ly x))

private lemma riff_echo
    (hx : M.IsReading (β.riff m c s) ι t X) (ht : 0 ≤ t) {l : ℕ}
    {d : Notes p l →+ DepthRing p (β.hi s*t)}
    (hd : Tuned d (integerMap ι c)) :
    Echo M t (tap p l) X (catalyst (β.lo s) (β.hi s) t d) := by
  have : PPower p (label p l) := meshPPower p l
  apply reading_echo _ hx ht
  intro x
  change d (digit 1 _ (key p (lx x) (ly x))) = depthMk p _ (integerMap ι (value c x))
  erw [hd, value, map_sub (integerMap ι), map_mul (integerMap ι),
    map_natCast (integerMap ι), map_natCast (integerMap ι)]

private lemma two_tuned (p : Nat.Primes) {u v : ℝ} (c c' : unitBall (Cp p)) :
    ∃ l : ℕ, (∃ d : Notes p l →+ DepthRing p u, Tuned d c) ∧
      (∃ e : Notes p l →+ DepthRing p v, Tuned e c') := by
  obtain ⟨l,h⟩ := exists_k_mul_logP p (max u v)
  exact ⟨l, exists_tuned _ ((le_max_left ..).trans h), exists_tuned _ ((le_max_right ..).trans h)⟩

variable [ShapeAPI p] [CatalystAPI]

private lemma riff_dist_le (k : M.Valid w) (ht : 0 ≤ t)
    (hx : M.IsReading (β.riff m c s) ι t X)
    (hx' : M.IsReading (β.riff m c s') ι t X')
    (le : s ≤ s') (fit : s' - s ≤ logP p - Real.log 2) :
    dist X X' ^2 ≤ w * (4*t^2*(s'-s)) := by
  obtain ⟨l,⟨d,hd⟩,e,he⟩ := two_tuned (u := β.hi s*t) (v := β.hi s'*t) p
    (integerMap ι c) (integerMap ι c)
  have h := β.range p s ht
  have h' := β.range p s' ht
  have : PPower p (label p l) := meshPPower p l
  apply ((β.riff_echo hx ht hd).dist_sq k (β.riff_echo hx' ht he)
    (catalyst_shell h d) (catalyst_shell h' e)).trans
  apply mul_le_mul_of_nonneg_left _ k.pos.le
  apply (slide_bound h h' _ _ _ hd he).trans
  · simp [lo, hi]
    exact le_of_eq (by ring)
  · unfold lo; gcongr
  · unfold hi; gcongr
  · unfold lo hi
    rw [← exp_logP p, ← Real.exp_add, Real.exp_le_exp]
    linarith [β.small]

lemma riff_dist (k : M.Valid w) (ht : 0 ≤ t)
    (hx : M.IsReading (β.riff m c s) ι t X)
    (hx' : M.IsReading (β.riff m c s') ι t X')
    (fit : |s' - s| ≤ logP p - Real.log 2) :
    dist X X' ^2 ≤ w * (4*t^2*|s'-s|) := by
  rcases le_total s s' with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at *
    exact β.riff_dist_le k ht hx hx' h fit
  · rw [dist_comm]; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at *
    exact β.riff_dist_le k ht hx' hx h fit

lemma riff_lag (k : M.Valid w) (ht : 0 ≤ t)
    (hx : M.IsReading (β.riff m c s) ι t X)
    (hx' : M.IsReading (β.riff m c' s') ι t X')
    (hc : depthMk p (logP p) (integerMap ι c') = depthMk p (logP p) ((integerMap ι c)^(p:ℕ)))
    (hs : s' = s - logP p) (fit : β.hi s' * t ≤ logP p) :
    X = X' := by
  obtain ⟨l,⟨d,hd⟩,e,he⟩ := two_tuned (u := β.hi s*t) (v := β.hi s'*t) p
    (integerMap ι c) (integerMap ι c')
  have : PPower p (label p l) := meshPPower p l
  have h := β.range p s ht
  exact (β.riff_echo hx ht hd).eq k (β.riff_echo hx' ht he) (catalyst_shell h d)
    (fun u _ => congrFun (lag_exact h (β.range p s' ht)
      (by rw [log_lo, log_lo, hs]; ring) (by rw [log_hi, log_hi, hs]; ring)
      hd he hc fit) u)

end Band
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
