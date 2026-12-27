module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Geometry
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Coordinate tubes at finite places
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2 Filter

namespace Surface

variable (X : Surface) {q : Nat.Primes}

/-- Normalized near `z` on a standard chart. -/
structure InTube (u : Above q) (z : X.I → Qbar) (b : X.I) (w : X.I → Qbar) : Prop where
  mem : ∃ y, X.Coords y w
  one : w b = 1
  lt (i) : u.abs (w i - z i) < 1

/-- A choice of coordinate indices giving isometric coordinates near `z`. -/
structure Patch (u : Above q) (z : X.I → Qbar) (b : X.I) (a : Fin X.g → X.I) : Prop where
  lift (v : Fin X.g → Qbar) : (∀ i, u.abs (v i - z (a i)) < 1) →
    ∃ w, X.InTube u z b w ∧ w ∘ a = v
  lip {w w' : X.I → Qbar} : X.InTube u z b w → X.InTube u z b w' →
    ∀ {r : ℝ}, (∀ i, u.abs (w (a i) - w' (a i)) ≤ r) →
      ∀ i, u.abs (w i - w' i) ≤ r

/-- Local geometric properties at a prime. -/
structure Sound (q : Nat.Primes) : Prop extends X.Good q where
  divide {u : Above q} {m : ℕ} (hm : ¬ q.val ∣ m) {r : ℝ} {x y : X.Pt} :
    X.Close u r (m • x) (m • y) → ∃ z, m • z = 0 ∧ X.Close u r x (y+z)
  param {u : Above q} {x : X.Pt} {z : X.I → Qbar} {b : X.I} :
    X.Normal u x z → z b = 1 → ∃ a, X.Patch u z b a

variable {X} {u : Above q} {x : X.Pt} {z w : X.I → Qbar} {b : X.I} {a : Fin X.g → X.I}

lemma Normal.inTube (h : X.Normal u x z) (hb : z b = 1) :
    X.InTube u z b z :=
  ⟨⟨x,h.coords⟩,hb,fun _ => by simp⟩

lemma InTube.small (hw : X.InTube u z b w) (h : X.Normal u x z) (i) :
    u.abs (w i) ≤ 1 := by
  simpa using u.add_le (hw.lt i).le (h.small i)

lemma InTube.normal (hw : X.InTube u z b w) (h : X.Normal u x z)
    {y} (hy : X.Coords y w) : X.Normal u y w :=
  ⟨hy, hw.small h, b, by rw [hw.one,map_one]⟩

lemma Patch.unique (p : X.Patch u z b a) {w' : X.I → Qbar}
    (hw : X.InTube u z b w) (hw' : X.InTube u z b w') (e : w ∘ a = w' ∘ a) : w = w' := by
  have he := p.lip hw hw' (r := 0) (fun i => by rw [show w (a i) = _ from congrFun e i]; simp)
  funext i
  exact sub_eq_zero.mp (u.abs.eq_zero.mp ((he i).antisymm (u.abs.nonneg _)))

lemma infinite_disc (u : Above q) (z : Qbar) :
    {w : Qbar | u.abs (w-z) < 1}.Infinite := by
  have h : u.abs ↑(q.val : ℚ) < 1 := by
    change u.val.abs _ < _
    rw [u.val.abs_base,u.property]
    change ‖algebraMap ℚ ℚ_[q.val] q.val‖ < 1
    rw [map_natCast]
    exact Padic.norm_p_lt_one
  rw [Rat.cast_natCast] at h
  refine (Set.infinite_range_of_injective (f := fun n : ℕ => z + n*(q.val : Qbar))
    (fun _ _ e => Nat.cast_injective (mul_right_cancel₀ (by exact_mod_cast q.property.ne_zero)
      (add_left_cancel e)))).mono ?_
  rintro _ ⟨n,rfl⟩
  change u.abs (_ - _) < _
  rw [add_sub_cancel_left,map_mul]
  exact (mul_le_of_le_one_left (u.abs.nonneg _)
    (u.nonarch.apply_natCast_le_one (by simp) (map_one u.abs))).trans_lt h

/-- Some tuple of coordinates of the affine cone is algebraically independent. -/
lemma Sound.exists_independent (s : X.Sound q) :
    ∃ c : Fin (X.g + 1) → X.I, ∀ P : MvPolynomial (Fin (X.g + 1)) Qbar,
      P ≠ 0 → ∃ x z, X.Coords x z ∧ P.eval (z ∘ c) ≠ 0 := by
  obtain ⟨u⟩ := (inferInstance : Nonempty (Above q))
  obtain ⟨z,b,h,hb⟩ := X.exists_unit u 0
  obtain ⟨a,p⟩ := s.param h hb
  let c : Fin (X.g+1) → X.I := Fin.cons b a
  refine ⟨c, fun P hP => ?_⟩
  contrapose! hP
  refine MvPolynomial.funext_set _ (fun i => infinite_disc u (z (c i))) ?_
  intro t ht
  rw [map_zero]
  have ht' (i) : u.abs (t i - z (c i)) < 1 := ht i trivial
  have h0 : u.abs (t 0 - 1) < 1 := hb ▸ ht' 0
  have hv : u.abs (t 0) = 1 := by
    simpa using u.nonarch.add_eq_right_of_lt u.abs.map_neg
      (h0.trans_eq (map_one u.abs).symm)
  have ne : t 0 ≠ 0 := u.abs.pos_iff.mp (hv.symm ▸ zero_lt_one)
  have hv' (i : Fin X.g) : u.abs ((t 0)⁻¹ * t i.succ - z (a i)) < 1 := by
    rw [show (t 0)⁻¹ * t i.succ - z (a i) =
      (t 0)⁻¹ * ((t i.succ - z (a i)) + -((t 0-1) * z (a i))) by field_simp; ring]
    rw [map_mul,map_inv₀,hv,inv_one,one_mul]
    refine (u.nonarch ..).trans_lt (max_lt ?_ ?_)
    · simpa [c] using ht' i.succ
    · rw [AbsoluteValue.map_neg, map_mul]
      exact (mul_le_of_le_one_right (u.abs.nonneg _) (h.small _)).trans_lt h0
  obtain ⟨w,hw,e⟩ := p.lift _ hv'
  obtain ⟨x,hx⟩ := hw.mem
  have he : ((t 0) • w) ∘ c = t := by
    funext i
    induction i using Fin.cases with
    | zero => simp [c,hw.one]
    | succ i => simp [c,show w (a i) = _ from congrFun e i,ne]
  rw [← he]
  exact hP x _ (hx.smul ne)

lemma Sound.independent (s : X.Sound q) : Nonempty (Seed.Independent X) := by
  obtain ⟨c,hc⟩ := s.exists_independent
  exact ⟨⟨c,fun {_ _} _ => hc _⟩⟩

lemma Sound.division (s : X.Sound q) (hne : q.val ≠ 2) : Seed.Division X q := by
  intro u r _ i _ _ _ h
  have : ¬ q.val ∣ 2^i := fun e =>
    hne ((Nat.prime_dvd_prime_iff_eq q.property Nat.prime_two).mp (q.property.dvd_of_dvd_pow e))
  exact s.divide this h

lemma Close.inTube {r : ℝ} {y : X.Pt} (c : X.Close u r x y) (hr : r < 1)
    (hz : X.Normal u x z) (hw : X.Normal u y w) (hz' : z b = 1) (hw' : w b = 1) :
    X.InTube u z b w :=
  ⟨⟨y,hw.coords⟩, hw', fun _ => (c.symm.sub_le hw hz hw' hz' _).trans_lt hr⟩

lemma Sound.tubes (s : X.Sound q) : Seed.Tubes X q := by
  intro u x z b hz hb r _ hr
  obtain ⟨a,p⟩ := s.param hz hb
  refine ⟨a, ?_, ?_⟩
  · intro t ht
    obtain ⟨w,hw,e⟩ := p.lift t (fun _ => (ht _).trans_lt hr)
    subst t
    obtain ⟨y,hy⟩ := hw.mem
    have hn := hw.normal hz hy
    exact ⟨y,w,(Close.of_sub hn hz (p.lip hw (hz.inTube hb) ht)).symm,hn,hw.one,fun _ => rfl⟩
  · intro y y' w w' c c' h h' he he' _
    exact p.lip (c.inTube hr hz h hb he) (c'.inTube hr hz h' hb he')

end Surface
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
