module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Mount.Strut
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Actors
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridBasic

/-!
# Marker actors on the joined grid

Choose exact translations in inverse pairs. To show that scalar and marker
translations anchor the binomial ink, take ratios: the actors have exactly
the same shifts (full pole charges, not just enclosing boxes).
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Mount

open Script Binomial MPoly

variable {C : Ac.{0}} [Abel C] {S : Type} [CommRing S]

namespace Moves

variable {P : Type} [AddCommGroup P] [SemilatticeSup P]
  {g : Grid C P} {f : S →+* g.Actor}

lemma twin {x y : S} {d : P} (hx : Moves f x d) (hy : Moves f y d)
    {μ : Type} (ink : Ink μ S) (ok : ∀ z, (f z).Shifts 0 → ink.ok z 0 0) :
    ink.Twin x y := by
  obtain ⟨hx,x',ex,hx'⟩ := hx
  obtain ⟨hy,y',ey,hy'⟩ := hy
  refine ⟨x*y',y*x',ok _ ?_,ok _ ?_,?_,?_⟩
  · simpa only [map_mul, add_neg_cancel] using hx.mul hy'
  · simpa only [map_mul, add_neg_cancel] using hy.mul hx'
  · rw [mul_comm y, mul_mul_mul_comm, ex, one_mul, mul_comm, ey]
  · rw [mul_left_comm, ey, mul_one]

lemma one : Moves f 1 0 := by
  have h : (f 1).Shifts 0 := by rw [map_one]; exact .one
  exact ⟨h, 1, one_mul _, by rwa [neg_zero]⟩

lemma ray (d : ℝ → P) (hd : d 0 = 0) (hn : ∀ r, d (-r) = -d r)
    (h : ∀ r, ∃ x, Moves f x (d r)) :
    ∃ mv : ℝ → S, ∀ r, Moves f (mv r) (d r) ∧ mv r * mv (-r) = 1 := by
  choose x hx using h
  choose y ey hy using fun r => (hx r).2
  refine ⟨fun r => if 0 < r then x r else if r < 0 then y (-r) else 1, fun r => ?_⟩
  rcases lt_trichotomy 0 r with hr | hr | hr
  · simpa [hr,hr.not_gt] using And.intro (hx r) (ey r)
  · subst r; simp [hd,one]
  · have hm : Moves f (y (-r)) (d r) :=
      ⟨by simpa [hn] using hy (-r), x (-r), (mul_comm ..).trans (ey (-r)),
        by rw [← hn]; exact (hx _).1⟩
    simpa [hr,hr.not_gt,hm] using (mul_comm ..).trans (ey (-r))

end Moves

public lemma marker_anchors {n : ℕ} {P : Type}
    [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
    {g : Grid C (Stack n P)} (f : S →+* g.Actor)
    (pin : Pin →+ P) (hpin : ∀ h, pin (h • Pin.H) = Poles.box (h,0))
    (i : Fin n)
    {C' : Ac.{0}} [Abel C'] {A : Twist.Anch}
    {g' : Grid C' (Twist.Context A (Fin n))}
    (a : Twist.Actors g') (mark : a.R →+* S)
    (hm : ∀ x d, Twist.Shift (a.act x) d → (f (mark x)).Shifts (peg pin i d))
    (scalar : K → ℚ → S)
    (hs : ∀ x : K, IsIntegral ℤ x → x ≠ 0 → ∀ r : ℚ, 0 ≤ r →
      Moves f (scalar x r) (Pi.single i (pin ((r : ℝ) • Pin.log x)),0)) :
    ∃ mv : Fin n → ℝ → S,
      (∀ j r, Moves f (mv j r) (slot P (spot i j r))) ∧
      (∀ j r, mv j r * mv j (-r) = 1) ∧
      ∃ ink : Ink (Fin n) S, ink.Raw ∧
        (∀ x h w, ink.ok x h w → (f x).Shifts (slot P (envelope (read i) h w))) ∧
        ink.Anchored scalar (fun j r => mv j r) := by
  have lift {x d} (hx : Twist.ShiftUnit a.act x d) : Moves f (mark x) (peg pin i d) := by
    obtain ⟨hx,y,ey,hy⟩ := hx
    exact ⟨hm _ _ hx, mark y, by rw [← map_mul, ey, map_one],
      by rw [← map_neg]; exact hm _ _ hy⟩
  have move (j : Fin n) :
      ∃ mv : ℝ → S, ∀ r, Moves f (mv r) (slot P (spot i j r)) ∧ mv r * mv (-r) = 1 := by
    apply Moves.ray _ (by rw [spot_zero, map_zero])
      (fun _ => by rw [spot_neg, map_neg])
    intro r
    rw [← peg_point pin]
    obtain ⟨x,hx⟩ := a.point_real j r
    exact ⟨_,lift hx⟩
  choose mv hmv using move
  let ink := a.ink.render mark (fun x h w => (f x).Shifts (peg pin i (Twist.fee h w)))
  have ok : ∀ z, (f z).Shifts 0 → ink.ok z 0 0 := by
    intro z hz
    change (f z).Shifts (peg pin i (Twist.fee 0 0))
    rwa [Twist.fee_zero, map_zero]
  refine ⟨mv,fun j r => (hmv j r).1,fun j r => (hmv j r).2,ink,?_,?_,⟨?_,?_⟩⟩
  · exact a.raw.render mark (fun _ _ _ h => hm _ _ (a.ok_shift h))
  · intro x h w hx
    rw [← peg_fee pin hpin]
    exact hx
  · intro x hx hn r hr
    refine (lift (a.scalar x hx hn r hr)).twin ?_ ink ok
    rw [peg_pin]
    exact hs x hx hn r hr
  · intro j r hr
    refine (lift (a.marker j r hr)).twin ?_ ink ok
    rw [peg_point]
    exact (hmv j r).1

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Mount
