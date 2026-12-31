module

public import OAI.Geometry.PlaneColoring.Voices.Board.Weak

/-!
Fault clearing.

A voice is clean (has no faults) and satisfies the eigenlaw (Weak) for
either side. Sending a voice makes a Weak signal on the other side.
Although possibly not clean, it has the weaker property that no fault
contains the target. Already this ensures that the law holds on both
sides, hence the send is the same no matter which side is used.

Following the hexagon, faults therefore also “walk” between the sends
from consecutive turns of a voice. Pentagon combinatorics plus shield
periodicity show that cleanness at three consecutive destinations
propagates. Thus Clear (the voice and these three sends are clean)
is preserved under both moves.
-/

public section
namespace OAI.Geometry.PlaneColoring.Voices.Board

open Function Side

variable {P : Type*} {b : Board P} {t : ℚ} {x y z : Signal P} {g : Gate} {s : Side}

variable {T : Finset (Fin 6)}

theorem R_fault : b.Fault (b.R x) T ↔ b.Fault x T := by
  unfold Fault
  rw [R_g, Gate.R_bad, ← (b.rot x.g).exists_congr_right]
  simp only [mark_rot, R_rot]

theorem L_fault : b.Fault (b.L x) T ↔ b.Fault x T := by rw [← R_fault, R_L]

theorem R_clean : b.Clean (b.R x) ↔ b.Clean x := by simp [Clean, R_fault]

theorem L_clean : b.Clean (b.L x) ↔ b.Clean x := by simp [Clean, L_fault]

theorem Weak.base_fault (hx : b.Weak t s x) (h : b.Fault x T) : x.g.base ∈ T := by
  obtain ⟨_, _, hn, hm⟩ := h
  exact b.mark_base (hx.ok hn) hm

theorem Weak.fault_send (hx : b.Weak t s x) (h : b.Fault x T) (hT : x.g.link 0 ∈ T) :
    b.Fault (b.send t s x) T := by
  obtain ⟨hb, p, hn, hm⟩ := h
  obtain ⟨q, hpq, hq⟩ := b.mark_test (hx.ok hn) hm hT
  exact ⟨(x.g.A_bad _).mpr hb, q, by rwa [← hx.agrees hpq], hq⟩

theorem Weak.fault_return (hx : b.Weak t s x) (h : b.Fault (b.send t s x) T)
    (hT : x.g.base ∈ T) : b.Fault x T := by
  rw [← hx.send_send]
  exact hx.sent.fault_send h hT

private theorem Weak.both (hx : b.Weak t s x)
    (h : ∀ T, b.Fault x T → x.g.link 0 ∉ T) (s') : b.Weak t s' x := by
  refine ⟨hx.nz, hx.finite, fun p => ?_⟩
  rw [hx.law p]
  refine finsum_congr fun q => ?_
  by_cases hq : x.f q = 0
  · rw [hq, mul_zero, mul_zero, mul_zero, mul_zero]
  · have e := b.m_coh (hx.ok hq) fun T hb hm => h T ⟨hb, q, hq, hm⟩
    cases s <;> cases s' <;> simp only [e]

theorem Voice.weak (hx : b.Voice t x) (s) : b.Weak t s x :=
  hx.both (fun T hf => (hx.clean T hf).elim) s

theorem Weak.voice (hx : b.Weak t s x) (hc : b.Clean x) : b.Voice t x :=
  ⟨hx.both (fun T hf => (hc T hf).elim) plus, hc⟩

theorem Voice.right (hx : b.Voice t x) : b.Voice t (b.R x) :=
  hx.toWeak.right.voice (R_clean.mpr hx.clean)

theorem Voice.left (hx : b.Voice t x) : b.Voice t (b.L x) :=
  (hx.weak minus).left.voice (L_clean.mpr hx.clean)

theorem Voice.agree (hx : b.Voice t x) {p q} (hpq : b.test x.g p q) :
    x.f p = (b.A t x).f q := hx.agrees hpq

theorem Voice.A_nobase (hx : b.Voice t x) (hf : b.Fault (b.A t x) T) : x.g.base ∉ T :=
  fun h => hx.clean _ (hx.fault_return hf h)

theorem Voice.A_weak (hx : b.Voice t x) (s) : b.Weak t s (b.A t x) :=
  hx.sent.both (fun _ => hx.A_nobase) s

theorem Voice.send_eq (hx : b.Voice t x) (s) : b.send t s x = b.A t x :=
  (eq_send (hx.A_weak _) rfl (fun _ _ hw => hx.agree (b.w_test hw))).symm

theorem Voice.invol (hx : b.Voice t x) : b.A t (b.A t x) = x := by
  conv => lhs; rhs; rw [← hx.send_eq minus]
  exact (hx.weak minus).send_send

theorem Voice.hexplus (hx : b.Voice t x) :
    b.R (b.A t (b.R x)) = b.A t (b.L (b.A t x)) := by
  rw [← hx.right.send_eq minus]
  exact hx.hexagon

private theorem Voice.walk (hx : b.Voice t x) (hf : b.Fault (b.A t x) T)
    (h : x.g.link 1 ∈ T) : b.Fault (b.A t (b.R x)) T := by
  rw [← R_fault, hx.hexplus]
  exact (hx.A_weak minus).left.fault_send (L_fault.mpr hf) h

private theorem Voice.walkBack (hx : b.Voice t x) (hf : b.Fault (b.A t (b.R x)) T)
    (h : x.g.link 0 ∈ T) : b.Fault (b.A t x) T := by
  rw [← R_fault, hx.hexplus] at hf
  exact L_fault.mp ((hx.A_weak minus).left.fault_return hf h)

theorem Clear.across (hx : b.Clear t x) : b.Clear t (b.A t x) := by
  have hy := (hx.A_weak plus).voice hx.ca
  refine ⟨hy, ?_, ?_, ?_⟩
  · rw [hx.invol]
    exact hx.clean
  · rw [← R_clean, hy.hexplus, hx.invol]
    exact hx.cl
  · rw [← hx.hexplus, R_clean]
    exact hx.cr

/-- Changing only center coordinates cannot affect cleanness at the
destination. Indeed the amplitude at a port with a bad mark sees no
nonzero center coordinate by Shield. -/
private theorem clean_congr (hx : b.Clean x) (hy : b.Clean y)
    (eg : x.g = y.g) (e : ∀ p, ¬ b.center p → x.f p = y.f p)
    (h : b.Clean (b.A t y)) : b.Clean (b.A t x) := by
  rcases x with ⟨g, f⟩
  rcases y with ⟨g', f'⟩
  cases eg
  rintro T ⟨hb, q, hn, hm⟩
  apply h T
  refine ⟨hb, q, (ne_of_eq_of_ne ?_ hn), hm⟩
  simp only [A, send]
  refine congrArg (· / t) (finsum_congr fun u => ?_)
  by_cases hB : b.B q u = 0
  · simp [hB]
  refine congrArg _ (finsum_congr fun p => ?_)
  by_cases hw : b.w g plus p u = 0
  · simp [hw]
  by_cases hc : b.center p
  · have inc : ¬ ∀ U, g.Bad U → ¬ b.mark p U :=
      fun ho => b.shield hc ho hw hB T ((g.A_bad _).mp hb) hm
    push Not at inc
    obtain ⟨U, hU, hp⟩ := inc
    have e₁ : f p = 0 := by_contradiction fun ne => hx U ⟨hU, p, ne, hp⟩
    have e₂ : f' p = 0 := by_contradiction fun ne => hy U ⟨hU, p, ne, hp⟩
    rw [e₁, e₂]
  · exact congrArg _ (e p hc).symm

private theorem clean_center (hx : b.Clean x) (hc : ∀ p, ¬ b.center p → x.f p = 0) :
    b.Clean (b.A t x) := by
  refine clean_congr (y := ⟨x.g, fun _ => 0⟩) hx ?_ rfl hc ?_
  · simp [Clean, Fault]
  · simp [Clean, Fault, A, send]

theorem R_normal {p} (hp : ¬ b.center p) : (b.R x).f p = x.f p := by
  simpa only [b.rot_normal hp] using b.R_rot x p

theorem L_normal {p} (hp : ¬ b.center p) : (b.L x).f p = x.f p := by
  simp [L, b.rot_normal hp]

/-- Voice supported on centers is clear. -/
theorem Voice.clear (hx : b.Voice t x) (hc : ∀ p, x.f p ≠ 0 → b.center p) :
    b.Clear t x := by
  have hc' (p) (hp : ¬ b.center p) : x.f p = 0 := by
    by_contra h
    exact hp (hc p h)
  exact ⟨hx, clean_center hx.clean hc',
    clean_center hx.right.clean (fun p hp => (R_normal hp).trans (hc' p hp)),
    clean_center hx.left.clean (fun p hp => (L_normal hp).trans (hc' p hp))⟩

/-- A fault that starts at a new destination would have to run through
the following two destinations. -/
private theorem Voice.skip (hx : b.Voice t x)
    (h0 : b.Clean (b.A t x))
    (h3 : b.Clean (b.A t (b.R (b.R (b.R x))))) :
    b.Clean (b.A t (b.R x)) := by
  intro T hf
  have h := hx.right
  obtain ⟨h₁, h₂⟩ := (b.R x).g.bad_start (T := T)
    ((Gate.A_bad _ _).mp hf.1)
    (h.A_nobase hf)
    ((h.A_weak plus).base_fault hf)
    (fun hp => h0 _ (hx.walkBack hf hp))
  exact h3 T (h.right.walk (h.walk hf h₁) h₂)

theorem Clear.right (hx : b.Clear t x) : b.Clear t (b.R x) := by
  have h := hx.toVoice.right
  refine ⟨h, hx.cr, h.skip hx.cr ?_, by simpa using hx.ca⟩
  -- Four turns vs. one inverse turn: equal on normals.
  refine clean_congr h.right.right.right.clean hx.left.clean ?_ ?_ hx.cl
  · simpa only [R_g, L_g, Gate.L_R] using congrArg Gate.L
      (show x.g.R.R.R.R.R = x.g from x.g.R_five)
  · intro p hp
    simp only [R_normal hp, L_normal hp]

/-- Transport around the hexagon. -/
theorem Clear.hex (hx : b.Clear t x) : (b.R ∘ b.A t)^[3] x = x := by
  change b.R (b.A t (b.R (b.A t (b.R (b.A t x))))) = _
  have h := hx.toVoice.left
  rw [hx.across.hexplus, hx.invol, h.invol, R_L]

theorem Clear.left (hx : b.Clear t x) : b.Clear t (b.L x) := by
  rw [← hx.hex]
  change b.Clear t (b.L (b.R _))
  rw [L_R]
  exact hx.across.right.across.right.across

end OAI.Geometry.PlaneColoring.Voices.Board
