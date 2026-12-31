module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap

/-! Teich index piecewise speeds on completed caps. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local
open Studio DC Function

variable {p : ℕ} [Fact p.Prime]

lemma tone_sum (t : Tone p) [Fintype (Set.range t)] :
    ∑ b : Set.range t, Sector.ind (t.fiber b) = (1 : Light p) := by
  unfold Sector.ind
  rw [Chip.idemp_sum (a := ⊤)]
  · simp
  · exact fun _ => le_top
  · exact fun x _ =>
      ⟨⟨t x, x, rfl⟩,rfl, fun b (e : t x=b) => Subtype.ext e.symm⟩

variable {R : Type} [Ring R]

lemma by_tone (t : Tone p) {X : Type} [AddCommGroup X] [Module R X]
    (u : Light p →+* Module.End R X)
    (P : Submodule R X)
    (x : X)
    (h : ∀ (y : Ray p), u (Sector.ind (t.fiber (t y))) x ∈ P) :
    x ∈ P := by
  let := t.step.finite_range.fintype
  rw [show x=u 1 x from by simp,← tone_sum t,map_sum,LinearMap.sum_apply]
  exact P.sum_mem (fun ⟨_,y,e⟩ _ => by subst e; exact h y)


namespace Lit.Speed
variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F : Fabric R D} {e : ℝ →+o D} {l : Lit p F e} (h : l.Speed)
variable {K : Set D} {d : D} {s : ℝ} {t : Tone p}

private lemma piece_eq (t : Tone p) (y) :
    Sector.ind (t.fiber (t y)) * Light.lift t =
      Sector.ind (t.fiber (t y)) * Light.teich (t y) :=
  Light.lift_piece fun _ h => h

include h
lemma cap_send_tone (ne : ∀ y, t y ≠ 0)
    (hs : 0 ≤ s) (hu : ∀ y : Ray p, s ≤ y.h * tv (t y))
    (x : F.cap [e] K d) :
    (F.capEval [e] K d s hs).f ((l.capOne K d (Light.lift t)).f x) = 0 := by
  let u := (End.fRing _).comp (l.capOne K d)
  refine by_tone t u (LinearMap.ker (F.capEval [e] K d s hs).f) (u (Light.lift t) x) ?_
  intro y
  rw [← Module.End.mul_apply,← map_mul,piece_eq]
  exact h.cap_send _ _ _ _ (ne y) hs (fun a (ha : t a=t y) => ha ▸ hu a) x


lemma cap_inj_tone (reg : F.RadReg e K) (ne : ∀ y, t y ≠ 0) :
    Injective (l.capOne K d (Light.lift t)).f := by
  let u := (End.fRing _).comp (l.capOne K d)
  rw [injective_iff_map_eq_zero]
  intro x hx
  change u (Light.lift t) x = 0 at hx
  apply by_tone t u ⊥ x
  intro y
  change _ = 0
  have i : Injective (u (Light.teich (t y))) := h.cap_injective reg _ _ (ne y)
  apply i
  rw [← Module.End.mul_apply,← map_mul,mul_comm,← piece_eq,map_mul,
    Module.End.mul_apply,hx,map_zero,map_zero]

lemma cap_image_tone (reg : F.RadReg e K) (ne : ∀ y, t y ≠ 0)
    (hs : 0 ≤ s) (hu : ∀ y : Ray p, y.h * tv (t y) ≤ s)
    (x : F.cap [e] K d) (hx : (F.capEval [e] K d s hs).f x = 0) :
    ∃ w, (l.capOne K d (Light.lift t)).f w = x := by
  let u := (End.fRing _).comp (l.capOne K d)
  apply by_tone t u (LinearMap.range (u (Light.lift t))) x
  intro y
  obtain ⟨w,r⟩ := h.cap_image reg (t.fiber (t y)) (t y) (ne y) hs
    (fun a (ha : t a=t y) => ha ▸ hu a) x hx
  change u _ w = u _ x at r
  refine ⟨u (Sector.ind (t.fiber (t y))) w,?_⟩
  rw [← Module.End.mul_apply,← map_mul,mul_comm,piece_eq,map_mul,
    Module.End.mul_apply,r,← Module.End.mul_apply,← map_mul,Sector.ind_mul_self]

lemma cap_image_cycles_tone (reg : F.RadReg e K) (ne : ∀ y, t y ≠ 0)
    (hs : 0 ≤ s) (hu : ∀ y : Ray p, y.h * tv (t y) ≤ s)
    (i) (x : (F.cap [e] K d).cycles i) (hx : (F.capEval [e] K d s hs).f x = 0) :
    ∃ w, (l.capOne K d (Light.lift t)).cycles i w = x :=
  cycle_lift _ (h.cap_inj_tone reg ne) _ _ (h.cap_image_tone (d:=d) reg ne hs hu x hx)

end Lit.Speed

/-- Interval-constrained Teich index. -/
structure Tone.Pitch (t : Tone p) (a b : ℝ) : Prop where
  ne (y) : t y ≠ 0
  low (y : Ray p) : a ≤ y.h * tv (t y)
  high (y : Ray p) : y.h * tv (t y) ≤ b

lemma Tone.Pitch.pow {t : Tone p} {a b} (h : t.Pitch a b) (n : ℕ) :
    Tone.Pitch (t ^ n) (n*a) (n*b) where
  ne y := by simpa using pow_ne_zero n (h.ne y)
  low y := by
    simp only [Steps.pow_apply,tv_pow (h.ne y)]
    rw [mul_left_comm _ (n : ℝ)]
    exact mul_le_mul_of_nonneg_left (h.low _) (Nat.cast_nonneg _)
  high y := by
    simp only [Steps.pow_apply,tv_pow (h.ne y)]
    rw [mul_left_comm _ (n : ℝ)]
    exact mul_le_mul_of_nonneg_left (h.high _) (Nat.cast_nonneg _)

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
