module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Kiln
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-!
# Thermal passage

Saturation of a small peg at arbitrarily high temperatures gives
a lower bound for any other probe's increment along its hot segment.
In particular, one can enlarge the heated peg.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

variable {F H : Type}

open _root_.Matrix

section select

variable {R : Type} [CommRing R] [Fintype H] [DecidableEq H]

/-- Matrix projection onto a sublist. -/
def rake (e : F ↪ H) : Matrix F H R := (1 : Matrix H H R).submatrix e id

lemma rake_mulVec (e : F ↪ H) (x : H → R) :
    rake e *ᵥ x = x ∘ e := by
  change ((1 : Matrix H H R) *ᵥ x) ∘ e = _
  rw [one_mulVec]

lemma rake_on (e : F ↪ H) : On (rake (R := R) e) :=
  fun y => ⟨peg e y, (rake_mulVec ..).trans (funext (peg_on e y))⟩

end select

section
variable {R : Type} [CommRing R] [Finite R]
    {G : Geo finiteKit} {L : Lab finiteKit}
    [Fintype F] [Fintype H] [DecidableEq F] [DecidableEq H]

open Function.Embedding

private lemma orth_std {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Cal.Beam G
      (Cal.heat (A := Cal.reg (F ⊕ H) R) Port.std (rake inl) s)
      (Cal.heat (A := Cal.reg (F ⊕ H) R) Port.std (rake inr) t) 0 := by
  let e := Equiv.sumArrowEquivProdArrow F H R
  rw [heat_as (X := Cal.reg H R) _ (e.trans (.prodComm ..)) hs,
    heat_as (X := Cal.reg F R) _ e ht,
    blend_symm (X := Cal.reg F R) _ (Tone.good_full ..) Tone.good_zero]
  · exact .prod _ (.zero (Tone.good_full ..)) (.symm (.zero (Tone.good_full ..)))
      (zero_add _).symm
  all_goals intro x; rw [rake_mulVec]; rfl

theorem orth_rake (p : Port L (F ⊕ H) R) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Cal.Beam G (Cal.heat p (rake inl) s) (Cal.heat p (rake inr) t) 0 := by
  obtain ⟨X,e,h,_⟩ := p.hidden
  rw [heat_blend (Y := Cal.reg _ R) p e Port.std hs (B := rake inl),
    heat_blend (Y := Cal.reg _ R) p e Port.std ht (B := rake inr)]
  · exact .pad _ (orth_std hs ht)
  all_goals intro x; rw [h]; rfl

end

lemma Screen.rake_fire (T : Screen B S) (i : T.I) [Fintype H] [DecidableEq H]
    {a : T.R} (e : H ↪ a.ι) (d) (v : F ↪ H) (s) :
    T.fire i (v.trans e) (fun x => d x ∘ v) s =
      Cal.heat (A := (T.reg i a).lab) (T.socket i e d) (rake v) s := by
  unfold fire Cal.heat
  simp only [rake_mulVec]; rfl

namespace Kiln
variable {I : Type} {U : UFrame I} {G : Grove (Blocks n T.top)}
    {p : Kiln T U G} {x y : G.X a}

abbrev cut (p : Kiln T U G) (d : p.Trace H) (v : F ↪ H) : p.Trace F :=
  fun i x => d i x ∘ v

lemma orth_fire [Fintype F] [Fintype H] {e : F ↪ a.ι} {f : H ↪ a.ι}
    (hne : ∀ i j, e i ≠ f j) (c d) {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    p.InTune (p.fire e c s) (p.fire f d t) 0 := by
  classical
  let g : F ⊕ H ↪ a.ι :=
    ⟨Sum.elim e f, by
      rintro (x|x) (y|y) h
      · rw [e.injective h]
      · exact (hne _ _ h).elim
      · exact (hne _ _ h.symm).elim
      · rw [f.injective h]⟩
  intro i
  let u := fun x => Sum.elim (c i x) (d i x)
  have a := T.rake_fire (p.i i) g u (.inl) s
  have b := T.rake_fire (p.i i) g u (.inr) t
  have h := orth_rake (G := p.X i) (L := p.reg _ i) (T.socket _ g u) hs ht
  rw [←a,←b] at h; exact h

variable {r t : ℝ}

/-- Positive-temperature saturation on the segment `x` to `y` of
metric speed squared `q` and duration `r`. -/
structure Pull (p : Kiln T U G) (w : ℝ → Probes (p.reg a)) (q r : ℝ) (x y : G.X a) : Prop where
  metric : dist y x ^ 2 = r^2 * q
  gain (s : ℝ) : 0 < s → p.score (w s) y - p.score (w s) x = s*r*q
  nonneg : 0 ≤ r

abbrev Stoke (p : Kiln T U G) [Fintype F] (e : F ↪ a.ι) (d) :=
  p.Pull (p.fire e d) (grain n F)

namespace Valid
variable (h : p.Valid)
include h

lemma draft {w} {q} (g : p.Pull w q r x y) (hq : 0 < q)
    (b : ∀ s, 0 < s → p.Dose (w s) (s^2*q))
    {u c} (v : p.Dose u c) {k}
    (z : ∀ s, 0 < s → p.InTune (w s) u (s*k)) :
    r*k ≤ p.score u y - p.score u x := by
  rcases g.nonneg.eq_or_lt with e|rp
  · have m := g.metric
    rw [←e] at m ⊢
    simp at m
    simp [m]
  by_contra! l
  let f := p.score u y - p.score u x
  obtain ⟨s,sp,d⟩ := exists_gt (max 0 (r*c/(2*(r*k-f)))) |>.imp fun _ => max_lt_iff.mp
  rw [div_lt_iff₀ (mul_pos (by norm_num) (sub_pos.mpr l))] at d
  obtain ⟨i,-⟩ := (Eventually.of_forall (f := U.f) fun _ => trivial).exists
  have a := ((z _ sp).eq (b _ sp) v i) ▸ sq_nonneg _
  have e := pow_le_pow_left₀ (abs_nonneg _)
    (h.mixed (b _ sp) v (z _ sp) y x) 2
  rw [g.gain s sp,sq_abs,mul_pow,g.metric,Real.sq_sqrt a] at e
  change (s*r*q-f)^2 ≤ _ at e
  linarith [mul_lt_mul_of_pos_left d (mul_pos rp hq),sq_nonneg f]

lemma stoke_of_ge [Fintype F] {e : F ↪ a.ι} {d}
    (hr : 0 ≤ r) (hq : 0 ≤ grain n F)
    (m : dist y x ^ 2 = r^2 * grain n F)
    (l : ∀ s, 0 < s → s*r*grain n F ≤ p.score (p.fire e d s) y - p.score (p.fire e d s) x) :
    p.Stoke e d r x y := by
  refine ⟨m,fun s hs => le_antisymm ?_ (l _ hs),hr⟩
  refine le_trans (le_abs_self _) ((h.lip (h.fire e d hs.le) y x).trans ?_)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,m,Real.sq_sqrt (by positivity)]; exact le_of_eq (by ring)

lemma rate (i) (F : Type) [Fintype F] :
    (p.X i).rate (Cal.reg F (p.Letter i)) = grain n F := by
  rw [Cal.rate_reg,h.toGood.rate,grain,mul_comm]

lemma enlarge [Fintype F] [Fintype H] (e : H ↪ a.ι) (d) (v : F ↪ H)
    (g : p.Stoke (v.trans e) (p.cut d v) r x y)
    (hq : 0 < grain n F) (ht : 0 ≤ t) :
    t*r*grain n F ≤ p.score (p.fire e d t) y - p.score (p.fire e d t) x := by
  classical
  rw [mul_comm t, mul_assoc]
  refine h.draft g hq (fun _ hs => h.fire _ _ hs.le) (h.fire _ _ ht) ?_
  intro s hs i
  unfold Kiln.fire cut
  rw [T.rake_fire (d := d i), T.fire_heat, ← mul_assoc, ← h.rate i]
  exact (rake_on v).beam_unit _ hs.le ht

end Valid
end Kiln
end OAI.NumberTheory.Langlands.BlochKato.SR
