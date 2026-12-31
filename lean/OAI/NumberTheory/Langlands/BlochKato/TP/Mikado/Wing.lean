module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Recital
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Notes.Tune
public import OAI.NumberTheory.Langlands.BlochKato.TP.EuchreBound
import all OAI.NumberTheory.Langlands.BlochKato.TP.Arcs.ArcsSlope
import all OAI.NumberTheory.Langlands.BlochKato.TP.WingBounds
import all OAI.NumberTheory.Langlands.BlochKato.TP.EuchreBound
import OAI.NumberTheory.Langlands.BlochKato.TP.LegalGood

/-!
# Pitch for wings at arithmetic saturation

Combine `Notes.pitch` with intermediary identities from the proofs
of `Arcs.slope`, the wing bound, and the boot argument. As in
`Notes.Tune`, uses private helpers via non-public imports.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open Module CMP Filter BKF Duality
open scoped Topology

universe u

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Finset VPlace}
  {E : Point} {W : Nominal E.R} {B : Album W}

private lemma slope {κ : Type} [Fintype κ] (s : Arcs p ι κ)
    {a : ∀ n, Dye (Arcs.coeff p ι n)} (h : ∀ n, s.Hands n (a n))
    (fin : ∀ n, Finite (Solutions S (a n) (s.tips S n))) :
    Tendsto (fun n => (logCard (Solutions S (a n) (s.tips S n)) -
      logCard (Arcs.coeff p ι n)) / (n * Real.log p)) atTop
      (𝓝 ((finrank ℚ_[p] (s.space S) : ℝ) - Fintype.card ι)) := by
  simp_rw [sub_div, logCard, Nat.card_congr (s.solutionsEquiv (h _))]
  apply Tendsto.sub (Arcs.log_growth ((s.triple S).slope
    (fun n => Finite.of_equiv _ (s.solutionsEquiv (h n)))).2)
  rw [← Nat.card_eq_fintype_card]
  apply Arcs.log_growth
  exact Growth.red p ι

variable {K : Kit p ι} (w : K.Wing) (ρ : AbsGal ℚ →* Matrix ι ι ℤ_[p])

private lemma describes {v : ↥S} (hv : v.val = (pSpot p).toPlace) (n) :
    ((w.ink ρ).l n).Describes v ((w.arcs ρ).tips S n) := by
  have hp : (pSpot p).toPlace ∈ S := hv ▸ v.prop
  obtain rfl : v = ⟨_,hp⟩ := Subtype.ext hv
  exact w.describes ρ hp n

lemma fits {v : ↥S} (hv : v.val = (pSpot p).toPlace) : Fits (w.arcs ρ) (w.ink ρ) v where
  rep _ := rfl
  lens n u σ := by
    have d := describes w ρ hv n
    by_cases h : u = v
    · subst u
      rw [slit_self, ← map_inv]
      exact AddMonoidHom.ext fun t => (d.at_v σ t).symm
    · rw [slit_other _ _ h]
      exact AddMonoidHom.ext fun t => (d.away u h σ t).symm

variable [PeriodRings]

theorem stable_pitch (bench : B.Benchmark p) (hc : Continuous ρ)
    (fl : Flutters (pRep ρ)) (r : w.Relevant)
    (hρ : ∀ g, ρ ((Local.base p).galMap g) = K.ρ g) :
    ∀ᶠ S in atTop, (p = 2 ∨ B.Boot p S) → ∀ (v u : ↥S),
      v.val = (pSpot p).toPlace → u.val = archSpot →
      (w.ink ρ).Good S v → ∀ (h : ℝ) (J : Finset ℕ),
      Scene S h → 4 ≤ J.card →
      B.rate S h v (w.ink ρ) J = (altitude (pRep ρ) : ℝ) + dPlus (pRep ρ) →
      Notes.Pitch (w.arcs ρ) v u := by
  let s := w.arcs ρ
  obtain ⟨N,hN⟩ := s.split hc
  obtain ⟨S₀,hb⟩ := bench N
  filter_upwards [eventually_ge_atTop S₀] with S hS
  intro ok v u hv hu good h J scene card rate
  have a n : s.Hands n ((w.ink ρ).a n) := fun _ _ => rfl
  have hh n := hb S hS ok scene card (good.a n) (good.l n) (hN _ _ (a n))
    (describes w ρ hv n)
  have he : B.rate S h v (w.ink ρ) J = (finrank ℚ_[p] (s.space S) : ℝ) - Fintype.card ι := by
    rw [Album.rate]
    apply Tendsto.limUnder_eq
    refine (slope s a fun n => (hh n).1).congr' (Eventually.of_forall fun n => ?_)
    rw [Album.avg, (hh n).2]
  refine Notes.pitch (w.arcs_on ρ fl base_at hρ r) hv hu ?_
  change _ = (s.height : ℝ) + s.plus at rate
  exact_mod_cast eq_sub_iff_add_eq.mp (rate.symm.trans he)


lemma boot_from_edge [BearingTheory] (tate : TateOK 2)
    {b : ℕ → ℝ} (chk : B.Checked b) (b2 : B.Benchmark 2)
    {t : Toy 2} {z : Toy p} (ht : t.Legal.{u}) (rt : t.wing.Relevant) (hz : z.Legal.{u}) :
    ∀ᶠ S in atTop, ∀ {x y}, B.Throws S t.ink x → B.Throws S z.ink y →
      (x = 0 → y = 0) → B.Boot p S := by
  have bt := t.wing.bound _ b2 (chassis_continuous _) tate.flutters rt ht.restriction
  filter_upwards [ht.eventually_good, hz.eventually_good, bt] with S gt gz bt x y hx hy edge
  have hx0 : x = 0 := le_antisymm
    (by simpa [tate.plus, tate.height] using bt (.inl rfl) gt x hx)
    (throws_nonneg chk gt hx)
  rw [edge hx0] at hy
  exact boot chk hz gz hy

end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
