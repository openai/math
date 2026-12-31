module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Gallery
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Ballroom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Level

/-!
# Heating up the mills

At a shared entropy zoom, we exhibit tests of the stage. The extra test
parameters don't obstruct comparison to the **raw** test (it's a
subspace). Heating preserves length comparisons (at the logarithmic
scaling) and compatibility with the shave map.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open FIN Scale Studio Filter CMP
open scoped NNReal _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {p : ℕ} [Fact p.Prime] {S : Finset VPlace} {s : Stage K}
  {I : Type} [Fintype I] [DecidableEq I]
  (T : Zoom s.E)

lemma warmed (p : ℕ) [Fact p.Prime] :
    Tendsto (height p) uf.f atTop ∧
    Tendsto (fun i ↦ weight i * ENNReal.ofReal (height p i * Real.log p)) uf.f (𝓝 1) := by
  have p1 := (Fact.out : p.Prime).one_lt
  refine ⟨height_tendsto p1, ?_⟩
  have h := weight_tendsto_of_approx (a := 1) (approx_log_level p1)
  simpa [level] using h

lemma here_ne (h : Armor.Safe p S) : (here h).val ≠ arch := by
  intro eq
  cases eq

def heat (Q : Bench s p I) : Vial T.target where
  full := Ob.of _ (T.Obj fun n ↦ Q.Warm (height p n))
  cold := Ob.of _ (T.Obj fun n ↦ ∀ i, (((Q.vx i).slot Q.day).X (height p n)).H 1)
  q := T.lin fun n ↦ Q.shave (height p n)
  raw := T.submodule fun n ↦ Q.rawTest.goal (height p n)

def kiln (Q : Bench s p I) (w : VPlace) (t t' : ℝ≥0) (le : t ≤ t') :
    Submodule T.target.R (heat T Q).full :=
  T.submodule fun n ↦ Q.band w t t' le (height p n)

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma grant
    (Q : Bench s p I) (w : VPlace) (t t' : ℝ≥0) (le : t ≤ t')
    (X : ℕ → Ob s.E.R) (r : ℕ) (z : ℝ)
    (h : Q.Trim w t t' le z r ∧ Q.Steam w t t' le X) :
    (heat T Q).Lit (kiln T Q w t t' le) (Ob.of _ (T.Obj fun n ↦ X (height p n))) r z := by
  unfold Vial.Lit
  obtain ⟨a, b⟩ := warmed p
  rw [Vial.hem]
  exact ⟨T.submodule_mono (.of_forall fun _ ↦ h.1.covers _), h.1.bounds T _ a b, h.2 T _ a b⟩

namespace Uniform

variable {e : Court s}
  {kit : BKF.Kit p I} {w : kit.Wing} {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]}
  (u : Uniform e S w ρ) (a : Axes s.b)

abbrev bench (b : Board) (D : ℝ≥0) : Bench s p I :=
  ⟨⟨a.J, S, b, D⟩, u.tier⟩

abbrev sheets (n : ℕ) : Ob s.E.R :=
  Ob.of _ (e.B.exam S (Real.log 2) ((w.ink ρ).a n) (here u.safe) ((w.ink ρ).l n) a.J)

def gallery : Gallery T.target where
  Pin := {w : VPlace // w ∈ S ∧ w ≠ arch}
  first := ⟨_, (here u.safe).property, here_ne u.safe⟩
  exam := Ob.of _ (T.Obj fun n ↦ u.sheets a (height p n))
  vial b D := heat T (u.bench a b D)
  test b w i := kiln T (u.bench a b i.1) w.1 i.2.1 (max i.2.1 i.2.2) (le_max_left ..)

theorem value [BearingTheory] (ball : Ballroom s)
    {r : ℕ} (seed : (w.ink ρ).Seed arch r)
    (grade : T.target.length (T.Obj fun n ↦ u.sheets a (height p n)) =
      ENNReal.ofReal (score a e.B u.safe (w.ink ρ))) :
    (u.gallery T a).Value r (score a e.B u.safe (w.ink ρ)) := by
  refine ⟨(BearingTheory.converge e.checked (scene u.safe) _ u.ink a.card.ge).2, grade, ?_⟩
  have h := u.criteriaV a ball seed
  filter_upwards [h] with b hb
  rintro ⟨w', mem, ne⟩
  unfold depths
  rw [eventually_curry_iff]
  filter_upwards [hb] with D hd
  rw [eventually_curry_iff]
  filter_upwards [hd w' mem ne] with t ht
  have htend : Tendsto (fun z ↦ max t z) atTop atTop :=
    tendsto_atTop_mono (fun z ↦ le_max_right t z) tendsto_id
  filter_upwards [htend.eventually ht] with t' ht'
  exact grant T (u.bench a b D) w' t (max t t') (le_max_left ..) (u.sheets a) r
    (score a e.B u.safe (w.ink ρ)) (ht' _)

end Uniform
end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
