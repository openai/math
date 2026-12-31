module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Ray
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Solo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Spike
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Geometry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics

/-!
# Homogeneity even beyond strict sensors

General lsc-positive-part profiles, by a supremum of strict sensors.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide

variable {N X L W : Type} [VerticalSystem] [Nontrivial N]

namespace Spike
variable {p : ℕ} [Fact p.Prime] (D : LocalScene p N) [Finite X] [Nonempty X]
    {r : Reading p X} {f : Plane → ℝ} {t : ℝ}

omit [VerticalSystem] in
public lemma scale_depth (hf : IsDepth f) (ht : 0 < t) :
    IsDepth (fun q => t * f q) := by
  rw [IsDepth.iff_isOpen] at *
  intro b hb
  simpa [div_lt_iff₀' ht] using hf (b/t) (div_nonneg hb ht.le)

lemma test [TestAPI] (a : Apt N) (hr : r.Valid) (hf : IsDepth f) (ht : 0 < t) :
    D.test a 0 r (fun q => t * f q) = D.D.record 0 id ⊔
      ⨆ s : Spike f, D.test a 0 r (fun q => t * s.m.f () q) := by
  have hs (s : Spike f) : IsDepth (fun q => t * s.m.f () q) :=
    IsDepth.of_continuous (continuous_const.mul (s.m.continuous_f _))
  apply le_antisymm
  · refine (D.test_le_iff_id hr (scale_depth hf ht)).mpr ⟨D.held_iff.mpr le_sup_left, fun q hq => ?_⟩
    by_contra! h
    obtain ⟨z, hz, h₁, h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
    have hz' : z / t < f q :=
      (div_lt_iff₀' ht).mpr (lt_of_not_ge fun e => h₂.not_ge (ENNReal.ofReal_le_ofReal e))
    obtain ⟨s, hs'⟩ := attain hf hq (div_nonneg hz ht.le) hz'
    apply h₁.not_ge
    rw [← mul_div_cancel₀ z ht.ne', ← hs']
    exact ((D.test_le_iff_id hr (hs s)).mp
      (le_sup_of_le_right (le_iSup_of_le s le_rfl))).2 q hq
  · refine sup_le (D.record_le_test ..) (iSup_le fun s =>
      D.test_mono _ _ hr (hs s) (Filter.Eventually.of_forall fun q => ?_))
    simpa [posPart, mul_max_of_nonneg _ _ ht.le] using mul_le_mul_of_nonneg_left (s.le q) ht.le

end Spike

namespace Spire

variable [Finite L] [Fintype X]
variable (S : Samples N) (a : Apt N) (u : L → X) (c : ℝ)

abbrev Packet := ∀ p i, State (S.loc p i).D.data X

def put (t : ℝ) (x : Packet (X := X) S) :=
  S.pull u (S.vert (t * c) (fun p i => (x p i).val))

lemma assemble {J : Type} {x : J → ℝ → Packet (X := X) S}
    (h : ∀ j, Ray S (fun t => put S u c t (x j t))) :
    Ray S (fun t => put S u c t (fun p i => ⨆ j, x j t p i)) := by
  classical
  let part (e : Finset J) (t) :=
    put S u c t (fun p i => e.sup (fun j => x j t p i))
  have hr (e) : Ray S (part e) := by
    induction e using Finset.induction_on with
    | empty =>
        refine Ray.one.congr fun t _ => ?_
        funext p i
        simp [part, put, Samples.pull, Samples.vert]
    | insert j e _ ih =>
        refine ((h j).mul ih).congr fun t _ => ?_
        funext p i
        simp [part, put, Samples.pull, Samples.vert, State.val_sup, Scene.vert_mul]
  refine (Ray.iSup hr).congr fun t _ => ?_
  funext p i
  simp only [part, put, Samples.pull, Samples.vert, iSup_apply,
    State.val_iSup, Scene.vert_iSup, Probe.pull_iSup]

variable [Nonempty X] (F : GField) (y : X → F)

def patch (f : Plane → ℝ) (t : ℝ) : Packet (X := X) S :=
  fun p i => (S.loc p i).test a 0
    (Reading.physical (fun x => letter (S.emb p i (F.emb (y x))))) (fun q => t * f q)

lemma chunk {f} (hy : ∀ x, IsIntegral ℤ (y x)) (s : Spike f) :
    Ray S (fun t => put S u c t (patch S a F y (s.m.f ()) t)) := by
  let r : Cluster N L := {
    I := Unit
    J := SpikeWalls
    W := Unit
    X := X
    F := F
    m := s.m
    y := fun _ => y
    apt := a
    symbol := u
    c := c
    s := 0
  }
  have hr : r.Valid := ⟨s.valid, fun _ => hy⟩
  refine (Ray.of_cluster hr).congr fun t _ => ?_
  change S.pull u (S.vert (t * c)
      (listen S a (fun _ x => F.emb (y x)) s.m t 0 * S.score 0 id (t • 0))) =
    S.pull u (S.vert (t * c) _)
  rw [smul_zero]
  congr 2
  funext p i
  have hl : (S.loc p i).D.record 0 id ≤ patch S a F y (s.m.f ()) t p i :=
    (S.loc p i).record_le_test ..
  simp [listen, sense, Spike.center, Samples.score, ← Scene.val_record, ← State.val_sup]
  exact congrArg State.val (sup_of_le_right hl)

variable [Fintype W] [Nonempty W] (w : W → Plane) (d : X → ℝ)

def apron (t : ℝ) : Packet (X := X) S :=
  fun p i => ⨆ j, (S.loc p i).D.record (a.site (t • w j)) id

include F in
lemma foot (hw : 0 ∈ Set.range w) :
    Ray S (fun t => put S u c t (apron S a w t) *
      S.pull u (S.vert (t * c) (S.score 0 id (t • d)))) := by
  let m : Model Empty Unit W := ⟨w, 0, Empty.elim, Empty.elim⟩
  let r : Cluster N L := {
    I := Empty
    J := Unit
    W := W
    X := X
    F := F
    m := m
    y := Empty.elim
    apt := a
    symbol := u
    c := c
    s := d
  }
  have hr : r.Valid := ⟨⟨hw, fun i => Empty.elim i, fun i => Empty.elim i⟩, fun i => Empty.elim i⟩
  refine (Ray.of_cluster hr).congr fun t _ => ?_
  dsimp only [put]
  rw [← Samples.pull_mul, ← Samples.vert_mul]
  change S.pull u (S.vert (t * c)
      (listen S a (includeY F (Empty.elim : Empty → X → F)) m t 0 *
        S.score 0 id (t • d))) = _
  congr 3
  funext p i
  simp [listen, sense, m, apron]

/-- Scaling a single sensor as in `solo`, without requiring a strict head
or even sensor syntax. Any profile with lsc positive part.

Together with `Ray.prod`, `Ray.homogeneous`, gives the general homogeneous
scaling clause of measurements:P:thm. -/
public theorem ray_solo [TestAPI] (hy : ∀ x, IsIntegral ℤ (y x)) (hw : 0 ∈ Set.range w)
    {f} (hf : IsDepth f) :
    Ray S (fun t => solo S a u (t * c) (Set.range (fun j => t • w j))
      (fun x => F.emb (y x)) (fun q => t * f q) (t • d)) := by
  let z (s : Spike f) := patch S a F y (s.m.f ())
  have h := assemble S u c (x := z) (chunk S a u c F y hy)
  refine ((foot S a u c F w d hw).mul h).congr fun t ht => ?_
  simp only [put, solo]
  rw [mul_right_comm]
  simp only [← Samples.pull_mul, ← Samples.vert_mul]
  congr 3
  funext p i
  have hl : (S.loc p i).D.record 0 id ≤ apron (X := X) S a w t p i := by
    obtain ⟨j, hj⟩ := hw
    exact le_iSup_of_le j (by simp [hj])
  simp only [Pi.mul_apply, ← State.val_sup, iSup_subtype, iSup_range]
  unfold apron at hl
  rw [Spike.test _ a (Reading.valid_physical _) hf ht, ← sup_assoc, sup_of_le_left hl]
  rfl

end Spire
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide
