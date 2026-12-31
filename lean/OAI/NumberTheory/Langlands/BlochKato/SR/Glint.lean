module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Lead
import OAI.NumberTheory.Langlands.BlochKato.Log
import OAI.NumberTheory.Langlands.BlochKato.CurveBasic
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-!
# Igniting the lead beam
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open HS Lab EN _root_.MeasureTheory Filter
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {p : Nat.Primes} {A : Lab finiteKit} {E : Engine B}

namespace Lead

private lemma lone {M : Mesh} {d : Beam → Tone A} (b : Beam)
    (h : (d b).Good) (off : ∀ c ≠ b, d c = 0) (r)
    (m : Tilt.Factors M) (g : ∀ j, 0 ≤ m b j) :
    CanTilt r d m (fun j => m b j • d b) 0 := by
  obtain ⟨ι,_,L,p,u,e⟩ := h
  let P : Tilt.Plan A M :=
    { I := ι, L := L, p := p, origin := fun i => ⟨some b,u i⟩, diag := fun _ => 0 }
  refine ⟨P,?_,.inl ⟨?_,?_⟩⟩
  · funext c
    by_cases eq : b = c
    · subst c; simpa only [Tilt.Plan.base,P,Tilt.Origin.coeff,↓reduceIte] using e
    rw [off c (Ne.symm eq)]
    simp [P,Tilt.Plan.base,Tilt.Origin.coeff,eq]
    exact Tone.ofParts_zero p
  · funext j
    rw [← e,Tone.smul_ofParts _ _ (g j)]
    have eq : P.post m j = fun i => m b j * u i := by
      funext i; simp [Tilt.Plan.post,P,Tilt.Origin.depth]
    rw [Tilt.Plan.tone,eq]
  · simp [Tilt.Plan.normSq,P,Curve.pair]

def Front (j : Lead B p) (t : DuetTorch B p) (s : Script B.D A) : Prop :=
  ∀ z ∈ t.event, ∀ b ≠ j.beam z, s.beam z b = 0

variable [SecondCountableTopology G]
  {j : Lead B p} {t : DuetTorch B p} {s : Script B.D A}

theorem Front.bend (h : j.Front t s) (v : s.Valid) (r) :
    (t.bend (j.target s t)).Valid r s where
  active := t.meas
  meas _ := j.target_meas ..
  bounded := by
    obtain ⟨C,c⟩ := j.bounded s
    refine ⟨C, fun _ z x y => ?_⟩
    change |j.share t z * _| ≤ _
    rw [abs_mul,abs_of_pos (j.share_pos t z)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (j.share_le t z)).trans (c ..)
  meas_twice := measurable_const
  bounded_twice := ⟨0,fun _ => abs_zero.le⟩
  can z hz := by
    have g (a) : 0 ≤ B.factors t.mesh z (j.beam z) a := by
      rw [t.eq_slot a]
      exact (j.share_pos t z).le
    have u := lone _ (j.tone_good _ v z) (h z hz) r _ g
    convert u using 1
    funext a; rw [t.eq_slot a]; rfl
    rfl

omit [SecondCountableTopology G] in
lemma Front.pull (h : j.Front t s) (e : E.CoreLaw) (x) {z} (hz : z ∈ t.event) :
    E.pull s x p t.r z = j.share t z * j.plain s E x z := by
  have v : E.Jaxis true s x p z.2 = 0 := by
    have zero : s.axis true p z.2 = 0 := h z hz .v (by cases j <;> simp [beam])
    rw [Engine.Jaxis,zero]; exact (e.axis _ _).zero_right ..
  have off (n) (ne : Beam.leg n ≠ j.beam z) :
      E.Jrel s x (phaseLeg (B.phi p) n z) = 0 := by
    have zero : s.rel (phaseLeg (B.phi p) n z) = 0 := h z hz _ ne
    rw [Engine.Jrel,zero]; exact e.rel.zero_right ..
  rw [Engine.pull,v,mul_zero,add_zero]
  cases j with
  | hor => simp [off _ (by simp [beam]),plain,share,beam,Surface.contact]
  | rel i hi =>
    have zero : s.axis false p z.1 = 0 := h z hz .h (by simp [beam])
    rw [Engine.Jaxis,zero,(e.axis _ _).zero_right,zero_add,finsum_eq_single _ (i z)]
    · rfl
    · intro n ne
      rw [off n (by simp [beam,ne]),mul_zero]

end Lead

namespace DuetTorch

variable {Y : Type} [MetricSpace Y]

/-- Word certification. -/
structure Lights (t : DuetTorch B p) (P : Plan E.remote A) (seat : Y → State E.X A)
    (f : Y → PhasePair G p → ℝ) (L : ℝ) : Prop extends t.Hears P seat f where
  int y : Integrable (f y) (legMeasure G p)
  lip y z : ∀ᵐ v ∂legMeasure G p, |f y v - f z v| ≤ 2*L * dist y z

lemma lights [SecondCountableTopology G] {P : Plan E.remote A}
    (e : E.CoreLaw) (v : P.Valid) {t : DuetTorch B p} {seat : Y → State E.X A}
    (iso : Isometry seat) (f : Y → PhasePair G p → ℝ) (j : Lead B p)
    (k) (w : 1/4 ≤ P.both.w k) (front : j.Front t (P.cell k).s)
    {L} (g : ∀ z, dist ((j.tone (P.cell k).s z).state E.X) 0 ≤ L)
    (eq : ∀ y, j.glint (P.cell k).s t E (seat y) = f y) :
    t.Lights P seat f L where
  valid := v
  event := by
    refine ⟨k,w,_,front.bend (v.cell k) _,fun y z hz => ?_⟩
    rw [Engine.discrepancy]
    change _ - E.pull _ _ p t.r z = _
    rw [front.pull e _ hz, ← eq]
    rfl
  int y := by rw [← eq]; exact j.glint_int _ e (v.cell k) g _
  lip y z := by rw [← eq, ← eq, ← iso.dist_eq y z]; exact j.glint_lip _ e (v.cell k) g ..

end DuetTorch
end OAI.NumberTheory.Langlands.BlochKato.SR
