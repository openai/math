module

public import OAI.NumberTheory.Langlands.BlochKato.Energy

/-!
# One-ray sensor on one cell
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open HS Lab EN _root_.MeasureTheory Filter
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {p : Nat.Primes} {A : Lab finiteKit} {E : Engine B}

/-- A measurable event at a good prime; also specifies one ray. -/
structure DuetTorch (B : Surface G) (p : Nat.Primes) where
  event : Set (PhasePair G p)
  meas : MeasurableSet event
  pos : 0 < (legMeasure G p).real event
  r : ℝ
  hr : 0 < r
  good : p ∈ B.good

namespace DuetTorch

variable (t : DuetTorch B p)

def mass := (legMeasure G p).real t.event

@[instance_reducible] def mesh : Mesh where
  rays := {t.r}
  pos _ h := (Finset.mem_singleton.mp h).symm ▸ t.hr

@[instance_reducible] def fan : Fan := ⟨{p},t.mesh⟩

abbrev site : t.fan.primes := ⟨p,Finset.mem_singleton_self _⟩

abbrev slot : t.mesh.Index := ⟨t.r,Finset.mem_singleton_self _⟩

lemma eq_site (p' : t.fan.primes) : p' = t.site :=
  Subtype.ext (Finset.mem_singleton.mp p'.2)

lemma eq_slot (j : t.mesh.Index) : j = t.slot :=
  Subtype.ext (Finset.mem_singleton.mp j.2)

lemma sum_sites (f : t.fan.primes → ℝ) : ∑ p', f p' = f t.site :=
  Finset.sum_eq_single_of_mem t.site (Finset.mem_univ _) fun _ _ ne => (ne (t.eq_site _)).elim

lemma sum_slots (f : t.fan.mesh.Index → ℝ) : ∑ j, f j = f t.slot :=
  Finset.sum_eq_single_of_mem t.slot (Finset.mem_univ _) fun _ _ ne => (ne (t.eq_slot _)).elim

/-- Zero-cost tilt on event. -/
def bend (a : PhasePair G p → Tone A) : Bend G t.mesh p A :=
  ⟨t.event, fun _ => a, 0⟩

open scoped Classical

def light {L : Lottery} (k : L) (a : PhasePair G p → Tone A) :
    Tilts G t.fan L A :=
  fun l q => if l = k then (t.eq_site q).symm ▸ t.bend a else 0

lemma burst {L : Lottery} (k : L) (a : PhasePair G p → Tone A) :
    t.light k a k t.site = t.bend a := by
  rw [light,ite_eq_left rfl]

variable {L : Lottery}

lemma out {k l : L} (a : PhasePair G p → Tone A) (ne : l ≠ k) :
    t.light k a l t.site = 0 := by rw [light,ite_eq_right ne]

lemma bill (k : L) (a : PhasePair G p → Tone A) :
    (t.light k a).bill = 0 := by
  refine (L.avg_congr (g := fun _ => 0) ?_).trans (L.avg_const _)
  intro l
  rw [t.sum_sites]
  by_cases eq : l = k
  · rw [eq,t.burst,Bend.bill,bend]; exact integral_zero ..
  rw [t.out _ eq,Bend.bill]
  exact integral_zero ..

lemma allows (P : Plan E.remote A) (k : P.both) {a}
    (h : (t.bend a).Valid E.X.rate (P.cell k).s) :
    E.Allows P (t.light k a) where
  good q hq := (Finset.mem_singleton.mp hq).symm ▸ t.good
  valid l q := by
    rw [t.eq_site q]
    by_cases eq : l = k
    · rw [eq,t.burst]; exact h
    rw [t.out _ eq]
    exact Bend.Valid.zero ..

/-- Bounded microphone adjustment on event. -/
structure Filtered (m : PhasePair G p → ℝ) : Prop where
  meas : Measurable m
  bound z : |m z| ≤ 1
  off (z) : z ∉ t.event → m z = 0

variable (k : L) (m : PhasePair G p → ℝ)

def sound : Pickup G t.fan L where
  f := 0
  curve l q := if l = k then (t.eq_site q).symm ▸ (fun z => ⟨fun _ => m z⟩) else 0

lemma sound_curv (l z j) :
    ((t.sound k m).curve l t.site z).curv j = if l = k then m z else 0 := by
  dsimp only [sound]
  split <;> rfl

lemma sound_read (h) :
    (t.sound k m).read h = L.w k *
      ∫ z, h k t.site t.slot z * m z ∂legMeasure G p := by
  rw [Pickup.read,Lottery.avg,Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · rw [t.sum_sites,t.sum_slots]
    simp only [t.sound_curv,↓reduceIte]
  · intro l _ ne
    rw [t.sum_sites,t.sum_slots]
    simp only [t.sound_curv,ite_eq_right ne,mul_zero,integral_zero]

variable {t m}

lemma Filtered.valid (h : t.Filtered m) (a : PhasePair G p → Tone A) :
    (t.sound k m).Valid B (t.light k a) where
  test := by
    change B.score.Test 0
    exact ⟨_,continuous_const,⟨0,fun _ => abs_zero.le⟩,by simp⟩
  meas l q := by
    rw [t.eq_site q]; intro j
    simp only [t.sound_curv]
    split
    · exact h.meas
    · exact measurable_const
  bounded := by
    refine ⟨1,fun l q => ?_⟩
    rw [t.eq_site q]; intro z j
    rw [sound_curv]; split
    · exact h.bound z
    · simp
  supported l q := by
    rw [t.eq_site q]; intro z hz
    ext j; rw [sound_curv]
    split
    · rename_i e
      rw [e,burst] at hz
      exact h.off z hz
    · rfl

lemma Filtered.charge (h : t.Filtered m) :
    (t.sound k m).charge B ≤ L.w k * (t.mass * t.r) := by
  have fee l z :
      ((t.sound k m).curve l t.site z).pair ((t.sound k m).curve l t.site z) =
        if l = k then (m z)^2 * t.r else 0 := by
    rw [Curve.pair,t.sum_slots,Curve.eval,t.sum_slots,sound_curv,min_self]
    change _ * (_ * t.r) = _
    split <;> ring
  rw [Pickup.charge,show (t.sound k m).f = 0 from rfl,map_zero,norm_zero,zero_pow (by decide),
    zero_add,Lottery.avg,Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · apply mul_le_mul_of_nonneg_left _ (L.nonneg k)
    rw [t.sum_sites]
    simp only [fee,↓reduceIte]
    have e : (∫ z, t.event.indicator (fun _ => t.r) z ∂legMeasure G p) = t.mass * t.r := by
      rw [integral_indicator t.meas,setIntegral_const]; rfl
    rw [← e]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ =>
      mul_nonneg (sq_nonneg _) t.hr.le) ((integrable_const _).indicator t.meas)
      (Eventually.of_forall fun z => ?_)
    change m z ^ 2 * t.r ≤ _
    by_cases hz : z ∈ t.event
    · rw [Set.indicator_of_mem hz]
      exact mul_le_of_le_one_left t.hr.le (by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (h.bound z) 2)
    · simp [hz,h.off z hz]
  · intro l _ ne
    rw [t.sum_sites]
    simp only [fee,ite_eq_right ne,integral_zero,mul_zero]

end DuetTorch
end OAI.NumberTheory.Langlands.BlochKato.SR
