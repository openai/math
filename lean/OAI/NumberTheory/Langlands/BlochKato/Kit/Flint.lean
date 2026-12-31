module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.Engine
public import OAI.NumberTheory.Langlands.BlochKato.Kit.ViewsAPI
public import OAI.NumberTheory.Langlands.BlochKato.Radar.Blend
public import OAI.NumberTheory.Langlands.BlochKato.EngineCore
import OAI.NumberTheory.Langlands.Mark.Exists
import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-!
# A single thermal site

The Engine value attributed to a temperature slot equals the
interaction at the stabilized site (times its degree). This is
the disintegration of the local J-reading.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Section Mark _root_.MeasureTheory _root_.Filter _root_.Topology TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit} {K : Kit F}

namespace Kit

open Analysis.Langlands

variable (k : K.Valid) {t : Tone A}


private lemma value (i : Bool) (d : B.D) (t : Tone A) (x) :
    K.engine.value i (Script.single d t) x =
      (∫ z, (if i then Age.u z else 1) * K.rel.J x (B.age d z • t) z ∂kappa G) +
      ∑ᶠ p, ∫ z, (K.axis i p).J x (B.depth p (B.side i d) z • t) z ∂phaseMeasure G p := by
  simp only [Engine.value, Engine.Jrel, Engine.Jaxis, ← Script.see_readRel, ← Script.see_readAxis,
    Script.see_single]
  rfl

include k
variable [Fam.SweepAPI] [StabilizeAPI] [ViewsAPI]

private lemma value_rel (i : Bool) (f : Age G) (t : Tone A) (x) :
    K.engine.value i (Script.single (B.rel f) t) x =
      ∫ z, (if i then Age.u z else 1) * K.rel.J x (f z • t) z ∂kappa G := by
  have := k.cart.cone
  rw [value]
  simp [(k.eyes.axis _ _).J_zero_right]

private lemma value_axis (i : Bool) (p) (f : Mask (B.m p)) (t : Tone A) (x) :
    K.engine.value i (Script.single (B.axis i (B.prime p f)) t) x =
      ∫ z, (K.axis i p).J x (f z • t) z ∂phaseMeasure G p := by
  have := k.cart.cone
  rw [value, finsum_eq_single _ p]
  · simp [k.eyes.rel.J_zero_right]
  · intro q hq; simp [hq, (k.eyes.axis _ _).J_zero_right]

private lemma value_off {i j : Bool} (ne : i ≠ j) (f : B.Axis) (t : Tone A) (x) :
    K.engine.value i (Script.single (B.axis j f) t) x = 0 := by
  have := k.cart.cone
  rw [value]
  simp [ne, k.eyes.rel.J_zero_right,(k.eyes.axis _ _).J_zero_right]

variable [Radar.BlendAPI]

private lemma value_pt (w : Place A) (i : Bool) {d} (hd : B.Slot d)
    (ht : t.Good) (x) :
    K.engine.value i (Script.single d t) x =
      B.D.deg d i * (F.axisScope d F.free i).J (K.draw w x)
        ((F.axisScope d F.free i).sun (K.draw w (t.state K.X))) := by
  have := k.cart.cone
  have := k.cart.sound
  have b := k.radar.blend
  cases hd with
  | @rel f h hw =>
    obtain ⟨_,_,_,hc⟩ := hw
    rw [value_rel k, (b.rel i h (hc.compact isCompact_Icc.isBounded)).val]
    exact integral_congr_ae (.of_forall fun z => by
      beta_reduce
      rw [← k.eyes.sees_rel.J w,Tone.state_smul _ ht (show 0 ≤ f z from h z),k.cart.draw_dilate])
  | @axis j p hp f h =>
    by_cases e : i = j
    · subst j
      rw [value_axis k,(b.axis i hp h).val]
      exact integral_congr_ae (.of_forall fun z => by
        beta_reduce
        rw [← (k.eyes.sees_axis i hp).J w,Tone.state_smul _ ht (show 0 ≤ f z from h z),k.cart.draw_dilate,one_mul])
    · have z : B.D.deg (B.axis j (B.prime p f)) i = 0 := by
        cases i <;> cases j <;> first | contradiction | simp; rfl
      rw [value_off k e,z,zero_mul]

theorem Valid.value_site [SiteAPI] (i : Bool) {d} (hd : B.Slot d)
    (ht : t.Good) (x) :
    K.engine.value i (Script.single d t) x = B.D.deg d i * K.J i d x (t.state _) := by
  obtain ⟨w⟩ : Nonempty (Place A) := inferInstance
  rw [value_pt k w i hd ht]
  rcases (show 0 ≤ B.D.deg d i from B.D.deg_nonneg hd.nonneg i).eq_or_lt with z|p
  · rw [← z, zero_mul, zero_mul]
  have r := (k.site i d).pos hd.nonneg p
  rw [← r.tone,r.value]

end Kit
end OAI.NumberTheory.Langlands.BlochKato
