module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthInf.FiniteMetric

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Central
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TowerSetting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Joint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Measure

/-!
# Construction of full phase events
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MeasureTheory Filter
open SharedCat SharedCat.QSlot P2
open scoped ENNReal NNReal Cut
variable {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I]
variable {M A : Type*} [Category* M] [Category* A] [Preadditive M] [Abelian A] [LengthInf A]
variable {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)} {Q : Obj M ⥤ A}
variable {c : ℝ} {S : Sounder X Q c}
local notation "T" => Twist I (RefinedPole p) Seam
open PhaseActions PhaseEvents
open Duration (piece)



namespace PhaseSetting

open scoped ERankMetric RankMetric
variable [Q.Additive] (P : PhaseSetting X Q)

include P in
lemma continuous_listen {ps qs} (r : Regular X qs) (l : Live X ps qs) (t : T) :
    letI := TowerEnd.rank Q X ps
    Continuous (S.listen _ r t _ l) := by
  let := TowerEnd.rank Q X ps
  have isom : Isometry (fun x : End (S.read _ r t) => (x.coeHom.hom : End _)) :=
    LengthInf.isometry_hom
  exact isom.isEmbedding.isInducing.continuous_iff.mpr (P.setting.continuous_probe r l t)

lemma event_countable (B : S.Beacon) (i : I) :
    letI := TowerEnd.rank Q X [expPin p i 1]
    (P.event i).IsCountablyAdditive := by
  let := TowerEnd.rank Q X [expPin p i 1]
  rw [Events.isCountablyAdditive_iff_empty]
  intro f hf hm hemp
  apply P.tendsto_full (S := S) (l := [i]) (by simp)
  intro qs hq l t
  refine Tendsto.congr' (Eventually.of_forall fun j => (P.event_fullLaw B i qs hq l t (hf j)).symm) ?_
  have h := tendsto_measure_iInter_atTop (μ := volume)
    (fun i => (hf i).nullMeasurableSet) hm ⟨0,measure_ne_top _ _⟩
  simpa [hemp] using ENNReal.Tendsto.const_mul h (.inr (P.setting.finite (P.regular_full hq) t))


/-- Coordinates joint system in its right many-axis tower. -/
def Weather {J : Type} [Finite J] (a : J ↪ I)
    (E : Events (J → Phase p) (TowerEnd X (axes p a))) : Prop :=
  letI := TowerEnd.rank Q X (axes p a)
  E.IsCountablyAdditive ∧
  ∀ j {s}, MeasurableSet s → E ((fun f => f j) ⁻¹' s) =
    TowerEnd.widen (single_subset_axes p a j) (P.event (a j) s)

lemma law_refl [Fintype I] (B : S.Beacon) {E} (hE : P.Weather (Function.Embedding.refl I) E) :
    FullLaw Q E := by
  intro qs hq l t
  let := TowerEnd.rank Q X (axes p (Function.Embedding.refl I))
  let m := elen (Q.obj ((Γ (QSlot X qs)).obj t))
  let F := E.map (S.listen _ (P.regular_full hq) t _ l)
  have hF : F.IsCountablyAdditive := hE.1.map _ (P.continuous_listen ..)
  have rank {s} (hs : MeasurableSet s) :
      F.measure s = erk (TowerEnd.probe Q qs l t (E s)).coeHom := by
    rw [hF.measure_apply hs]
    exact LengthInf.ofReal_rk (F s).coeHom
  have rect (s : I → Set (Phase p)) (hs : ∀ i, MeasurableSet (s i)) :
      F.measure (Set.univ.pi s) = (m • volume) (Set.univ.pi s) := by
    rw [rank (MeasurableSet.univ_pi hs),Measure.smul_apply,smul_eq_mul,volume_pi,Measure.pi_pi]
    exact P.tile_rank B (P.tile_joint E (fun i _ hi => hE.2 i hi) hs) hs qs hq t
  have eq : F.measure = m • volume := by
    apply ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi
    · rintro _ ⟨s,hs,rfl⟩
      exact rect s (fun i => hs i trivial)
    · simpa using rect (fun _ => Set.univ) (fun _ => .univ)
  intro s hs
  rw [← rank hs,eq]
  rfl

lemma sub {J K : Type} [Finite J] [Finite K] {a : J ↪ I} {E}
    (hE : P.Weather a E)
    (b : K ↪ J) {F} (hF : P.Weather (b.trans a) F)
    {s} (hs : MeasurableSet s) :
    E ((fun f => f ∘ b) ⁻¹' s) = TowerEnd.widen (axes_subset p a b) (F s) := by
  let := TowerEnd.rank Q X (axes p a)
  let := TowerEnd.rank Q X (axes p (b.trans a))
  have := P.setting.t2 (P.regular_axes a)
  have m : Measurable (fun f : J → Phase p => f ∘ b) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (b i)
  have eq : E.push _ m = F.map (TowerEnd.widen (axes_subset p a b)) := by
    apply (hE.1.push _ m).ext_pi (hF.1.map _ (P.setting.continuous_widen (P.regular_axes a) _))
    intro i
    apply Events.ext
    intro t ht
    have mt : MeasurableSet ((fun f : K → Phase p => f i) ⁻¹' t) := ht.preimage (measurable_pi_apply i)
    rw [Events.marginal_apply _ i ht, Events.marginal_apply _ i ht, Events.push_apply _ _ _ mt,
      ← Set.preimage_comp, Events.map_apply, hF.2 i ht]
    exact hE.2 (b i) ht
  rw [← Events.push_apply _ _ m hs,eq]; rfl

private lemma vol_precomp {I : Type} [Finite I] [LinearOrder I]
    [Fintype I] {J : Type} [Fintype J] (a : J ↪ I) :
    MeasurePreserving (fun f : I → Phase p => f ∘ a) volume volume := by
  classical
  let e := Equiv.ofInjective a a.injective
  let : Fintype (Set.range a) := Subtype.fintype _
  have h : MeasurePreserving (fun f : I → Phase p => fun i : Set.range a => f i.val)
      volume volume :=
    measurePreserving_fst.comp
      (volume_preserving_piEquivPiSubtypeProd (fun _ => Phase p) (· ∈ Set.range a))
  convert (volume_measurePreserving_piCongrLeft (fun _ => Phase p) e.symm).comp h using 1
  ext f i
  simp
  simpa using! (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Phase p)
    e.symm (fun j => f j.val) (e i)).symm

lemma law {J : Type} [Fintype J] {a : J ↪ I} (B : S.Beacon)
    {E} (hE : P.Weather a E) {F} (hF : P.Weather (Function.Embedding.refl I) F) :
    FullLaw Q E := by
  let := Fintype.ofFinite I
  intro qs hq l t s hs
  have m := vol_precomp (p := p) a
  have := P.law_refl B hF qs hq (hq.live_axes _) t (hs.preimage m.measurable)
  rw [P.sub hF a hE hs,m.measure_preimage hs.nullMeasurableSet] at this
  exact this

include P S in
lemma joint_ae {J : Type} [Fintype J] {a : J ↪ I} {E : Events _ (TowerEnd X (axes p a))}
    (hE : FullLaw (Ω := J → Phase p) Q E)
    {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) (h : s =ᵐ[volume] t) :
    E s = E t := by

  have z := P.null_full (S := S) a hE (hs.diff ht) (ae_le_set.mp h.le)
  have z' := P.null_full (S := S) a hE (ht.diff hs) (ae_le_set.mp h.ge)
  rw [Events.sdiff E hs ht,sub_eq_zero] at z
  rw [Events.sdiff E ht hs,sub_eq_zero,Set.inter_comm] at z'
  exact z.trans z'.symm

variable [Length.Complete (LengthInf.Fin A)]

lemma exists_weather (B : S.Beacon) {J : Type} [Finite J] (a : J ↪ I) :
    ∃ E, P.Weather a E := by
  let := TowerEnd.rank Q X (axes p a)
  have := P.setting.t2 (P.regular_axes a)
  have := P.setting.hasCube (P.regular_axes a)
  let E j := (P.event (a j)).map (TowerEnd.widen (single_subset_axes p a j))
  have count j : (E j).IsCountablyAdditive := by
    let := TowerEnd.rank Q X [expPin p (a j) 1]
    exact (P.event_countable B (a j)).map _ (P.setting.continuous_widen (P.regular_axes a) _)
  have commute j k : (E j).Commutes (E k) := by
    intro s t
    exact (((P.shaded (a j)).interlock P s).widen (single_subset_axes p a j)).central
      (P.setting.regular_level (P.regular_axes a)) _
  obtain ⟨F,hF,m⟩ := Events.exists_joint count commute
  refine ⟨F,hF,fun j s hs => ?_⟩
  rw [show (fun f : J → Phase p => f j) = Function.eval j from rfl,← F.marginal_apply j hs,m]
  rfl

include P in
lemma exists_phaseEvents (B : S.Beacon) :
    ∃ E : PhaseEvents p X, E.Measured Q := by
  choose F hF using fun (J : Type) [Finite J] (a : J ↪ I) => P.exists_weather B a
  have law (J : Type) [Fintype J] (a : J ↪ I) :=
    P.law B (hF J a) (hF I (Function.Embedding.refl _))
  let E : PhaseEvents p X := {
    event := P.event
    joint a := F _ a
    event_ae i := P.shaded_eq i (P.shaded i) (P.shaded i)
    event_kill i _ hs := (P.shaded i).kill hs
    joint_ae a := P.joint_ae (S := S) (law _ a)
    joint_event a := (hF _ a).2
    joint_sub a b := P.sub (hF _ a) b (hF ..)
  }
  exact ⟨E,P,P.event_countable B,fun a => (hF _ a).1,fun a => law _ a⟩

end PhaseSetting
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
