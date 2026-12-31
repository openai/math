module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SparkClass
import OAI.NumberTheory.Langlands.BlochKato.PermitTurn
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Descending pulse ages to the coarse labels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
namespace Weave

open Analysis.Langlands GaloisReciprocity

section Descend

open _root_.MeasureTheory Age

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {H' : Type} [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H']
  [CompactSpace H'] [MeasurableSpace H'] [BorelSpace H'] [DiscreteTopology H']
  (q : G →ₜ* H')

lemma discrete_regular (surj : Function.Surjective q) {F : TimeGroup H' → ℝ}
    (r : Regular (F ∘ TimeGroup.map q)) : Regular F := by
  choose f eq using fun a => surj a
  let lift (z : TimeGroup H') : TimeGroup G := (z.1, f z.2)
  have onto z : TimeGroup.map q (lift z) = z := Prod.ext rfl (eq z.2)
  have mp := TimeGroup.kappa_preserving q surj
  have meas : Measurable F := by
    have c : Continuous f := continuous_of_discreteTopology
    have l : Continuous lift := continuous_fst.prodMk (c.comp continuous_snd)
    simpa [Function.comp_def, onto] using r.measurable.comp l.measurable
  refine ⟨meas, ?_, ?_, ?_⟩
  · rw [← mp.map_eq, ae_map_iff mp.measurable.aemeasurable (measurableSet_of_continuousAt _)]
    have o : IsOpenMap (TimeGroup.map q) :=
      IsOpenMap.id.prodMap (show IsOpenMap q from fun _ _ => isOpen_discrete _)
    refine r.ae_cont.mono fun z hz => ?_
    rw [ContinuousAt, ← o.map_nhds_eq (TimeGroup.map q).continuous.continuousAt,
      Filter.tendsto_map'_iff]
    exact hz
  · obtain ⟨C,c,h⟩ := r.bound
    refine ⟨C,c,fun z => ?_⟩
    simpa only [Function.comp_apply, onto] using h (lift z)
  intro P
  let Q : Age.Path G :=
    { toFun := fun x => ((P x).1, 1)
      map_one' := by simp
      map_mul' := by intros; simp
      continuous_toFun := P.continuous.fst.prodMk continuous_const }
  have path x : TimeGroup.map q (Q x) = P x := by
    refine Prod.ext rfl ?_
    change q 1 = (P x).2
    have h : (P 1).2 = (P x).2 :=
      PreconnectedSpace.constant (inferInstanceAs (PreconnectedSpace ℝ)) P.continuous.snd
    rw [← h, map_one, map_one]; rfl
  obtain ⟨B,h,m⟩ := r.modulus Q
  refine ⟨B,h,fun t a s ht => ?_⟩
  have hs : Measurable (Age.shift P t a s) := (shift_preserving ..).measurable
  rw [← int_mp mp (f := fun z => ‖F (Age.shift P t a s z) - F z‖)
     (((meas.comp hs).sub meas).norm).aestronglyMeasurable]
  have hs' z : TimeGroup.map q (Age.shift Q t (lift a) s z) =
      Age.shift P t a s (TimeGroup.map q z) := by
    cases s <;> simp [Age.shift, path, onto]
  simpa only [Function.comp_apply, hs'] using m t (lift a) s ht

lemma discrete_descend (surj : Function.Surjective q) (x : Age G)
    (h : ∀ z w : TimeGroup G, z.1 = w.1 → q z.2 = q w.2 → x z = x w) :
    ∃ y : Age H', ∀ z, y (TimeGroup.map q z) = x z := by
  choose f eq using fun a => surj a
  let y (z : TimeGroup H') := x (z.1, f z.2)
  have e z : y (TimeGroup.map q z) = x z := h _ _ rfl (eq _)
  have sig : signal y ∘ TimeGroup.map q = x.sig := by
    funext z
    change rt z * y _ = rt z * x z
    rw [e]
  exact ⟨Age.mk y (discrete_regular q surj (sig.symm ▸ x.regular)), e⟩

end Descend

open Lab World Age

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {C : Reel K} {k : ℕ} {Y Z : ALab finiteKit} {p : Pulse (C.G k) (C.A k) Y Z}

open Classical in
private lemma raw (p : Pulse (C.G k) (C.A k) Y Z) (j z) :
    Kit.groove p j z = if C.label k z.2 = j then p.age z else 0 := by
  rw [Kit.groove, mask_apply]
  split
  · exact Set.indicator_of_mem (by assumption) _
  · exact Set.indicator_of_notMem (by assumption) _

structure Strip (p : Pulse (C.G k) (C.A k) Y Z) : Prop where
  nn (j) : 0 ≤ Kit.groove p j
  short (j) : Surface.Short (Kit.groove p j)
  compact (j) : (Kit.groove p j).Compact
  sep : Pairwise fun j j' => Kit.groove p j ⊓ Kit.groove p j' = 0

lemma strip (h : (C.stencil k).Slot p.age) : Strip p := by
  have nn j : 0 ≤ Kit.groove p j := mask_nonneg h.nonneg _
  obtain ⟨a,b,t,pitch⟩ := h.narrow
  have q j := pitch.of_le (nn j) (mask_le h.nonneg _)
  refine ⟨nn, fun j => ⟨_,_,t,q j⟩, fun j => (q j).compact isCompact_Icc.isBounded, ?_⟩
  intro j k ne
  ext z
  have pos := Age.le_iff.mp h.nonneg z
  rw [inf_apply, raw, raw, Age.zero_apply]
  simp only [Age.zero_apply] at pos
  split_ifs with e f
  · exact (ne (e.symm.trans f)).elim
  all_goals simp [pos]

variable {ℓ : Nat.Primes} {D : C.Encoder ℓ} {i : Bool} {T : ℝ}

private lemma tinder (h : p.Eligible D true T) :
    ∃ f, Kindling C k T f ∧
      ∀ g, (f g).pull (C.label k) = (Kit.groove p g).toProfile := by
  have onto : Function.Surjective (TimeGroup.map (C.label k)) := by
    intro z
    obtain ⟨g,e⟩ := C.label_surjective k z.2
    exact ⟨(z.1,g), Prod.ext rfl e⟩
  choose y eq using fun g => discrete_descend (C.label k) (C.label_surjective k)
    (Kit.groove p g) (by
      intro z w a b
      rw [raw, raw, b, h.slot.coarse z w a b])
  have sp := strip h.slot
  obtain ⟨a,b,t,pitch⟩ := h.slot.narrow
  have nn g : 0 ≤ y g := Age.le_iff.mpr (by
    rintro z
    obtain ⟨z,rfl⟩ := onto z
    rw [eq]
    exact Age.le_iff.mp (sp.nn g) z)
  have narrow g : (y g).InPitch (Set.Icc a b) := by
    intro z d
    obtain ⟨z,rfl⟩ := onto z
    rw [eq]
    exact (pitch.of_le (sp.nn g) (mask_le h.slot.nonneg _)) z d
  have val g := toProfile_apply_of_nonneg ((narrow g).compact isCompact_Icc.isBounded) (nn g)
  have pin g z (nz : (y g).toProfile (TimeGroup.map (C.label k) z) ≠ 0) :
      C.label k z.2 = g ∧ p.age z ≠ 0 := by
    rw [val, eq, raw] at nz
    split at nz
    · exact ⟨by assumption,nz⟩
    · contradiction
  refine ⟨fun g => (y g).toProfile, ⟨?_, ⟨_,_,t,?_⟩, ?_, fun g => ⟨_,val g⟩, ?_⟩, ?_⟩
  · intro g z nz
    obtain ⟨z,rfl⟩ := onto z
    exact (pin _ _ nz).1
  · intro g z nz
    rw [val] at nz
    exact of_not_not fun d => nz (narrow g z d)
  · intro g z g' z' nz nz'
    obtain ⟨z,rfl⟩ := onto z
    obtain ⟨z',rfl⟩ := onto z'
    obtain ⟨rfl,pz⟩ := pin _ _ nz
    obtain ⟨rfl,pz'⟩ := pin _ _ nz'
    exact h.slot.same z z' pz pz'
  · intro g z
    obtain ⟨z,rfl⟩ := onto z
    rw [val, eq]
    change Age.u z * Kit.groove p g z ≤ T
    exact (mul_le_mul_of_nonneg_left
      (Age.le_iff.mp (mask_le h.slot.nonneg _) z) (u_pos _).le).trans (h.thickness z)
  · intro g
    ext z
    rw [Profile.pull_apply, val, eq, toProfile_apply_of_nonneg (sp.compact g) (sp.nn g)]

private lemma swap (p : Pulse (C.G k) (C.A k) Y Z) (g) :
    Kit.groove p.reflect g = (Kit.groove p g⁻¹).check := by
  ext z
  rw [raw, check_apply, raw, Pulse.age_reflect, check_apply, Prod.snd_inv]
  have e : C.label k z.2⁻¹ = g⁻¹ ↔ C.label k z.2 = g := by rw [map_inv, inv_inj]
  split
  · rw [ite_eq_left (e.mpr (by assumption))]
  · rw [ite_eq_right (mt e.mp (by assumption)), mul_zero]

lemma fuel (h : p.Eligible D i T) :
    ∃ (e : Equiv.Perm (C.A k)), ∃ f, Kindling C k T f ∧
      (∀ g, (f g).pull (C.label k) =
        (Stitch.turn (!i) (Kit.groove p (e g))).toProfile) ∧
      D.Realizes k (fun g => p.read (e (g⁻¹))) := by
  cases i
  · obtain ⟨f, hf, pull⟩ := tinder h.reflect
    refine ⟨Equiv.inv _, f, hf, ?_, h.reflect.realizes⟩
    intro g
    rw [pull, swap]
    rfl
  · obtain ⟨f, hf, pull⟩ := tinder h
    exact ⟨Equiv.refl _, f, hf, pull, h.realizes⟩

lemma killed (h : WordFree ℓ.val k Y) : Passive.Killed (ℓ.val ^ k) Y := by
  obtain ⟨I, _, e⟩ := h
  obtain ⟨e⟩ := e
  intro x
  apply e.injective
  rw [map_nsmul, map_zero]
  ext j
  rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

end Weave

end OAI.NumberTheory.Langlands.BlochKato
