module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ZoomAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Change
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EqJet

/-!
# Intrinsic meaning of the red readings: API

Besides the covariance of the rates and exact coordinates (see Hb2),
we state locality for measurements at a single reading, including
locality on metric jets.

See the contract `IntrinsicAPI` and wrappers at end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Bichar
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

variable {a : ℕ}

/-! ## Locality -/

/-- The comparison metric is periodic and has the same jet along one
period on a `Red` ray. We include regularity (symmetry near the ray
doesn't follow just from jet equality). -/
structure EchoAgree (m : ℕ) (P : ℝ) (g : Met) (e : Phase) (h : Met) : Prop where
  periodic : Function.Periodic h (tx P 0)
  eqJet : ∀ t ∈ Icc 0 P, EqJet m g h (point g e t)
  regular : ∀ t ∈ Icc 0 P, Regular h (point g e t)

/-- Consequences of agreement along the red ray, for m ≥ 2. -/
structure LocalFacts (a m : ℕ) (P : ℝ) (g : Met) (e : Phase) (r : Rates)
    (h : Met) : Prop where
  red : Red a P h e r
  slow_eq : slow P h e r = slow P g e r
  ray_eq : ray h 0 e = ray g 0 e
  point_eq : point h e = point g e
  turn_eq : turn h e = turn g e
  slots_eq (hm : a + 2 ≤ m) {d : Rates} (hd : d.normsOK) :
    readSlots a P h e d = readSlots a P g e d
  coords_jet {k : ℕ} (hm : k + a + 5 ≤ m) {d : Rates} (hd : d.normsOK) (t : ℝ) :
    EqJet k (coords g r (readSlots a P g e d))
      (coords h r (readSlots a P h e d)) (point g e t)
  coords_germ (hm : a + 5 ≤ m)
      (he : ∀ t ∈ Icc 0 P, g =ᶠ[𝓝 (point g e t)] h)
      {d : Rates} (hd : d.normsOK) (t : ℝ) :
    coords g r (readSlots a P g e d) =ᶠ[𝓝 (point g e t)]
      coords h r (readSlots a P h e d)

/-! ## Gauge covariance -/

/-- Conformal identification at a source ray. -/
structure MapOn (P : ℝ) (C : Change) (g : Met) (e : Phase) (h : Met) : Prop where
  sign : C.σ = 1
  echo_f (z : V 4) : C.f (z + tx P 0) = C.f z + tx P 0
  echo_w : Function.Periodic C.w (tx P 0)
  valid (t : ℝ) : C.At g h (point g e t)

/-- Push of source recurrent phase matches target recurrent phase
up to re-timing and constant frequency scaling. -/
structure Mapped (P : ℝ) (C : Change) (g : Met) (e : Phase)
    (h : Met) (f : Phase) : Prop extends MapOn P C g e h where
  point_maps (t : ℝ) :
    C.f (point g e t) = point h f (C.time (point g e t))
  phase_maps :
    ∃ c : ℝ, 0 < c ∧ ∀ t, C.phase g t (ray g 0 e t) =
      rescale c (ray h 0 f (C.time (point g e t)))

/-- Gauge comparison conclusion (for sufficiently small changes). -/
structure Covariant (a : ℕ) (P : ℝ) (C : Change) (g : Met) (e : Phase)
    (r : Rates) (h : Met) (f : Phase) : Prop extends Mapped P C g e h f where
  red : Red a P h f r
  read_eq : read a P h f = r
  coords_map {d d' : Rates} (hd : d.normsOK) (hd' : d'.normsOK) :
    ∃ v : V 3, (∀ i, 0 < v i) ∧ ∀ t, ∀ᶠ z in 𝓝 (point g e t),
      coords h r (readSlots a P h f d') (C.f z) = v * coords g r (readSlots a P g e d) z

class IntrinsicAPI : Prop where
  locality {a m : ℕ} (hm : 2 ≤ m) {P : ℝ} {g : Met} {e : Phase} {r : Rates}
      (hr : Red a P g e r) {h : Met} (he : EchoAgree m P g e h) :
      LocalFacts a m P g e r h
  agree_germ {a m : ℕ} {P : ℝ} {g : Met} {e : Phase} {r : Rates}
      (hr : Red a P g e r) (hg : m ≤ 2 ∨ RayReg P g e m)
      {h : Met} (hp : Function.Periodic h (tx P 0))
      (he : ∀ t ∈ Icc 0 P, g =ᶠ[𝓝 (point g e t)] h) :
      EchoAgree m P g e h
  safe_congr {P : ℝ} {g : Met} {seed e : Phase} {U : Set (V 4)}
      (hs : Safe P g seed e U) {h : Met} (he : ∀ z ∈ U, g =ᶠ[𝓝 z] h) :
      Safe P h seed e U
  label_congr {a : ℕ} {g : Met} {r : Rates} {s : ℝ → Slot a} {t : ℝ} {e l : Phase}
      (hl : Label g r s t e l) {h : Met}
      (he : ∀ u ≤ t, g =ᶠ[𝓝 (tx u (ray g t e u).1)] h) :
      Label h r s t e l
  covariant {ι : Type} {a : ℕ} {P : ℝ} {g : Met} {e : Phase} {r : Rates}
      (hr : Red a P g e r)
      {L : Filter ι} {h : ι → Met} {f : ι → Phase} {C : ι → Change}
      (ha : ∀ᶠ i in L, Function.Periodic (h i) (tx P 0) ∧
        Fixed P (h i) (f i) ∧ MapOn P (C i) g e (h i))
      (hf : Tendsto f L (𝓝 e))
      (ht : ∀ t ∈ Icc 0 P, TendsCAt (2 * a + 6 : ℕ) L h g (point g e t))
      (hreg : ∀ t ∈ Icc 0 P, ∀ᶠ y in L ×ˢ 𝓝 (point g e t), Regular (h y.1) y.2)
      (hC : ∀ t ∈ Icc 0 P,
        TendsCAt (2 * a + 6 : ℕ) L (fun i => (C i).f) id (point g e t)) :
      ∀ᶠ i in L, Covariant a P (C i) g e r (h i) (f i)

export IntrinsicAPI (locality agree_germ safe_congr label_congr covariant)

section

variable {P : ℝ} {g h : Met} {r : Rates} {e f : Phase}

/-- Transfer of a hit when the metrics agree on the safety domain
(not necessarily itself periodic). -/
lemma Hit.congr [ReadingAPI] [IntrinsicAPI]
    {seed : Phase} {U : Set (V 4)}
    (hh : Hit a P g seed U) (hp : Function.Periodic h (tx P 0))
    (he : ∀ z ∈ U, g =ᶠ[𝓝 z] h) :
    Hit a P h seed U ∧ locate P h seed = locate P g seed ∧
      LocalFacts a 2 P g (locate P g seed) (read a P g (locate P g seed)) h := by
  have hr := hh.present
  have hl := locality le_rfl hr (agree_germ hr (.inl le_rfl) hp
    (fun t ht => he _ (hh.safe.through.mem t (Icc_subset_uIcc ht))))
  have hs := safe_congr hh.safe he
  exact ⟨hs.hit hl.red.facts.present, hs.locate_eq hl.red.toFixed, hl⟩

lemma Covariant.optical_map {C : Change} (hc : Covariant a P C g e r h f)
    {d d' : Rates} (hd : d.normsOK) (hd' : d'.normsOK) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, ∀ᶠ z in 𝓝 (point g e t),
      optical h r (readSlots a P h f d') (C.f z) =
        c * optical g r (readSlots a P g e d) z := by
  obtain ⟨v, hv, he⟩ := hc.coords_map hd hd'
  exact ⟨_, hv 0, fun t => (he t).mono fun z hz => congrFun hz 0⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
