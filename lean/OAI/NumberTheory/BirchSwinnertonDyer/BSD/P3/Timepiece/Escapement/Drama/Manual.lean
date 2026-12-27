module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Sync
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Urn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Board
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.House.Apply

/-! # Junction: arithmetic certificates for synchronized ideals -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement.Drama

open SharedCat P2 Ramp
open scoped Cut

variable {p : Nat.Primes} {I : Type}
variable {R : Realization} [R.World] {z : ℝ} {c : Nat.Primes} {n : ℕ}
variable [Fintype I] [LinearOrder I]
variable (A : Drama R z c p n) (B : Block z I)
variable {i j k : I}

/-- License, also when restricting rates to measurable sectors. -/
theorem sync_license_cut (X Y : Fob p) {U V : Set (Phase p)}
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    {s : Quad → State p I}
    (hs : Board s i j (Duration.cut U X.rate) (Duration.cut V Y.rate))
    (hl : ∀ Q, (s Q).AllLive) :
    (A.windows B s hs.antitone).License (hs.factor R c n) (urn p)
      (fun f Q => A.sync B i j X Y f (s Q)) := by
  exact House.license A B X Y hU hV hs hl

theorem sync_license (X Y : Fob p) {s : Quad → State p I}
    (hs : Board s i j X.rate Y.rate) (hl : ∀ Q, (s Q).AllLive) :
    (A.windows B s hs.antitone).License (hs.factor R c n) (urn p)
      (fun f Q => A.sync B i j X Y f (s Q)) := by
  have h : Board s i j (Duration.cut univ X.rate) (Duration.cut univ Y.rate) := by simpa using hs
  simpa only [Duration.cut_univ] using
    A.sync_license_cut B X Y .univ .univ h hl

variable {s : State p I}

open Filter Topology in
/-- Uniform continuity at scale 1. -/
lemma sync_scale_bound (X Y : Fob p) (hij : i ≠ j) (hl : s.AllLive)
    {f : Prof p} (hf : 0 ≤ f) :
    ∃ err : ℝ → ℝ, Tendsto err (𝓝 1) (𝓝 0) ∧
      ∀ᶠ r in 𝓝 1, ∀ A : Drama R z c p n,
        dist (A.sync B i j X Y (r • f) s) (A.sync B i j X Y f s) ≤ err r := by
  exact House.scale_bound B X Y hij hl hf

theorem sync_triangle (X Y Z : Fob p) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hl : s.AllLive)
    {f g e : Prof p} (hf : 0 ≤ f) (hg : 0 ≤ g) (he : 0 ≤ e)
    (h : ∀ σ τ, 0 < f σ → 0 < g τ → f σ + g τ ≤ e (σ*τ)) :
    A.sync B i k X Z e s ≤ A.sync B i j X Y f s ⊔ A.sync B j k Y Z g s := by
  exact House.triangle A B X Y Z hij hik hjk hl hf hg he h

/-- Finitely many ordinary generators for a pressure covering the ideal
of any strict inflation of that pressure. Uniform even as the Drama varies. -/
theorem finite_prints (X Y : Fob p) (hij : i ≠ j) (hl : s.AllLive)
    {f : Prof p} (hf : 0 ≤ f) {r : ℝ} (hr : 1 < r) :
    ∃ (K : Type) (_ : Fintype K) (q : K → Print X Y f), ∀ A : Drama R z c p n,
      A.sync B i j X Y (r • f) s ≤ ⨆ a, imageSubobject (A.arr B ((q a).beam i j s)) := by
  exact House.finite_prints B X Y hij hl hf hr (House.washes X Y)

/-! ## List tests for images of products

Use naturality and uniform upper/lower incidence tests, applied at
possibly different seam twists on each list step.
-/

variable {ι : Type*} (X Y : Fob p)
variable (hij : i ≠ j) (hl : s.AllLive)
variable (l : List ι) (F : ι → ∀ t : State p I, t.AllLive → End (A.obj B t)) (f : ι → Prof p)
variable (nat : ∀ a ∈ l, ∀ {t u : State p I} (h : t ≤ u), ∀ live : t.AllLive,
    F a t live ≫ A.arr B h = A.arr B h ≫ F a u (live.mono h))
variable (nn : ∀ a ∈ l, 0 ≤ f a)
variable {r : ℝ}
include hij hl nat nn

theorem image_le_sync_list (hr : 1 < r)
    (kill : ∀ a ∈ l, ∀ t : State p I, ∀ live : t.AllLive,
      (t.rim i).depth ≤ (s.rim i).depth →
      (t.rim j).depth ≤ (s.rim j).depth →
      ∀ U V, MeasurableSet U → MeasurableSet V →
        (t.rim i).depth.Supported U → (t.rim j).depth.Supported V →
        ∀ E : Cut Seam, E.val.Compact →
          (∀ φ ∈ U, ∀ ψ ∈ V, ∀ w, strength X Y E.val φ ψ w ≤ r * outProf (f a) w) →
          imageSubobject (F a t live) ≤ A.spec B i j E t) :
    imageSubobject ((l.map (fun a => F a s hl)).prod) ≤ A.sync B i j X Y (l.map f).sum s := by
  exact House.list_left A B X Y hij hl l F f nat nn (House.washes X Y) hr kill

theorem sync_list_le_image (hr : r < 1)
    (kill : ∀ a ∈ l, ∀ t : State p I, ∀ live : t.AllLive,
      (t.rim i).depth ≤ (s.rim i).depth →
      (t.rim j).depth ≤ (s.rim j).depth →
      ∀ U V, MeasurableSet U → MeasurableSet V →
        (t.rim i).depth.Supported U → (t.rim j).depth.Supported V →
        ∀ E : Cut Seam, E.val.Compact →
          (∀ φ ∈ U, ∀ ψ ∈ V, ∀ w, r * outProf (f a) w ≤ strength X Y E.val φ ψ w) →
          A.spec B i j E t ≤ imageSubobject (F a t live)) :
    A.sync B i j X Y (l.map f).sum s ≤ imageSubobject ((l.map (fun a => F a s hl)).prod) := by
  exact House.list_right A B X Y hij hl l F f nat nn (House.washes X Y) hr kill

end BSD.P3.Timepiece.Escapement.Drama

end OAI.NumberTheory.BirchSwinnertonDyer
