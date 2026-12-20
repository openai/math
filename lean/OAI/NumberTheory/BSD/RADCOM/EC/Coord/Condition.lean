module

public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Frame
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Gauge

/-!
# Frame conditioning

We work with the canonical fiber gauges of `OAI.NumberTheory.BSD.RADCOM.EC.Metric`.
Our costs will typically be one above primes of good reduction
and small on the exponential scale of the problem elsewhere.

* `Frame.Loss`: conditioning factor.
* `Frame.ofSec`: to give a frame with projector identity.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Frame

open AG

variable {X Y : Space KB} {L : Line X} {M : Line Y} {ι κ : Type}

section Basis

variable [Fintype ι]

lemma synth_single [DecidableEq ι] (F : Frame X ι) (j : ι) (k : KB) :
    F.synth (Pi.single j k) = k • F.sec j := by
  simp [synth_apply, Pi.single_apply, ite_smul]

/-- Basis property of frame data (for some subspace, not specified here). -/
def Basis (F : Frame X ι) : Prop :=
  Function.LeftInverse F.coord F.synth

namespace Basis

variable {F : Frame X ι}

lemma coord_synth (h : F.Basis) (x : ι → KB) : F.coord (F.synth x) = x :=
  h x

lemma proj [DecidableEq ι] (h : F.Basis) : F.proj = 1 := by
  ext i j
  simpa only [proj_apply, synth_single, one_smul, Pi.single_apply, Matrix.one_apply]
    using congrFun (h.coord_synth (Pi.single j 1)) i

lemma injective_synth (h : F.Basis) : Function.Injective F.synth :=
  Function.LeftInverse.injective h

lemma over [X.GalStable] {K : NF} (h : F.Basis)
    (hs : ∀ i, (F.sec i).Over K) : F.Over K := by
  classical
  refine ⟨hs, fun i j => ?_⟩
  rw [h.proj, Matrix.one_apply]
  split <;> simp

lemma isFor (h : F.Basis) (hs : ∀ i, F.sec i ∈ L.sects)
    (hsurj : ∀ s ∈ L.sects, ∃ x, F.synth x = s) :
    F.For L :=
  ⟨hs, fun s hmem => by
    obtain ⟨_, rfl⟩ := hsurj s hmem
    rw [h.coord_synth]⟩

lemma for_of_finrank [fd : FiniteDimensional KB L.sects] (h : F.Basis)
    (hs : ∀ i, F.sec i ∈ L.sects)
    (hd : Module.finrank KB L.sects ≤ Fintype.card ι) :
    F.For L := by
  have le : LinearMap.range F.synth ≤ L.sects.restrictScalars KB := by
    rintro _ ⟨x, rfl⟩
    exact L.sects.sum_mem fun i _ => L.sects.smul_of_tower_mem _ (hs i)
  have : FiniteDimensional KB (L.sects.restrictScalars KB) := fd
  have heq := Submodule.eq_of_le_of_finrank_le le (by
    rw [LinearMap.finrank_range_of_inj h.injective_synth,
        Module.finrank_fintype_fun_eq_card]
    exact hd)
  exact h.isFor hs fun s hs =>
    (show s ∈ LinearMap.range F.synth by rw [heq]; exact hs)

end Basis

lemma basis_iff [DecidableEq ι] (F : Frame X ι) :
    F.Basis ↔ F.proj = 1 :=
  ⟨Basis.proj, fun h x => by rw [← proj_mulVec, h, Matrix.one_mulVec]⟩

@[no_expose]
def coordOfSec (s : ι → X.Fn) : X.Fn →ₗ[KB] ι → KB :=
  Classical.epsilon fun g => g.comp (Frame.mk s 0).synth = LinearMap.id

/-- Choose coordinate functionals for a basis. -/
def ofSec (s : ι → X.Fn) : Frame X ι :=
  ⟨s, coordOfSec s⟩

@[simp] lemma ofSec_sec (s : ι → X.Fn) : (ofSec s).sec = s := rfl

lemma basis_of_injective {s : ι → X.Fn} (h : Function.Injective (ofSec s).synth) :
    (ofSec s).Basis := by
  have hinv := LinearMap.exists_leftInverse_of_injective
    (Frame.mk s 0).synth (LinearMap.ker_eq_bot.mpr h)
  exact DFunLike.congr_fun (Classical.epsilon_spec hinv)

lemma basis_of_linearIndependent {s : ι → X.Fn} (h : LinearIndependent KB s) :
    (ofSec s).Basis :=
  basis_of_injective (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
    fun x hx => funext (Fintype.linearIndependent_iff.mp h x hx)))

end Basis

variable [X.Group] [Y.Group] {r : RP}

/-- Conditioning with loss factor C at v. -/
structure Loss (F : Frame X ι) (v : Abs r) (L : Line X) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  sec (i : ι) (x) : L.size v (F.sec i) x ≤ C
  coord ⦃s⦄ : s ∈ L.sects → ∀ {B}, (∀ x, L.size v s x ≤ B) →
    ∀ i, v.abs (F.coord s i) ≤ C * B

namespace Loss

variable {F : Frame X ι} {G : Frame Y κ} {v : Abs r} {C D : ℝ}

lemma mono (h : F.Loss v L C) (hle : C ≤ D) :
    F.Loss v L D where
  nonneg := h.nonneg.trans hle
  sec i x := (h.sec i x).trans hle
  coord _ hs _ hb i := (h.coord hs hb i).trans <| mul_le_mul_of_nonneg_right hle
    ((L.size_nonneg ..).trans (hb 0))

lemma synth [Fintype ι] (h : F.Loss v L C) {B : ℝ} (hB : 0 ≤ B)
    {a : ι → KB} (ha : ∀ i, v.abs (a i) ≤ B) (x) :
    L.size v (F.synth a) x ≤ archLoss r (Fintype.card ι) * (B * C) := by
  refine L.size_sum_le Finset.univ (mul_nonneg hB h.nonneg) fun i _ => ?_
  rw [Line.size_smul]
  exact mul_le_mul (ha i) (h.sec i x) (L.size_nonneg ..) hB

lemma proj [Fintype ι] (h : F.Loss v L C) (hF : F.For L) (i j : ι) :
    v.abs (F.proj i j) ≤ C * C :=
  h.coord (hF.sec_mem j) (h.sec j) i

lemma mat [Fintype ι] (h : F.Loss v L C) (hF : F.For L) (k : G.Loss v M D)
    {f : X.Fn →ₗ[KB] Y.Fn}
    (hf : ∀ s ∈ L.sects, f s ∈ M.sects) {B : ℝ}
    (hb : ∀ s ∈ L.sects, (∀ x, L.size v s x ≤ C) →
      ∀ y, M.size v (f s) y ≤ B) (i j) :
    v.abs (F.mat G f i j) ≤ D * B :=
  k.coord (hf _ (hF.sec_mem j)) (hb _ (hF.sec_mem j) (h.sec j)) i

end Loss

end OAI.NumberTheory.BSD.RADCOM.Frame
