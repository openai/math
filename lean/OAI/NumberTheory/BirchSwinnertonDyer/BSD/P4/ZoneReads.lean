module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WZone.ZoneSlice
public import Mathlib.Topology.Instances.ZMod
import OAI.NumberTheory.BirchSwinnertonDyer.Tag

/-!
# Finite dependence of tests

At sufficiently large Galois level, each atomic test is a function
of its key's color. Thus it passes on every fitting zone slice; for
any well-formed expression we get steady tests by slicing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 Filter

variable {I : Type} {F L : Level} {z : WZone I} {g h : I → GQ}

namespace WZone

@[simp] lemma below_pinColor (hl : F ≤ L) (v) (g : GQ) :
    Level.below hl (pinColor L v g) = pinColor F v g :=
  AbsPlace.below_res _ _

lemma Same.lower (hz : z.Same L g h) (hl : F ≤ L) : z.Same F g h := by
  cases z with
  | glob => trivial
  | pin => rw [same_pin] at *; simpa using congrArg (Level.below hl) hz
  | edge => rw [same_edge] at *; simpa only [Level.restr_res] using congrArg (Level.restr hl) hz

lemma continuous_pinColor (F) (v) : Continuous (pinColor F v) :=
  (AbsPlace.continuous_res _).comp
    (continuous_subtype_val.comp (continuous_id'.smul continuous_const))

lemma isClosed_same (F : Level) (z : WZone I) :
    IsClosed {x : (I → GQ) × (I → GQ) | z.Same F x.1 x.2} := by
  have ev (i : I) : Continuous (fun g : I → GQ => g i) := continuous_apply i
  cases z with
  | glob => exact isClosed_univ
  | pin i v =>
    have hc := (continuous_pinColor F v).comp (ev i)
    exact isClosed_eq (hc.comp continuous_fst) (hc.comp continuous_snd)
  | edge i j =>
    have hc := F.continuous_res.comp ((ev i).div' (ev j))
    exact isClosed_eq (hc.comp continuous_fst) (hc.comp continuous_snd)

-- Compare PlaceOver.exists_factors in OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sector.
lemma eventually_reads {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    {f : (I → GQ) → X} (hc : Continuous f)
    (hs : ∀ g h, (∀ F, z.Same F g h) → f g = f h) :
    ∀ᶠ F in atTop, ∀ g h, z.Same F g h → f g = f h := by
  have hk : IsCompact {x : (I → GQ) × (I → GQ) | f x.1 ≠ f x.2} :=
    ((isClosed_discrete {y : X × X | y.1 ≠ y.2}).preimage (hc.prodMap hc)).isCompact
  let U (F : Level) := {x : (I → GQ) × (I → GQ) | z.Same F x.1 x.2}ᶜ
  have hm : Monotone U := fun _ _ hl => Set.compl_subset_compl.mpr fun _ he => Same.lower he hl
  obtain ⟨F,hF⟩ := hk.elim_directed_cover U
    (fun F => (isClosed_same F z).isOpen_compl) (by
      intro x hx
      rw [Set.mem_iUnion]
      exact not_forall.mp (mt (hs _ _) hx)) hm.directed_le
  filter_upwards [eventually_ge_atTop F] with L hl g h hz
  by_contra he
  exact hF (a := (g,h)) he (hz.lower hl)

end WZone

lemma WKey.continuous_label (k : WKey I) : Continuous k.label := by
  cases k with
  | glob => exact continuous_const
  | pin => exact continuous_apply _
  | edge => exact (continuous_apply _).div' (continuous_apply _)

variable {p : Nat.Primes} {n : ℕ} {x y : Wrd I}

namespace WAtom

def ReadsAt (a : WAtom x y) (p : Nat.Primes) (n : ℕ) (F : Level) : Prop :=
  ∀ ⦃g h⦄, a.key.zone.Same F g h →
    a.testMat p n (a.key.label g) = a.testMat p n (a.key.label h)

variable {a : WAtom x y}

lemma WFAt.continuous_testLabel (ha : a.WFAt p) (n : ℕ) :
    Continuous (fun g => a.testMat p n (a.key.label g)) := by
  by_cases hk : a.key = .glob
  · simp [hk]; exact continuous_const
  exact continuous_matrix fun i j =>
    (PadicInt.continuous_toZModPow n).comp
      (((ha.cont hk).matrix_elem i j).comp a.key.continuous_label)

lemma WFAt.mat_eq_of_same (ha : a.WFAt p)
    (hs : ∀ F, a.key.zone.Same F g h) :
    a.mat p (a.key.label g) = a.mat p (a.key.label h) := by
  cases hk : a.key with
  | glob => rfl
  | pin i v s =>
    rw [hk] at hs
    have hp : g i • PlaceOver.origin v = h i • PlaceOver.origin v :=
      Subtype.ext (AbsPlace.ext hs)
    have hd : (g i)⁻¹ * h i ∈ v.decomp :=
      PlaceOver.smul_origin_eq_iff.mp (by rw [mul_smul, ← hp, inv_smul_smul])
    simpa using (ha.decomp i v s hk (g i) _ hd).symm
  | edge i j e =>
    rw [hk] at hs
    congr 1
    change g i / g j = h i / h j
    ext x
    obtain ⟨F,t,rfl⟩ := Level.exists_coe x
    rw [← Level.coe_res, ← Level.coe_res, (show F.res _ = F.res _ from hs F)]

lemma WFAt.eventually_readsAt (ha : a.WFAt p) (n : ℕ) :
    ∀ᶠ F in atTop, a.ReadsAt p n F :=
  WZone.eventually_reads (ha.continuous_testLabel n)
    (fun g h hs => by rw [testMat, testMat, ha.mat_eq_of_same hs])

lemma ReadsAt.steady (ha : a.ReadsAt p n F)
    (hk : z.Fits a.key) (hs : ∀ h, z.Labels h → a.key.zone.Same F h g) :
    a.Steady p n z g :=
  ⟨hk,fun h hh => ha (hs h hh)⟩

lemma ReadsAt.steady_slice (ha : a.ReadsAt p n F) (hk : z.Fits a.key) (g) :
    a.Steady p n (z.slice F g) g :=
  ha.steady (hk.of_le (z.slice_le F g))
    fun _ hh => ((WZone.labels_slice ..).mp hh).2.fits hk

end WAtom

namespace WOp

def ReadsAt (f : WOp x y) (p : Nat.Primes) (n : ℕ) (F : Level) : Prop :=
  f.All (fun a => a.ReadsAt p n F)

variable {f : WOp x y}

lemma WFAt.eventually_readsAt (hf : f.WFAt p) (n : ℕ) :
    ∀ᶠ F in atTop, f.ReadsAt p n F := by
  induction f with
  | atom => exact ((wfAt_atom ..).mp hf).eventually_readsAt n
  | id => exact Eventually.of_forall (fun _ => trivial)
  | comp f k ih jh =>
    obtain ⟨hf,hk⟩ := (wfAt_comp ..).mp hf
    exact (ih hf).and (jh hk)

lemma ReadsAt.steady_slice (hf : f.ReadsAt p n F)
    (hz : ∀ k ∈ f.keys, z.Fits k) (g) :
    f.Steady p n (z.slice F g) g := by
  rw [← all_keys] at hz
  exact All.imp ((all_and ..).mpr ⟨hf,hz⟩) fun _ ha => ha.1.steady_slice ha.2 g

end WOp
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
