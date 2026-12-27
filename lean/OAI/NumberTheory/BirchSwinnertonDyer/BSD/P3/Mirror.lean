module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Early

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.AdjugateOrdinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Adjust

/-!
# Calibration by origin: local tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open _root_.CategoryTheory CategoryTheory MeasureTheory Filter Set TopologicalSpace
open Common.Hodge SharedCat P2 Origin
open scoped ENNReal NNReal Cut
variable {p : Nat.Primes}

abbrev SpinTuple (p : Nat.Primes) :=
  Icc 0 (Phase.period p) × PhasePlace p × Gp p


namespace SpinTuple
open Phase
open scoped LocalNorm

def phase (x : SpinTuple p) : Phase p :=
  Phase.of p ⟨x.1.val,x.2.1.transport * (ratPlace p).loc x.2.2⁻¹⟩

lemma continuous_phase : Continuous (phase (p := p)) := by
  have h : Continuous (fun x : SpinTuple p => (x.1.val,x.2.1.transport * (ratPlace p).loc x.2.2⁻¹)) := by fun_prop
  exact Phase.continuous_of.comp (TimeType.homeo.symm.continuous.comp h)

@[simp]
lemma place (x : SpinTuple p) : x.phase.place = x.2.1 := by
  apply Subtype.ext
  apply AbsPlace.ext_abs
  intro a
  have hw := Phase.place_abs (p := p) ⟨0,x.2.1.transport⟩ a
  rw [PhasePlace.place_transport] at hw
  rw [phase,hw,Phase.place_abs]
  simp only [mul_inv_rev, map_inv, inv_inv, AlgEquiv.mul_apply]
  apply (ratPlace p).mem_decomp_iff.mp
  exact ⟨_,rfl⟩

lemma time (x : SpinTuple p) (h : x.phase.time ≠ 0) :
    x.phase.time = x.1.val := by
  rcases x.1.2.2.lt_or_eq with ht|ht
  · exact Phase.time_of_eq ⟨x.1.2.1, ht⟩
  · simp [phase,Phase.time_of,ht] at h
    exact (h (by simpa using toIcoMod_add_right (period_pos p) 0 0)).elim



lemma residue (x : SpinTuple p) (h : x.phase.time ≠ 0) (a : k0 p) :
    x.2.2 • (x.phase.adjust • a) = a := by
  let y : TimeAxis := ⟨x.1.val,x.2.1.transport * (ratPlace p).loc x.2.2⁻¹⟩
  have hy : y.t ∈ Ico 0 (0 + period p) := by
    change x.1.val ∈ _
    rw [← x.time h,zero_add]
    exact time_mem _
  have hz : x.phase.rep.t ∈ Ico 0 (0 + period p) := by rw [rep_t,zero_add]; exact time_mem _
  have hloc : (ratPlace p).loc (x.2.2 * x.phase.adjust) ∈ (ratPlace p).inertia := by
    convert ((of_eq_on hy hz).mp (of_rep _).symm).2 using 1
    simp [loc_adjust,y,mul_assoc]
  obtain ⟨τ,hτ,e⟩ := hloc
  have eq := (ratPlace p).isClosedEmbedding_loc.injective e
  subst τ
  change x.2.2 * x.phase.adjust ∈ localInertia ℚ_[p] at hτ
  rw [← ker_residueGal,MonoidHom.mem_ker] at hτ
  rw [← mul_smul]
  exact DFunLike.congr_fun hτ a

/-- Workspace of a test: phases all of whose lifts are good. -/
def room (U : Set (SpinTuple p)) : Set (Phase p) := (phase '' Uᶜ)ᶜ

lemma isOpen_room {U : Set (SpinTuple p)} (h : IsOpen U) : IsOpen (room U) :=
  (h.isClosed_compl.isCompact.image continuous_phase).isClosed.isOpen_compl

lemma mem_room {U : Set (SpinTuple p)} {q} : q ∈ room U ↔ ∀ x, phase x = q → x ∈ U := by
  constructor
  · exact fun h x e => by_contra fun bad => h ⟨x,bad,e⟩
  · rintro h ⟨x,bad,e⟩; exact bad (h x e)


lemma ae_time_ne (t : ℝ) : ∀ᵐ q : Phase p, q.time ≠ t :=
  measurePreserving_time.quasiMeasurePreserving.ae (p := (· ≠ t)) (by simp [ae_iff])

lemma isClopen_smul (x y : k0 p) :
    IsClopen {τ : Gp p | τ • x = y} := by
  let : TopologicalSpace (k0 p) := ⊥
  let : DiscreteTopology (k0 p) := ⟨rfl⟩
  have : ContinuousSMul (Gp p) (k0 p) := LocalRes.continuousSMul ℚ_[p]
  have h : Continuous (fun τ : Gp p => τ • x) := by fun_prop
  exact (isClopen_discrete ({y} : Set (k0 p))).preimage h

end SpinTuple

namespace Mirror
open Phase SpinTuple

variable {R : Realization} [R.World] {n : ℕ}
variable {B : AxBlock ℝ (Option Unit)} {U : Set (SpinTuple p)}

variable {S : Type*} [Ring S]
variable {X Z : WindowActions p S}

structure Toss (U : Set (SpinTuple p)) (X Z : WindowActions p S) (t : Set ℝ)
    (w : Clopens (PhasePlace p)) : Prop where
  joint : X.Joint Z
  event (s : Set ℝ) (v : Clopens (PhasePlace p)) (tests) :
    (OrbitTest.mk s t v w tests).eval X Z ≠ 0 →
    ∃ x ∈ U, x.1.val ∈ closure s ∧ x.2.1 ∈ v ∧ ∀ y ∈ tests, x.2.2 • y.1 = y.2


open Refinement Track
open scoped RootOrder

def Pass (U : Set (SpinTuple p)) (T : Poly p) : Prop :=
  ∀ {S : Type 1} [Ring S] {X Z : WindowActions p S} {t w}, Toss U X Z t w →
    Z.band t w * eval X Z.t T = 0

lemma Pass.localTest {T} (h : Pass U T) :
    LocalTest R n T B (room U) := by
  intro d E he ℓ b hb qs lx lz X Z
  have ij : Twins (some ()) none := ⟨by simp, by rintro (_|_) <;> simp⟩
  refine h (X := X) (Z := Z) (t := b.times) (w := b.places) ⟨⟨?_,?_,?_⟩,?_⟩
  · exact (R.broadcast p n B _ rfl).laws.map _
  · exact (R.broadcast p n B _ rfl).laws.map _
  · intro i j
    simp only [X,Z,WindowActions.map_eval]
    exact R.window_comm p n B ij.ne i j _ lx lz
  · intro s v tests hne
    obtain ⟨a,ha,c,hc,i,hi,j,hj,σ,hw,label,hlabel,eq⟩ :=
      R.orbit p n B ij he qs (QSlot.killed _ (by simp [qs,triple])) lx lz _ hne
    have ha' : a ∈ Icc 0 (period p) :=
      closure_minimal (inter_subset_right.trans Ico_subset_Icc_self) isClosed_Icc ha
    let x : SpinTuple p := (⟨a,ha'⟩,i,σ)
    exact ⟨x, mem_room.mp (hb label hlabel (read (c,j))
        ⟨(c,j),⟨closure_mono inter_subset_left hc,hj⟩,rfl⟩) x eq,
      closure_mono inter_subset_left ha,hi,hw⟩

def clockPoly (s : Set ℝ) : Poly p := FreeRing.of (.inl (.time s))
def placePoly (v : Clopens (PhasePlace p)) : Poly p := FreeRing.of (.inl (.place v))
def tag (x : k0 p) : AInf p := algebraMap _ _ (WittVector.teichmuller p x)
def resPoly (x y : k0 p) : Poly p :=
  FreeRing.of (.inl (.t (tag x))) - FreeRing.of (.inr (tag y))

lemma eval_clock (κ : AInf p →+* S) (s) :
    eval X κ (clockPoly s) = X.time s := eval_key ..
lemma eval_place (κ : AInf p →+* S) (v) :
    eval X κ (placePoly v) = X.place v := eval_key ..
lemma eval_res (κ : AInf p →+* S) (x y) :
    eval X κ (resPoly x y) = X.t (tag x) - κ (tag y) := by
  rw [resPoly,map_sub,eval_key,eval_witt]
  rfl

lemma pass_clock (s : Set ℝ) :
    Pass {x : SpinTuple p | x.1.val ∉ closure s} (clockPoly s) := by
  intro S _ X Z t w h
  rw [eval_clock, (h.joint.symm.clear_band _ _ |>.time _).eq]
  by_contra ne
  obtain ⟨x,hx,hh,-⟩ := h.event s ⊤ ∅ (by
    simpa [OrbitTest.eval,OrbitTest.bands,WindowActions.band,h.joint.left.place_top])
  exact hx hh

lemma pass_place (v : Clopens (PhasePlace p)) :
    Pass {x : SpinTuple p | x.2.1 ∉ v} (placePoly v) := by
  intro S _ X Z t w h
  rw [eval_place, (h.joint.symm.clear_band _ _ |>.place _).eq]
  by_contra ne
  obtain ⟨x,hx,-,hh,-⟩ := h.event univ v ∅ (by
    simpa [OrbitTest.eval,OrbitTest.bands,WindowActions.band])
  exact hx hh

lemma pass_res (r s : k0 p) :
    Pass {x : SpinTuple p | x.2.2 • r = s} (resPoly r s) := by
  intro S _ X Z t w h
  let := ZMod.algebra (k0 p) p
  rw [eval_res,mul_sub, (h.joint.symm.clear_band _ _ |>.t _).eq,
    (h.joint.right.clear_band _ _ |>.t _).eq, sub_eq_zero]
  apply (Residue.eq_mul_iff h.joint.residue_comm r s _).mp
  have aux y (hne : y ≠ s) :
      Residue.eq X.residue Z.residue r y * Z.band t w = 0 := by
    by_contra ne
    obtain ⟨x,hx,-,-,hh⟩ := h.event univ ⊤ {(r,y)} (by
      simp [OrbitTest.eval,OrbitTest.bands,WindowActions.band,h.joint.left.place_top,
        Residue.tests]; exact ne)
    exact hne ((hh (r,y) (by simp)).symm.trans hx)
  have z := congrArg (· * Z.band t w) (Residue.sum_eq X.residue Z.residue r)
  rw [Finset.sum_mul,Finset.sum_eq_single s (fun y _ h => aux y h), one_mul] at z
  · exact z
  · intro hs; rw [Residue.eq_zero _ _ hs,zero_mul]

end Mirror
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
