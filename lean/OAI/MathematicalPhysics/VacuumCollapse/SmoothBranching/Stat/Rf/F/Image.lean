module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Charge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Wave.SymbolAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Image of the system under geometric interpretation

This law of an Rf system says:

* Low and higher fields, read as linear operators on a state, have
  spatial parts exactly unpacking that state.
* Evaluate charges on these fields. The additions and time solves
  applied to the charges give exactly the unpacked evolution RHS for
  these spatial parts.
* This is on any real input with small lower fields (not just solutions).
* The additions in the exterior equations use a regularized Riesz transform.
  The Maxwell addition is left adjustable here, with a symbol condition
  that gives principal damping in the subsidiary equation.

We use Fourier array operations throughout (including to specify the
slots representing spatial derivatives).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Micro
open scoped FastFD

/-! ## Fields read on an input -/

section

variable (s : Sys I layout) (t : ℝ) (u : FSeq 3 I)

def lo : FSeq 3 (Idx Low) := s.L.op t u

def hi : FSeq 3 (Idx HighFields) :=
  ap (fun p : In₀ => p.2.h) (s.U₀.op t u)

def readFields (x : V 3) : In₁ :=
  let l := lo s t u
  let h := hi s t u
  ((vreal l x, fun i => vreal (vdiffOp i l) x, vreal h x),
    fun i => vreal (vdiffOp i h) x)

lemma vreal_lo (x : V 3) :
    vreal (lo s t u) x = dec (X := Low) (s.L.read t u x) := vreal_eq _ _

lemma vreal_hi (x : V 3) :
    vreal (hi s t u) x = (dec (X := In₀) (s.U₀.read t u x)).2.h := by
  have hl : Lin (fun p : In₀ => p.2.h) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  rw [hi, vreal_ap hl, vreal_eq]
  rfl

end

lemma lin_lowSpatial : Lin Low.spatial := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
lemma lin_highSpatial : Lin HighFields.spatial := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## Evolution -/

abbrev AddSlot := Rf.Slot (Idx HP) (Idx MaxA)

def rhoSym (i : Fin 3) (ξ : V 3) : ℂ :=
  Complex.I * ↑(ξ i / ell ξ)

/-- Regularized Riesz transform (sign i). -/
def rhoOp {J : Type} (i : Fin 3) : FOp 3 J J :=
  diagOp fun p => rhoSym i (freq p.1)

/-- Identification of a proposed evolution RHS `w` (after unweighting),
in terms of the charges. All the terms are increments; in particular
flux and force already have their background values subtracted. -/
structure ReadsAs
    (A : FOp 3 (Idx HP) (Idx MaxA)) (w : FSeq 3 I)
    (p : V 3 → Out₁) (r : V 3 → Out₀) : Prop where
  tractor :
    ap (fun v : State => v.1.I) w =
      -vhat (fun x => (p x).E 0) +
        (2 : ℝ) • ∑ i, rhoOp i (vhat (fun x => tail (p x).E i))
  conn :
    ap (fun v : State => v.1.U) w =
      -vhat (fun x => (p x).F.1) -
        (2 : ℝ) • ∑ i, rhoOp i (vhat (fun x => cross3 (Pi.single i 1) (p x).F.2))
  b :
    ap (fun v : State => v.2.b) w =
      vhat (fun x => tail (r x).G) +
        ∑ i, rhoOp i (vhat (fun x => long3 (Pi.single i 1) ((r x).G 0)))
  a :
    ap (fun v : State => v.2.a) w =
      -vhat (fun x => (r x).ea) + A (vhat (fun x => (r x).hp))
  potential :
    ap (fun v : State => v.1.potential) w = vhat (fun x => (p x).potential)
  momentum :
    ap (fun v : State => v.2.momentum) w =
      -vhat (fun x => (r x).force) -
        ∑ i, vdiffOp i (vhat (fun x => tail (p x).flux i))

/-- Recovering subsidiary flux from charge and temporal solve. -/
def restoreCharge (m : Mat 4 4) (i : Fin 3) (p : HP) :=
  tail (Wave.EAinv m 0 p) i
def restoreAdd (m : Mat 4 4) (i : Fin 3) (a : MaxA) :=
  tail (Wave.EAinv m a 0) i

def Damps (m : Mat 4 4) (ξ : V 3) (A : MatC HP MaxA) : Prop :=
  ∑ i, (Complex.I * ↑(ξ i)) •
    (mtx (restoreCharge m i) + mtx (restoreAdd m i) * A) = eucl ξ • 1

structure ImageAt (r : Response) (c : Canvas) (s : Sys I layout)
    (A : AddSlot) (δ : ℝ) (t : ℝ) : Prop where
  low (u) :
    ap Low.spatial (lo s t u) = ap Prod.fst (unweigh u)
  high (u) :
    ap HighFields.spatial (hi s t u) = ap Prod.snd (unweigh u)
  evolution (u) : vflipConj u = u → (∀ x, ‖vreal (lo s t u) x‖ ≤ δ) →
    let charges := fun x => c.chargeAt r (tx t x) (readFields s t u x)
    ReadsAs (A.op t) (unweigh (s.F t u)) (fun x => (charges x).1) (fun x => (charges x).2)
  damps (x ξ) : ξ ≠ 0 → Damps (c.slice t x).cof ξ (A.top t (x,ξ))

open Ultra

def Image (r : Response) (c : Hy Canvas) (s : Hy (Sys I layout)) : Prop :=
  ∃ (A : Hy AddSlot) (δ : Hy ℝ), SlotGood 0 A ∧ Ev (0 < δ) ∧ δ ≐[sharp] 1 ∧
    Ev (∀ t ∈ Set.Icc (0 : ℝ) 1, ImageAt r c s A δ t)

/-! ## Reading lemmas -/

lemma ImageAt.spatial {r c s A δ t} (h : ImageAt r c s A δ t) (u : FSeq 3 I) (x : V 3) :
    let l := vreal (lo s t u) x
    let v := vreal (hi s t u) x
    (l.spatial, v.spatial) = unpack u x := by
  dsimp only
  rw [unpack_eq, ← vreal_ap lin_lowSpatial, ← vreal_ap lin_highSpatial, h.low, h.high,
    vreal_ap lin_fst, vreal_ap lin_snd]

section

variable [Wave.FeedbackAPI]

lemma lin_restore (m) (i : Fin 3) : Lin (fun v : MaxA × HP => tail (Wave.EAinv m v.1 v.2) i) :=
  (lin_eval i.succ).comp (Wave.FeedbackAPI.linear_EAinv m)

lemma lin_restoreCharge (m i) : Lin (restoreCharge m i) := by
  have := (lin_restore m i).comp (lin_zero.pair lin_id)
  exact this

lemma lin_restoreAdd (m i) : Lin (restoreAdd m i) := by
  have := (lin_restore m i).comp (lin_id.pair lin_zero)
  exact this

lemma restore_sum (m i p a) :
    restoreCharge m i p + restoreAdd m i a = tail (Wave.EAinv m a p) i := by
  exact ((lin_restore m i).map_add (0,p) (a,0)).symm.trans (by
    simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add])

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ∞ω} {x : X}
  {m : X → Mat 4 4} (i : Fin 3)
  (dm : ContDiffAt ℝ k m x) (hm : TimeFrame (m x))
include dm hm

lemma cd_restore {p : X → HP} {a : X → MaxA}
    (dp : ContDiffAt ℝ k p x) (da : ContDiffAt ℝ k a x) :
    ContDiffAt ℝ k (fun z => tail (Wave.EAinv (m z) (a z) (p z)) i) x := by
  have := (lin_eval i.succ).cd ((Wave.FeedbackAPI.cd_EAinv _ _ hm).comp x (dm.prodMk (da.prodMk dp)))
  dsimp only [Function.comp_def] at this
  exact this

lemma cd_restoreCharge {p : X → HP} (dp : ContDiffAt ℝ k p x) :
    ContDiffAt ℝ k (fun z => restoreCharge (m z) i (p z)) x := by
  exact cd_restore i dm hm dp contDiffAt_const

lemma cd_restoreAdd {a : X → MaxA} (da : ContDiffAt ℝ k a x) :
    ContDiffAt ℝ k (fun z => restoreAdd (m z) i (a z)) x := by
  exact cd_restore i dm hm contDiffAt_const da

end

/-! ## Constant matrix operations -/

section

variable {J : Type}

lemma rhoOp_apply (i) (u : FSeq 3 J) (p) :
    rhoOp i u p = rhoSym i (freq p.1) * u p := rfl

lemma vecAt_rhoOp (i) (u : FSeq 3 J) (k) :
    vecAt k (rhoOp i u) = rhoSym i (freq k) • vecAt k u := rfl

lemma vecAt_vdiffOp (i) (u : FSeq 3 J) (k) :
    vecAt k (vdiffOp i u) = (Complex.I * ↑(freq k i)) • vecAt k u := rfl

lemma conj_rhoSym_neg (i) (ξ : V 3) : (starRingEnd ℂ) (rhoSym i (-ξ)) = rhoSym i ξ := by
  simp [rhoSym, ell_neg, neg_div]

lemma vflipConj_rhoOp (i) (u : FSeq 3 J) :
    vflipConj (rhoOp i u) = rhoOp i (vflipConj u) := by
  funext p
  simp only [vflipConj_apply, rhoOp_apply, freq_neg, map_mul, conj_rhoSym_neg]

variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

lemma vecAt_ap (f : X → Y) (u : FSeq 3 (Idx X)) (k) :
    vecAt k (ap f u) = mtx f *ᵥ vecAt k u := by
  rw [ap, vecAt_mmulOp]

lemma ap_rhoOp (f : X → Y) (i) (u : FSeq 3 (Idx X)) :
    ap f (rhoOp i u) = rhoOp i (ap f u) :=
  vecAt_ext fun _ => by rw [vecAt_ap, vecAt_rhoOp, vecAt_rhoOp, vecAt_ap, Matrix.mulVec_smul]

lemma ap_vdiffOp (f : X → Y) (i) (u : FSeq 3 (Idx X)) :
    ap f (vdiffOp i u) = vdiffOp i (ap f u) :=
  vecAt_ext fun _ => by rw [vecAt_ap, vecAt_vdiffOp, vecAt_vdiffOp, vecAt_ap, Matrix.mulVec_smul]

lemma ap_ap {g : Y → Z} (hg : Lin g) (f : X → Y) (u : FSeq 3 (Idx X)) :
    ap g (ap f u) = ap (fun x => g (f x)) u :=
  vecAt_ext fun _ => by rw [vecAt_ap, vecAt_ap, Matrix.mulVec_mulVec, mtx_mul hg, vecAt_ap]

lemma ap_id (u : FSeq 3 (Idx X)) : ap (fun x => x) u = u :=
  vecAt_ext fun _ => by rw [vecAt_ap, mtx_id, Matrix.one_mulVec]

lemma ap_zero (u : FSeq 3 (Idx X)) : ap (fun _ => (0 : Y)) u = 0 :=
  vecAt_ext fun _ => by rw [vecAt_ap, mtx_zero, Matrix.zero_mulVec, map_zero]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F
