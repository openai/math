module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PhysicalEmit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.OrdinaryRate
public import OAI.NumberTheory.Langlands.Digit.OrdinaryAPI

/-!
# Ordinary digit model: emitter lattice and grades
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit EN Lab Function Filter

namespace OrdinaryModel.Valid

variable {o : OrdFrame} {p : Nat.Primes} {G : Geo o.kit} {M : OrdinaryModel o p G} {w : ℝ}
    (m : M.Valid w) (D E : o.replica)
    [∀ i, PPower p (D.seq i)] [∀ i, PPower p (E.seq i)] [Digit.API]

local notation "DE" => (fun i => D.seq i × E.seq i)
local notation "send" => D.obj.lab.Reps E.obj.lab

variable {f : ∀ i, D.seq i →+ E.seq i} {g : Map D.obj.lab E.obj.lab}

local notation "σf" => (fun i => AddEquiv.toAddMonoidHom (addRightEquiv (f i)))

section
omit [∀ i, PPower p (D.seq i)] [∀ i, PPower p (E.seq i)] [Digit.API]

lemma reps_shear (hf : send g (fun i => f i)) :
    (D.prod E).obj.lab.Reps (D.prod E).obj.lab (shear E.obj g) (fun i => σf i) := by
  intro x
  refine Prod.ext rfl ?_
  change E.cls (fun i => (x i).2) + g (D.obj.lab.cls (fun i => (x i).1)) = _
  rw [hf]
  exact (E.cls_add _ _).symm

lemma surj_shear : ∀ᶠ i in o.U.f, Surjective (σf i) :=
  Eventually.of_forall fun i => (addRightEquiv (f i)).surjective

end

include m

omit [Digit.API] in
lemma push_shear (hf : send g (fun i => f i)) {W : OShell p DE} (h : o.digitScale.Valid W) :
    M.read (D.prod E) (W.project σf) =
      push (shear E.obj g) (M.read (D.prod E) W) := by
  exact m.project (D.prod E) (D.prod E) σf _ (reps_shear D E hf)
    (Eventually.of_forall fun i => (addRightEquiv (f i)).bijective) h

variable {U : OShell p (fun i => D.seq i)} {V : OShell p (fun i => E.seq i)}

lemma emit_iff_shear (hf : send g (fun i => f i))
    (hU : o.digitScale.Valid U) (hV : o.digitScale.Valid V) :
    Emit E.obj g (M.read D U) (M.read E V) ↔
      (o.digit p (D.prod E)).gap ((U.direct V).project σf) (U.direct V) = 0 := by
  rw [Emit, ← m.direct D E hU hV]
  have hW := hU.direct hV
  exact (m.laws _).fixed_iff m.pos _ hW (hW.project (surj_shear D E)) (m.push_shear D E hf hW)

/-- Shear emission by eventually pointwise inclusion. -/
lemma emit (hf : send g (fun i => f i)) (hU : o.digitScale.Valid U) (hV : o.digitScale.Valid V)
    (hl : ∀ᶠ i in o.U.f, ∀ t ∈ slit p, U.project f i t ≤ V i t) :
    Emit E.obj g (M.read D U) (M.read E V) := by
  have hW := hU.direct hV
  rw [m.emit_iff_shear D E hf hU hV]
  apply Scale.gap_zero_of_le (hW.project (surj_shear D E)) hW
  refine hl.mono fun i hi t ht => ?_
  rw [← sup_eq_right]
  have he := sup_project_shear (f := f i) (σ := σf i) (fun _ _ => rfl) (U i) (V i)
  have hs := congrFun he t
  erw [Pi.sup_apply, direct_apply, direct_apply, Pi.sup_apply, sup_eq_right.mpr (hi t ht)] at hs
  exact hs

theorem emulates : Emulates w D.obj (o.digit p D) (M.read D) where
  toOnDigit := m.laws D
  pos := m.pos
  emit {U V} hU hV := by
    refine (m.emit_iff_shear D D (f := fun i => AddMonoidHom.id (D.seq i))
      (fun _ => rfl) hU hV).trans ?_
    have e := Scale.gap_project_shear hU hV
      (σ := fun i => (addRightEquiv (AddMonoidHom.id (D.seq i))).toAddMonoidHom)
      (Eventually.of_forall fun _ _ _ => rfl)
    exact ⟨fun a => e.symm.trans a, fun a => e.trans a⟩

lemma em_direct (hU : o.digitScale.Valid U) (hV : o.digitScale.Valid V) :
    (m.emulates (D.prod E)).em (hU.direct hV) =
      ((m.emulates D).em hU).pair ((m.emulates E).em hV) :=
  Em.ext (m.direct D E hU hV)

variable [EmCore G] [∀ (D : ALab o.kit), BTMetric (Em G D)]

/-- The read of the shear lattice meets the original pair as predicted. -/
private lemma shear_meet (hf : send g (fun i => f i)) (hg : ∀ᶠ i in o.U.f, Surjective (f i))
    (hU : o.digitScale.Valid U) (hV : o.digitScale.Valid V) :
    ∃ y : Em G (D.prod E).obj,
      let x := (m.emulates D).em hU
      let z := (m.emulates E).em hV
      y.state = push (shear E.obj g) (x.pair z).state ∧
      y ⊓ x.pair z = x.pair ((m.emulates E).em (hU.project hg) ⊓ z) := by
  have hW := hU.direct hV
  refine ⟨(m.emulates (D.prod E)).em (hW.project (surj_shear D E (f := f))), ?_⟩
  dsimp only
  rw [← m.em_direct D E hU hV]
  refine ⟨m.push_shear D E hf hW, ?_⟩
  rw [← Emulates.em_sup, ← Emulates.em_sup,
    ← m.em_direct D E hU ((hU.project hg).sup hV)]
  refine Em.ext (congrArg (M.read _) (funext fun i => ?_))
  exact sup_project_shear (f := f i) (σ := σf i) (fun _ _ => rfl) (U i) (V i)

variable {D} {A Q : o.replica}
    [∀ i, PPower p (A.seq i)] [∀ i, PPower p (Q.seq i)]
    {a : ∀ i, A.seq i →+ D.seq i} {b : ∀ i, D.seq i →+ Q.seq i}

theorem grades (F : ALab.Flag A.obj D.obj Q.obj)
    (ha : A.obj.lab.Reps D.obj.lab F.i (fun i => a i))
    (hb : D.obj.lab.Reps Q.obj.lab F.p (fun i => b i))
    (hi : ∀ᶠ i in o.U.f, Injective (a i)) (he : ∀ᶠ i in o.U.f, Exact (a i) (b i))
    (hp : ∀ᶠ i in o.U.f, Surjective (b i)) (hU : o.digitScale.Valid U) :
    F.ker (M.read D U) = M.read A (U.restrict a) ∧
    F.quot (M.read D U) = M.read Q (U.project b) := by
  have hv := hU.restrict hi
  have hu := hU.project hp
  apply meter_grade F ((m.emulates D).em hU) ((m.emulates A).em hv) ((m.emulates Q).em hu)
  · exact m.emit D Q hb hU hu (.of_forall fun _ _ _ => le_rfl)
  · exact m.emit A D ha hv hU (.of_forall fun _ _ _ => Submodule.map_comap_le _ _)
  · simp only [Emulates.state_em]
    rw [(m.laws D).lon hU, (m.laws Q).lon hu, (m.laws A).lon hv, ← mul_add]
    exact congrArg (w * ·) (Scale.cost_exact hU hi he hp).symm
  · intro t
    let g := o.digit p Q
    have h : (m.emulates Q).em (g.valid_delta t g.valid_std) = Em.c G Q.obj t :=
      Em.ext ((m.laws Q).anchor t)
    rw [← h]
    exact m.shear_meet D Q hb hp hU _

end OrdinaryModel.Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
