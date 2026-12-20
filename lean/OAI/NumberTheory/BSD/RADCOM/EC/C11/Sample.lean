module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Code
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Dense
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Sections
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Division
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Cube
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Dense
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Rank

/-! Density and sampling, also after scalar extension. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

lemma dense_tor : M.Dense (Set.range tor) :=
  Curve.dense_of_infinite (Set.infinite_range_of_injective (fun _ _ h =>
    torpt_injective (by rw [← value_tor, ← value_tor, h])))

lemma dense_tors : (mp I).Dense (Set.range tors) := by
  apply (Space.Dense.pi (fun _ => dense_tor)).mono
  rintro _ ⟨p,hp,rfl⟩
  choose x hx using hp
  rw [← funext hx]
  exact ⟨x,rfl⟩

lemma evalTLin_bijective (L : Line M) : Function.Bijective (evalTLin L) := by
  refine ⟨?_,evalTLin_surjective L⟩
  rw [injective_iff_map_eq_zero]
  intro s hs
  refine Subtype.ext (dense_tor.eq_zero_value s.property ?_)
  rintro _ ⟨x,rfl⟩
  rw [value_tor]
  exact congrFun (congrArg Subtype.val hs) x

lemma evalTsLin_bijective (L : Line (mp I)) : Function.Bijective (evalTsLin L) := by
  refine ⟨?_,evalTsLin_surjective L⟩
  rw [injective_iff_map_eq_zero]
  intro s hs
  refine Subtype.ext (dense_tors.eq_zero_value s.property ?_)
  rintro _ ⟨x,rfl⟩
  rw [value_tors]
  exact congrFun (congrArg Subtype.val hs) x

variable {F : Type} [Field F] (φ : KB →+* F)

/-- Test point after scalar extension. -/
def basePoint (x : pt KB ⟶ X) : X.base φ (LR.self F) :=
  value (x.base φ)

lemma dense_test {α : Type*} {t : α → (pt KB ⟶ X)} (hd : X.Dense (Set.range t))
    {L : Line (X.base φ)} {s : (X.base φ).Fn} (hs : s ∈ L.sects)
    (hz : ∀ a, s (basePoint φ (t a)) = 0) : s = 0 := by
  refine (hd.base φ).eq_zero_value hs ?_
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  exact hz x

lemma basePoint_tor (x : Γ) :
    basePoint φ (tor x) = (Curve.aux.map φ x.val).toProj := by
  let := Curve.aux.smooth_map φ
  change value ((Curve.aux.points KB x.val).base φ) = _
  rw [Curve.base_points]
  exact Curve.value_points _

def Degree (L : Line (M.base φ)) (d : ℤ) : Prop :=
  let := Curve.aux.smooth_map φ
  ∃ a : Curve.aux.Point F, Line.HasDiv L d a

variable [CubeLaw] [Unary] [JetDivision]
variable {φ} {L : Line (M.base φ)} {d : ℤ} {S : Finset Γ}

lemma Degree.detect (h : Degree φ L d) (hS : d < S.card) :
    Function.Injective (fun s : L.sects => fun x : S => s.val (basePoint φ (tor x))) := by
  let := Curve.aux.smooth_map φ
  obtain ⟨_,ha⟩ := h
  simp_rw [basePoint_tor]
  exact ha.eval_injective _
    ((Curve.map_injective _ _).comp (Subtype.val_injective.comp Subtype.val_injective))
    (by simpa using hS)

lemma Degree.surj (h : Degree φ L d) (hS : (S.card : ℤ) < d) :
    Function.Surjective (fun s : L.sects => fun x : S => s.val (basePoint φ (tor x))) := by
  let := Curve.aux.smooth_map φ
  obtain ⟨_,ha⟩ := h
  simp_rw [basePoint_tor]
  exact ha.eval_surjective _
    ((Curve.map_injective _ _).comp (Subtype.val_injective.comp Subtype.val_injective))
    (by simpa using hS)

end OAI.NumberTheory.BSD.RADCOM.C11EC
