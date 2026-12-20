module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.GabberTheorem.Mo
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Open

/-!
# Charged bundles on opens
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry Scheme TB Matrix
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber
variable {X : Scheme.{0}}
variable {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

open CategoryTheory

variable {U V W : X.Opens}

abbrev inc (e : U ≤ V) := X.homOfLE e
lemma inc_ι (e : U ≤ V) : inc e ≫ V.ι = U.ι := X.homOfLE_ι e
lemma inc_comp (e : U ≤ V) (f : V ≤ W) : inc e ≫ inc f = inc (e.trans f) := X.homOfLE_homOfLE e f

abbrev Tw (U : X.Opens) := U.toScheme.TB

abbrev res (le : U ≤ V) (A : Tw V i) : Tw U i := A.pull (inc le)

lemma res_res (u : U ≤ V) (v : V ≤ W) (A : Tw W i) :
    res u (res v A) = res (u.trans v) A := by
  rw [res,res, ← pull_comp, inc_comp]

lemma res_self (A : Tw U i) : res le_rfl A = A := by
  rw [res,inc,X.homOfLE_rfl,pull_id]

abbrev band (g : X.Gerb) (U : X.Opens) := U.ι.gerbMap g

lemma res_band (u : U ≤ V) (g : X.Gerb) :
    (inc u).gerbMap (band g V) = band g U := by
  rw [band, ← Hom.gerbMap_comp,inc_ι]

variable {g : X.Gerb}

lemma charge_res (u : U ≤ V) {A : Tw V i} (h : A.Charge (band g V)) :
    (res u A).Charge (band g U) :=
  res_band u g ▸ h.pull (inc u)

def ExistsOn (g : X.Gerb) (U : X.Opens) : Prop :=
  ∃ (i : Type) (_ : Fintype i) (_ : DecidableEq i) (_ : Nonempty i),
    ∃ A : Tw U i, A.Charge (band g U)

lemma existsOn [Nonempty i] {A : Tw U i} (h : A.Charge (band g U)) :
    ExistsOn g U := ⟨_,_,_,inferInstance,A,h⟩

lemma ExistsOn.mono (h : ExistsOn g V) (u : U ≤ V) : ExistsOn g U :=
  let ⟨_,_,_,_,_,h⟩ := h
  existsOn (charge_res u h)

abbrev overlap₁ (U V : X.Opens) := res (i := i) (inf_le_left : U ⊓ V ≤ U)
abbrev overlap₂ (U V : X.Opens) := res (i := i) (inf_le_right : U ⊓ V ≤ V)

lemma rigidify (K : Tw W i)
    {A : Tw U i} (h : A.Charge (band g U))
    (iso : (overlap₁ U W A).Isomorphic (overlap₂ U W K)) :
    ∃ B : Tw U i, B.Charge (band g U) ∧
      ∀ (V) (u : V ≤ U) (w : V ≤ W), res u B = res w K := by
  obtain ⟨F,f⟩ := iso
  obtain ⟨G,e,rfl⟩ := R0.lift_isEquiv_open (inc inf_le_left) f.equiv
  let B := A.gauge e
  have eq : overlap₁ U W B = overlap₂ U W K := by
    rw [overlap₁,res,show B = _ from rfl,pull_gauge,gauge_eq_iff]
    exact f.hom
  exact ⟨B,h.gauge _,fun _ u w => by
    simpa only [overlap₁,overlap₂,res_res] using congrArg (res (le_inf u w)) eq⟩

lemma around_core [Nonempty i] {ι : Type} (U : ι → X.Opens)
    (K : Tw W i)
    (localB : ∀ a, ∃ A : Tw (U a) i, A.Charge (band g _) ∧
      (overlap₁ _ _ A).Isomorphic (overlap₂ _ _ K))
    (inter : ∀ a b, a ≠ b → U a ⊓ U b ≤ W) :
    ExistsOn g (⨆ a, U a) := by
  let j a := inc (le_iSup U a)
  have cov (x : (↑(⨆ a, U a) : Scheme)) : ∃ a, x ∈ Set.range (j a) := by
    obtain ⟨a,ha⟩ := TopologicalSpace.Opens.mem_iSup.mp (show x.val ∈ iSup U from x.property)
    exact ⟨a,⟨_,ha⟩,Subtype.ext (Scheme.homOfLE_apply ..)⟩
  choose B h agree using fun a =>
    (localB a).elim fun _ e => rigidify K e.1 e.2
  have compat (a b) : overlap₁ (U a) (U b) (B a) = overlap₂ (U a) (U b) (B b) := by
    obtain rfl|ne := eq_or_ne a b
    · rfl
    exact (agree a _ _ (inter a b ne)).trans (agree b _ _ (inter a b ne)).symm
  obtain ⟨A,eq⟩ := TB.glue j cov B fun a b => by
    obtain ⟨f,l,r⟩ := (isPullback_opens_inf_le (le_iSup U a) (le_iSup U b)).exists_lift
      _ _ Limits.pullback.condition
    rw [← l, ← r,pull_comp,pull_comp]
    exact congrArg (fun A => A.pull f) (compat a b)
  refine existsOn (A := A) (charge_etale (EtLocally.cover j cov fun a => ?_))
  rw [eq, show j a = inc _ from rfl,res_band]
  exact h a

lemma binary [Nonempty i] {A : Tw U i} {B : Tw V i}
    (ha : A.Charge (band g U)) (hb : B.Charge (band g V))
    (h : (overlap₁ _ _ A).Isomorphic (overlap₂ _ _ B)) :
    ExistsOn g (U ⊔ V) := by
  let d (b : Bool) := cond b U V
  refine (around_core d B ?_ ?_).mono (sup_le (le_iSup d true) (le_iSup d false))
  · rintro (_ | _)
    · exact ⟨B,hb,.refl _⟩
    · exact ⟨A,ha,h⟩
  · rintro (_ | _) (_ | _) ne
    · exact (ne rfl).elim
    · exact inf_le_left
    · exact inf_le_right
    · exact (ne rfl).elim

end OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber
