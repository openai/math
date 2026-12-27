module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MHSCompact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Reedy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Wrap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Project

/-!
# Mixed Hodge structure on diagrams

Over the complex numbers we descend from diagrams with good
compactifications. Indeed, diagrams admit such lifts; arrows admit
lifts after refining the source; strictness ensures a refinement
identifies structures.

For a general complex point of the base, apply to base change to
the complex numbers. Thus we have strict compatibility with all
changes of base.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

open Function

namespace Dia

variable {R S : Type} [CommRing R] [CommRing S]
  {D E : Dia (QP R)} {k : ℤ} {r s : R →+* ℂ}

section Descent

private lemma pt_pre {L : Dia (QP R)} (g : E.Hom L k) (f : D ⟶ᵈ E) (r : R →+* ℂ) :
    (g.pre f).pt r = (g.pt r).pre (f.pt r) :=
  Hom.ext (DMat.map_seq ..)

theorem compactMH_open {X Y : Dia (SNC ℂ)}
    (f : X.inside.Hom Y.inside k) :
    Y.compactMH.Into X.compactMH ((f.pt (.id ℂ)).B ℂ) := by
  obtain ⟨C,r,g,⟨e,he⟩,h⟩ := f.reedy
  have hi : Injective ((r.inside.pt (.id ℂ)).B ℂ) := by
    rw [he]
    exact ((e.pt (.id ℂ)).ev_bijective (Sing ℂ)).1
  refine ((r.compactMH_pull.strict X.compactMH_good C.compactMH_good
    (_root_.map_add _)).reflects hi).cancel ?_
  refine g.compactMH_pull.congr fun x => ?_
  rw [← h, pt_pre, Hom.B, Hom.ev_pre]
  rfl

private def Descends (X : Dia (QP ℂ)) (m : ((X.pt (.id ℂ)).B ℂ).MH) : Prop :=
  ∀ C : Dia (SNC ℂ),
  (∀ f : C.inside ⟶ᵈ X, m.Into C.compactMH ((f.pt (.id ℂ)).B ℂ)) ∧
  (∀ g : X ⟶ᵈ C.inside, C.compactMH.Into m ((g.pt (.id ℂ)).B ℂ))

private lemma descends (X : Dia (QP ℂ)) : ∃ m, Descends X m := by
  induction X using inside_induction with
  | _ Y => exact ⟨Y.compactMH, fun _ => ⟨compactMH_open, compactMH_open⟩⟩

private noncomputable opaque descent (X : Dia (QP ℂ)) :
    {m // Descends X m} :=
  ⟨(descends X).choose, (descends X).choose_spec⟩

/-- Descended mixed Hodge structure over the complex numbers.
Normally use `MH`, which reduces to this in the identity case. -/
def rootMH (X : Dia (QP ℂ)) : ((X.pt (.id ℂ)).B ℂ).MH :=
  (descent X).1

lemma rootMH_inside (C : Dia (SNC ℂ)) :
    C.inside.rootMH = C.compactMH := by
  have h := (descent C.inside).2 C
  have h₁ := h.1 C.inside.id
  have h₂ := h.2 C.inside.id
  simp only [Hom.pt, Hom.B, Hom.map_id, Hom.ev_id] at h₁ h₂
  exact DG.MH.hodge_injective (Hodge.ext_of_into h₁ h₂)

private def Properties (S : Dia TopCat.{0}) (m : (S.B ℂ).MH) : Prop :=
  m.Good ∧ m.Into m.swap (S.extB (starRingEnd ℂ)) ∧ m.F 0 = ⊤ ∧ m.G 0 = ⊤

private lemma root_props (X : Dia (QP ℂ)) : Properties _ X.rootMH := by
  induction X using inside_induction with
  | _ C =>
    rw [rootMH_inside]
    exact ⟨C.compactMH_good, C.compactMH_real, C.compactMH_f_top, C.compactMH_g_top⟩

private lemma root_pull {X Y : Dia (QP ℂ)} (f : X.Hom Y k) :
    Y.rootMH.Into X.rootMH ((f.pt (.id ℂ)).B ℂ) := by
  induction X using inside_induction
  induction Y using inside_induction
  rw [rootMH_inside, rootMH_inside]
  exact compactMH_open f

private lemma root_product (X Y : Dia (QP ℂ)) :
    X.rootMH.Product Y.rootMH (X.tensor Y).rootMH
      (X.ptCup Y (.id ℂ) ℂ) := by
  induction X using inside_induction
  induction Y using inside_induction
  rename_i C D
  rw [rootMH_inside, rootMH_inside]
  change C.compactMH.Product D.compactMH (C.tensor D).inside.rootMH _
  rw [rootMH_inside]
  exact C.compactMH_product D

private lemma root_vertex (X : QP ℂ) :
    (of X).rootMH.Bounds ∧ (X.Proj → (of X).rootMH.ProjBound) := by
  obtain ⟨K⟩ := (inferInstance : Nonempty X.Wrap)
  change (of K.snc).inside.rootMH.Bounds ∧
    (X.Proj → (of K.snc).inside.rootMH.ProjBound)
  rw [rootMH_inside]
  exact ⟨compactMH_bounds K.snc, compactMH_projBound K.snc⟩

end Descent

/-- Mixed Hodge structure on Betti cohomology. -/
@[expose, instance_reducible]
def MH (D : Dia (QP R)) (r : R →+* ℂ) : ((D.pt r).B ℂ).MH :=
  (D.bc r).rootMH

abbrev MHS (D : Dia (QP R)) (r : R →+* ℂ) : Hodge ((D.pt r).B ℂ) :=
  (D.MH r).hodge

theorem MH_bc (D : Dia (QP R)) (a : R →+* S) (b : S →+* ℂ) :
    (D.bc a).MH b = D.MH (b.comp a) := rfl

theorem MH_inside₀ (C : Dia (SNC ℂ)) :
    C.inside.MH (.id ℂ) = C.compactMH :=
  C.rootMH_inside

theorem MH_inside (C : Dia (SNC R)) (r : R →+* ℂ) :
    C.inside.MH r = (C.cbc r).compactMH :=
  (C.cbc r).rootMH_inside

theorem Hom.MH_pull (f : D.Hom E k) (r : R →+* ℂ) :
    (E.MH r).Into (D.MH r) ((f.pt r).B ℂ) :=
  root_pull (f.bc r)

section

variable (D E : Dia (QP R)) (r : R →+* ℂ)

private lemma mh_props : Properties _ (D.MH r) :=
  root_props (D.bc r)

theorem MH_good : (D.MH r).Good := (D.mh_props r).1

theorem MH_real : (D.MH r).Into (D.MH r).swap ((D.pt r).extB (starRingEnd ℂ)) :=
  (D.mh_props r).2.1

theorem MH_f_top : (D.MH r).F 0 = ⊤ := (D.mh_props r).2.2.1

theorem MH_g_top : (D.MH r).G 0 = ⊤ := (D.mh_props r).2.2.2

theorem MH_product :
    (D.MH r).Product (E.MH r) ((D.tensor E).MH r) (D.ptCup E r ℂ) := by
  have h := root_product (D.bc r) (E.bc r)
  rw [ptCup_bc] at h -- reduces strictness check
  exact h

end

theorem Hom.MH_strict (f : D.Hom E k) (r : R →+* ℂ) :
    (E.MHS r).Strict (D.MHS r) ((f.pt r).B ℂ) :=
  (f.MH_pull r).strict (E.MH_good r) (D.MH_good r) (_root_.map_add _)

theorem MH_ptTransport (D : Dia (QP R)) (h : r = s) :
    (D.MH s).Into (D.MH r) ((D.ptTransport h).hom.B ℂ) := by
  subst s
  rw [ptTransport_rfl]
  change (D.MH r).Into _ ((D.pt r).id.ev (Sing ℂ))
  rw [Hom.ev_id]
  exact (D.MHS r).into_id

end Dia

namespace QP

open Sing

variable {R S : Type} [CommRing R] [CommRing S]
  {X Y : QP R} {k : ℤ} {r s : R →+* ℂ}

abbrev MH (X : QP R) (r : R →+* ℂ) : (Betti (X.pt r) ℂ).MH :=
  (Dia.of X).MH r

abbrev MHS (X : QP R) (r : R →+* ℂ) : Hodge (Betti (X.pt r) ℂ) :=
  (X.MH r).hodge

theorem MH_bc (X : QP R) (a : R →+* S) (b : S →+* ℂ) :
    (X.bc a).MH b = X.MH (b.comp a) := rfl

theorem MH_pull (u : X ⟶ Y) (r : R →+* ℂ) :
    (Y.MH r).Into (X.MH r) (bPull (u.pt r).hom.continuous ℂ) :=
  (Dia.ofHom u).MH_pull r

variable (X : QP R) (r : R →+* ℂ)

theorem MH_good : (X.MH r).Good := (Dia.of X).MH_good r

theorem MH_real :
    (X.MH r).Into (X.MH r).swap (bCoeff _ (starRingEnd ℂ).toAddMonoidHom) :=
  (Dia.of X).MH_real r

theorem MH_product :
    (X.MH r).Product (X.MH r) (X.MH r) (bCup (X.pt r) ℂ) :=
  ((Dia.MH_product (.of X) (.of X) r).post
    ((Dia.ofHom (ProdCat.diag X) ≫ᵈ (Dia.ofProd X X).inv).MH_pull r)).congr
    (Dia.diag_cupAlong X (ptFunctor r) ℂ)

private theorem mh_vertex :
    (X.MH r).Bounds ∧ ((X.bc r).Proj → (X.MH r).ProjBound) :=
  Dia.root_vertex (X.bc r)

theorem MH_bounds : (X.MH r).Bounds := (X.mh_vertex r).1

theorem MH_projBound_bc (h : (X.bc r).Proj) : (X.MH r).ProjBound :=
  (X.mh_vertex r).2 h

theorem MH_projBound (h : X.Proj) : (X.MH r).ProjBound :=
  X.MH_projBound_bc r (h.bc r)

theorem MH_deg_zero {x} (h : (Betti (X.pt r) ℂ).Deg 0 x) :
    x ∈ (X.MH r).W 0 ∧ x ∈ (X.MH r).F 0 ∧ x ∈ (X.MH r).G 0 :=
  ⟨(X.MH_bounds r).w_top (by decide) h,
   by rw [(X.MH_bounds r).f_top]; trivial,
   by rw [(X.MH_bounds r).g_top]; trivial⟩

theorem MH_one :
    bOne (X.pt r) ℂ ∈ (X.MH r).W 0 ∧
    bOne (X.pt r) ℂ ∈ (X.MH r).F 0 ∧
    bOne (X.pt r) ℂ ∈ (X.MH r).G 0 :=
  X.MH_deg_zero r (deg_bOne _ _)

end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
