module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalSubgroups
import OAI.NumberTheory.Transcendence.Groups.Group.Quotient
import OAI.NumberTheory.Transcendence.Groups.Structure.Levi
import OAI.NumberTheory.Transcendence.Groups.Structure.Reductive
import OAI.NumberTheory.Transcendence.Groups.Chevalley.Theorem

/-!
# Quotient groups and adjoint.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp
variable {G H : QGrp}

attribute [local instance] StructureTheory.assemblyStep assemblyStepChevalley

/-- Structure theory on a QGrp. -/
lemma theory (G : QGrp) : MatrixStructure G.sub := G.closed.theory

lemma Hom.rep_range (f : G.Hom H) (hf : Function.Surjective f) : f.rep.range = H.sub := by
  ext y
  constructor
  · rintro ⟨g,rfl⟩
    exact (f g).property
  · intro hy
    obtain ⟨g,hg⟩ := hf ⟨y,hy⟩
    exact ⟨g, congrArg Subtype.val hg⟩

lemma Hom.conn (f : G.Hom H) (hf : Function.Surjective f) (hc : G.Conn) : H.Conn := by
  have h := f.regular_rep.zConnected_range_subgroup hc
  rwa [f.rep_range hf] at h

lemma Hom.map_W (f : G.Hom H) (hf : Function.Surjective f) :
    (G.W.subgroupOf G.sub).map f.rep = H.W := by
  rw [← show _ = (G.W.subgroupOf G.sub).map f.rep from G.theory.radical_range _ f.regular_rep,
    f.rep_range hf]

lemma Hom.red (f : G.Hom H) (hf : Function.Surjective f) (hr : G.Red) : H.Red := by
  apply H.theory.reductive_iff.mpr
  change H.W = ⊥
  rw [← f.map_W hf, show G.W = ⊥ from G.theory.reductive_iff.mp hr]
  simp

lemma Hom.QuotientBy.red {f : G.Hom H} (hf : f.QuotientBy G.W) : H.Red := by
  apply H.theory.reductive_iff.mpr
  change H.W = ⊥
  rw [← f.map_W hf.1]
  apply le_bot_iff.mp
  rintro _ ⟨g,hg,rfl⟩
  exact Subgroup.mem_bot.mpr (congrArg (fun y : H => y.val) ((hf.2 g).mpr hg))

/-- Representation built from matrix group map. -/
abbrev ofRep {n : Type} [Fintype n] [DecidableEq n] (r : G →* GL n ℂ)
    (ha : Regular r) (hb : RationalOn ℚ r) : G.Rep n where
  hom := r.codRestrict _ (fun _ => trivial)
  regular := ha.subtype_mk _
  gal σ g := Subtype.ext (hb σ (.rat _) _ g.property _).symm

lemma exists_quotient (G : QGrp) (N : Subgroup (GL G.n ℂ))
    (hc : ZClosed (N : Set (GL G.n ℂ)))
    (hr : DefinedOver ℚ (N : Set (GL G.n ℂ)))
    (hn : G.sub ≤ Subgroup.normalizer (N : Set (GL G.n ℂ))) :
    ∃ (H : QGrp) (f : G.Hom H), f.QuotientBy N := by
  obtain ⟨d,r,ha,hb,h⟩ := G.rational.exists_normal_quotient hr hc hn
  let f := ofRep r ha hb
  refine ⟨f.im.group, f.toIm, f.surj_toIm, fun g => ?_⟩
  rw [← Subtype.val_inj]
  change g ∈ r.ker ↔ _
  rw [h]
  rfl

lemma exists_red_quotient (G : QGrp) :
    ∃ (H : QGrp) (f : G.Hom H), f.QuotientBy G.W :=
  G.exists_quotient G.W G.theory.radical_closed (G.theory.radical_definedOver G.rational)
    G.theory.radical_normal

lemma exists_adjoint (G : QGrp) :
    ∃ (H : QGrp) (f : G.Hom H), f.Adjoint := by
  obtain ⟨H,f,q⟩ := G.exists_quotient _ G.closed.subgroupCenter G.rational.subgroupCenter
    (le_normalizer_subgroupCenter _)
  refine ⟨H,f,q.1, fun g => ?_⟩
  rw [← subgroupCenter_subgroupOf]
  exact q.2 g

lemma center_commutator (hc : G.Conn) (hr : G.Red) (g : G) :
    ∃ z ∈ Subgroup.center G, ∃ y ∈ _root_.commutator G, z * y = g := by
  obtain ⟨z,hz,y,hy,e⟩ := mul_center_commutator G.closed hr hc g.property
  have h := zIdentityComponent_le _ hz
  rw [← Subgroup.map_subtype_commutator] at hy
  obtain ⟨y,hy,rfl⟩ := hy
  refine ⟨⟨z,subgroupCenter_le _ h⟩, ?_, y,hy,Subtype.ext e⟩
  rw [← subgroupCenter_subgroupOf]
  exact h

open scoped commutatorElement in
private lemma center_aux {A : Type} [Group A] (g : A)
    (hz : ∀ x, ⁅g,x⁆ ∈ Subgroup.center A)
    (h : ∀ x : A, ∃ z ∈ Subgroup.center A, ∃ y ∈ commutator A, z * y = x) :
    g ∈ Subgroup.center A := by
  let j : A →* A :=
    MonoidHom.mk' (fun x => ⁅g,x⁆) (by
      intro x y
      rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅g,x⁆ x,
        Subgroup.mem_center_iff.mp (hz y) x, ← mul_assoc, mul_inv_cancel_right])
  have hj : commutator A ≤ j.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro x _ y _
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact Subgroup.mem_center_iff.mp (hz y) (j x)
  apply Subgroup.mem_center_iff.mpr
  intro x
  have : x ∈ j.ker := by
    obtain ⟨z,hz,y,hy,rfl⟩ := h x
    refine j.ker.mul_mem ?_ (hj hy)
    change ⁅g,z⁆ = 1
    exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz _)
  exact (commutatorElement_eq_one_iff_mul_comm.mp (show ⁅g,x⁆ = 1 from this)).symm

open scoped commutatorElement in
lemma Hom.Adjoint.centerless {f : G.Hom H} (hf : f.Adjoint) (hc : G.Conn) (hr : G.Red) :
    H.Centerless := by
  apply le_bot_iff.mp
  intro h hh
  obtain ⟨g,rfl⟩ := hf.1 h
  apply Subgroup.mem_bot.mpr
  apply (hf.2 g).mpr
  have hz (x) : ⁅g,x⁆ ∈ Subgroup.center G := by
    apply (hf.2 _).mp
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp hh _).symm
  exact center_aux g hz (center_commutator hc hr)
