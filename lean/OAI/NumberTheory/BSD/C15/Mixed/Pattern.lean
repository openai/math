module

public import OAI.NumberTheory.BSD.C15.Mixed.Ascent
import OAI.NumberTheory.BSD.C07.Horiz.Action
import OAI.NumberTheory.BSD.C03.TensorExchange
import OAI.NumberTheory.BSD.C14.Register.UnionBundle
import OAI.NumberTheory.BSD.C14.Register.UnionLaws

/-!
# Splitting on loose widths

An isomorphism pattern on loose shapes, used to construct
a patch. Each free object is expressed as plain object
tensor the tensor of the auxiliary singletons. The pattern
takes the split into a plain split and a tensor-union operation.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.Mixed
open Horiz AC

@[expose] public section

lemma Shape.Join.markerParts {s t r : Shape} (j : s.Join t r) :
    Parts₂ s.z t.z r.z s.marker t.marker r.marker :=
  ⟨j.parts_z, ⟨_, j.valid.unif_z⟩, j.left.mark, j.right.mark, j.marker.symm⟩

/-- Replace width, keeping frame. -/
abbrev Shape.atW (s : Shape) (w : Width) : Shape := ⟨s.z, s.u, w⟩

namespace Bank

variable {X : Case} {S : ArithSys} (F : Bank X S)

abbrev panelAtom (a : Axis → Width) (i : Axis) : S.A.Bundle :=
  (F.atom i).eval (a i)

abbrev panel (a : Axis → Width) (u : Scope) : S.A.Bundle :=
  Bundle.tensor (fun i : u => F.panelAtom a i.val)

abbrev panelAct (a a' : Axis → Width) (u : Scope) (y : Axis → MarkVal) :
    F.panel a u ⟶ᵦ F.panel a' u :=
  Bundle.Hom.tensor (fun i : u => (F.atom i.val).act (a i.val) (a' i.val) (y i.val))

structure Pattern where
  iso {s : Shape} {a} (hs : s.Free a) :
    F.obj s ≅ᵦ Horiz.obj S.coord X.E s.z s.marker ⊗ᵦ F.panel a s.u
  mul {s : Shape} {a w f b}
      (hs : s.Free a) (hs' : (s.atW w).Free a)
      (hf : OK X.E ((s.atW w).marker - s.marker) f b) :
    Sq (F.mul s (s.atW w) f)
      (Horiz.mul S.coord X.E s.z s.marker (s.atW w).marker f ⊗ₕ (F.panel a s.u).fiber.id)
      (iso hs).fiber.hom (iso hs').fiber.hom
  nat {s : Shape} {a a' w x} {y : Axis → MarkVal}
      (hs : s.Free a) (hs' : (s.atW w).Free a')
      (hx : x ∈ marks X.E ((s.atW w).marker - s.marker))
      (hy : ∀ i ∈ s.u, y i ∈ marks X.E (a' i - a i)) :
    Sq (F.act s (s.atW w) (x * ∏ i ∈ s.u, y i)).fiber
      (((plain S.coord X.E s.z).act s.marker (s.atW w).marker x).fiber ⊗ₕ
        (F.panelAct a a' s.u y).fiber)
      (iso hs).fiber.hom (iso hs').fiber.hom

end Bank
end

/-! ## Categorical lemmas -/

section

variable {A : AC} [A.Tensor] {X Y P P₁ P₂ Q Q₁ Q₂ : A.Bundle}
variable (p : P ≅ᵦ P₁ ⊗ᵦ P₂) (q : Q ≅ᵦ Q₁ ⊗ᵦ Q₂)
  (i : X ≅ᵦ P ⊗ᵦ Q)
  (j : Y ≅ᵦ (P₁ ⊗ᵦ Q₁) ⊗ᵦ (P₂ ⊗ᵦ Q₂))

private def conj : X ≅ᵦ Y :=
  i.trans (((p.tens q).trans (Bundle.interchange ..)).trans j.symm)

private lemma conj_fiber :
    (conj p q i j).fiber.hom =
      j.fiber.symm.hom ∘ₒ p.fiber.hom.splitTensor q.fiber.hom ∘ₒ i.fiber.hom := by
  rw [← Hom.assoc]
  rfl

private lemma conj_sq :
    Sq i.fiber.hom j.fiber.hom (conj p q i j).fiber.hom
      (p.fiber.hom.splitTensor q.fiber.hom) := by
  constructor
  rw [conj_fiber]
  rw [← Hom.assoc, Iso.hom_symm_comp, Hom.id_comp]

end

section

variable {C : Stage} [C.Tensor] (X : Axis → C.Obj)
variable {s t u v w r : Scope}

private lemma union_cocomm
    (d : Disjoint s t) (h : s ∪ t = r) (k : t ∪ s = r) :
    Cocomm (tensorUnion X d h).symm.hom (tensorUnion X d.symm k).symm.hom := by
  constructor
  rw [tensorUnion_braid X d h k]
  rw [Iso.symm_trans, Iso.trans_hom, ← Hom.assoc, Iso.hom_symm_comp, Hom.id_comp]

private lemma union_coassoc
    (d : Disjoint s t) (h : s ∪ t = v)
    (e : Disjoint t u) (k : t ∪ u = w)
    (d' : Disjoint v u) (h' : v ∪ u = r)
    (e' : Disjoint s w) (k' : s ∪ w = r) :
    Coassoc (tensorUnion X d h).symm.hom (tensorUnion X d' h').symm.hom
      (tensorUnion X e k).symm.hom (tensorUnion X e' k').symm.hom := by
  have a := congrArg (fun p => p.symm.hom) (tensorUnion_assoc X d h e k d' h' e' k')
  constructor
  simp [Iso.trans_hom] at a
  rw [a, ← Hom.assoc, Iso.hom_symm_comp, Hom.id_comp]

end

private lemma conj_natural
    {A : AC} [A.Tensor] {X Y P P₁ P₂ Q Q₁ Q₂ X' Y' P' P₁' P₂' Q' Q₁' Q₂' : A.Bundle}
    {p : P ≅ᵦ P₁ ⊗ᵦ P₂} {q : Q ≅ᵦ Q₁ ⊗ᵦ Q₂}
    {i : X ≅ᵦ P ⊗ᵦ Q}
    {j : Y ≅ᵦ (P₁ ⊗ᵦ Q₁) ⊗ᵦ (P₂ ⊗ᵦ Q₂)}
    {p' : P' ≅ᵦ P₁' ⊗ᵦ P₂'} {q' : Q' ≅ᵦ Q₁' ⊗ᵦ Q₂'}
    {i' : X' ≅ᵦ P' ⊗ᵦ Q'}
    {j' : Y' ≅ᵦ (P₁' ⊗ᵦ Q₁') ⊗ᵦ (P₂' ⊗ᵦ Q₂')}
    {a : P.fiber ⟶ₒ P'.fiber} {b : Q.fiber ⟶ₒ Q'.fiber}
    {a₁ : P₁.fiber ⟶ₒ P₁'.fiber} {b₁ : Q₁.fiber ⟶ₒ Q₁'.fiber}
    {a₂ : P₂.fiber ⟶ₒ P₂'.fiber} {b₂ : Q₂.fiber ⟶ₒ Q₂'.fiber}
    {x y}
    (hi : Sq x (a ⊗ₕ b) i.fiber.hom i'.fiber.hom)
    (hj : Sq y ((a₁ ⊗ₕ b₁) ⊗ₕ (a₂ ⊗ₕ b₂)) j.fiber.hom j'.fiber.hom)
    (hp : Sq a (a₁ ⊗ₕ a₂) p.fiber.hom p'.fiber.hom)
    (hq : Sq b (b₁ ⊗ₕ b₂) q.fiber.hom q'.fiber.hom) :
    Sq x y (conj p q i j).fiber.hom (conj p' q' i' j').fiber.hom := by
  rw [conj_fiber, conj_fiber]
  exact (hi.horiz (hp.splitTensor hq)).horiz hj.hinv


private lemma kn [MarkAPI] {E : RankCircuits.EC.Geo}
    {z : Scope} {m : Width} (hm : GoodWidthIn z m)
    {a : Axis → Width} (u : Scope)
    (hd : Disjoint z u) (ha : ∀ i ∈ u, GoodWidthIn {i} (a i))
    {P : MarkVal → Prop} (add : ∀ x y, P x → P y → P (x+y))
    (mul : ∀ x ∈ marks E m, ∀ y : Axis → MarkVal, (∀ i ∈ u, y i ∈ marks E (a i)) →
      P (x * ∏ i ∈ u, y i))
    {x} (hx : x ∈ marks E (m + ∑ i ∈ u, a i)) : P x := by
  induction u using Finset.induction_on generalizing P x with
  | empty =>
    rw [Finset.sum_empty, add_zero] at hx
    simpa using mul x hx 0 (by simp)
  | @insert i u hi ih =>
    obtain ⟨hiz, hd⟩ := Finset.disjoint_insert_right.mp hd
    have hu (j) (hj : j ∈ u) := ha j (Finset.mem_insert_of_mem hj)
    have hi' := ha i (Finset.mem_insert_self ..)
    have hr : GoodWidthIn (z ∪ u) (m + ∑ j ∈ u, a j) :=
      (hm.mono Finset.subset_union_left).add (.sum fun j hj =>
        (hu j hj).mono (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hj)))
    have dis : Disjoint ({i} : Scope) (z ∪ u) := by simp [hi, hiz]
    rw [Finset.sum_insert hi, add_left_comm, marks,
      sections_add_of_disjoint E hi'.1.toRawWidth hr.1.toRawWidth hi'.2 hr.2 dis] at hx
    refine Submodule.mul_induction_on hx ?_ add
    intro y hy r hr'
    refine ih hd hu (P := fun t => P (y*t))
      (fun x z h g => by rw [mul_add]; exact add _ _ h g) ?_ hr'
    intro w hw v hv
    let v' := Function.update v i y
    have eqi : v' i = y := Function.update_self ..
    have eq j (hj : j ∈ u) : v' j = v j := Function.update_of_ne (fun (e : j = i) => hi (e ▸ hj)) ..
    have g j (hj : j ∈ insert i u) : v' j ∈ marks E (a j) := by
      rcases Finset.mem_insert.mp hj with h | h
      · rw [h, eqi]; exact hy
      · rw [eq j h]; exact hv j h
    have h := mul w hw v' g
    rw [Finset.prod_insert hi, Finset.prod_congr rfl eq, eqi,
      mul_left_comm] at h
    exact h

@[elab_as_elim] private lemma Shape.Free.kn_ind [MarkAPI] {E : RankCircuits.EC.Geo}
    {s : Shape} {a a' : Axis → Width} {w : Width}
    (hs : s.Free a) (hs' : (s.atW w).Free a')
    {P : MarkVal → Prop} {x} (hx : x ∈ marks E (w-s.w))
    (add : ∀ x y, P x → P y → P (x+y))
    (mul : ∀ x ∈ marks E ((s.atW w).marker - s.marker),
      ∀ y : Axis → MarkVal, (∀ i ∈ s.u, y i ∈ marks E (a' i - a i)) →
      P (x * ∏ i ∈ s.u, y i)) : P x := by
  have e : w-s.w = ((s.atW w).marker - s.marker) + ∑ i ∈ s.u, (a' i - a i) := by
    rw [Finset.sum_sub_distrib, ← add_sub_add_comm, ← hs.eq]
    exact congrArg (· - s.w) hs'.eq
  rw [e] at hx
  exact kn (hs'.mz.sub hs.mz) s.u hs.disj (fun i hi => (hs'.atom i hi).sub (hs.atom i hi))
    add mul hx

namespace Bank.Pattern

variable {X : Case} {S : ArithSys} {F : Bank X S} (P : F.Pattern)
variable {s t u v w r : Shape} {a : Axis → Width}
variable [PlainAPI]

private def zip (j : s.Join t r) (hs : s.Free a) (ht : t.Free a) :
    F.obj r ≅ᵦ F.obj s ⊗ᵦ F.obj t :=
  conj
    (split₂Iso S.coord X.E j.markerParts)
    (Bundle.tensorUnion (F.panelAtom a) j.apart.u j.u.symm).symm
    (P.iso (j.free hs ht)) ((P.iso hs).tens (P.iso ht))

private lemma zip_sq (j : s.Join t r) (hs : s.Free a) (ht : t.Free a) :
    Sq (P.iso (j.free hs ht)).fiber.hom
      ((P.iso hs).fiber.hom ⊗ₕ (P.iso ht).fiber.hom)
      (P.zip j hs ht).fiber.hom
      ((split₂ S.coord X.E s.z t.z r.z s.marker t.marker r.marker).fiber.splitTensor
        (tensorUnion (fun i => (F.panelAtom a i).fiber) j.apart.u j.u.symm).symm.hom) :=
  conj_sq
    (split₂Iso S.coord X.E j.markerParts)
    (Bundle.tensorUnion (F.panelAtom a) j.apart.u j.u.symm).symm
    (P.iso (j.free hs ht)) ((P.iso hs).tens (P.iso ht))

private lemma comm (j : s.Join t r) (hs : s.Free a) (ht : t.Free a) :
    Cocomm (P.zip j hs ht).fiber.hom (P.zip j.symm ht hs).fiber.hom := by
  refine Cocomm.of_iso ?_ (P.zip_sq j hs ht) (P.zip_sq j.symm ht hs)
  refine Cocomm.splitTensor ⟨?_⟩ (union_cocomm ..)
  exact congrArg Bundle.Hom.fiber ((plainLaws ..).split₂_braid j.markerParts)

private lemma assoc
    (i : s.Join t v) (j : v.Join u r)
    (k : t.Join u w) (l : s.Join w r)
    (hs : s.Free a) (ht : t.Free a) (hu : u.Free a) :
    Coassoc (P.zip i hs ht).fiber.hom (P.zip j (i.free hs ht) hu).fiber.hom
      (P.zip k ht hu).fiber.hom (P.zip l hs (k.free ht hu)).fiber.hom := by
  refine Coassoc.of_iso ?_ (P.zip_sq i hs ht) (P.zip_sq j _ hu)
    (P.zip_sq k ht hu) (P.zip_sq l hs _)
  refine Coassoc.splitTensor ⟨?_⟩ (union_coassoc ..)
  exact congrArg Bundle.Hom.fiber ((plainLaws ..).split₂_assoc i.markerParts j.markerParts
    k.markerParts l.markerParts)

variable [OKAPI]

private lemma zip_mul {s t r s' t' r' : Shape} {d e f g b c}
    (j : s.Join t r) (j' : s'.Join t' r')
    (ds : s.Step s' d) (dt : t.Step t' e)
    (hs : s.Free a) (ht : t.Free a)
    (hf : OK X.E d f b) (hg : OK X.E e g c) :
    Sq (F.mul r r' (f*g)) (F.mul s s' f ⊗ₕ F.mul t t' g)
      (P.zip j hs ht).fiber.hom (P.zip j' (ds.free hs) (dt.free ht)).fiber.hom := by
  have dr := j.step j' ds dt
  obtain ⟨x,rfl⟩ := ds.same.build
  obtain ⟨y,rfl⟩ := dt.same.build
  obtain ⟨z,rfl⟩ := dr.same.build
  have h₁ : OK X.E ((s.atW x).marker - s.marker) f b := ds.mark_eq.symm ▸ hf
  have h₂ : OK X.E ((t.atW y).marker - t.marker) g c := dt.mark_eq.symm ▸ hg
  have h₃ : OK X.E ((r.atW z).marker - r.marker) (f*g) (b+c) := dr.mark_eq.symm ▸ (hf.mul hg)
  unfold zip
  apply conj_natural (j := (P.iso hs).tens (P.iso ht))
    (j' := (P.iso (ds.free hs)).tens (P.iso (dt.free ht)))
  · exact P.mul (j.free hs ht) (dr.free (j.free hs ht)) h₃
  · exact (P.mul hs (ds.free hs) h₁).tens (P.mul ht (dt.free ht) h₂)
  · exact ⟨((plainLaws ..).split₂_mul j.markerParts j'.markerParts h₁ h₂).symm⟩
  · rw [id_tens_id]
    exact Sq.vid _

variable [MarkAPI]

private lemma zip_separated {a' vw ww rw' x y} {z : Axis → MarkVal}
    (j : s.Join t r) (j' : (s.atW vw).Join (t.atW ww) (r.atW rw'))
    (hs : s.Free a) (ht : t.Free a)
    (hs' : (s.atW vw).Free a') (ht' : (t.atW ww).Free a')
    (hx : x ∈ marks X.E ((s.atW vw).marker - s.marker))
    (hy : y ∈ marks X.E ((t.atW ww).marker - t.marker))
    (hz : ∀ i ∈ r.u, z i ∈ marks X.E (a' i - a i)) :
    Sq
      (F.act r (r.atW rw')
        ((x * ∏ i ∈ s.u, z i) * (y * ∏ i ∈ t.u, z i))).fiber
      ((F.act s (s.atW vw) (x * ∏ i ∈ s.u, z i)).fiber ⊗ₕ
       (F.act t (t.atW ww) (y * ∏ i ∈ t.u, z i)).fiber)
      (P.zip j hs ht).fiber.hom (P.zip j' hs' ht').fiber.hom := by
  have hxy : x*y ∈ marks X.E ((r.atW rw').marker - r.marker) := by
    rw [j'.marker, j.marker, add_sub_add_comm]
    exact mul_mem_sections hx hy
  have e :
      (x * ∏ i ∈ s.u, z i) * (y * ∏ i ∈ t.u, z i) =
      (x*y) * ∏ i ∈ r.u, z i := by
    rw [j.u, Finset.prod_union j.apart.u, mul_mul_mul_comm]
  rw [e]
  unfold zip
  apply conj_natural (j := (P.iso hs).tens (P.iso ht))
    (j' := (P.iso hs').tens (P.iso ht'))
  · exact P.nat (j.free hs ht) (j'.free hs' ht') hxy hz
  · rw [j.u] at hz
    exact (P.nat hs hs' hx fun i hi => hz i (Finset.mem_union_left _ hi)).tens
      (P.nat ht ht' hy fun i hi => hz i (Finset.mem_union_right _ hi))
  · exact ⟨congrArg Bundle.Hom.fiber (split₂_act _ j.markerParts j'.markerParts hx hy).symm⟩
  · exact (tensorUnion_sq
      (X := fun i => (F.panelAtom a i).fiber)
      (Y := fun i => (F.panelAtom a' i).fiber)
      (fun i => ((F.atom i).act (a i) (a' i) (z i)).fiber)
      j.apart.u j.u.symm).flip.hinv

private lemma zip_nat {a' vw ww rw' x y}
    (j : s.Join t r) (j' : (s.atW vw).Join (t.atW ww) (r.atW rw'))
    (hs : s.Free a) (ht : t.Free a)
    (hs' : (s.atW vw).Free a') (ht' : (t.atW ww).Free a')
    (hx : x ∈ marks X.E (vw-s.w)) (hy : y ∈ marks X.E (ww-t.w)) :
    Sq
      (F.act r (r.atW rw') (x*y)).fiber
      ((F.act s (s.atW vw) x).fiber ⊗ₕ (F.act t (t.atW ww) y).fiber)
      (P.zip j hs ht).fiber.hom (P.zip j' hs' ht').fiber.hom := by
  refine hs.kn_ind hs' hx ?_ ?_
  · intro x₁ x₂ h₁ h₂
    rw [add_mul, F.act_add, Bundle.Hom.add_fiber, F.act_add, Bundle.Hom.add_fiber,
      Hom.add_tens]
    exact (h₁.flip.hadd h₂.flip).flip
  intro x hx b hb
  refine ht.kn_ind ht' hy ?_ ?_
  · intro y₁ y₂ h₁ h₂
    rw [mul_add, F.act_add, Bundle.Hom.add_fiber, F.act_add, Bundle.Hom.add_fiber,
      Hom.tens_add]
    exact (h₁.flip.hadd h₂.flip).flip
  intro y hy c hc
  let z (i : Axis) := if i ∈ s.u then b i else c i
  have zb i (hi : i ∈ s.u) : z i = b i := ite_eq_left hi
  have zc i (hi : i ∈ t.u) : z i = c i :=
    ite_eq_right (Finset.disjoint_right.mp j.apart.u hi)
  rw [← Finset.prod_congr rfl zb, ← Finset.prod_congr rfl zc]
  refine P.zip_separated (z := z) j j' hs ht hs' ht' hx hy ?_
  rw [j.u]
  intro i hi
  rcases Finset.mem_union.mp hi with h | h
  · rw [zb i h]; exact hb i h
  · rw [zc i h]; exact hc i h

include P in
public theorem patch : Nonempty F.Patch :=
  ⟨{
    iso := P.zip
    comm := P.comm
    assoc := P.assoc
    mul := P.zip_mul
    nat := by
      intro s t r s' t' r' a a' d e x y j j' ds dt hs ht hs' ht' hx hy
      have dr := j.diff j' ds dt
      obtain ⟨_, rfl⟩ := ds.same.build
      obtain ⟨_, rfl⟩ := dt.same.build
      obtain ⟨_, rfl⟩ := dr.same.build
      exact P.zip_nat j j' hs ht hs' ht' (ds.diff.symm ▸ hx) (dt.diff.symm ▸ hy)
  }⟩

end Bank.Pattern
end OAI.NumberTheory.BSD.Mixed
