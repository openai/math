module

public import OAI.NumberTheory.Langlands.ED.FieldPass
public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
import OAI.NumberTheory.Langlands.ED.FieldPencil
import OAI.NumberTheory.Langlands.ED.FieldPass.FieldPassOps
import OAI.NumberTheory.Langlands.ED.WidthUI
import OAI.NumberTheory.Langlands.ED.Family
import OAI.NumberTheory.Langlands.ED.Upper.UpperPath
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent

/-! # Product pencils pass on all widths -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ED
open ArithmeticIntersections Arith
open scoped Ac

variable [Division] {I : Type} {U : UFrame I}
  {R : I → Arith} {S : Arith} {p : Passage U R S}
  {d : Type} [Fintype d]

variable {e : Type} [Fintype e]
  {A : ∀ i, Diagram d (R i).B} {B : ∀ i, Diagram e (R i).B}
  {C : ∀ i, Diagram (d ⊕ e) (R i).B}
  {X : Diagram d S.B} {Y : Diagram e S.B} {Z : Diagram (d ⊕ e) S.B}
  {s : ∀ i, Scalar (R i)} {t : Scalar S}


namespace FieldPass

open CategoryTheory.Langlands

variable (a : FieldPass p A X) (b : FieldPass p B Y)
  (u : ∀ i, Splitting (tensorBi _) Set.univ Set.univ (A i) (B i) (C i))
  (v : Splitting (tensorBi _) Set.univ Set.univ X Y Z)

include u a b in
private theorem ui_split (W : Width d) (V : Width e) :
    UI U (fun i => C i (W.sum V)) := by
  have := p.coherent_src
  refine ((a.bridge W).tensor (b.bridge V)).ui.of_iso (.of_forall fun i => ?_)
  exact ⟨(R i).obj.iso ((u i).iso (Set.mem_univ W) (Set.mem_univ V)).symm⟩

include u a b in
private theorem ui_cross [PencilExtension.{0}] (hs : ∀ i, (s i).Valid)
    (hc : ∀ i, IsPencil (s i).target Set.univ (C i)) (H : Width (d ⊕ e)) :
    UI U (fun i => C i H) := by
  obtain ⟨W, _, V, _, hlo⟩ := (Upper.univ.mem_joint Upper.univ H).mp
    (by simpa only [joint_univ] using Set.mem_univ H)
  obtain ⟨W', _, V', _, hhi⟩ := Upper.univ.exists_split_larger Upper.univ H
  exact width_ui p hs hc hlo hhi (ui_split a b u W V) (ui_split a b u W' V')

variable {Z₀ : Diagram (d ⊕ e) S.B} (c : FieldPass p C Z₀)

private def productIso (W : Width d) (V : Width e) :
    IsoA (Z₀ (W.sum V)) (X W ⊗ₒ Y V) :=
  (c.bridge _).isoB ((a.bridge W).tensor (b.bridge V))
    (fun i => (u i).iso (Set.mem_univ W) (Set.mem_univ V))

private theorem productArrives (W : Width d) (V : Width e) :
    (c.bridge _).Arrives ((a.bridge W).tensor (b.bridge V))
      (fun i => (u i).hom W V) (productIso a b u c W V).hom :=
  rfl

private theorem productFits {W W' : Width d} {V V' : Width e}
    (f : Division.Arrow W W') (g : Division.Arrow V V') :
    Fits (productIso a b u c W V) (productIso a b u c W' V')
      (Z₀.map (Division.box f g)) (X.map f ⊗ₐ Y.map g) :=
  ((c.map (Division.box f g)).seq (productArrives a b u c _ _)).unique <|
    ((productArrives a b u c _ _).seq ((a.map f).tensor (b.map g))).of_eq
      (fun i => (u i).natural (Set.mem_univ W) (Set.mem_univ W') (Set.mem_univ V) (Set.mem_univ V') f g)

variable [PencilExtension.{0}] [Division.Laws]

include c in
private theorem adjust (ht : t.Valid)
    (hc : IsPencil t.target Set.univ Z₀) (hz : IsPencil t.target Set.univ Z) :
    ∃ k : FieldPass p C Z, ∀ W V,
      (k.bridge (W.sum V)).Arrives ((a.bridge W).tensor (b.bridge V))
        (fun i => (u i).hom W V) (v.hom W V) := by
  rw [← joint_univ] at hc hz
  obtain ⟨f, hn, h⟩ := joint_full ht.effective .univ .univ hc hz
    (fun W hw V hv => ((productIso a b u c W V).trans (v.iso hw hv).symm).hom)
    (fun _ _ _ _ hw hw' hv hv' x y =>
      (productFits a b u c x y).trans (v.fits hw hw' hv hv' x y).symm)
  have hi := completed_isIso ht.effective (.split .univ .univ) hc hz hn
    (by
      rintro _ ⟨W,hw,V,hv,rfl⟩
      rw [h W hw V hv]; exact IsoA.hom_isIso _)
  change ∀ x ∈ joint Set.univ Set.univ, _ at hi
  rw [joint_univ] at hn hi
  let i x := (hi x (Set.mem_univ _)).iso
  refine ⟨c.via i hn, fun W V => ?_⟩
  have he := (c.bridge (W.sum V)).arrives_via (i _)
  suffices e : (i (W.sum V)).inv ≫ₐ (productIso a b u c W V).hom = v.hom W V by
    rw [← e]
    exact ((he.inv (i := fun _ => IsoA.refl _)).seq (productArrives a b u c W V)).of_eq
      (fun _ => (Mor.aid_seq _).symm)
  have ie : i (W.sum V) = (productIso a b u c W V).trans
      (v.iso (Set.mem_univ W) (Set.mem_univ V)).symm :=
    IsoA.ext (h W (Set.mem_univ W) V (Set.mem_univ V))
  rw [ie, IsoA.trans_inv, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
  rfl

/-- External products pass, compatibly with chosen splittings. No UI
assumption needed on mixed widths. -/
public theorem cross (hs : ∀ i, (s i).Valid) (ht : t.Valid)
    (compat : ∀ r, p.unit.mor p.unit (fun i => s i r) = t r)
    (hc : ∀ i, IsPencil (s i).target Set.univ (C i))
    (hz : IsPencil t.target Set.univ Z) :
    ∃ k : FieldPass p C Z, ∀ W V,
      (k.bridge (W.sum V)).Arrives ((a.bridge W).tensor (b.bridge V))
        (fun i => (u i).hom W V) (v.hom W V) := by
  let c := fieldPass p C (ui_cross a b u hs hc)
  exact adjust a b u v c ht (c.pencil compat hc) hz

end FieldPass
end OAI.NumberTheory.Langlands.ED
