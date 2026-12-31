module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Deck.Pull
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Deck.Disk

/-! # Covers and weak refinement -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

variable {L M : Type} [Field L] [Field M]
  {R A B : Subring L} {S : Subring M} {s : Set L}

def adj (R : Subring L) (s : Set L) := R ⊔ Subring.closure s

lemma adj_base : R ≤ adj R s := le_sup_left

lemma adj_gens : s ⊆ adj R s :=
  Set.Subset.trans Subring.subset_closure
    (show Subring.closure s ≤ adj R s from le_sup_right)

lemma adj_le (h : R ≤ A) (g : s ⊆ A) : adj R s ≤ A :=
  sup_le h (Subring.closure_le.mpr g)

def FG (R A : Subring L) : Prop := ∃ s : Set L, s.Finite ∧ adj R s = A

lemma FG.base (h : FG R A) : R ≤ A := by
  obtain ⟨_,_,rfl⟩ := h
  exact adj_base

lemma FG.refl : FG R R :=
  ⟨∅,Set.finite_empty,le_antisymm (adj_le le_rfl (Set.empty_subset _)) adj_base⟩

lemma FG.adjoin (h : FG R A) (hs : s.Finite) : FG R (adj A s) := by
  obtain ⟨t,f,rfl⟩ := h
  refine ⟨_,f.union hs,?_⟩
  rw [adj,Subring.closure_union]
  exact (sup_assoc ..).symm

lemma FG.sup (h : FG R A) (k : FG R B) : FG R (A ⊔ B) := by
  obtain ⟨s,f,rfl⟩ := k
  rw [adj, ← sup_assoc, sup_eq_left.mpr h.base]
  exact h.adjoin f

lemma FG.place (h : FG R A) (p : Place L M) (hp : R ≤ p.pre S) (ha : A ≤ p.dom) :
    FG S (S ⊔ p.send A) := by
  obtain ⟨t,f,rfl⟩ := h
  refine ⟨_,f.image p,le_antisymm (adj_le le_sup_left ?_) (sup_le adj_base (p.send_le ?_))⟩
  · rintro _ ⟨x,m,rfl⟩
    exact (show p.send (adj R t) ≤ S ⊔ _ from le_sup_right)
      (p.begin_send ha (adj_gens m)).2
  · exact adj_le (hp.trans (p.ahead adj_base)) (fun _ hx =>
      ⟨ha (adj_gens hx), adj_gens ⟨_,hx,rfl⟩⟩)

lemma FG.map (h : FG R A) (f : L →+* M) : FG (R.map f) (A.map f) := by
  obtain ⟨t,ft,rfl⟩ := h
  exact ⟨_,ft.image f,by rw [adj,adj,Subring.map_sup,RingHom.map_closure]⟩

namespace Deck

structure Covers (X : Deck L) (R : Subring L) : Prop where
  fg : ∀ i, FG R (X i)
  hit : ∀ v : ValuationSubring L, R ≤ v.toSubring → ∃ i, X i ≤ v.toSubring

variable {X Y : Deck L}

lemma Covers.base (h : X.Covers R) (i) : R ≤ X i := (h.fg i).base

abbrev product (X Y : Deck L) : Deck L := ⟨X.I × Y.I,fun i => X i.1 ⊔ Y i.2⟩

lemma sub_fst : Sub X (X.product Y) Prod.fst := fun _ => le_sup_left

lemma sub_snd : Sub Y (X.product Y) Prod.snd := fun _ => le_sup_right

lemma Covers.product (h : X.Covers R) (k : Y.Covers R) : (X.product Y).Covers R := by
  refine ⟨fun i => (h.fg i.1).sup (k.fg i.2),fun v hv => ?_⟩
  obtain ⟨i,hi⟩ := h.hit v hv
  obtain ⟨j,hj⟩ := k.hit v hv
  exact ⟨(i,j),sup_le hi hj⟩

/-- `X` weakly refines `Y`. -/
def Dominates (X Y : Deck L) : Prop :=
  ∀ (i : X.I) (v : ValuationSubring L), X i ≤ v.toSubring →
    ∃ j, Y j ≤ localize (X i) v

lemma Dominates.qi (h : X.Dominates Y) (R : Subring L) :
    ((sub_fst (X := X) (Y := Y)).res R).QI := by
  apply Sub.qi
  intro i w
  apply disk_local
  intro v hv
  obtain ⟨j,hj⟩ := h (w 0) v ((patch_le w 0).trans hv)
  exact ⟨(w 0,j),sup_le ((patch_le w 0).trans le_localize)
    (hj.trans (loc_mono (patch_le w 0)))⟩

variable {p : Place L M}

@[instance_reducible]
def send (X : Deck L) (p : Place L M) (S : Subring M) : Deck M :=
  ⟨{i // X i ≤ p.dom}, fun i => S ⊔ p.send (X i)⟩

lemma send_reads (X : Deck L) (hp : R ≤ p.pre S) :
    Reads X (X.send p S) p R S Subtype.val :=
  ⟨hp,fun i => (p.begin_send i.property).trans (p.ahead le_sup_right)⟩

lemma Covers.send (h : X.Covers R) (hp : R ≤ p.pre S) :
    (X.send p S).Covers S := by
  refine ⟨fun i => (h.fg i.val).place p hp i.property, fun v hv => ?_⟩
  obtain ⟨i,hi⟩ := h.hit (p.vpre v) (hp.trans (p.ahead hv))
  exact ⟨⟨i,fun _ hx => (hi hx).1⟩,sup_le hv (p.send_le hi)⟩

variable (f : L →+* M)

abbrev image (X : Deck L) (f : L →+* M) : Deck M :=
  ⟨X.I, fun i => (X i).map f⟩

lemma image_reads (X : Deck L) (R) :
    Reads X (X.image f) (.full f) R (R.map f) id :=
  ⟨fun _ h => ⟨trivial,_,h,rfl⟩,fun _ _ h => ⟨trivial,_,h,rfl⟩⟩

lemma Covers.image (h : X.Covers R) : (X.image f).Covers (R.map f) := by
  refine ⟨fun i => (h.fg i).map f, fun v hv => ?_⟩
  obtain ⟨i,hi⟩ := h.hit (v.comap f) (Subring.map_le_iff_le_comap.mp hv)
  exact ⟨i,Subring.map_le_iff_le_comap.mpr hi⟩

lemma join_image (R) {n} (w : W X.I n) :
    (X.image f).join (R.map f) w = (X.join R w).map f := by
  rw [join_def,join_def,Subring.map_sup,Subring.map_iSup]

lemma image_qi (X : Deck L) (R) : (X.image_reads f R).pull.QI := by
  refine Cx.Hom.qi_of_bijective _ (fun n => ⟨fun x y h => ?_, fun x => ?_⟩)
  · exact Subtype.ext (funext fun w => f.injective (congrFun (congrArg Subtype.val h) w))
  · choose y hy e using fun w => show x.val w ∈ (X.join R w).map f by
      rw [← join_image]; exact x.property _
    exact ⟨⟨y,hy⟩,Subtype.ext (funext e)⟩

end Deck
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann
