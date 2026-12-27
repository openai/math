module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Square
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PtDetect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack.StackHigh

/-!
# Vector criteria
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open CategoryTheory Limits Filter BSD.SharedCat

variable {I : Type*} [Finite I] [LinearOrder I]
  {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {J : Type*} [Finite J] [LinearOrder J]
  {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {K : Type*} [Finite K] [LinearOrder K]
  {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Abelian C]
  [Category* D] [Abelian D]
  [Category* E] [Abelian E]
variable {X X₁ X₂ : Sh I T C}
variable {Y Y₁ Y₂ : Sh J U D}
variable {Z Z₁ Z₂ : Sh K V E}
variable {C' D' E' : Type*} [Category* C'] [Abelian C']
  [Category* D'] [Abelian D']
  [Category* E'] [Abelian E']
variable {X' X₁' : Sh I T C'}
variable {Y' Y₁' : Sh J U D'}
variable {Z' Z₁' : Sh K V E'}

variable {i : C ⥤ C'} {j : D ⥤ D'} {ℓ : E ⥤ E'}
variable {p : Txn i (TMap.id T) X X'} {q : Txn j (TMap.id U) Y Y'}
variable {w : Txn ℓ (TMap.id V) Z Z'}
variable {p₁ : Txn i (TMap.id T) X₁ X₁'} {q₁ : Txn j (TMap.id U) Y₁ Y₁'}
variable {w₁ : Txn ℓ (TMap.id V) Z₁ Z₁'}
variable {d : T} {e : U} {c : V}
variable {f : Sat X X₁ d} {g : Sat Y Y₁ e} {k : Sat Z Z₁ c}
variable {f' : Sat X' X₁' d} {g' : Sat Y' Y₁' e} {k' : Sat Z' Z₁' c}

variable [HasVectors C] [HasVectors D] [HasVectors E]
variable [HasVectors C'] [HasVectors D'] [HasVectors E']


namespace Stack

variable {μ : BiAdd C D E} {ν : BiAdd C' D' E'}
variable {sq : μ.Compare ν i j ℓ} {τ σ : TMap₂ T U V}
variable {S : Stack μ τ X Y Z} {S' : Stack ν τ X' Y' Z'}
variable {R : Stack μ σ X₁ Y₁ Z₁} {R' : Stack ν σ X₁' Y₁' Z₁'}


variable [Vec.Prod μ]

lemma Rel.pt (h : S.Rel R f g k) (x : Pt X) (y : Pt Y) :
    k.pt (S.pt x y) ≤ R.pt (f.pt x) (g.pt y) := by
  rw [k.pt_le_iff]
  refine ⟨h.fee le_rfl le_rfl, ?_⟩
  change ((Vec.prod μ x.val y.val).ap (S.app x.deg y.deg).hom).ap
      (k.Γ.app (τ x.deg y.deg) (σ (x.deg+d) (y.deg+e)) (h.fee le_rfl le_rfl)) =
    (Vec.prod μ (x.val.ap (f.Γ.app x.deg _ le_rfl)) (y.val.ap (g.Γ.app y.deg _ le_rfl))).ap
      (R.app (x.deg+d) (y.deg+e)).hom
  rw [← Vec.ap_comp, ← h.comm, Vec.ap_comp, Vec.prod_ap]

section

variable [VectorSpan C] [VectorSpan D] [VectorSpan E] [Vec.SpanProd μ]
variable {A : Type} [AddCommGroup A] [PartialOrder A] [IsDirectedOrder A]
  {r : RayData I A T}
variable {B : Type} [AddCommGroup B] [PartialOrder B] [IsDirectedOrder B]
  {s : RayData J B U}
variable {H : Type} [AddCommGroup H] [PartialOrder H]
  {t : RayData K H V}


lemma rel_pt (rl : ∀ x, (σ.left x).Rays s t) (rr : ∀ y, (σ.right y).Rays r t)
    (hz : t.IsWeak Z₁)
    (hx : r.SpannedHigh X) (hy : s.SpannedHigh Y)
    (hx₁ : r.SpannedHigh X₁) (hy₁ : s.SpannedHigh Y₁)
    (h : ∀ x y, k.pt (S.pt x y) ≤ R.pt (f.pt x) (g.pt y)) :
    S.Rel R f g k := by
  have fee : Fee τ σ d e c := fun x _ y _ a b =>
    (Pt.deg_mono (h ⟨x,0⟩ ⟨y,0⟩)).trans (σ.monotone a b)
  apply rel_high rl rr hz fee
  filter_upwards [hx, (r.high_shift d).eventually hx₁] with x hx hx₁
  filter_upwards [hy, (s.high_shift e).eventually hy₁] with y hy hy₁
  apply (hx.prod hy μ).ext ((hx₁.prod hy₁ μ).iso (R.app (x+d) (y+e))).spanned
  rintro _ ⟨v,-,w,-,rfl⟩
  rw [Vec.ap_comp, Vec.ap_comp, Vec.prod_ap]
  obtain ⟨_,hv⟩ := k.pt_le_iff.mp (h ⟨x,v⟩ ⟨y,w⟩)
  exact hv.symm

lemma natRel_pt (rl : ∀ x, (τ.left x).Rays s t) (rr : ∀ y, (τ.right y).Rays r t)
    (hz : t.IsWeak Z₁)
    (hx : r.SpannedHigh X) (hy : s.SpannedHigh Y)
    (hx₁ : r.SpannedHigh X₁) (hy₁ : s.SpannedHigh Y₁)
    {R : Stack μ τ X₁ Y₁ Z₁}
    {a : X ⟶ X₁} {b : Y ⟶ Y₁} {l : Z ⟶ Z₁}
    (h : ∀ x y, (S.pt x y).ap l = R.pt (x.ap a) (y.ap b)) :
    S.NatRel R a b l := by
  rw [← rel_ofNat]
  exact rel_pt rl rr hz hx hy hx₁ hy₁ (fun x y => by simpa using (h x y).le)

end

variable [Vec.Prod ν] [Vec.Push i] [Vec.Push j] [Vec.Push ℓ]

lemma Square.pt (a : S.Square S' p q w sq)
    (unit : (Vec.prod ν (Vec.push i Vec.one) (Vec.push j Vec.one)).ap (sq.app _ _).hom =
      Vec.push ℓ (Vec.prod μ Vec.one Vec.one))
    (x : Pt X) (y : Pt Y) :
    S'.pt (p.pt x) (q.pt y) = w.pt (S.pt x y) := by
  rw [a.eq_rebase]
  apply rebase_pt
  exact unit

variable {A : Type} [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [IsDirectedOrder A]
  {r : RayData I A T}
variable {B : Type} [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B] [IsDirectedOrder B]
  {s : RayData J B U}
variable {H : Type} [AddCommGroup H] [PartialOrder H] [IsOrderedAddMonoid H] [IsDirectedOrder H]
  {t : RayData K H V}

variable [VectorSpan C] [VectorSpan D] [VectorSpan C'] [VectorSpan D'] [VectorSpan E']
  [Vec.SpanPush i] [Vec.SpanPush j] [Vec.SpanProd ν]

set_option backward.isDefEq.respectTransparency false in
lemma square_pt (rl : ∀ x, (τ.left x).Rays s t) (rr : ∀ y, (τ.right y).Rays r t)
    (hz : t.IsWeak Z') (hx : r.SpannedHigh X) (hy : s.SpannedHigh Y)
    (unit : (Vec.prod ν (Vec.push i Vec.one) (Vec.push j Vec.one)).ap (sq.app _ _).hom =
      Vec.push ℓ (Vec.prod μ Vec.one Vec.one))
    (h : ∀ x y, S'.pt (p.pt x) (q.pt y) = w.pt (S.pt x y)) :
    S.Square S' p q w sq := by
  suffices S' = S.rebase p q w sq S'.can_transfer by rw [this]; exact square_rebase ..
  apply ext_high hz rl rr
  filter_upwards [hx] with x hx
  filter_upwards [hy] with y hy
  ext : 1
  have b := ((hx.push i).iso (p.app x)).prod ((hy.push j).iso (q.app y)) ν
  apply b.ext (b.iso (S'.app x y)).spanned
  rintro _ ⟨_, ⟨_, ⟨v,-,rfl⟩,rfl⟩, _, ⟨_, ⟨w',-,rfl⟩,rfl⟩,rfl⟩
  exact Pt.mk_eq_mk.mp ((h ⟨x,v⟩ ⟨y,w'⟩).trans (S.rebase_pt p q w sq _ unit _ _).symm)

end Stack

namespace Txn

variable {F : C ⥤ D} {G : C' ⥤ D'} {sq : i ⋙ G ≅ F ⋙ j} {τ σ : TMap T U}
variable {S : Txn F τ X Y} {S' : Txn G τ X' Y'}
variable {R : Txn F σ X₁ Y₁} {R' : Txn G σ X₁' Y₁'}


variable [Vec.Push F] [Vec.Push G] [Vec.Push i] [Vec.Push j]

lemma Square.pt (a : S.Square S' p q sq)
    (unit : (Vec.push G (Vec.push i Vec.one)).ap (sq.hom.app _) =
      Vec.push j (Vec.push F Vec.one))
    (x : Pt X) :
    S'.pt (p.pt x) = q.pt (S.pt x) := by
  rw [a.eq_rebase]
  apply rebase_pt
  exact unit

variable {A : Type} [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [IsDirectedOrder A]
  {r : RayData I A T}
variable {B : Type} [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B] [IsDirectedOrder B]
  {s : RayData J B U}

variable [VectorSpan C] [VectorSpan C'] [VectorSpan D'] [Vec.SpanPush i] [Vec.SpanPush G]

set_option backward.isDefEq.respectTransparency false in
lemma square_pt (rays : τ.Rays r s) (hy : s.IsWeak Y') (hx : r.SpannedHigh X)
    (unit : (Vec.push G (Vec.push i Vec.one)).ap (sq.hom.app _) =
      Vec.push j (Vec.push F Vec.one))
    (h : ∀ x, S'.pt (p.pt x) = q.pt (S.pt x)) :
    S.Square S' p q sq := by
  suffices S' = S.rebase p q sq S'.can_transfer by rw [this]; exact square_rebase ..
  apply ext_high hy rays
  filter_upwards [hx] with x hx
  ext : 1
  have b := ((hx.push i).iso (p.app x)).push G
  apply b.ext (b.iso (S'.app x)).spanned
  rintro _ ⟨_, ⟨_, ⟨v,-,rfl⟩,rfl⟩,rfl⟩
  exact Pt.mk_eq_mk.mp ((h ⟨x,v⟩).trans (S.rebase_pt p q sq _ unit _).symm)

end Txn
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
