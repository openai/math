module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Push
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic

/-!
# Point calculations

Additive calculations on points in a fixed degree. Testing comparison
after sum or after injective shifts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.CategoryTheory CategoryTheory Limits SharedCat
variable {I J K : Type*} [Finite I] [Finite J] [Finite K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]
variable [HasVectors C] [HasVectors D] [HasVectors E]
variable {X X' : Sh I T C} {Y Y' : Sh J U D} {Z : Sh K V E}
variable {α : Type*} {d : T} {e : U}

def Pt.Additive (f : Pt X → Pt Y) : Prop :=
  ∀ d, ∃ e, ∃ g : Vec ((Γ X).obj d) →+ Vec ((Γ Y).obj e),
    ∀ v, f ⟨d,v⟩ = ⟨e,g v⟩

section
variable [LinearOrder I] [LinearOrder J] [LinearOrder K]

theorem Txn.pt_additive {F : C ⥤ D} [F.Additive] [Vec.Push F]
    {τ : TMap T U} (S : Txn F τ X Y) :
    Pt.Additive S.pt :=
  fun _ => ⟨_, AddMonoidHom.mk' S.vec (by simp [Txn.vec]), fun _ => rfl⟩

variable {μ : BiAdd C D E} [Vec.Prod μ] {τ : TMap₂ T U V} (S : Stack μ τ X Y Z)

theorem Stack.pt_additive_left (x : Pt X) :
    Pt.Additive (S.pt x) :=
  fun _ => ⟨_, AddMonoidHom.mk' (S.vec x.val) (by simp [Stack.vec]), fun _ => rfl⟩

theorem Stack.pt_additive_right (y : Pt Y) :
    Pt.Additive (fun x => S.pt x y) :=
  S.flip.pt_additive_left y

end

namespace Pt

variable {x x' : Pt X}

omit [AddCommGroup T] [IsOrderedAddMonoid T] [AddCommGroup U] [IsOrderedAddMonoid U] in
theorem Additive.congr_deg {f : Pt X → Pt Y} (hf : Additive f) (h : x.deg = x'.deg) :
    (f x).deg = (f x').deg := by
  cases x; cases x'; cases h
  obtain ⟨_,_,eq⟩ := hf ‹T›
  rw [eq, eq]

private lemma vec_ap_zsmul {A B : C} (c : ℤ) (v : Vec A) (f : A ⟶ B) :
    v.ap (c • f) = c • v.ap f :=
  map_zsmul (AddMonoidHom.mk' (fun f : A ⟶ B => v.ap f) (by simp)) _ _

theorem Additive.map_zsum {f : Pt X → Pt Y} (hf : Additive f)
    (x : Pt X') (y : Pt Y') (s : Finset α) (c : α → ℤ)
    (a : α → Sat X' X d) (b : α → Sat Y' Y e)
    (deg : ∀ v, v.deg = x.deg + d → (f v).deg = y.deg + e)
    (h : ∀ i ∈ s, f ((a i).pt x) = (b i).pt y) :
    f ((∑ i ∈ s, c i • a i).pt x) = (∑ i ∈ s, c i • b i).pt y := by
  obtain ⟨e',g,hg⟩ := hf (x.deg+d)
  have he := deg ⟨_,0⟩ rfl
  rw [hg] at he
  change e' = _ at he
  subst e'
  simp only [Sat.pt, hg, mk_eq_mk] at h ⊢
  simp
  exact Finset.sum_congr rfl fun i hi => by rw [vec_ap_zsmul, vec_ap_zsmul, map_zsmul, h i hi]

theorem Additive.map_sum {f : Pt X → Pt Y} (hf : Additive f)
    (x : Pt X') (y : Pt Y') (s : Finset α)
    (a : α → Sat X' X d) (b : α → Sat Y' Y e)
    (deg : ∀ v, v.deg = x.deg + d → (f v).deg = y.deg + e)
    (h : ∀ i ∈ s, f ((a i).pt x) = (b i).pt y) :
    f ((∑ i ∈ s, a i).pt x) = (∑ i ∈ s, b i).pt y := by
  simpa using hf.map_zsum x y s (fun _ => 1) a b deg h

lemma sum_le (s : Finset α) (f : α → Sat X X' d)
    (deg : x.deg ≤ x'.deg)
    (h : ∀ i ∈ s, (f i).pt x ≤ (f i).pt x') :
    (∑ i ∈ s, f i).pt x ≤ (∑ i ∈ s, f i).pt x' := by
  refine ⟨add_le_add_left deg d, ?_⟩
  simp [Sat.pt]
  exact Finset.sum_congr rfl fun i hi => val_ap_of_le (h i hi)

lemma le_of_reg {p : Cut T} (hp : QSlot.Reg X p)
    (deg : x.deg ≤ x'.deg)
    {y : Pt X} (left : x ≤ y) (right : x' ≤ y)
    (bound : y.deg ≤ x'.deg + p.val) : x ≤ x' := by
  let i := homOfLE (deg_mono right)
  have : Mono (X.map i) := hp.mono_map i bound
  have : Mono ((Γ X).map i) := inferInstanceAs <| Mono ((sections I C).map (X.map i))
  refine ⟨deg, Vec.ap_injective ((Γ X).map i) ?_⟩
  rw [← Vec.ap_comp, ← Functor.map_comp]
  exact (val_ap_of_le left).trans (val_ap_of_le right).symm

lemma le_relax (x : Pt X) (h : 0 ≤ d) :
    x ≤ ((Sat.id X).relax h).pt x := by
  simpa using (Sat.id X).pt_relax h x

end Pt
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
