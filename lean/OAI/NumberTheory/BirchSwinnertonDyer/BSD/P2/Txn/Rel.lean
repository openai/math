module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Sat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn

/-!
# Comparisons on saturated arrows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open CategoryTheory Limits Filter BSD.SharedCat

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]

namespace Txn

variable {F : C ⥤ D} {G : D ⥤ E} {τ σ ρ : TMap T U} {μ ν : TMap U V}
variable {X X' X'' : Sh I T C} {Y Y' Y'' : Sh J U D} {Z Z' : Sh K V E}
variable {d d' : T} {e e' : U} {u : V}

/-- Compatibility of degrees D, E under twist maps τ and σ. -/
def Fee (τ σ : TMap T U) (d : T) (e : U) : Prop :=
  ∀ ⦃x y⦄, x + d ≤ y → τ x + e ≤ σ y

lemma fee_iff : Fee τ τ d e ↔ e ≤ τ.lin d :=
  ⟨fun h => by
      have := h (le_refl (0 + d))
      rw [τ.add] at this
      exact le_of_add_le_add_left this,
    fun h _ _ a => (add_le_add_right h _).trans (by rw [← τ.add]; exact τ.monotone a)⟩

lemma Fee.eq (τ : TMap T U) (d : T) : Fee τ τ d (τ.lin d) := fee_iff.2 le_rfl

lemma Fee.zero (τ : TMap T U) : Fee τ τ 0 0 := fee_iff.2 (by simp)

omit [IsOrderedAddMonoid T] in
lemma Fee.comp (h : Fee τ σ d e) (h' : Fee σ ρ d' e') :
    Fee τ ρ (d + d') (e + e') := by
  intro x y a
  rw [← add_assoc]
  apply (add_le_add_left (h le_rfl) _).trans
  apply h'
  rwa [add_assoc]

omit [IsOrderedAddMonoid T] [IsOrderedAddMonoid U] [IsOrderedAddMonoid V] in
lemma Fee.trans (h : Fee τ σ d e) (h' : Fee μ ν e u) :
    Fee (τ.trans μ) (σ.trans ν) d u := fun _ _ a => h' (h a)

/-- Compatibility of arrows with transaction comparisons. -/
structure Rel (S : Txn F τ X Y) (R : Txn F σ X' Y') (f : Sat X X' d) (g : Sat Y Y' e) :
    Prop where
  fee : Fee τ σ d e
  comm (x y : T) (a : x + d ≤ y) :
    F.map (f.Γ.app x y a) ≫ (R.app y).hom =
      (S.app x).hom ≫ g.Γ.app (τ x) (σ y) (fee a)

/-- Compatibility of ordinary arrows with transaction comparisons. -/
def NatRel (S : Txn F τ X Y) (R : Txn F τ X' Y') (f : X ⟶ X') (g : Y ⟶ Y') : Prop :=
  ∀ x : T, F.map ((Γmap f).app x) ≫ (R.app x).hom =
    (S.app x).hom ≫ (Γmap g).app (τ x)


variable {S : Txn F τ X Y} {R : Txn F σ X' Y'} {f : Sat X X' d} {g : Sat Y Y' e}

attribute [reassoc] Rel.comm

lemma Rel.mk' (fee : Fee τ σ d e)
    (comm : ∀ x, F.map (f.Γ.app x _ le_rfl) ≫ (R.app (x + d)).hom =
      (S.app x).hom ≫ g.Γ.app (τ x) (σ (x + d)) (fee le_rfl)) :
    S.Rel R f g := by
  refine ⟨fee, fun x y a => ?_⟩
  rw [← f.Γ.post (le_refl _) (homOfLE a), F.map_comp_assoc, R.naturality,
    ← Category.assoc, comm, Category.assoc, g.Γ.post]

lemma Rel.id (S : Txn F τ X Y) : S.Rel S (Sat.id X) (Sat.id Y) :=
  ⟨Fee.zero _, fun _ _ h => S.naturality (by simpa using h)⟩

lemma Rel.comp {R' : Txn F ρ X'' Y''} {f' : Sat X' X'' d'} {g' : Sat Y' Y'' e'}
    (h : S.Rel R f g) (h' : R.Rel R' f' g') :
    S.Rel R' (f.comp f') (g.comp g') := by
  refine ⟨h.fee.comp h'.fee, fun x z a => ?_⟩
  have b : x + d + d' ≤ z := by rwa [add_assoc]
  rw [Sat.Γ_comp, Sat.Γ_comp, Sat.comp_app', F.map_comp_assoc,
    h'.comm, h.comm_assoc, Sat.comp_app _ _ (h.fee le_rfl) (h'.fee b)]

set_option backward.isDefEq.respectTransparency false in
lemma Rel.trans {S' : Txn G μ Y Z} {R' : Txn G ν Y' Z'} {k : Sat Z Z' u}
    (h : S.Rel R f g) (h' : S'.Rel R' g k) :
    (S.trans S').Rel (R.trans R') f k := by
  refine ⟨h.fee.trans h'.fee, fun x y a => ?_⟩
  simp only [trans_app, Iso.trans_hom, Functor.mapIso_hom, Functor.comp_map, Category.assoc]
  rw [← G.map_comp_assoc, h.comm, G.map_comp_assoc, h'.comm]
  rfl

lemma Rel.relax (h : S.Rel R f g) (hd : d ≤ d') (he : e ≤ e') (fee : Fee τ σ d' e') :
    S.Rel R (f.relax hd) (g.relax he) :=
  ⟨fee, fun _ _ a => h.comm _ _ ((add_le_add_right hd _).trans a)⟩


lemma Rel.relax_left (h : S.Rel R f g) (hd : d ≤ d') : S.Rel R (f.relax hd) g :=
  h.relax hd le_rfl (fun _ _ a => h.fee ((add_le_add_right hd _).trans a))

@[reassoc]
lemma NatRel.comm {R : Txn F τ X' Y'} {i : X ⟶ X'} {j : Y ⟶ Y'} (h : S.NatRel R i j)
    (x : T) : F.map ((Γmap i).app x) ≫ (R.app x).hom =
    (S.app x).hom ≫ (Γmap j).app (τ x) := h x

lemma Rel.append {R' : Txn F σ X'' Y''} {i : X' ⟶ X''} {j : Y' ⟶ Y''}
    (h : S.Rel R f g) (h' : R.NatRel R' i j) :
    S.Rel R' (f.append i) (g.append j) := by
  refine ⟨h.fee, fun x y a => ?_⟩
  simp only [Sat.Γ_append, Sat.append_app]
  rw [F.map_comp_assoc, h'.comm, h.comm_assoc]

lemma Rel.prepend {S' : Txn F τ X'' Y''} {i : X'' ⟶ X} {j : Y'' ⟶ Y}
    (h : S.Rel R f g) (h' : S'.NatRel S i j) :
    S'.Rel R (f.prepend i) (g.prepend j) := by
  refine ⟨h.fee, fun x y a => ?_⟩
  simp only [Sat.Γ_prepend, Sat.prepend_app]
  rw [F.map_comp_assoc, h.comm, h'.comm_assoc]

lemma NatRel.ofNat {R : Txn F τ X' Y'} {i : X ⟶ X'} {j : Y ⟶ Y'} (h : S.NatRel R i j) :
    S.Rel R (Sat.ofNat i) (Sat.ofNat j) := (Rel.id R).prepend h

lemma Rel.nat {R : Txn F τ X' Y'} {f : Sat X X' 0} {g : Sat Y Y' 0} (h : S.Rel R f g) :
    S.NatRel R f.nat g.nat :=
  fun x => h.comm _ _ (by simp)

lemma rel_ofNat {R : Txn F τ X' Y'} {i : X ⟶ X'} {j : Y ⟶ Y'} :
    S.Rel R (Sat.ofNat i) (Sat.ofNat j) ↔ S.NatRel R i j :=
  ⟨fun h => by simpa using h.nat, NatRel.ofNat⟩

lemma rel_id (f : Sat X X' d) : (Txn.id X).Rel (Txn.id X') f f :=
  ⟨Fee.eq _ _, fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩

variable [F.Additive]

lemma Rel.zero (S : Txn F τ X Y) (R : Txn F σ X' Y') (fee : Fee τ σ d e) :
    S.Rel R (0 : Sat _ _ d) (0 : Sat _ _ e) := ⟨fee, by simp⟩

lemma Rel.add {f' : Sat X X' d} {g' : Sat Y Y' e} (h : S.Rel R f g) (h' : S.Rel R f' g') :
    S.Rel R (f + f') (g + g') :=
  ⟨h.fee, by intros; simp [h.comm, h'.comm]⟩

lemma Rel.neg (h : S.Rel R f g) : S.Rel R (-f) (-g) :=
  ⟨h.fee, by intros; simp [h.comm]⟩

lemma Rel.sub {f' : Sat X X' d} {g' : Sat Y Y' e} (h : S.Rel R f g) (h' : S.Rel R f' g') :
    S.Rel R (f - f') (g - g') := by simpa [sub_eq_add_neg] using h.add h'.neg

lemma Rel.zsmul (h : S.Rel R f g) (n : ℤ) : S.Rel R (n • f) (n • g) :=
  ⟨h.fee, by intros; simp [h.comm]⟩

lemma Rel.nsmul (h : S.Rel R f g) (n : ℕ) : S.Rel R (n • f) (n • g) := by
  simpa using h.zsmul n

lemma Rel.sum {ι : Type*} {f : ι → Sat X X' d} {g : ι → Sat Y Y' e}
    (fee : Fee τ σ d e) (s : Finset ι) (h : ∀ i ∈ s, S.Rel R (f i) (g i)) :
    S.Rel R (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Rel.zero S R fee
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

end Txn
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
