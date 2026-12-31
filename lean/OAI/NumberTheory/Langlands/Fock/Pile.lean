module

public import OAI.NumberTheory.Langlands.Fock.Generate
public import OAI.NumberTheory.Langlands.AbelBipro
public import OAI.NumberTheory.Langlands.BiAF.BiExact
import OAI.NumberTheory.Langlands.BiproConcrete

/-!
# Finite sums of functors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Fock

open scoped Ac

variable {I J : Type} {C D E A B : Ac.{0}}

theorem finiteInd {P : ∀ (I : Type) [Finite I], Prop}
    (iso : ∀ {I J} [Finite I] [Finite J], I ≃ J → P I → P J)
    (empty : P PEmpty) (option : ∀ {I} [Finite I], P I → P (Option I))
    (I : Type) [Finite I] : P I := by
  let := Fintype.ofFinite I
  exact Fintype.induction_empty_option (P := fun X _ => P X)
    (fun X Y _ e h =>
      letI : Finite X := Finite.of_equiv Y e.symm
      iso e h)
    empty (fun _ _ h => option h) I

namespace AddClosed

lemma isZero {P : C → Prop} (h : AddClosed P) {X} (z : IsZeroA X) : P X :=
  h.iso z.isoZero h.zero

lemma pile [Finite I] {P : C → Prop} (h : AddClosed P) {X : I → C}
    (k : ∀ i, P (X i)) : P (bipro X) := by
  refine finiteInd (P := fun I _ => ∀ X : I → C, (∀ i, P (X i)) → P (bipro X))
    ?_ ?_ ?_ I X k
  · intro _ _ _ _ e ih X k
    exact h.iso (bipro.reindex X e).symm (ih _ (fun i => k (e i)))
  · exact fun X _ => h.isZero (bipro.isZero_of_empty X)
  · intro _ _ ih X k
    exact h.iso (BiproData.option X (biproData _)).iso.symm
      (h.add (k none) (ih _ (fun i => k (some i))))

end AddClosed

variable [Finite I] [Finite J]

def unpile (X : I → C) (i) (h : ∀ j, j ≠ i → IsZeroA (X j)) :
    IsoA (bipro X) (X i) where
  hom := bipro.proj X i
  inv := bipro.incl X i
  inv_hom := bipro.incl_proj ..
  hom_inv := by
    refine bipro.ext_in (fun j => ?_)
    by_cases k : j = i
    · subst j; simp
    exact ((h j k).eq_to _).trans ((h j k).eq_to _).symm

@[instance_reducible] def pile (F : I → AF C D) : AF C D where
  obj X := bipro (fun i => F i X)
  map f := bipro.map (fun i => (F i).map f)
  map_aid _ := by simp
  map_seq _ _ := by rw [bipro.map_seq_map]; simp
  map_add f g := by simp [bipro.map_add]

lemma pile_exact [Abel C] [Abel D] {F : I → AF C D} (e : ∀ i, (F i).Exact) :
    (pile F).Exact := by
  intro _ _ _ _ _ h
  exact ⟨(bipro.monic_map_iff _).mpr (fun i => (e i h).monic),
    (bipro.exact_map_iff ..).mpr (fun i => (e i h).exact),
    (bipro.epic_map_iff _).mpr (fun i => (e i h).epic)⟩

def unpileAI (F : I → AF C D) (i)
    (h : ∀ X j, j ≠ i → IsZeroA (F j X)) :
    AI (pile F) (F i) where
  app X := unpile _ i (h X)
  natural _ := bipro.map_proj _ i

@[instance_reducible] def pileBi (F : I → BiAF C D E) : BiAF C D E where
  obj X Y := bipro (fun i => F i X Y)
  map f g := bipro.map (fun i => (F i).map f g)
  map_aid _ _ := by simp
  map_seq _ _ _ _ := by rw [bipro.map_seq_map]; simp [BiAF.map_seq]
  add_map _ _ _ := by simp [bipro.map_add, BiAF.add_map]
  map_add _ _ _ := by simp [bipro.map_add, BiAF.map_add]

lemma pileBi_exact [Abel C] [Abel D] [Abel E] {F : I → BiAF C D E}
    (e : ∀ i, (F i).Exact) : (pileBi F).Exact where
  left X := pile_exact (F := fun i => (F i).left X) (fun i => (e i).left X)
  right Y := pile_exact (F := fun i => (F i).right Y) (fun i => (e i).right Y)

def unpileBi (F : I → BiAF C D E) (i)
    (h : ∀ X Y j, j ≠ i → IsZeroA (F j X Y)) :
    BiAI (pileBi F) (F i) where
  app X Y := unpile _ i (h X Y)
  natural _ _ := bipro.map_proj _ i

lemma scatter (m : BiAF C D E) (X : I → C) (Y : J → D)
    (Z : I × J → E) (w : ∀ i j, IsoA (m (X i) (Y j)) (Z (i,j))) :
    ∃ a : IsoA (m (bipro X) (bipro Y)) (bipro Z), ∀ i j,
      a.hom ≫ₐ bipro.proj Z (i,j) =
        m.map (bipro.proj X i) (bipro.proj Y j) ≫ₐ (w i j).hom := by
  let A := (m.right (bipro Y)).biproIso X
  let B (i) := ((m.left (X i)).biproIso Y).trans (bipro.iso (w i))
  refine ⟨A.trans ((bipro.iso B).trans (bipro.flattenProd Z)), fun i j => ?_⟩
  simp [A, B]
  erw [AF.biproIso_hom_proj_seq, ← Mor.seq_assoc]
  change (m.map _ _ ≫ₐ m.map _ _) ≫ₐ _ = _
  rw [← m.map_seq, Mor.seq_aid, Mor.aid_seq]

lemma distribute (m : BiAF C D E) (F : I → AF A C) (G : J → AF B D)
    (H : I × J → BiAF A B E)
    (w : ∀ i j, BiAI (m.pre (F i) (G j)) (H (i,j))) :
    Nonempty (BiAI (m.pre (pile F) (pile G)) (pileBi H)) := by
  choose t ht using fun X Y => scatter m (fun i => F i X) (fun j => G j Y)
    (fun p => H p X Y) (fun i j => (w i j).app X Y)
  refine ⟨⟨t, ?_⟩⟩
  intro X X' Y Y' f g
  change m.map (bipro.map (fun i => (F i).map f)) (bipro.map (fun j => (G j).map g)) ≫ₐ
    (t X' Y').hom = (t X Y).hom ≫ₐ bipro.map (fun p => (H p).map f g)
  apply bipro.ext_in
  rintro ⟨i,j⟩
  erw [Mor.seq_assoc, ht, ← Mor.seq_assoc, ← m.map_seq, bipro.map_proj, bipro.map_proj,
    m.map_seq]
  conv => rhs; rw [Mor.seq_assoc, bipro.map_proj, ← Mor.seq_assoc, ht]
  erw [Mor.seq_assoc, Mor.seq_assoc]
  congr 1
  exact (w i j).natural f g

end OAI.NumberTheory.Langlands.Fock
