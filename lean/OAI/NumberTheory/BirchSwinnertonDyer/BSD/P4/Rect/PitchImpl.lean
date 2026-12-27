module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Damp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.ProtoLaw

/-!
# Backing of the horizontal trivializations

Both marker and shot are split surjections with identical kernel,
identified in each finite fiber by row tests after the thick-slot
restriction. They therefore differ by an isomorphism which also has
support.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

open Log

section algebra

variable {R : Type} [Ring R] {A B D : Raw R} {S : Subring R}
variable {f : A ⟶ B} {g : A ⟶ D}

theorem Onto.after_epi (h : Onto S f) {𝒞 : Type*} [Category* 𝒞] (F : Raw R ⥤ 𝒞) :
    Epi (F.map f) :=
  let ⟨r,e,_⟩ := h.section'
  (SplitEpi.mk (F.map r) (by rw [← F.map_comp, e, F.map_id])).epi


private theorem Onto.cospan (p : Onto S f) (q : Onto S g)
    (h : ∀ u : A ⟶ A, u ≫ f = 0 → u ≫ g = 0) :
    ∃ k, f ≫ k = g ∧ k.over S := by
  obtain ⟨r,e,s⟩ := p.section'
  have t := h (f ≫ r - 𝟙 _) (by
    rw [Preadditive.sub_comp,Category.assoc,e,Category.comp_id,Category.id_comp,sub_self])
  rw [Preadditive.sub_comp,Category.id_comp,Category.assoc,sub_eq_zero] at t
  exact ⟨_,t,s.comp q.over⟩

theorem Onto.align (p : Onto S f) (q : Onto S g)
    (h : ∀ u : A ⟶ A, u ≫ f = 0 ↔ u ≫ g = 0) :
    ∃ i : B ≅ D, f ≫ i.hom = g ∧ i.hom.over S ∧ i.inv.over S := by
  obtain ⟨k,e,s⟩ := p.cospan q fun u => (h u).mp
  obtain ⟨l,d,t⟩ := q.cospan p fun u => (h u).mpr
  have := p.epi
  have := q.epi
  exact ⟨⟨k,l,
    by rw [← cancel_epi f, ← Category.assoc,e,d,Category.comp_id],
    by rw [← cancel_epi g, ← Category.assoc,d,e,Category.comp_id]⟩,
    e,s,t⟩

end algebra

namespace Backdrop

variable {C : Context} (D : Backdrop C) (Y : Primary) {p : Packet} {P Q : Pool C}
variable (hp : Here C p.face) (e : Free P (D.foot p.face))

section
variable {l : Nat.Primes} {T : Raw (C.R.F l)}


include hp e in
theorem shot_row {j} (pos : 0 < j) (le : j ≤ Y.height) {u} (hu : Y.Silent l (j-1) u) :
    (fwd C l).map (D.shot Y p P) ≫ (D.stalk p).row P Y l j u =
      D.anthem Y p l u ≫ (fwd C l).map (D.trickle Y p le) :=
  (D.zone hp e).shot_row (D.alive hp) (n := Y.height) (D.hdr_anthem Y hp e).toReads le_rfl pos le hu

include hp e in
theorem shot_kernel (f : T ⟶ (fwd C l).obj (D.warm Y p)) :
    f ≫ (fwd C l).map (D.shot Y p P) = 0 ↔ D.Muffled Y p l f := by
  constructor
  · intro h j pos le u hu
    rw [← D.shot_row Y hp e pos le hu, ← Category.assoc, h, zero_comp]
  · intro h
    apply (D.zone hp e).row_ext (D.alive hp)
    intro j pos le u hu
    rw [Category.assoc,D.shot_row Y hp e pos le hu,h j pos le u hu,zero_comp]

theorem marker_cast {A} (ha : Here C A.face) :
    D.marker Y (p := .cell A) ha ≫ eqToHom (D.cell_evening Y A ha) =
      D.shot Y (.cell A) (D.reference (.cell A)) :=
  D.pellet_cast Y A ha


theorem marker_kernel (f : T ⟶ (fwd C l).obj (D.warm Y p)) :
    f ≫ (fwd C l).map (D.marker Y hp) = 0 ↔ D.Muffled Y p l f := by
  cases p with
  | step s I => exact D.marker_step_kernel Y hp I l f
  | cell A =>
    rw [← cancel_mono ((fwd C l).map (eqToHom (D.cell_evening Y A hp))), zero_comp,
      Category.assoc, ← Functor.map_comp, D.marker_cast]
    exact D.shot_kernel Y hp (D.reference_free _) f

end

include e in
theorem marker_iff_shot {T} (u : T ⟶ D.warm Y p) :
    u ≫ D.marker Y hp = 0 ↔ u ≫ D.shot Y p P = 0 := by
  let l : Nat.Primes := ⟨2,Nat.prime_two⟩
  have ef {U} (f : T ⟶ U) : f = 0 ↔ (fwd C l).map f = 0 :=
    (by rw [← (fwd C l).map_zero]; exact ⟨congrArg _, fwd_inj l⟩)
  rw [ef, ef (u ≫ _), Functor.map_comp, Functor.map_comp, D.marker_kernel, D.shot_kernel Y hp e]


opaque tetherImpl (D : Backdrop C) (Y : Primary) (hp : Here C p.face) (e : Free P (D.foot p.face)) :
    { i : D.K Y p ≅ (D.stalk p).prototype P Y //
      D.marker Y hp ≫ i.hom = D.shot Y p P ∧
      i.hom.over (C.inBlockQ (C.halo (D.foot p.face) ∪ P.active)) ∧
      i.inv.over (C.inBlockQ (C.halo (D.foot p.face) ∪ P.active)) } :=
  Classical.indefiniteDescription _ (
    ((D.onto_marker Y hp).mono (C.inBlockQ_mono Set.subset_union_left)).align
      ((D.onto_shot Y hp e).mono (C.inBlockQ_mono (Set.union_subset_union (C.subset_halo _) le_rfl)))
      (D.marker_iff_shot Y hp e))

variable {l : Nat.Primes} {j : ℕ} {u : Module.Dual ℚ_[l] (Y.dR l)}

theorem tetherImpl_row (eq : Free Q (D.foot p.face)) (pos : 0 < j) (hu : Y.Silent l (j-1) u) :
    (fwd C l).map (D.tetherImpl Y hp e).1.hom ≫ (D.stalk p).row P Y l j u =
      (fwd C l).map (D.tetherImpl Y hp eq).1.hom ≫ (D.stalk p).row Q Y l j u := by
  rcases lt_or_ge Y.height j with h|h
  · rw [Stem.row_high _ _ _ _ h, Stem.row_high _ _ _ _ h, comp_zero, comp_zero]
  have := (D.onto_marker Y hp).after_epi (fwd C l)

  rw [← cancel_epi ((fwd C l).map (D.marker Y hp)),
    ← Category.assoc, ← Functor.map_comp, (D.tetherImpl Y hp e).2.1, D.shot_row Y hp e pos h hu]
  symm
  rw [← Category.assoc, ← Functor.map_comp, (D.tetherImpl Y hp eq).2.1, D.shot_row Y hp eq pos h hu]

end Backdrop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
