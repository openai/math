module

public import OAI.NumberTheory.Langlands.AG.QC.FpqcGlue
public import OAI.NumberTheory.Langlands.AG.QC.Move

/-! # fpqc descent of sections and homomorphisms -/

@[expose] public section
open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.QC

variable {k : Type} [CommRing k] {X Y : Space k} {A : CommAlgCat.{0} k} {M N : QC X}


/-- Glue sections using a stable, single-valued, locally total relation. -/
lemma exists_sec (R : ∀ {A} (x : X A), M.obj x → Prop)
    (stable : ∀ {A B} {x : X A} {y} (φ : A ⟶ B) (e : X.map φ x = y)
      {m}, R x m → R y (M.map φ e m))
    (uniq : ∀ {A} (x : X A) {m n}, R x m → R x n → m = n)
    (cover : ∀ {A} (x : X A), FLocal A fun φ => ∃ m, R (X.map φ x) m) :
    ∃ s : M.Sec, ∀ ⦃A⦄ (x : X A) ⦃m⦄, R x m → s.eval x = m := by
  choose t ht using fun A (x : X A) =>
    exists_value (x := x) (fun _ _ _ => R _)
      (fun _ ψ _ _ _ h _ r => stable ψ h r) (fun _ _ _ _ _ r => uniq _ r) (cover x)
  have ok {A} (x : X A) {m} (h : R x m) : t _ x = m :=
    (M.map_id _ _).symm.trans (ht _ x (𝟙 _) (X.map_id x) h)
  refine ⟨⟨fun x => t _ x, ?_⟩, fun _ x _ => ok x⟩
  intro A B x y φ e
  refine eq_of_fLocal ((cover y).mono ?_)
  rintro C ψ ⟨m, h⟩
  rw [M.map_map, ht _ y _ rfl h]
  exact ht _ x _ _ h

/-- Glue homomorphisms using a partial graph. The covering condition says
that locally on affine points there's a linear map related on all inputs. -/
lemma exists_hom (R : ∀ {A} (x : X A), M.obj x → N.obj x → Prop)
    (stable : ∀ {A B} {x : X A} {y} (φ : A ⟶ B) (e : X.map φ x = y)
      {m n}, R x m n → R y (M.map φ e m) (N.map φ e n))
    (uniq : ∀ {A} (x : X A) {m n n'}, R x m n → R x m n' → n = n')
    (cover : ∀ {A} (x : X A), FLocal A fun {B} φ =>
      ∃ g : _ →ₗ[B] _, ∀ m, R (X.map φ x) m (g m)) :
    ∃ f : M ⟶ N, ∀ ⦃A⦄ (x : X A) ⦃m n⦄, R x m n → f.app x m = n := by
  have H (A) (x : X A) (m : M.obj x) :
      ∃ t, ∀ ⦃B⦄ (φ : A ⟶ B) ⦃y⦄ (e : X.map φ x = y) ⦃n⦄,
        R y (M.map φ e m) n → N.map φ e t = n := by
    refine exists_value (fun φ _ e => R _ (M.map φ e m)) ?_
      (fun _ _ _ _ _ r => uniq _ r) ((cover x).mono fun _ ⟨_, h⟩ => ⟨_, h _⟩)
    intro B C φ ψ y z h e n r
    simpa only [M.map_map] using stable ψ e r
  choose f hf using H
  have nat {A B} {x : X A} {y} (φ : A ⟶ B) (e : X.map φ x = y) (m) :
      f _ y (M.map φ e m) = N.map φ e (f _ x m) := by
    refine eq_of_fLocal ((cover y).mono ?_)
    rintro C ψ ⟨g, h⟩
    rw [hf _ y _ _ rfl (h _), M.map_map, N.map_map]
    exact (hf _ x m _ _ (h _)).symm
  refine ⟨⟨fun x => f _ x, ?_, ?_, @nat⟩, ?_⟩
  · intro A x m n
    refine eq_of_fLocal ((cover x).mono ?_)
    rintro B φ ⟨g, h⟩
    rw [N.map_add', hf _ _ _ _ rfl (h _), hf _ _ _ _ rfl (h _),
      hf _ _ _ _ rfl (h _), M.map_add', g.map_add]
  · intro A x a m
    refine eq_of_fLocal ((cover x).mono ?_)
    rintro B φ ⟨g, h⟩
    rw [N.map_smul', hf _ _ _ _ rfl (h _), hf _ _ _ _ rfl (h _), M.map_smul', g.map_smul]
  · intro A x m n r
    exact (N.map_id _ _).symm.trans (hf _ x m _ (X.map_id x) (by simpa using r))

end OAI.NumberTheory.Langlands.AG.QC

namespace OAI.NumberTheory.Langlands.AG.FpqcJoint

open QC

variable {k : Type} [CommRing k] {X : Space k} {M N : QC X}
variable {ι : Type*} {Y : ι → Space k} {a : ∀ i, Y i ⟶ X}
variable (h : FpqcJoint a)
include h

lemma sec_ext {s t : M.Sec} (e : ∀ i, s.pull (a i) = t.pull (a i)) :
    s = t := by
  refine Sec.ext fun A x => eq_of_fLocal ((h x).mono ?_)
  rintro B φ ⟨i, y, hy⟩
  rw [s.naturality, t.naturality, ← hy]
  exact congrArg (·.eval y) (e i)

lemma qc_ext {f g : M ⟶ N}
    (e : ∀ i, (pull (a i)).map f = (pull (a i)).map g) : f = g := by
  refine QC.hom_ext fun A x m => eq_of_fLocal ((h x).mono ?_)
  rintro B φ ⟨i, y, hy⟩
  rw [← f.naturality, ← g.naturality]
  have H (z : X B) (ee : (a i).app y = z) (u : M.obj z) :
      f.app z u = g.app z u := by
    subst z
    exact congrArg (fun p => p.app y u) (e i)
  exact H _ hy _

set_option backward.isDefEq.respectTransparency.types false in
lemma exists_sec (s : ∀ i, ((pull (a i)).obj M).Sec)
    (agree : ∀ i j ⦃A⦄ (y : Y i A) (z : Y j A)
      (e : (a i).app y = (a j).app z),
      M.move e ((s i).eval y) = (s j).eval z) :
    ∃ t : M.Sec, ∀ i, t.pull (a i) = s i := by
  refine Exists.imp ?_ (QC.exists_sec
    (fun x m => ∃ (i : _) (y : _) (e : (a i).app y = x), M.move e ((s i).eval y) = m)
    ?_ ?_ ?_)
  · exact fun _ H i => Sec.ext fun _ y => H _ ⟨i, y, rfl, rfl⟩
  · rintro A B _ x φ e _ ⟨i, y, rfl, rfl⟩
    refine ⟨i, _, ((a i).naturality φ y).trans e, ?_⟩
    rw [← (s i).naturality φ (x := y) rfl]
    simp
  · rintro A _ _ _ ⟨i, y, rfl, rfl⟩ ⟨j, z, e, rfl⟩
    exact (agree j i z y e).symm
  · intro A x
    refine (h x).mono ?_
    rintro B φ ⟨i, y, e⟩
    exact ⟨_, i, y, e, rfl⟩

lemma exists_qc_hom
    (f : ∀ i, (pull (a i)).obj M ⟶ (pull (a i)).obj N)
    (agree : ∀ i j ⦃A⦄ (y : Y i A) (z : Y j A)
      (e : (a i).app y = (a j).app z) (m),
      N.move e ((f i).app y m) = (f j).app z (M.move e m)) :
    ∃ g : M ⟶ N, ∀ i, (pull (a i)).map g = f i := by
  let R {A} (x : X A) (m : M.obj x) (n : N.obj x) :=
    ∃ (i : _) (y : _) (e : (a i).app y = x),
      (f i).app y (M.move e.symm m) = N.move e.symm n
  refine Exists.imp ?_ (QC.exists_hom R ?_ ?_ ?_)
  · exact fun _ H i => QC.hom_ext fun _ y m => H _ ⟨i, y, rfl, rfl⟩
  · rintro A B _ x φ e m n ⟨i, y, rfl, v⟩
    refine ⟨i, _, ((a i).naturality φ y).trans e, ?_⟩
    rw [M.move_map, N.move_map, ← show (f i).app y m = n from v]
    exact (f i).naturality φ rfl m
  · rintro A _ m n n' ⟨i, y, rfl, v⟩ ⟨j, z, e, v'⟩
    apply (N.moveEquiv e.symm).injective
    change N.move e.symm n = N.move e.symm n'
    rw [← v', ← show (f i).app y m = n from v]
    exact agree i j y z e.symm m
  · intro A x
    refine (h x).mono ?_
    rintro B φ ⟨i, y, e⟩
    rw [← e]
    exact ⟨(f i).appL y, fun _ => ⟨i, y, rfl, rfl⟩⟩

end OAI.NumberTheory.Langlands.AG.FpqcJoint
