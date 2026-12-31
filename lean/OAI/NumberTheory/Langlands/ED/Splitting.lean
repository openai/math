module

public import OAI.NumberTheory.Langlands.ED.ProductDomain
public import OAI.NumberTheory.Langlands.ED.PencilBasic
import OAI.NumberTheory.Langlands.ED.Width.WidthBasic

/-! # Working with splittings of products on pairs of widths -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open scoped Ac

section

variable {C D E : Ac} {X Y Z X' Y' Z' X'' Y'' : C} {U V U' V' : D}

/-- Commutativity of an isomorphism square. -/
def Fits (i : IsoA X X') (j : IsoA Y Y') (f : Mor X Y) (g : Mor X' Y') : Prop :=
  f ≫ₐ j.hom = i.hom ≫ₐ g

namespace Fits

variable {i : IsoA X X'} {j : IsoA Y Y'} {f : Mor X Y} {g : Mor X' Y'}

theorem eq (h : Fits i j f g) : f ≫ₐ j.hom = i.hom ≫ₐ g := h

theorem eq_left (h : Fits i j f g) {f' : Mor X Y} (h' : Fits i j f' g) : f = f' :=
  j.hom_isIso.cancel_right.mp (h.eq.trans h'.eq.symm)

theorem refl (f : Mor X Y) : Fits (.refl X) (.refl Y) f f := by simp [Fits]

theorem symm (h : Fits i j f g) : Fits i.symm j.symm g f := by
  change g ≫ₐ j.inv = i.inv ≫ₐ f
  apply i.hom_isIso.cancel_left.mp
  rw [← Mor.seq_assoc, ← h.eq]
  simp

theorem trans (h : Fits i j f g) {i' : IsoA X' X''} {j' : IsoA Y' Y''} {g' : Mor X'' Y''}
    (h' : Fits i' j' g g') : Fits (i.trans i') (j.trans j') f g' := by
  rw [Fits, IsoA.trans_hom, IsoA.trans_hom, ← Mor.seq_assoc, h.eq, Mor.seq_assoc,
    h'.eq, Mor.seq_assoc]

theorem seq (h : Fits i j f g) {k : IsoA Z Z'} {f' : Mor Y Z} {g' : Mor Y' Z'}
    (h' : Fits j k f' g') : Fits i k (f ≫ₐ f') (g ≫ₐ g') := by
  rw [Fits, Mor.seq_assoc, h'.eq, ← Mor.seq_assoc, h.eq, Mor.seq_assoc]

theorem aid (i : IsoA X X') : Fits i i (aid X) (aid X') := by simp [Fits]

theorem neg (h : Fits i j f g) : Fits i j (-f) (-g) := by simp [Fits,h.eq]

theorem map (h : Fits i j f g) (F : AF C D) :
    Fits (F.iso i) (F.iso j) (F.map f) (F.map g) := by
  simpa using! congrArg F.map h.eq

theorem map₂ (P : BiAF C D E) (h : Fits i j f g)
    {k : IsoA U U'} {l : IsoA V V'} {u : Mor U V} {v : Mor U' V'}
    (h' : Fits k l u v) :
    Fits (P.iso i k) (P.iso j l) (P.map f u) (P.map g v) := by
  change _ ≫ₐ P.map _ _ = P.map _ _ ≫ₐ _
  rw [← P.map_seq, h.eq, h'.eq, P.map_seq]

end Fits

end

/-- Width-sum is injective. -/
theorem sum_inj {d e : Type} {W W' : Width d} {V V' : Width e}
    (h : W.sum V = W'.sum V') : W = W' ∧ V = V' := by
  constructor
  · apply Width.ext
    intro i j
    simpa using congrArg (fun X => X.val (Sum.inl i) (Sum.inl j)) h
  · apply Width.ext
    intro i j
    simpa using congrArg (fun X => X.val (Sum.inr i) (Sum.inr j)) h

/-- Extend dependently typed data from split widths. -/
theorem extend_split {d e : Type} {D : Set (Width d)} {E : Set (Width e)}
    (S : Width (d ⊕ e) → Type*) (s₀ : ∀ X, S X)
    (s : ∀ W ∈ D, ∀ V ∈ E, S (W.sum V)) :
    ∃ t : ∀ X, S X, ∀ W (hw : W ∈ D) V (hv : V ∈ E), t (W.sum V) = s W hw V hv := by
  have aux (X) : ∃ u : S X, ∀ W (hw : W ∈ D) V (hv : V ∈ E) (h : W.sum V = X),
      u = h ▸ s W hw V hv := by
    by_cases hx : X ∈ split D E
    · obtain ⟨W,hw,V,hv,rfl⟩ := hx
      refine ⟨s W hw V hv, fun _ _ _ _ h => ?_⟩
      obtain ⟨rfl,rfl⟩ := sum_inj h
      rfl
    · exact ⟨s₀ X, fun W hw V hv h => (hx ⟨W,hw,V,hv,h⟩).elim⟩
  choose t ht using aux
  exact ⟨t,fun W hw V hv => ht _ W hw V hv rfl⟩

open Division (Arrow symbol)

variable [Division]
variable {d e : Type} [Fintype d] [Fintype e] {D : Set (Width d)} {E : Set (Width e)}
variable {W W' : Width d} {V V' : Width e}
variable {C C' F : Ac} {P : BiAF C C' F} {R : Target F}
variable {A : Diagram d C} {B : Diagram e C'} {X Y : Diagram (d ⊕ e) F}

theorem Diagram.fits_symbols [Division.Laws] {U U' : Width d} (A : Diagram d C)
    (h : W = W') (k : U = U')
    {f : Arrow W U} {g : Arrow W' U'} (e : symbol f = symbol g) :
    Fits (.ofEq (congrArg A h)) (.ofEq (congrArg A k)) (A.map f) (A.map g) :=
  A.map_symbols h k e

namespace Splitting

/-- Construct a splitting from pointwise isomorphisms. -/
theorem build
    (i : ∀ W ∈ D, ∀ V ∈ E, IsoA (X (W.sum V)) (P (A W) (B V)))
    (h : ∀ ⦃W W' V V'⦄ (hw : W ∈ D) (hw' : W' ∈ D) (hv : V ∈ E) (hv' : V' ∈ E)
        (f : Arrow W W') (g : Arrow V V'),
      Fits (i W hw V hv) (i W' hw' V' hv') (X.map (Division.box f g))
        (P.map (A.map f) (B.map g))) :
    Nonempty (Splitting P D E A B X) := by
  classical
  exact ⟨{
    hom := fun W V => if p : W ∈ D ∧ V ∈ E then (i W p.1 V p.2).hom else 0
    inv := fun W V => if p : W ∈ D ∧ V ∈ E then (i W p.1 V p.2).inv else 0
    hom_inv := by intros; simp_all
    inv_hom := by intros; simp_all
    natural := by
      intro W W' V V' hw hw' hv hv' f g
      simpa [hw,hw',hv,hv'] using (h hw hw' hv hv' f g).eq
  }⟩

variable (s : Splitting P D E A B X)

/-- Isomorphism at split width. -/
def iso (hw : W ∈ D) (hv : V ∈ E) : IsoA (X (W.sum V)) (P (A W) (B V)) :=
  ⟨s.hom W V,s.inv W V,s.hom_inv hw hv,s.inv_hom hw hv⟩

theorem fits (hw : W ∈ D) (hw' : W' ∈ D) (hv : V ∈ E) (hv' : V' ∈ E)
    (f : Arrow W W') (g : Arrow V V') :
    Fits (s.iso hw hv) (s.iso hw' hv')
      (X.map (Division.box f g)) (P.map (A.map f) (B.map g)) :=
  s.natural hw hw' hv hv' f g

/-- Isomorphism at a width given as split by an equality. -/
def isoAt (hw : W ∈ D) (hv : V ∈ E) {U} (h : U = W.sum V) :
    IsoA (X U) (P (A W) (B V)) :=
  (IsoA.ofEq (congrArg X h)).trans (s.iso hw hv)

theorem fitsAt [Division.Laws]
    (hw : W ∈ D) (hw' : W' ∈ D) (hv : V ∈ E) (hv' : V' ∈ E)
    {U U'} (h : U = W.sum V) (h' : U' = W'.sum V')
    (f : Arrow W W') (g : Arrow V V')
    {x : Arrow U U'} (hx : symbol x = symbol (Division.box f g)) :
    Fits (s.isoAt hw hv h) (s.isoAt hw' hv' h')
      (X.map x) (P.map (A.map f) (B.map g)) :=
  (X.fits_symbols h h' hx).trans (s.fits hw hw' hv hv' f g)

include s in
theorem transport (h : X.IsoOn Y (split D E)) :
    Nonempty (Splitting P D E A B Y) := by
  obtain ⟨i,hi⟩ := h.symm.exists_iso
  apply build (fun W hw V hv => (i _ (sum_mem_split hw hv)).trans (s.iso hw hv))
  intro W W' V V' hw hw' hv hv' f g
  exact Fits.trans (hi _ _ _) (s.fits hw hw' hv hv' f g)

end Splitting

/-- Choose a splitting. -/
def IsBox.splitting (h : IsBox R P D E A B X) : Splitting P D E A B X :=
  Classical.choice h.splits

end OAI.NumberTheory.Langlands.ED
