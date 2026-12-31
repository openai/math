module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Mast

/-!
# Postcompose a wear
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open _root_.CategoryTheory DG LatticeModifications Emission PIT Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J L : Type}

variable {x : Lot K I} {y : Lot K J} {z : Lot K L}
  {π : J → I} {ρ : L → J}

variable {D : Type} [AddCommGroup D] {eff : D → Prop}
variable {C C' : Type*} [Category* C] [Category* C']
variable {X : (x.core.seeds eff).Rep C} {Y : (y.core.seeds eff).Rep C}
  {Z : (z.core.seeds eff).Rep C}

variable {M : Manifest x π y} {N : Manifest y ρ z} {P : Manifest x (π ∘ ρ) z}

def Rigging.comp (r : Rigging π X Y) (s : Rigging ρ Y Z) :
    Rigging (π ∘ ρ) X Z where
  shift := ⟨fun c => s.shift.grown (r.next c)⟩
  iso c a := r.iso c a ≪≫ s.iso (r.next c) a
  vertical c _ _ g := (r.vertical c g).id_comp (s.vertical (r.next c) g)

theorem iso_of_fraction {A B A' B' : C} {f : A ⟶ B} {e : A ≅ A'} {d : B ≅ B'}
    {p : A' ⟶ A'} {g : A' ⟶ B'} (hf : IsIso f) (hp : IsIso p)
    (h : Fraction f e d p g) : IsIso g := by
  rw [← h]
  infer_instance

def Manifest.Chains (M : Manifest x π y) (N : Manifest y ρ z)
    (P : Manifest x (π ∘ ρ) z) : Prop :=
  ∀ c d p f q g r h, M.sends c d p f q g →
    N.sends (rep π c) (rep π d) q g r h → P.sends c d p f r h

def Wears.comp (r : Wears M X Y) (s : Tacks N Y Z) (h : M.Chains N P) :
    Wears P X Z where
  toRigging := r.toRigging.comp s.toRigging
  sale c d f := by
    obtain ⟨t, ht, hn⟩ := r.sale c d f
    obtain ⟨u, hu, hh⟩ := s.shunt (r.next c) (r.next d) t
    refine ⟨u, h _ _ _ _ _ _ _ _ ht hu, fun a => ?_⟩
    obtain ⟨hp, hf⟩ := hn a
    obtain ⟨q, hq, hd, hn⟩ := hh a
    exact ⟨iso_of_fraction hp hq hd, hf.comp hd hn⟩

variable (F : C ⥤ C')

theorem map_fraction {A B A' B' : C} {f : A ⟶ B} {e : A ≅ A'} {d : B ≅ B'}
    {p : A' ⟶ A'} {g : A' ⟶ B'} (h : Fraction f e d p g) :
    Fraction (F.map f) (F.mapIso e) (F.mapIso d) (F.map p) (F.map g) := by
  simpa only [Functor.map_comp] using! congrArg F.map h

def Rigging.post (r : Rigging π X Y) :
    Rigging π (X.post F) (Y.post F) where
  shift := r.shift
  iso c a := F.mapIso (r.iso c a)
  vertical c _ _ g := by
    have h := map_fraction F (r.vertical c g)
    rw [F.map_id] at h
    exact h

def Wears.post (r : Wears M X Y) :
    Wears M (X.post F) (Y.post F) where
  toRigging := r.toRigging.post F
  sale c d f := by
    obtain ⟨t, ht, hn⟩ := r.sale c d f
    refine ⟨t, ht, fun a => ?_⟩
    obtain ⟨hp, hf⟩ := hn a
    exact ⟨inferInstanceAs (IsIso (F.map (hor Y (r.next c) (r.next c) a t.den))),
      map_fraction F hf⟩

theorem left_fraction {G : Graph} {R R' : G.Rep C} (i : R' ≅ R) {c d} {f : G.edge c d}
    {A B} {e : R.obj c ≅ A} {j : R.obj d ≅ B} {p g}
    (h : Fraction (R.map f) e j p g) :
    Fraction (R'.map f) (Graph.Rep.isoAt i c ≪≫ e) (Graph.Rep.isoAt i d ≪≫ j) p g := by
  simpa only [Fraction, Iso.trans_hom, Iso.trans_inv, Category.assoc,
    Signal.isoAt_hom_nat_assoc, Iso.inv_hom_id_assoc] using h

variable {X' : (x.core.seeds eff).Rep C}

def Rigging.left (r : Rigging π X Y) (i : X' ≅ X) :
    Rigging π X' Y where
  shift := r.shift
  iso c a := Graph.Rep.isoAt i _ ≪≫ r.iso c a
  vertical c _ _ g := left_fraction i (r.vertical c g)

def Wears.left (r : Wears M X Y) (i : X' ≅ X) :
    Wears M X' Y where
  toRigging := r.toRigging.left i
  sale c d f := by
    obtain ⟨t, h, k⟩ := r.sale c d f
    exact ⟨t, h, fun a => ⟨(k a).1, left_fraction i (k a).2⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
