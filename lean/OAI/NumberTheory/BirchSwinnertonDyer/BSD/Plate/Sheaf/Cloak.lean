module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Pair
public import Mathlib.Topology.Inseparable

/-!
# Generization

Transport on stalks along the specialization preorder.
Given a continuous endomap pointwise specializing the identity,
a natural operation on sheaves over that map invisible on sections.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.Plate.Sheaf

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (A : Sheaf X) {x y z : X}

variable {A} in
lemma Good.of_specializes {s} (hs : A.Good x s) (h : y ⤳ x) : A.Good y s :=
  h.mem_open (A.isOpen_good s) hs

lemma exists_generize (h : y ⤳ x) :
    ∃ g : (A.stalk x).Hom (A.stalk y), ∀ s, A.Good x s → g (s x) = s y := by
  choose t ht et using (fun a : A.stalk x => A.realize a)
  let f (a : A.stalk x) := t a y
  have e {s} (hs : A.Good x s) : f (s x) = s y :=
    (((ht (s x)).eq hs (et (s x))).filter_mono h.nhds_le_nhds).self_of_nhds
  refine ⟨.mkZero (.mk' f ?_) (.of_part ?_) ?_, fun s hs => e hs⟩
  · rintro a b
    obtain ⟨_,ha,rfl⟩ := A.realize a
    obtain ⟨_,hb,rfl⟩ := A.realize b
    rw [e ha,e hb]
    exact e (ha.add hb)
  · intro i a
    change (A.stalk y).part i (f a) = f _
    obtain ⟨_,ha,rfl⟩ := A.realize a
    rw [e ha]
    exact (e (ha.part i)).symm
  · intro a
    change (A.stalk y).d (f a) = f _
    obtain ⟨_,ha,rfl⟩ := A.realize a
    rw [e ha]
    exact (e ha.d).symm

/-- Canonical transport on stalks. -/
def generize (h : y ⤳ x) : (A.stalk x).Hom (A.stalk y) :=
  (A.exists_generize h).choose

variable {A} in
lemma Good.generize {s} (hs : A.Good x s) (h : y ⤳ x) :
    A.generize h (s x) = s y :=
  (A.exists_generize h).choose_spec s hs

@[simp]
lemma generize_refl (h : x ⤳ x) : A.generize h = (A.stalk x).id := by
  ext a
  obtain ⟨_,ha,rfl⟩ := A.realize a
  exact ha.generize h

@[simp]
lemma generize_generize (h : y ⤳ x) (k : z ⤳ y) (a) :
    A.generize k (A.generize h a) = A.generize (k.trans h) a := by
  obtain ⟨_,ha,rfl⟩ := A.realize a
  rw [ha.generize, (ha.of_specializes h).generize, ha.generize]

lemma generize_bijective (h : y ⤳ x) (k : x ⤳ y) : Function.Bijective (A.generize h) :=
  Function.bijective_iff_has_inverse.mpr ⟨A.generize k, fun _ => by simp, fun _ => by simp⟩

lemma generize_linear (h : y ⤳ x) (R : Type) [CommRing R]
    [∀ w, Module R (A.stalk w)] [A.Linear R] : (A.generize h).Linear R := by
  intro c a
  obtain ⟨_,ha,rfl⟩ := A.realize a
  rw [ha.generize]
  exact (ha.smul c).generize h

variable {A}
variable {B C : Sheaf X}

lemma Pair.generize (p : A.Pair B C) (h : y ⤳ x) (a b) :
    C.generize h (p x a b) = p y (A.generize h a) (B.generize h b) := by
  obtain ⟨_,ha,rfl⟩ := A.realize a
  obtain ⟨_,hb,rfl⟩ := B.realize b
  rw [ha.generize,hb.generize]
  exact (p.good ha hb).generize h

variable {G : Sheaf Y} {g : CMap Y X} {i : ℤ}

lemma Map.generize (u : A.Map g G i) {w v : Y} (h : w ⤳ v) (a) :
    G.generize h (u v a) = u w (A.generize (h.map g.continuous) a) := by
  obtain ⟨_,ha,rfl⟩ := A.realize a
  rw [ha.generize]
  exact (u.good ha).generize h

variable (A)

/-- Reindex by specializations. -/
def cloak (f : CMap X X) (h : ∀ x, x ⤳ f x) : A.Map f A where
  at_ x := A.generize (h x)
  good' {x _} hs := (hs.of_specializes (h x)).congr
    (((f.tendsto x).eventually hs.eventually).mono fun y hy => (hy.generize (h y)).symm)

variable (f : CMap X X) (h : ∀ x, x ⤳ f x)

lemma cloak_apply (x) : A.cloak f h x = A.generize (h x) := rfl

@[simp]
lemma cloak_Γ : (A.cloak f h).Γ = A.Γ.id := by
  ext s x
  exact (s.good (f x)).generize (h x)

lemma cloak_linear (R : Type) [CommRing R] [∀ w, Module R (A.stalk w)] [A.Linear R] :
    (A.cloak f h).Linear R :=
  fun x => A.generize_linear (h x) R

variable {A}

lemma cloak_naturality (p : CMap Y Y) (k : ∀ y, y ⤳ p y)
    (u : A.Map g G) (sq : f.comp g = g.comp p) :
    (u.comp (A.cloak f h)).rebase sq = (G.cloak p k).comp u := by
  ext y a
  obtain ⟨s,hs,rfl⟩ := A.realize a
  rw [Map.rebase_apply_family]
  change u y (A.generize (h (g y)) (s (f (g y)))) =
    G.generize (k y) (u (p y) (s (g (p y))))
  have ha : A.Good (f (g y)) s := by
    change A.Good (f.comp g y) s
    rw [sq]
    exact hs
  rw [ha.generize, u.generize]
  exact congrArg (u y) (hs.generize ((k y).map g.continuous)).symm

lemma cloak_comp (u : A.Hom B) :
    u.comp (A.cloak f h) = (B.cloak f h).comp u :=
  cloak_naturality f h f h u rfl

end BSD.Plate.Sheaf

end OAI.NumberTheory.BirchSwinnertonDyer
