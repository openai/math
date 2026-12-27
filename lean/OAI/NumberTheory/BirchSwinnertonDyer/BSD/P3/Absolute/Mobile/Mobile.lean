module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cochain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cube
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Basic.Real.Basic

/-!
# Package for the absolute simplex calculation

We work on the nonempty faces of a finite block, with ordinary
grading (vertices in degree 0, etc.). The absolute calculation
provides an augmentation isomorphism in degree zero, vanishing results,
and in Laurent mode an index calculation in degree one.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P3.Absolute
open SharedCat

namespace Mobile
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {J K R : Finset ℝ}

attribute [local instance] Abelian.hasFiniteBiproducts


abbrev F (J : Finset ℝ) := (simplex J).offset (-1)

abbrev Diagram (J : Finset ℝ) (C : Type u) [Category.{v} C] :=
  Faces J ⥤ C

abbrev chain (X : Diagram J C) := (F J).cochain X
abbrev map {X Y : Diagram J C} (f : X ⟶ Y) := (F J).cochainMap f

variable {X Y : Diagram J C} {A : C} {τ : Prop} {m n : ℤ}
variable {i j : ℝ}

def point (hi : i ∈ J) : Faces J := ⟨{i},by simp [hi]⟩

def segment (hi : i ∈ J) (hj : j ∈ J) : Faces J := ⟨{i,j},by simp [Finset.insert_subset_iff,hi,hj]⟩

lemma deg (s : Faces J) : (F J).deg s = (s.val.card:ℤ) + -1 := rfl

lemma deg_point (hi : i ∈ J) : (F J).deg (point hi) = 0 := by simp [point]

lemma deg_segment (hi : i ∈ J) (hj : j ∈ J) (e : i ≠ j) :
    (F J).deg (segment hi hj) = 1 := by
  simp [segment,e]

lemma left (hi : i ∈ J) (hj : j ∈ J) :
    point hi ≤ segment hi hj := by exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)

lemma right (hi : i ∈ J) (hj : j ∈ J) :
    point hj ≤ segment hi hj := Finset.subset_insert ..

lemma exists_point (s : Faces J) (h : (F J).deg s = 0) : ∃ i, ∃ hi : i ∈ J, s = point hi := by
  rw [deg] at h
  obtain ⟨i,e⟩ := Finset.card_eq_one.mp (show s.val.card = 1 by omega)
  exact ⟨i,s.property.1 (by simp [e]),Subtype.ext e⟩

lemma exists_segment (s : Faces J) (h : (F J).deg s = 1) :
    ∃ i j, i < j ∧ ∃ (hi : i ∈ J) (hj : j ∈ J), s = segment hi hj := by
  rw [deg] at h
  obtain ⟨i,j,n,e⟩ := Finset.card_eq_two.mp (show s.val.card = 2 by omega)
  have hi : i ∈ J := s.property.1 (by simp [e])
  have hj : j ∈ J := s.property.1 (by simp [e])
  rcases lt_or_gt_of_ne n with g|g
  · exact ⟨i,j,g,hi,hj,Subtype.ext e⟩
  · rw [Finset.pair_comm] at e
    exact ⟨j,i,g,hj,hi,Subtype.ext e⟩

lemma point_ne (hi : i ∈ J) (hj : j ∈ J) (e : i ≠ j) :
    point hi ≠ point hj := fun h => e (Finset.singleton_inj.mp (congrArg Subtype.val h))

lemma segment_inc (hi : i ∈ J) (hj : j ∈ J) (e : i < j) :
    (F J).inc (point hi) (segment hi hj) = 1 ∧
    (F J).inc (point hj) (segment hi hj) = -1 := by
  constructor
  · change Cube.inc {i} {i,j} = _
    rw [Finset.pair_comm,Cube.inc_insert _ _ (by simp [e.ne'])]
    simp [Cube.sign,Finset.filter_singleton,e.not_gt]
  · change Cube.inc {j} {i,j} = _
    rw [Cube.inc_insert _ _ (by simp [e.ne])]
    simp [Cube.sign,Finset.filter_singleton,e]

lemma segment_faces (hi : i ∈ J) (hj : j ∈ J) (e : i < j) :
    (F J).faces (segment hi hj) = {point hi,point hj} := by
  ext s
  rw [Cell.mem_faces,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro h
    have k := (F J).step h
    rw [deg_segment hi hj e.ne] at k
    obtain ⟨a,ha,rfl⟩ := exists_point s (by omega)
    have : a ∈ ({i,j} : Finset ℝ) := (F J).le h (Finset.mem_singleton_self a)
    simp only [Finset.mem_insert,Finset.mem_singleton] at this
    rcases this with rfl|rfl
    · left; rfl
    · right; rfl
  · rintro (rfl|rfl)
    · rw [(segment_inc hi hj e).1]; decide
    · rw [(segment_inc hi hj e).2]; decide

lemma d_segment (hi : i ∈ J) (hj : j ∈ J) (e : i < j) :
    (chain X).d 0 1 ≫ (F J).π X 1 (segment hi hj) =
    (F J).π X 0 (point hi) ≫ X.map (homOfLE (left hi hj)) -
    (F J).π X 0 (point hj) ≫ X.map (homOfLE (right hi hj)) := by
  refine ((F J).d_π X 0 _).trans ?_
  rw [Cell.δ, segment_faces hi hj e,Finset.sum_pair (point_ne hi hj e.ne),
    Cell.edge_of_le _ _ (left hi hj),Cell.edge_of_le _ _ (right hi hj),
    (segment_inc hi hj e).1,(segment_inc hi hj e).2, one_smul, neg_smul, one_smul,
    Preadditive.comp_neg, sub_eq_add_neg]

/-- A cone will induce an augmentation. -/
structure Legs (X : Diagram J C) (A : C) where
  app (s) : A ⟶ X.obj s
  along {s t} (f : s ⟶ t) : app s ≫ X.map f = app t

variable (a : Legs X A)

def start : A ⟶ (chain X).X 0 := (F J).lift X 0 (fun s _ => a.app s)

@[reassoc] lemma start_point (hi : i ∈ J) :
    start a ≫ (F J).π X 0 (point hi) = a.app (point hi) :=
  (F J).lift_π X _ _ (deg_point hi)

lemma start_d : start a ≫ (chain X).d 0 1 = 0 := by
  apply (F J).π_ext
  intro s h
  obtain ⟨i,j,e,hi,hj,rfl⟩ := exists_segment s h
  rw [Category.assoc,d_segment hi hj e, Preadditive.comp_sub, start_point_assoc,
    start_point_assoc, Legs.along, Legs.along, sub_self, zero_comp]

def aug : A ⟶ (chain X).cycles 0 :=
  (chain X).liftCycles (start a) 1 (by simp) (start_d a)

@[reassoc] lemma aug_i :
    aug a ≫ (chain X).iCycles 0 = start a :=
  (chain X).liftCycles_i ..

/-- Index property we track for (input object, first cohomology).
This will be "both have models over the base category with the same finite length". -/
structure Fee (C : Type*) [Category* C] where
  test : C → C → Prop
  iso {A B U V} (i : A ≅ U) (j : B ≅ V) : test A B → test U V

/-- Desired absolute calculation through degree m. -/
structure Expect (τ : Prop) (m : ℤ) (a : Legs X A) (p : Fee C) : Prop where
  degree_zero : IsIso (aug a)
  vanish (n : ℤ) (hn : 0 < n) (hn' : n ≤ m) (hne : n = 1 → ¬τ) :
    IsZero ((chain X).homology n)
  price (ht : τ) : p.test A ((chain X).homology 1)

lemma point_ext {T : C} {f g : T ⟶ (chain X).X 0}
    (h : ∀ i (hi : i ∈ J), f ≫ (F J).π X 0 (point hi) = g ≫ (F J).π X 0 (point hi)) :
    f = g := by
  apply (F J).π_ext; intro s k
  obtain ⟨i,hi,rfl⟩ := exists_point s k; exact h ..

lemma term_zero (h : ∀ s, (F J).deg s ≠ n) : IsZero ((chain X).X n) := by
  rw [IsZero.iff_id_eq_zero]
  exact (F J).π_ext X (fun s k => (h s k).elim)

lemma neg (h : n < 0) : IsZero ((chain X).X n) := by
  refine term_zero (fun s => ?_)
  rw [deg]; have := Finset.card_pos.mpr s.property.2; omega

open HomologicalComplex

lemma hπ : IsIso ((chain X).homologyπ 0) :=
  (chain X).isIso_homologyπ (-1) _ (by simp) ((neg (by decide)).eq_of_src _ _)

variable {a}

/-! ## Focus -/

/-- Faces containing a compulsory set. -/
def core (J R : Finset ℝ) : Set (Faces J) := {s | R ⊆ s.val}

abbrev Core (J R : Finset ℝ) := ↥(core J R)

lemma upper : IsUpperSet (core J R) :=
  fun _ _ h hs => Finset.Subset.trans hs h

abbrev zone (J R : Finset ℝ) := (F J).restrict (core J R) upper.ordConnected

abbrev toFaces (J R : Finset ℝ) : Core J R ⥤ Faces J :=
  (show Monotone (fun s : Core J R => s.val) from fun _ _ h => h).functor

abbrev focus (X : Diagram J C) (R : Finset ℝ) :=
  (zone J R).cochain (toFaces J R ⋙ X)

def reach (J : Finset ℝ) : ℤ := (J.card:ℤ) - 2

/-- Rooted subcomplexes are concentrated at the top (or higher). -/
def Rooted (X : Diagram J C) : Prop :=
  ∀ ⦃R : Finset ℝ⦄, R.Nonempty → R ⊆ J → ∀ n ≤ reach J, (focus X R).ExactAt n

lemma Rooted.point (h : Rooted X) (hi : i ∈ J) :
    ∀ n ≤ reach J, (focus X {i}).ExactAt n :=
  h (Finset.singleton_nonempty i) (Finset.singleton_subset_iff.mpr hi)

lemma Core.root (s : Core J R) : R ⊆ s.val.val := s.property

lemma Core.sub (s : Core J R) : s.val.val ⊆ J := s.val.property.1

lemma high (h : reach J + 1 < n) : IsZero ((chain X).X n) := by
  refine term_zero (fun s => ?_)
  rw [deg]
  have := Finset.card_le_card s.property.1
  unfold reach at h
  omega

lemma hom_high (h : reach J + 1 < n) : IsZero ((chain X).homology n) := by
  have z : IsZero ((chain X).cycles n) :=
    (high h).of_mono ((chain X).iCycles n)
  exact z.of_epi ((chain X).homologyπ n)

lemma reach_pos (h : 4 ≤ J.card) : 1 < reach J := by unfold reach; omega

lemma reach_add (J : Finset ℝ) : reach J + 2 = J.card := by simp [reach]


/-! ## Transport -/

/-- Quasi-iso range with injection at endpoint. -/
structure Q {K L : CochainComplex C ℤ} (m : ℤ) (f : K ⟶ L) : Prop where
  iso (n : ℤ) : n < m → IsIso (homologyMap f n)
  mono : Mono (homologyMap f m)

namespace Q

lemma of_app (m : ℤ) (f : X ⟶ Y) (h : ∀ s, IsIso (f.app s)) : Q m (map f) :=
  letI := (NatTrans.isIso_iff_isIso_app f).mpr h
  letI : IsIso (map f) := inferInstanceAs (IsIso ((F J).cochainFunctor.map f))
  ⟨fun _ _ => inferInstance,inferInstance⟩

lemma comp {Z : Diagram J C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : Q m (map f)) (k : Q m (map g)) : Q m (map (f ≫ g)) := by
  rw [show map (f ≫ g) = map f ≫ map g from (F J).cochainFunctor.map_comp _ _]
  constructor
  · intro n l
    rw [homologyMap_comp]
    have := h.iso n l
    have := k.iso n l
    infer_instance
  · have := h.mono
    have := k.mono
    rw [homologyMap_comp]; infer_instance

end Q

variable {B : C} {p : Fee C}

private lemma aug_equiv {Y : Diagram K C} {b : Legs Y B}
    (f : chain X ⟶ chain Y) (g : A ≅ B)
    (ok : start a ≫ f.f 0 = g.hom ≫ start b)
    (k : IsIso (homologyMap f 0)) :
    IsIso (aug a) ↔ IsIso (aug b) := by
  have := hπ (X := X)
  have := hπ (X := Y)
  have iso : IsIso (cyclesMap f 0) := by
    have : IsIso (cyclesMap f 0 ≫ (chain Y).homologyπ 0) := by
      rw [← homologyπ_naturality]; infer_instance
    exact IsIso.of_isIso_comp_right _ ((chain Y).homologyπ 0)
  have eq : aug a ≫ cyclesMap f 0 = g.hom ≫ aug b := by
    rw [← cancel_mono ((chain Y).iCycles 0), Category.assoc, cyclesMap_i,
      aug_i_assoc, ok, Category.assoc, aug_i]
  constructor
  · intro h
    have : IsIso (g.hom ≫ aug b) := by rw [← eq]; infer_instance
    exact IsIso.of_isIso_comp_left g.hom _
  · intro h
    have : IsIso (aug a ≫ cyclesMap f 0) := by rw [eq]; infer_instance
    exact IsIso.of_isIso_comp_right _ (cyclesMap f 0)

private lemma start_legs {b : Legs Y B} (f : X ⟶ Y) (g : A ⟶ B)
    (ok : ∀ s, a.app s ≫ f.app s = g ≫ b.app s) :
    start a ≫ (map f).f 0 = g ≫ start b := by
  apply point_ext
  intro i hi
  rw [Category.assoc,Cell.cochainMap_π,start_point_assoc,ok,Category.assoc,start_point]

lemma Expect.pull {Y : Diagram K C} {b : Legs Y B} (h : Expect τ m b p)
    (lo : 1 < m) (f : chain X ⟶ chain Y) (g : A ≅ B)
    (ok : start a ≫ f.f 0 = g.hom ≫ start b)
    (k : Q m f) : Expect τ m a p := by
  refine ⟨(aug_equiv f g ok (k.iso 0 (by omega))).mpr h.degree_zero,?_,?_⟩
  · intro n pos l t
    have : Mono (homologyMap f n) := by
      rcases l.eq_or_lt with rfl|e
      · exact k.mono
      · have := k.iso n e; infer_instance
    exact (h.vanish n pos l t).of_mono (homologyMap f n)
  · intro ht
    have := k.iso 1 lo
    exact p.iso g.symm (asIso (homologyMap f 1)).symm (h.price ht)

lemma Expect.mapped {b : Legs Y A} (h : Expect τ m b p)
    (lo : 1 < m) (f : X ⟶ Y)
    (ok : ∀ s, a.app s ≫ f.app s = b.app s)
    (k : Q m (map f)) : Expect τ m a p :=
  h.pull lo _ (Iso.refl _) (start_legs _ (𝟙 A)
    (fun s => (ok s).trans (Category.id_comp _).symm)) k

lemma expect_iff {b : Legs Y B}
    (lo : 1 < m) (f : X ⟶ Y) (g : A ≅ B)
    (ok : ∀ s, a.app s ≫ f.app s = g.hom ≫ b.app s)
    (k : ∀ n ≤ m, IsIso (homologyMap (map f) n)) :
    Expect τ m a p ↔ Expect τ m b p := by
  have eq := start_legs _ _ ok
  constructor
  · intro h
    refine ⟨(aug_equiv _ g eq (k 0 (by omega))).mp h.degree_zero,?_,?_⟩
    · intro n pos l t
      have := k n l
      exact (h.vanish n pos l t).of_epi (homologyMap (map f) n)
    · intro ht
      have := k 1 lo.le
      exact p.iso g (asIso (homologyMap (map f) 1)) (h.price ht)
  · have := k m le_rfl
    exact fun h => h.pull lo _ g eq ⟨fun n l => k n l.le,inferInstance⟩

omit [Abelian C] in
def Fee.Upgrade (p : Fee C) : Prop :=
  ∀ ⦃A B⦄, p.test A B → ∀ (f : A ⟶ B), Mono f → IsIso f

end Mobile
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
