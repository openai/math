module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.RawMap.SES.SES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.HMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.RawBounds

/-!
# Exactness and vanishing of cohomology
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

variable {X : Land} {A B C : Box X} {i j k : ℤ} {u : A.raw B}
  {v : B.raw C} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ A}

private theorem cone_exact (cu : u.Closed 0) :
    (Hmap (dcl u)).Exact (Hmap (dcl cu.coneIn)) := by
  intro x
  change Function.Exact (cu.deg_dcl.hAt x) (cu.closed_coneIn.deg_dcl.hAt x)
  rw [cu.hAt_dcl,cu.closed_coneIn.hAt_dcl,cu.hom_coneIn]
  exact (cu.hom x).cone_les.middle

/-- Exactness on cohomology needs homogeneity only on the first arrow. -/
theorem Exact.hmap (s : Exact f g) (df : Deg i f) :
    (Hmap f).Exact (Hmap g) := by
  intro x y
  constructor
  · intro e
    obtain ⟨I,J,u,cu,a,b,c,_,_,_,_,_,_,p,q⟩ := s.std df
    obtain ⟨z,d⟩ := (cone_exact cu x (Hmap b x y)).mp (by
      rw [← Hmap_comp_apply,← q,Hmap_comp_apply,e,map_zero])
    obtain ⟨z,rfl⟩ := (bij_Hmap a x).surjective z
    exact ⟨z,(bij_Hmap b x).injective (by rw [← Hmap_comp_apply,p,Hmap_comp_apply,d])⟩
  · rintro ⟨z,rfl⟩
    rw [← Hmap_comp_apply,s.zero,map_zero]; rfl

theorem Exact.hAt (s : Exact f g) (df : Deg i f) (dg : Deg j g) (x) :
    Function.Exact (df.hAt x) (dg.hAt x) :=
  s.hmap df x

theorem LES.hAt (s : LES f g h) (df : Deg i f) (dg : Deg j g) (dh : Deg k h) (x) :
    DG.LES (df.hAt x) (dg.hAt x) (dh.hAt x) :=
  ⟨s.left.hAt _ _ _, s.middle.hAt _ _ _, s.right.hAt _ _ _⟩

theorem Triangle.hAt (s : Triangle f g h) (x) :
    DG.LES (s.df.hAt x) (s.dg.hAt x) (s.dh.hAt x) :=
  s.les.hAt _ _ _ _

namespace RawMap.SES

variable (s : u.SES v)

theorem Hmap_δ (x c) :
    Hmap s.δ x c = (s.stalk x).δ c := by
  obtain ⟨c,rfl⟩ := (bij_Hmap (dcl s.fromCone) x).surjective c
  rw [← Hmap_comp_apply,s.fromCone_δ,map_neg,raw.neg_apply,DG.iHom.neg_apply,
    s.left.closed_coneFst.Hmap_dcl,s.left.hom_coneFst,
    s.closed_fromCone.Hmap_dcl,s.hom_fromCone]
  exact ((s.stalk x).triangle.δ_desc c).symm

theorem hAt_δ (x) :
    s.deg_δ.hAt x = (s.stalk x).δ :=
  DG.Hom.ext (s.Hmap_δ _)

theorem Hmap_δ_cl {x : X.Pt} {a c} (hc : (C.stalk x).Cycle c) (b : B.stalk x)
    (e : v x b = c) (h : u x a = (B.stalk x).d b) :
    Hmap s.δ x ((C.stalk x).cl c hc) = (A.stalk x).cl a ((s.stalk x).cycle_lift_d h) := by
  rw [s.Hmap_δ]
  exact (s.stalk x).δ_eq hc b e h

end RawMap.SES

/-! ## Bounds -/

/-- Vanishing of a cohomology sheaf. -/
def Vanishes (A : Box X) (i : ℤ) : Prop := ∀ x, (A.stalk x).H.Vanishes i
/-- Cohomology vanishes strictly below degree `i`. -/
def GE (A : Box X) (i : ℤ) : Prop := ∀ x, (A.stalk x).H.GE i
/-- Cohomology vanishes strictly above degree `i`. -/
def LE (A : Box X) (i : ℤ) : Prop := ∀ x, (A.stalk x).H.LE i
/-- Cohomology lives in degree `i`. -/
def Single (A : Box X) (i : ℤ) : Prop := ∀ x, (A.stalk x).H.Single i

theorem GE.mono (a : A.GE i) (h : j ≤ i) : A.GE j := fun x ↦ (a x).mono h
theorem LE.mono (a : A.LE i) (h : i ≤ j) : A.LE j := fun x ↦ (a x).mono h

theorem GE.vanishes (a : A.GE i) (h : j < i) : A.Vanishes j := fun x ↦ a x h
theorem LE.vanishes (a : A.LE i) (h : i < j) : A.Vanishes j := fun x ↦ a x h
theorem Single.vanishes (a : A.Single i) (h : j ≠ i) : A.Vanishes j :=
  fun x ↦ (a x).vanishes h

theorem ge_iff : A.GE i ↔ ∀ j < i, A.Vanishes j := rawGE_iff (A:=A.H)
theorem le_iff : A.LE i ↔ ∀ j > i, A.Vanishes j := rawLE_iff (A:=A.H)
theorem single_iff : A.Single i ↔ A.GE i ∧ A.LE i := rawSingle_iff (A:=A.H)
theorem Single.ge (h : A.Single i) : A.GE i := (single_iff.mp h).1
theorem Single.le (h : A.Single i) : A.LE i := (single_iff.mp h).2

theorem exists_ge (A : Box X) : ∃ i, A.GE i := A.H.bdd

variable {Y : Land}

theorem Vanishes.pull (a : A.Vanishes i) (p : Y ⟶ X) : (pull p A).Vanishes i :=
  fun y ↦ a (p y)
theorem Vanishes.raw (a : A.Vanishes i) : A.H.RawVanishes i := a

theorem GE.pull (a : A.GE i) (p : Y ⟶ X) : (pull p A).GE i :=
  fun y ↦ a (p y)
theorem GE.raw (a : A.GE i) : A.H.RawGE i := a

theorem LE.pull (a : A.LE i) (p : Y ⟶ X) : (pull p A).LE i :=
  fun y ↦ a (p y)
theorem LE.raw (a : A.LE i) : A.H.RawLE i := a

theorem Single.pull (a : A.Single i) (p : Y ⟶ X) : (pull p A).Single i :=
  fun y ↦ a (p y)
theorem Single.raw (a : A.Single i) : A.H.RawSingle i := a

theorem RawVanishes.derived (a : A.RawVanishes i) : A.Vanishes i := fun x ↦ (a x).H
theorem RawGE.derived (a : A.RawGE i) : A.GE i := fun x ↦ (a x).H
theorem RawLE.derived (a : A.RawLE i) : A.LE i := fun x ↦ (a x).H
theorem RawSingle.derived (a : A.RawSingle i) : A.Single i :=
  single_iff.mpr ⟨a.ge.derived, a.le.derived⟩

theorem RawZeroD.vanishes_iff (a : A.RawZeroD) : A.Vanishes i ↔ A.RawVanishes i :=
  ⟨fun h ↦ a.bij_classIso.monic.vanishes₀ a.closed_classIso.deg h.raw, RawVanishes.derived⟩

theorem Deg.vanishes_iff (df : Deg i f) [IsIso f] (k) :
    A.Vanishes k ↔ B.Vanishes (k+i) :=
  ⟨fun h ↦ (bij_Hmap f).epic.vanishes df.deg_Hmap (by rw [add_sub_cancel_right]; exact h.raw),
    fun h ↦ (bij_Hmap f).monic.vanishes df.deg_Hmap h.raw⟩

theorem Deg.vanishes_iff₀ (df : Deg 0 f) [IsIso f] (k) :
    A.Vanishes k ↔ B.Vanishes k := by
  simpa using df.vanishes_iff k

theorem Exact.vanishes (s : Exact f g) (df : Deg i f) (dg : Deg j g)
    (a : A.Vanishes (k-i)) (c : C.Vanishes (k+j)) : B.Vanishes k :=
  (s.hmap df).vanishes df.deg_Hmap dg.deg_Hmap a.raw c.raw

theorem Exact.vanishes₀ (s : Exact f g) (df : Deg 0 f) (dg : Deg 0 g)
    (a : A.Vanishes k) (c : C.Vanishes k) : B.Vanishes k :=
  (s.hmap df).vanishes₀ df.deg_Hmap dg.deg_Hmap a.raw c.raw

theorem Triangle.vanishes (s : Triangle f g h)
    (a : A.Vanishes k) (c : C.Vanishes k) : B.Vanishes k :=
  s.middle.vanishes₀ s.df s.dg a c

theorem RawZeroD.ge_iff (a : A.RawZeroD) : A.GE i ↔ A.RawGE i :=
  ⟨fun h ↦ a.bij_classIso.monic.ge₀ a.closed_classIso.deg h.raw, RawGE.derived⟩

theorem Deg.ge_iff (df : Deg i f) [IsIso f] (k) :
    A.GE k ↔ B.GE (k+i) :=
  ⟨fun h ↦ (bij_Hmap f).epic.ge df.deg_Hmap (by rw [add_sub_cancel_right]; exact h.raw),
    fun h ↦ (bij_Hmap f).monic.ge df.deg_Hmap h.raw⟩

theorem Deg.ge_iff₀ (df : Deg 0 f) [IsIso f] (k) :
    A.GE k ↔ B.GE k := by
  simpa using df.ge_iff k

theorem Exact.ge (s : Exact f g) (df : Deg i f) (dg : Deg j g)
    (a : A.GE (k-i)) (c : C.GE (k+j)) : B.GE k :=
  (s.hmap df).ge df.deg_Hmap dg.deg_Hmap a.raw c.raw

theorem Exact.ge₀ (s : Exact f g) (df : Deg 0 f) (dg : Deg 0 g)
    (a : A.GE k) (c : C.GE k) : B.GE k :=
  (s.hmap df).ge₀ df.deg_Hmap dg.deg_Hmap a.raw c.raw

theorem Triangle.ge (s : Triangle f g h)
    (a : A.GE k) (c : C.GE k) : B.GE k :=
  s.middle.ge₀ s.df s.dg a c

theorem RawZeroD.le_iff (a : A.RawZeroD) : A.LE i ↔ A.RawLE i :=
  ⟨fun h ↦ a.bij_classIso.monic.le₀ a.closed_classIso.deg h.raw, RawLE.derived⟩

theorem Deg.le_iff (df : Deg i f) [IsIso f] (k) :
    A.LE k ↔ B.LE (k+i) :=
  ⟨fun h ↦ (bij_Hmap f).epic.le df.deg_Hmap (by rw [add_sub_cancel_right]; exact h.raw),
    fun h ↦ (bij_Hmap f).monic.le df.deg_Hmap h.raw⟩

theorem Deg.le_iff₀ (df : Deg 0 f) [IsIso f] (k) :
    A.LE k ↔ B.LE k := by
  simpa using df.le_iff k

theorem Exact.le (s : Exact f g) (df : Deg i f) (dg : Deg j g)
    (a : A.LE (k-i)) (c : C.LE (k+j)) : B.LE k :=
  (s.hmap df).le df.deg_Hmap dg.deg_Hmap a.raw c.raw

theorem Exact.le₀ (s : Exact f g) (df : Deg 0 f) (dg : Deg 0 g)
    (a : A.LE k) (c : C.LE k) : B.LE k :=
  (s.hmap df).le₀ df.deg_Hmap dg.deg_Hmap a.raw c.raw

theorem Triangle.le (s : Triangle f g h)
    (a : A.LE k) (c : C.LE k) : B.LE k :=
  s.middle.le₀ s.df s.dg a c

theorem RawZeroD.single_iff (a : A.RawZeroD) : A.Single i ↔ A.RawSingle i :=
  ⟨fun h ↦ a.bij_classIso.monic.single₀ a.closed_classIso.deg h.raw, RawSingle.derived⟩

theorem Deg.single_iff (df : Deg i f) [IsIso f] (k) :
    A.Single k ↔ B.Single (k+i) :=
  ⟨fun h ↦ (bij_Hmap f).epic.single df.deg_Hmap (by rw [add_sub_cancel_right]; exact h.raw),
    fun h ↦ (bij_Hmap f).monic.single df.deg_Hmap h.raw⟩

theorem Deg.single_iff₀ (df : Deg 0 f) [IsIso f] (k) :
    A.Single k ↔ B.Single k := by
  simpa using df.single_iff k

theorem Exact.single (s : Exact f g) (df : Deg i f) (dg : Deg j g)
    (a : A.Single (k-i)) (c : C.Single (k+j)) : B.Single k :=
  (s.hmap df).single df.deg_Hmap dg.deg_Hmap a.raw c.raw

theorem Exact.single₀ (s : Exact f g) (df : Deg 0 f) (dg : Deg 0 g)
    (a : A.Single k) (c : C.Single k) : B.Single k :=
  (s.hmap df).single₀ df.deg_Hmap dg.deg_Hmap a.raw c.raw

theorem Triangle.single (s : Triangle f g h)
    (a : A.Single k) (c : C.Single k) : B.Single k :=
  s.middle.single₀ s.df s.dg a c

theorem Triangle.vanishes_left (s : Triangle f g h)
    (b : B.Vanishes k) (c : C.Vanishes (k-1)) : A.Vanishes k :=
  s.left.vanishes s.dh s.df c (by simpa using b)

theorem Triangle.vanishes_right (s : Triangle f g h)
    (a : A.Vanishes (k+1)) (b : B.Vanishes k) : C.Vanishes k :=
  s.right.vanishes s.dg s.dh (by simpa using b) a

theorem Triangle.ge_left (s : Triangle f g h)
    (b : B.GE k) (c : C.GE (k-1)) : A.GE k :=
  s.left.ge s.dh s.df c (by simpa using b)

theorem Triangle.ge_right (s : Triangle f g h)
    (a : A.GE (k+1)) (b : B.GE k) : C.GE k :=
  s.right.ge s.dg s.dh (by simpa using b) a

theorem Triangle.le_left (s : Triangle f g h)
    (b : B.LE k) (c : C.LE (k-1)) : A.LE k :=
  s.left.le s.dh s.df c (by simpa using b)

theorem Triangle.le_right (s : Triangle f g h)
    (a : A.LE (k+1)) (b : B.LE k) : C.LE k :=
  s.right.le s.dg s.dh (by simpa using b) a

theorem Triangle.single_left (s : Triangle f g h)
    (b : B.Single k) (c : C.Single (k-1)) : A.Single k :=
  s.left.single s.dh s.df c (by simpa using b)

theorem Triangle.single_right (s : Triangle f g h)
    (a : A.Single (k+1)) (b : B.Single k) : C.Single k :=
  s.right.single s.dg s.dh (by simpa using b) a

open CategoryTheory.Limits

theorem isZero_iff : IsZero A ↔ ∀ x, (A.stalk x).Acyclic := by
  constructor
  · intro h x
    refine DG.acyclic_iff.mpr fun a ↦ ?_
    change rid A.H x a = 0
    rw [← Hmap_id,h.eq_of_tgt (𝟙 A) 0,map_zero]
    rfl
  · intro h
    have z : IsIso (0 : A ⟶ A) := by
      apply (deg_zero (i:=0)).iso_of_Hmap
      intro x
      have : Subsingleton (A.H.stalk x) := (h x).subsingleton
      exact ⟨fun _ _ _ ↦ Subsingleton.elim .., fun _ ↦ ⟨0,Subsingleton.elim ..⟩⟩
    rw [IsZero.iff_id_eq_zero,← IsIso.hom_inv_id (0 : A ⟶ A),zero_comp]

theorem isZero_iff_vanishes : IsZero A ↔ ∀ i, A.Vanishes i := by
  simp only [isZero_iff,DG.acyclic_iff_vanishes,Vanishes]
  exact forall_comm

theorem ge_zero_obj (a : IsZero A) (i) : A.GE i :=
  ge_iff.mpr fun _ _ ↦ isZero_iff_vanishes.mp a _
theorem le_zero_obj (a : IsZero A) (i) : A.LE i :=
  le_iff.mpr fun _ _ ↦ isZero_iff_vanishes.mp a _

theorem GE.isZero (g : A.GE i) (l : A.LE j) (e : j < i) : IsZero A := by
  refine isZero_iff_vanishes.mpr fun k ↦ ?_
  by_cases d : k < i
  · exact g.vanishes d
  · exact l.vanishes (by omega)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
