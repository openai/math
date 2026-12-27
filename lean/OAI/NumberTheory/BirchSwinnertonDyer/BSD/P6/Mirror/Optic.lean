module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Rule
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Mirror.Stripes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Interpolate

/-!
# Comparing short positive and pond objects

The generating phases match if detected by doubling. Thus for an
isomorphism (at the level of objects), compatible with shrink
arrows, we can also compare the center-change phases.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Mirror
open CategoryTheory P3.Vol BSD.Bound Depth SharedCat
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
variable {W : C} {b : PBase W Unit}

abbrev develop (C : Type*) [Category* C] [Preadditive C] [CostCat C]
    [Linear ℝ C] [CostLinear ℝ C] :
    PMCat C ⥤ FKar (EntCat C) :=
  PMCat.entire C ⋙ FKar.of _

abbrev fog (C : Type*) [Category* C] [Preadditive C] [CostCat C]
    [Linear ℝ C] [CostLinear ℝ C] :
    PropCat C ⥤ FKar (EntCat C) :=
  PMCat.static C ⋙ develop C

/-- Comparison at one object. -/
abbrev Optic (A : PCat b) (x : PropCat C) :=
  (PCat.evalEntire b ()).obj A ≅ (fog C).obj x

variable {A B D : PCat b} {x y z : PropCat C}

namespace Optic

def view (a : Optic A x) (c : Optic B y) (f : A ⟶ B) :
    (fog C).obj x ⟶ (fog C).obj y :=
  a.inv ≫ (PCat.evalEntire b ()).map f ≫ c.hom

lemma view_comp (a : Optic A x) (c : Optic B y) (d : Optic D z) (f : A ⟶ B) (g : B ⟶ D) :
    a.view d (f ≫ g) = a.view c f ≫ c.view d g := by
  simp only [view, Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp]

lemma view_id (a : Optic A x) : a.view a (𝟙 _) = 𝟙 _ := by
  rw [view, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]

def Matches (a : Optic A x) (c : Optic B y) (f : A ⟶ B)
    (g : (PMCat.static C).obj x ⟶ (PMCat.static C).obj y) : Prop :=
  a.view c f = (develop C).map g

lemma matches_iff (a : Optic A x) (c : Optic B y) (f : A ⟶ B)
    (g : (PMCat.static C).obj x ⟶ (PMCat.static C).obj y) :
    a.Matches c f g ↔
      (PCat.evalEntire b ()).map f ≫ c.hom = a.hom ≫ (develop C).map g := by
  unfold Matches view
  rw [← cancel_epi a.inv]
  erw [Iso.inv_hom_id_assoc]

def Reads (a : Optic A x) (c : Optic B y) (f : A ⟶ B) (g : x ⟶ y) : Prop :=
  a.Matches c f ((PMCat.static C).map g)

lemma reads_iff (a : Optic A x) (c : Optic B y) (f : A ⟶ B) (g : x ⟶ y) :
    a.Reads c f g ↔
      (PCat.evalEntire b ()).map f ≫ c.hom = a.hom ≫ (fog C).map g :=
  matches_iff ..

lemma Matches.comp {a : Optic A x} {c : Optic B y} {d : Optic D z}
    {f : A ⟶ B} {g : B ⟶ D}
    {p : (PMCat.static C).obj x ⟶ (PMCat.static C).obj y}
    {q : (PMCat.static C).obj y ⟶ (PMCat.static C).obj z}
    (hp : a.Matches c f p) (hq : c.Matches d g q) :
    a.Matches d (f ≫ g) (p ≫ q) := by
  unfold Matches at *
  rw [view_comp a c, hp, hq, Functor.map_comp]

/-- Rebase along isomorphism, e.g. identify a port at cutoff zero
via its rise. -/
def shift (a : Optic A x) (r : z ≅ x) : Optic A z :=
  a ≪≫ (fog C).mapIso r.symm

lemma Reads.shift {a : Optic A x} {c : Optic B y} {f : A ⟶ B} {g : x ⟶ y}
    (h : a.Reads c f g)
    {x' y'} (r : x' ≅ x) (s : y' ≅ y) {g' : x' ⟶ y'}
    (e : g' ≫ s.hom = r.hom ≫ g) :
    (a.shift r).Reads (c.shift s) f g' := by
  rw [reads_iff] at h ⊢
  change _ ≫ c.hom ≫ (fog C).map s.inv = (a.hom ≫ (fog C).map r.inv) ≫ _
  have q : g ≫ s.inv = r.inv ≫ g' := by
    rw [← cancel_mono s.hom, Category.assoc, Category.assoc, e]
    simp
  rw [← Category.assoc, h, Category.assoc, Category.assoc, ← Functor.map_comp,
    q, Functor.map_comp]

def ray (a : Optic A x) (c : Optic B y) (f : A ⟶ B) : Series x y :=
  (EntCat.forget C).map (a.view c f).f

lemma matches_ray (a : Optic A x) (c : Optic B y) (f : A ⟶ B)
    (g : (PMCat.static C).obj x ⟶ (PMCat.static C).obj y) :
    a.Matches c f g ↔ a.ray c f = PMCat.series g :=
  ⟨fun h => congrArg (fun p => (EntCat.forget C).map (FKar.Hom.f p)) h,
    fun h => FKar.hom_ext ((EntCat.forget C).map_injective h)⟩

lemma Reads.ray {a : Optic A x} {c : Optic B y} {f : A ⟶ B} {g : x ⟶ y}
    (h : a.Reads c f g) : a.ray c f = Formal.const g :=
  ((matches_ray ..).mp h).trans (PMCat.series_static _)

lemma ray_comp (a : Optic A x) (c : Optic B y) (d : Optic D z) (f : A ⟶ B) (g : B ⟶ D) :
    a.ray d (f ≫ g) = a.ray c f ≫ c.ray d g := by
  unfold ray
  rw [view_comp a c, FKar.comp_f, Functor.map_comp]

lemma ray_id (a : Optic A x) : a.ray a (𝟙 _) = 𝟙 _ := by
  unfold ray
  rw [view_id]
  exact (EntCat.forget C).map_id _

local notation "F" => PCat.evalEntire b ()
local notation "G" => EntCat.forget C

private lemma timeImage (A : PCat b) (t : ℝ) :
    (G).map ((F).map (A.time t)).f =
      (G).map ((F).map (𝟙 A)).f ≫ Formal.time _ t := by
  let p := (G).map ((F).map (𝟙 A)).f
  have hp : (G).map ((F).map (𝟙 A)).f = Formal.const (p 0) := by
    refine Formal.ext ?_
    rintro (_|n) <;> rfl
  rw [hp]
  erw [Formal.const_comp_time (p 0)]
  refine Formal.ext fun n => MatSystem.hom_ext ?_
  rw [Formal.atom_apply]
  ext i j
  change (Formal.const (A.e () i j) ≫ Formal.time W t) n = ((-t)^n / n.factorial) • A.e () i j
  rw [Formal.const_comp_time, Formal.atom_apply]

private lemma layer {D : Type*} [Category* D]
    (S : EntCat C ⥤ D) (a : Optic A x) {f : A ⟶ A}
    {P : S.obj ((fog C).obj x).X ⟶ S.obj ((fog C).obj x).X}
    (h : S.map ((F).map f).f ≫ S.map a.hom.f = S.map a.hom.f ≫ P) :
    S.map (a.view a f).f = P := by
  have h' : S.map a.inv.f ≫ S.map a.hom.f = 𝟙 _ := by
    rw [← Functor.map_comp, ← FKar.comp_f, Iso.inv_hom_id]
    exact S.map_id _
  rw [view, FKar.comp_f, FKar.comp_f, Functor.map_comp, Functor.map_comp,
    h, ← Category.assoc, h', Category.id_comp]

lemma ray_time (a : Optic A x) (t : ℝ) :
    a.ray a (A.time t) = Formal.time _ t := by
  let v : (G).obj ((F).obj A).X ⟶ (G).obj ((F).obj A).X := Formal.time _ t
  let w : (G).obj ((fog C).obj x).X ⟶ (G).obj ((fog C).obj x).X := Formal.time x t
  have m : (G).map ((F).map (A.time t)).f = (G).map ((F).map (𝟙 A)).f ≫ v :=
    timeImage A t
  have k : v ≫ (G).map a.hom.f = (G).map a.hom.f ≫ w := Formal.time_natural t _
  refine layer G a (f := A.time t) (P := w) ?_
  rw [m, Category.assoc, k, ← Category.assoc, ← Functor.map_comp, ← FKar.comp_f,
      (F).map_id, Category.id_comp]

lemma ray_head (a : Optic A x) {f : A ⟶ A} (hf : f.floor = A.e) :
    a.ray a f 0 = 𝟙 _ := by
  let S := EntCat.head C
  refine layer S a (P := 𝟙 _) ?_
  have k : S.map ((F).map f).f = S.map ((F).map (𝟙 A)).f :=
    MatSystem.hom_ext (congrArg (fun p => PMatrix.mat p ()) hf)
  rw [k, ← Functor.map_comp, ← FKar.comp_f, (F).map_id,
    Category.id_comp, Category.comp_id]

lemma ray_calm (a : Optic A x) {Q : ℕ → (A ⟶ A)} (h : Cheap Q) (n : ℕ) :
    Calm (fun j => a.ray a (Q j) n) := by
  let u := fun j : ℕ => ell j
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨d,K,hK,_,hk⟩ := h.bounded
  have middle : EWt u (c.label d hK) (fun _ => 0)
      (fun j => ((F).map (Q j)).f.mat) :=
    (hk.eWt h.source h.target hK).mono hc
  obtain ⟨_,hl⟩ := a.inv.f.ebound
  obtain ⟨_,hr⟩ := a.hom.f.ebound
  exact ⟨_, (((hl.const u).comp (middle.comp (hr.const u))).of_le
    (fun _ => by norm_num)).coeff' (fun _ => n)⟩

end Optic

open P4 Slice P3.Stars

variable {ι M : Type} [DecidableEq ι] {B : Base ι Unit} {l : ℝ} {w : M → Window}
variable {X : Pond (B.Short l) w (PropCat C)} {Y : Test (B.Short l) → PCat b}

theorem Tracks.matches (hl : l ≤ 1) {a} {i : ι}
    {res : ∀ z, Test.Shrink a z → (Y a ⟶ Y z)}
    {phase : Y a ⟶ Y a}
    (k : Tracks Y a i res phase) (hi : a.Leaf i)
    (h : X.KeepsTime)
    (free : (h.proj a).FreeFrom (X.obj a))
    (o : ∀ z, Optic (Y z) (X.obj z))
    (reads : ∀ z r, (o a).Reads (o z) (res z r) (X.arr r.le))
    (s : a.Socket) (e : s.j = i) :
    (o a).Matches (o a) phase (h.clock s).exp := by
  rw [h.exp_congr s (peg hl hi) e, Optic.matches_ray]
  obtain ⟨Q,hq,rfl,hd,step⟩ := k
  rw [Optic.ray_comp _ (o a), Optic.ray_time]
  refine stripe_exp hl hi h free (Q := fun j => (o a).ray (o a) (Q j))
    ((o a).ray_calm hq) (fun j => (o a).ray_head (hd j)) ?_
  intro j z r β d
  have t := congrArg ((o a).ray (o z)) (step j z r β d)
  simp only [Optic.ray_comp _ (o a), Optic.ray_time, (reads z r).ray] at t
  exact t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Mirror
