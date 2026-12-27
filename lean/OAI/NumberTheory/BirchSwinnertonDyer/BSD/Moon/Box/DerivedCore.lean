module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Global
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Derived morphisms

Here the `Box` category: **derived**, morphisms of mixed degree
(finite sums). Use `A ⟶ B` as type, including for homogeneous
morphisms; then `Deg i f` is a proposition.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

variable {X : Land} {A B C : Box X} {i j k : ℤ}

/-! ## The category -/

instance (X : Land) : Category (Box X) where
  Hom A B := (universal X).hom A B
  id A := (universal X).fromK (kid A)
  comp f g := (universal X).comp g f
  id_comp := (universal X).id_comp
  comp_id := (universal X).comp_id
  assoc := (universal X).assoc

instance (X : Land) : Preadditive (Box X) where
  homGroup A B := ((universal X).hom A B).inst
  add_comp _ _ _ f f' g := ((universal X).comp g).map_add' f f'
  comp_add _ _ _ f g g' := ((universal X).comp.toAddMonoidHom.flip f).map_add' g g'

/-- The graded derived Hom group, zero differential. API wrapper
to give morphisms type `A ⟶ B` directly. -/
@[instance_reducible]
def D (A B : Box X) : DG :=
  { (universal X).hom A B with carrier := A ⟶ B, inst := inferInstance }

@[simp] theorem d_D (f : A ⟶ B) : (A.D B).d f = 0 := (universal X).zero_d _

@[simp] theorem cycle_D (f : A ⟶ B) : (A.D B).Cycle f := d_D f

def part (i : ℤ) : (A ⟶ B) →+ (A ⟶ B) := (A.D B).part i
def Deg (i : ℤ) (f : A ⟶ B) : Prop := part i f = f
def odd : (A ⟶ B) →+ (A ⟶ B) := (A.D B).odd
def par (i : ℤ) : (A ⟶ B) →+ (A ⟶ B) := (A.D B).par i

/-! ## Grading wrappers -/

variable {f f' : A ⟶ B}

@[simp] theorem part_D (i) (f : A ⟶ B) : (A.D B).part i f = part i f := rfl
@[simp] theorem odd_D (f : A ⟶ B) : (A.D B).odd f = odd f := rfl
@[simp] theorem par_D (i) (f : A ⟶ B) : (A.D B).par i f = par i f := rfl
@[simp] theorem deg_D : (A.D B).Deg i f ↔ Deg i f := Iff.rfl

theorem deg_iff : Deg i f ↔ part i f = f := Iff.rfl

theorem Deg.dg (h : Deg i f) : (A.D B).Deg i f := h

@[simp] theorem deg_zero : Deg i (0 : A ⟶ B) := map_zero (part i)
@[simp] theorem deg_part (i) (f : A ⟶ B) : Deg i (part i f) := (A.D B).deg_part ..

namespace Deg

theorem eq (h : Deg i f) : part i f = f := h

theorem part (h : Deg i f) (j) : part j f = if j=i then f else 0 := h.dg.part _

theorem eq_zero (h : Deg i f) (ne : j ≠ i) : Box.part j f = 0 := h.dg.eq_zero ne

theorem cast (h : Deg i f) (e : i=j) : Deg j f := e ▸ h

theorem add (h : Deg i f) (h' : Deg i f') : Deg i (f + f') := h.dg.add h'.dg

theorem neg (h : Deg i f) : Deg i (-f) := h.dg.neg

theorem sub (h : Deg i f) (h' : Deg i f') : Deg i (f - f') := h.dg.sub h'.dg

theorem odd (h : Deg i f) : odd f = tw i f := h.dg.odd

theorem par (h : Deg i f) (j) : par j f = tw (j*i) f := h.dg.par _

theorem tw (h : Deg i f) (j) : Deg i (tw j f) := h.dg.tw _

theorem nsmul (h : Deg i f) (n : ℕ) : Deg i (n • f) := by simp [Deg, h.eq]

theorem zsmul (h : Deg i f) (n : ℤ) : Deg i (n • f) := by simp [Deg, h.eq]

end Deg

theorem deg_sum {I : Type*} {s : Finset I} {t : I → (A ⟶ B)}
    (h : ∀ a ∈ s, Deg i (t a)) : Deg i (∑ a ∈ s, t a) :=
  DG.deg_sum (A:=A.D B) h

theorem part_ext (h : ∀ i, part i f = part i f') : f = f' :=
  DG.part_ext (A:=A.D B) h

@[elab_as_elim]
theorem hom_induction {motive : (A ⟶ B) → Prop} (f)
    (deg : ∀ i f, Deg i f → motive f)
    (add : ∀ f g, motive f → motive g → motive (f+g)) : motive f :=
  DG.induction (A:=A.D B) (motive:=motive) f deg add

@[simp] theorem deg_neg : Deg i (-f) ↔ Deg i f := DG.deg_neg (A:=A.D B)
@[simp] theorem deg_tw : Deg i (tw j f) ↔ Deg i f := DG.deg_tw (A:=A.D B)
@[simp] theorem deg_odd : Deg i (odd f) ↔ Deg i f := DG.deg_odd (A:=A.D B)
@[simp] theorem deg_par : Deg i (par j f) ↔ Deg i f := DG.deg_par (A:=A.D B)

@[simp] theorem part_part (i j) (f : A ⟶ B) :
    part i (part j f) = if i = j then part i f else 0 :=
  (A.D B).part_part ..

@[simp] theorem odd_odd (f : A ⟶ B) : odd (odd f) = f := (A.D B).odd_odd _

@[simp] theorem par_zero (f : A ⟶ B) : par 0 f = f := rfl

@[simp] theorem par_one (f : A ⟶ B) : par 1 f = odd f := rfl

@[simp] theorem par_par (i) (f : A ⟶ B) : par i (par i f) = f := (A.D B).par_par ..

theorem par_add (i j) (f : A ⟶ B) : par (i+j) f = par i (par j f) := (A.D B).par_add ..

@[simp] theorem par_neg (i) (f : A ⟶ B) : par (-i) f = par i f := (A.D B).par_neg ..

theorem par_comm (i j) (f : A ⟶ B) : par i (par j f) = par j (par i f) := (A.D B).par_comm ..

@[simp] theorem part_odd (i) (f : A ⟶ B) : part i (odd f) = tw i (part i f) :=
  (A.D B).part_odd ..
@[simp] theorem odd_part (i) (f : A ⟶ B) : odd (part i f) = tw i (part i f) :=
  (A.D B).odd_part ..
@[simp] theorem part_par (i j) (f : A ⟶ B) : part j (par i f) = tw (i*j) (part j f) :=
  (A.D B).part_par ..
@[simp] theorem par_part (i j) (f : A ⟶ B) : par i (part j f) = tw (i*j) (part j f) :=
  (A.D B).par_part ..

/-! ## Composition -/

def composition : (B.D C).Pair (A.D B) (A.D C) := (universal X).comp

@[simp] theorem composition_apply (g : B ⟶ C) (f : A ⟶ B) : composition g f = f ≫ g := rfl

@[simp] theorem deg_id (A : Box X) : Deg 0 (𝟙 A) :=
  (universal X).fromK.deg₀ (deg_kid A)

@[simp] theorem deg_eqToHom (h : A = B) : Deg 0 (eqToHom h) := by
  subst h; exact deg_id _

@[simp] theorem odd_id (A : Box X) : odd (𝟙 A) = 𝟙 A := (deg_id A).odd

@[simp] theorem par_id (i) (A : Box X) : par i (𝟙 A) = 𝟙 A := by simp [(deg_id A).par]

@[simp] theorem odd_comp (f : A ⟶ B) (g : B ⟶ C) :
    odd (f ≫ g) = odd f ≫ odd g :=
  composition.odd_apply g f

@[simp] theorem par_comp (i) (f : A ⟶ B) (g : B ⟶ C) :
    par i (f ≫ g) = par i f ≫ par i g :=
  composition.par_apply i g f

variable {g : B ⟶ C}

theorem Deg.comp (df : Deg i f) (dg : Deg j g) : Deg (i+j) (f ≫ g) :=
  (composition.deg dg.dg df.dg).cast (add_comm ..)

/-- Left argument degree zero. -/
theorem Deg.compL (df : Deg 0 f) (dg : Deg j g) : Deg j (f ≫ g) :=
  (df.comp dg).cast (zero_add _)

/-- Right argument degree zero. -/
theorem Deg.compR (df : Deg i f) (dg : Deg 0 g) : Deg i (f ≫ g) :=
  (df.comp dg).cast (add_zero _)

theorem Deg.part_comp (df : Deg i f) (k) (g : B ⟶ C) :
    Box.part k (f ≫ g) = f ≫ Box.part (k-i) g :=
  composition.part_right df.dg k g

theorem Deg.comp_part (dg : Deg j g) (k) (f : A ⟶ B) :
    Box.part k (f ≫ g) = Box.part (k-j) f ≫ g :=
  composition.part_left dg.dg k f

theorem Deg.part_comp₀ (df : Deg 0 f) (k) (g : B ⟶ C) :
    Box.part k (f ≫ g) = f ≫ Box.part k g := by simpa using df.part_comp k g

theorem Deg.comp_part₀ (dg : Deg 0 g) (k) (f : A ⟶ B) :
    Box.part k (f ≫ g) = Box.part k f ≫ g := by simpa using dg.comp_part k f

theorem Deg.cancel_left (df : Deg i f) [Epi f] (h : Deg k (f ≫ g)) : Deg (k-i) g := by
  rw [deg_iff, ← cancel_epi f, ← df.part_comp, h.eq]

theorem Deg.cancel_right (dg : Deg j g) [Mono g] (h : Deg k (f ≫ g)) : Deg (k-j) f := by
  rw [deg_iff, ← cancel_mono g, ← dg.comp_part, h.eq]

theorem Deg.inv (df : Deg i f) [IsIso f] : Deg (-i) (inv f) :=
  (df.cancel_left (k:=0) (by simp)).cast (zero_sub _)

theorem Deg.inv₀ (df : Deg 0 f) [IsIso f] : Deg 0 (CategoryTheory.inv f) := df.inv

/-! ## Pre- and post-composition -/

def pre (f : A ⟶ B) : (B ⟶ C) →+ (A ⟶ C) := Preadditive.leftComp C f

def post (g : B ⟶ C) : (A ⟶ B) →+ (A ⟶ C) := Preadditive.rightComp A g

@[simp] theorem pre_apply (f : A ⟶ B) (g : B ⟶ C) : pre f g = f ≫ g := rfl
@[simp] theorem post_apply (g : B ⟶ C) (f : A ⟶ B) : post g f = f ≫ g := rfl

@[reassoc, simp] theorem tw_comp (i) (f : A ⟶ B) (g : B ⟶ C) :
    tw i f ≫ g = tw i (f ≫ g) :=
  map_tw (post g) i f

@[reassoc, simp] theorem comp_tw (i) (f : A ⟶ B) (g : B ⟶ C) :
    f ≫ tw i g = tw i (f ≫ g) :=
  map_tw (pre f) i g

def Deg.pre (df : Deg i f) (C : Box X) : (B.D C).Hom (A.D C) i where
  toAddMonoidHom := Box.pre f
  map_deg _ _ dg := (df.comp dg).cast (add_comm ..)
  d_map := by simp

def Deg.post (dg : Deg j g) (A : Box X) : (A.D B).Hom (A.D C) j where
  toAddMonoidHom := Box.post g
  map_deg _ _ df := Deg.comp df dg
  d_map := by simp

@[simp] theorem Deg.pre_apply (df : Deg i f) (g : B ⟶ C) : df.pre C g = f ≫ g := rfl
@[simp] theorem Deg.post_apply (dg : Deg j g) (f : A ⟶ B) : dg.post A f = f ≫ g := rfl

theorem bij_post (A : Box X) (g : B ⟶ C) [IsIso g] :
    Function.Bijective (post (A:=A) g) :=
  Function.bijective_iff_has_inverse.mpr ⟨post (inv g), by intro; simp, by intro; simp⟩

theorem bij_pre (f : A ⟶ B) (C : Box X) [IsIso f] :
    Function.Bijective (pre (C:=C) f) :=
  Function.bijective_iff_has_inverse.mpr ⟨pre (inv f), by intro; simp, by intro; simp⟩

theorem isIso_iff_post : IsIso f ↔ ∀ C, Function.Bijective (post (A:=C) f) := by
  refine ⟨fun _ _ => bij_post .., fun h => ?_⟩
  obtain ⟨g,hg⟩ := (h B).2 (𝟙 B)
  rw [post_apply] at hg
  exact ⟨g, (h A).1 (by simp [hg]), hg⟩

theorem isIso_iff_pre : IsIso f ↔ ∀ C, Function.Bijective (pre (C:=C) f) := by
  refine ⟨fun _ _ => bij_pre .., fun h => ?_⟩
  obtain ⟨g,hg⟩ := (h A).2 (𝟙 A)
  rw [pre_apply] at hg
  exact ⟨g, hg, (h B).1 (by rw [pre_apply, pre_apply, ← Category.assoc, hg]; simp)⟩

instance (i) (f : A ⟶ B) [IsIso f] : IsIso (tw i f) :=
  ⟨tw i (inv f), by simp, by simp⟩

@[simp] theorem isIso_tw (i) (f : A ⟶ B) : IsIso (tw i f) ↔ IsIso f :=
  ⟨fun _ => by rw [← Plate.tw_tw i f]; infer_instance, fun _ => inferInstance⟩

instance (i) (f : A ⟶ B) [IsIso f] : IsIso (par i f) :=
  ⟨par i (inv f), by rw [← par_comp]; simp, by rw [← par_comp]; simp⟩

instance (f : A ⟶ B) [IsIso f] : IsIso (odd f) :=
  inferInstanceAs (IsIso (par 1 f))

@[simp] theorem isIso_par (i) (f : A ⟶ B) : IsIso (par i f) ↔ IsIso f :=
  ⟨fun _ => by rw [← par_par i f]; infer_instance, fun _ => inferInstance⟩

@[simp] theorem isIso_odd (f : A ⟶ B) : IsIso (odd f) ↔ IsIso f := isIso_par 1 f

/-! ## Passage K → D -/

def toDHom : (A.raw B).H.Hom (A.D B) := (universal X).fromK

def toD : (A.raw B).H →+ (A ⟶ B) := toDHom.toAddMonoidHom

@[simp] theorem toDHom_apply (f : (A.raw B).H) : toDHom f = toD f := rfl

@[simp] theorem part_toD (i) (f : (A.raw B).H) :
    part i (toD f) = toD ((A.raw B).H.part i f) :=
  toDHom.part_apply₀ ..

@[simp] theorem odd_toD (f : (A.raw B).H) :
    odd (toD f) = toD ((A.raw B).H.odd f) :=
  toDHom.odd_apply₀ ..

@[simp] theorem par_toD (i) (f : (A.raw B).H) :
    par i (toD f) = toD ((A.raw B).H.par i f) :=
  toDHom.graded.par ..

theorem deg_toD {f} (df : (A.raw B).H.Deg i f) : Deg i (toD f) :=
  toDHom.deg₀ df

@[simp] theorem toD_kid (A : Box X) : toD (kid A) = 𝟙 A := rfl

@[reassoc, simp] theorem toD_kcomp (g : (B.raw C).H) (f : (A.raw B).H) :
    toD (kcomp g f) = toD f ≫ toD g :=
  (universal X).functorial ..

open scoped Classical in
opaque boundaryGate (u : A.raw B) :
    { z : A ⟶ B // z = if h : (A.raw B).Cycle u then toD ((A.raw B).cl u h) else 0 } :=
  ⟨_, rfl⟩

/-- Derived class of a raw cycle. Extended by zero on non-cycles for a simpler type. -/
def dcl (u : A.raw B) : A ⟶ B := (boundaryGate u).1

open scoped Classical in
theorem dcl_form (u : A.raw B) :
    dcl u = if h : (A.raw B).Cycle u then toD ((A.raw B).cl u h) else 0 :=
  (boundaryGate u).2

variable {u u' : A.raw B} {v : B.raw C}

@[simp] theorem toD_cl (hu : (A.raw B).Cycle u) :
    toD ((A.raw B).cl u hu) = dcl u :=
  by rw [dcl_form, _root_.dite_eq_left hu]

@[simp] theorem dcl_zero : dcl (0 : A.raw B) = 0 := by simp [dcl_form]

theorem deg_dcl (du : (A.raw B).Deg i u) : Deg i (dcl u) := by
  rw [dcl_form]
  split
  · exact deg_toD (du.cl _)
  · exact deg_zero

theorem RawMap.Closed.deg_dcl (hu : u.Closed i) : Deg i (dcl u) :=
  Box.deg_dcl hu.deg

@[simp] theorem dcl_d (u : A.raw B) : dcl ((A.raw B).d u) = 0 := by simp [dcl_form]

theorem dcl_zero_of_boundary (h : (A.raw B).Boundary u) : dcl u = 0 := by
  obtain ⟨_,rfl⟩ := h
  exact dcl_d _

theorem dcl_add (hu : (A.raw B).Cycle u) (hu' : (A.raw B).Cycle u') :
    dcl (u + u') = dcl u + dcl u' := by
  rw [← toD_cl (hu.add hu'), DG.cl_add hu hu', map_add, toD_cl, toD_cl]

theorem dcl_sub (hu : (A.raw B).Cycle u) (hu' : (A.raw B).Cycle u') :
    dcl (u - u') = dcl u - dcl u' := by
  rw [← toD_cl (hu.sub hu'), DG.cl_sub hu hu', map_sub, toD_cl, toD_cl]

theorem dcl_sum {I : Type*} (s : Finset I) (v : I → A.raw B)
    (h : ∀ i, (A.raw B).Cycle (v i)) :
    dcl (∑ i ∈ s, v i) = ∑ i ∈ s, dcl (v i) := by
  rw [← toD_cl (DG.cycle_sum (fun i _ => h i)), DG.cl_sum _ _ h]
  simp

theorem dcl_congr (h : (A.raw B).Boundary (u-u')) : dcl u = dcl u' := by
  have e : (A.raw B).d u = (A.raw B).d u' := by simpa [DG.Cycle, sub_eq_zero] using h.cycle
  by_cases hu : (A.raw B).Cycle u
  · have hu' : (A.raw B).Cycle u' := e.symm.trans hu.eq
    rw [← sub_eq_zero, ← dcl_sub hu hu']
    exact dcl_zero_of_boundary h
  · have hu' : ¬ (A.raw B).Cycle u' := fun v => hu (e.trans v.eq)
    simp [dcl_form, hu, hu']

@[simp] theorem dcl_neg (u : A.raw B) : dcl (-u) = -dcl u := by
  by_cases hu : (A.raw B).Cycle u
  · rw [← toD_cl hu.neg, DG.cl_neg hu, map_neg, toD_cl]
  · simp [dcl_form, hu]

@[simp] theorem dcl_tw (i) (u : A.raw B) : dcl (tw i u) = tw i (dcl u) := by
  unfold tw; split <;> simp

theorem dcl_zsmul (hu : (A.raw B).Cycle u) (i : ℤ) :
    dcl (i • u) = i • dcl u := by
  rw [← toD_cl (hu.smul i), DG.cl_smul hu, map_zsmul, toD_cl]

theorem dcl_nsmul (hu : (A.raw B).Cycle u) (i : ℕ) :
    dcl (i • u) = i • dcl u := by simpa using dcl_zsmul hu (i:ℤ)

theorem part_dcl (hu : (A.raw B).Cycle u) (i) :
    part i (dcl u) = dcl ((A.raw B).part i u) := by
  rw [← toD_cl hu, part_toD, DG.part_cl, toD_cl]

@[simp] theorem par_dcl (i) (u : A.raw B) :
    par i (dcl u) = dcl ((A.raw B).par i u) := by
  by_cases hu : (A.raw B).Cycle u
  · rw [← toD_cl hu, par_toD, DG.par_cl, toD_cl]
  · have h : ¬ (A.raw B).Cycle ((A.raw B).par i u) := fun c =>
      hu (by simpa using c.par i)
    simp [dcl_form, hu, h]

@[simp] theorem odd_dcl (u : A.raw B) : odd (dcl u) = dcl ((A.raw B).odd u) :=
  par_dcl 1 _

@[simp] theorem dcl_rid (A : Box X) : dcl (rid A) = 𝟙 A :=
  (toD_cl (closed_rid A).cyc).symm.trans (toD_kid A)

@[reassoc] theorem dcl_comp (hv : (B.raw C).Cycle v) (hu : (A.raw B).Cycle u) :
    dcl (v.comp u) = dcl u ≫ dcl v := by
  rw [← toD_cl hu, ← toD_cl hv, ← toD_kcomp, kcomp_cl, toD_cl]

@[reassoc] theorem RawMap.Closed.dcl_comp (hv : v.Closed j) (hu : u.Closed i) :
    dcl (v.comp u) = dcl u ≫ dcl v :=
  Box.dcl_comp hv.cyc hu.cyc

theorem RawMap.QI.iso (q : u.QI i) : IsIso (dcl u) := by
  rw [← toD_cl q.cyc]
  exact ⟨(universal X).iso q⟩

/-! ## Representatives -/

namespace Inj

theorem bij_toD (h : B.Inj) (A : Box X) : Function.Bijective (toD (A:=A) (B:=B)) :=
  (universal X).bij _ h

theorem dcl_eq (h : B.Inj) (hu : (A.raw B).Cycle u) (hu' : (A.raw B).Cycle u') :
    dcl u = dcl u' ↔ (A.raw B).Boundary (u-u') := by
  rw [← toD_cl hu, ← toD_cl hu', (h.bij_toD A).1.eq_iff, DG.cl_eq]

theorem dcl_eq_zero (h : B.Inj) (hu : (A.raw B).Cycle u) :
    dcl u = 0 ↔ (A.raw B).Boundary u := by
  simpa using h.dcl_eq hu (DG.cycle_zero _)

theorem exists_dcl (h : B.Inj) (f : A ⟶ B) : ∃ u, (A.raw B).Cycle u ∧ dcl u = f := by
  obtain ⟨g,rfl⟩ := (h.bij_toD _).2 f
  obtain ⟨u,hu,rfl⟩ := (A.raw B).exists_cl g
  exact ⟨_, hu, (toD_cl hu).symm⟩

theorem exists_closed (h : B.Inj) (df : Deg i f) :
    ∃ u : A.raw B, u.Closed i ∧ dcl u = f := by
  obtain ⟨u,hu,rfl⟩ := h.exists_dcl f
  exact ⟨_, ⟨DG.deg_part .., hu.part i⟩, (part_dcl hu i).symm.trans df.eq⟩

end Inj

def resolve (A : Box X) : Box X := (resolution A).obj

def embed (A : Box X) : A.raw A.resolve := (resolution A).embed

theorem inj_resolve (A : Box X) : A.resolve.Inj := (resolution A).inj

theorem qi_embed (A : Box X) : A.embed.QI 0 := (resolution A).qi
theorem closed_embed (A : Box X) : A.embed.Closed 0 := A.qi_embed.closed
theorem monic_embed (A : Box X) : A.embed.Monic := (resolution A).monic

theorem RawGE.resolve (h : A.RawGE i) : A.resolve.RawGE i := (resolution A).ge h

@[simp] theorem deg_dcl_embed (A : Box X) : Deg 0 (dcl A.embed) :=
  A.closed_embed.deg_dcl

instance (A : Box X) : IsIso (dcl A.embed) := A.qi_embed.iso

theorem exists_rep (f : A ⟶ B) :
    ∃ u, (A.raw B.resolve).Cycle u ∧ dcl u = f ≫ dcl B.embed :=
  B.inj_resolve.exists_dcl _

theorem Deg.exists_rep (df : Deg i f) :
    ∃ u : A.raw B.resolve, u.Closed i ∧ dcl u = f ≫ dcl B.embed :=
  B.inj_resolve.exists_closed (df.compR (deg_dcl_embed _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
