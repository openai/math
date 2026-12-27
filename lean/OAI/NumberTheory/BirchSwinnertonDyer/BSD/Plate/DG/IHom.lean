module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Trim

/-!
# Internal Hom

The additive internal Hom complex `A.iHom B` for the concrete `DG` model.
Elements are additive functions `f : A → B` finite in *map degree*.
No boundedness required for `A` or `B`. The differential is the graded
commutator: `d f x = d (f x) - odd(f) (d x)`.
Evaluation `eval` and composition `compPair` are pairings of complexes.
Homogeneous cycles are `Hom`s.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG
noncomputable section

/-! ## Construction -/

section
namespace iHom

variable {A B : DG} {i : ℤ} {x : A}

/-- Test additive functions on homogeneous inputs. -/
public theorem ext_deg {F : Type*} [FunLike F A B]
    [AddMonoidHomClass F A B] {f g : F}
    (h : ∀ i x, A.Deg i x → f x = g x) : f = g := by
  apply DFunLike.ext
  intro x
  induction x using DG.induction with
  | deg => exact h _ _ ‹_›
  | add x y hx hy => simp [hx, hy]

private def cut' (k : ℤ) (f : A →+ B) : A →+ B :=
  liftSlice fun i => (B.part (i+k)).comp (f.comp (A.slice i).subtype)

private theorem cut'_apply (k : ℤ) (f : A →+ B) (hx : A.Deg i x) :
    cut' k f x = B.part (i+k) (f x) := by
  rw [cut', hx.liftSlice]; rfl

private def cut'' (k : ℤ) : (A →+ B) →+ (A →+ B) :=
  .mk' (cut' k) fun _ _ => ext_deg fun _ _ hx => by simp [cut'_apply _ _ hx]

private theorem cut''_apply (k : ℤ) (f : A →+ B) (hx : A.Deg i x) :
    cut'' k f x = B.part (i+k) (f x) := cut'_apply _ _ hx

private def commutator : (A →+ B) →+ (A →+ B) :=
  biHom (fun (f : A →+ B) x => B.d (f x) - B.odd (f (A.odd (A.d x))))
    (by intros; simp [-odd_d]; exact add_sub_add_comm ..)
    (by intros; simp [-odd_d]; exact add_sub_add_comm ..)

private theorem commutator_apply (f : A →+ B) (x) :
    commutator f x = B.d (f x) - B.odd (f (A.odd (A.d x))) := rfl

private def weakImpl (A B : DG) : Weak (A →+ B) where
  d := commutator
  part := cut''
  d_d f := DFunLike.ext _ _ fun x => by
    rw [commutator_apply, commutator_apply, commutator_apply]
    have e : A.d (A.odd (A.d x)) = 0 := by simp
    rw [e]
    simp
  part_d k f := ext_deg fun i x hx => by
    rw [cut''_apply _ _ hx, commutator_apply, commutator_apply,
      cut''_apply _ _ hx, cut''_apply _ _ (deg_odd.mpr hx.d),
      map_sub, part_d, part_odd, odd_part, show i+(k-1)=i+k-1 by omega,
      show i+1+(k-1)=i+k by omega]
  part_part i j f := ext_deg fun _ _ hx => by
    rw [cut''_apply _ _ hx, cut''_apply _ _ hx, part_part]
    by_cases h : i = j <;> simp [h,cut''_apply _ _ hx]
  part_ext {f g} h := ext_deg fun i x hx => by
    apply DG.part_ext
    intro k
    have t := DFunLike.congr_fun (h (k-i)) x
    rwa [cut''_apply _ _ hx, cut''_apply _ _ hx, show i+(k-i)=k by omega] at t

private noncomputable opaque weakChoice (A B : DG) : {W // W = weakImpl A B} :=
  ⟨_,rfl⟩

/-- Weak internal Hom, allowing all additive functions. -/
public def weak (A B : DG) : Weak (A →+ B) :=
  (weakChoice A B).1

private theorem weak_eq (A B : DG) : weak A B = weakImpl A B :=
  (weakChoice A B).2

public theorem weak_d (f : A →+ B) (x) :
    (weak A B).d f x = B.d (f x) - B.odd (f (A.odd (A.d x))) := by
  rw [weak_eq]
  rfl

public theorem weak_part (k) (f : A →+ B) (hx : A.Deg i x) :
    (weak A B).part k f x = B.part (i+k) (f x) := by
  rw [weak_eq]
  exact cut''_apply _ _ hx

public theorem weak_deg {k} {f : A →+ B} : (weak A B).part k f = f ↔ OfDeg A B k f :=
  ⟨fun h _ _ hx => (weak_part _ _ hx).symm.trans (DFunLike.congr_fun h _),
    fun h => ext_deg fun _ _ hx => (weak_part _ _ hx).trans (h hx).eq⟩

end iHom
end

@[expose] public section

/-- Internal Hom, mixed degrees. -/
@[instance_reducible]
def iHom (A B : DG) : DG := (iHom.weak A B).trim

variable {A B C : DG} {i j k : ℤ}

namespace iHom

instance : FunLike (A.iHom B) A B where
  coe f := f.val
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

instance : AddMonoidHomClass (A.iHom B) A B where
  map_zero f := map_zero f.val
  map_add f := map_add f.val

@[ext] theorem ext {f g : A.iHom B} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

variable (f g : A.iHom B)

theorem val_apply (x : A) : f.val x = f x := rfl

@[simp] theorem zero_apply (x : A) : (0 : A.iHom B) x = 0 := rfl
@[simp] theorem add_apply (x : A) : (f + g) x = f x + g x := rfl
@[simp] theorem neg_apply (x : A) : (-f) x = - f x := rfl
@[simp] theorem sub_apply (x : A) : (f - g) x = f x - g x := rfl
@[simp] theorem nsmul_apply (n : ℕ) (x : A) : (n • f) x = n • f x := rfl
@[simp] theorem zsmul_apply (n : ℤ) (x : A) : (n • f) x = n • f x := rfl

def atElem (x : A) : A.iHom B →+ B := .mk' (fun f => f x) fun _ _ => rfl

@[simp] theorem atElem_apply (x : A) : atElem x f = f x := rfl

@[simp] theorem tw_apply (i) (x : A) : tw i f x = tw i (f x) :=
  map_tw (atElem x) _ _

theorem sum_apply {ι : Type*} (s : Finset ι) (g : ι → A.iHom B) (x : A) :
    (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := map_sum (atElem x) _ _

variable {x : A}

theorem part_apply (k) (hx : A.Deg i x) :
    (A.iHom B).part k f x = B.part (i+k) (f x) :=
  weak_part _ _ hx

variable {f}

theorem deg_iff : (A.iHom B).Deg k f ↔ OfDeg A B k f :=
  ((weak A B).deg_iff f k).trans weak_deg

theorem deg_zero_iff : (A.iHom B).Deg 0 f ↔ Graded A B f :=
  deg_iff.trans ofDeg_zero

end iHom

variable {f : A.iHom B}

theorem Deg.ofDeg (hf : (A.iHom B).Deg k f) : OfDeg A B k f :=
  iHom.deg_iff.mp hf

theorem Deg.graded (hf : (A.iHom B).Deg 0 f) : Graded A B f :=
  iHom.deg_zero_iff.mp hf

namespace iHom

variable (f)

theorem par_apply (k x) :
    (A.iHom B).par k f x = B.par k (f (A.par k x)) := by
  induction f using DG.induction with
  | deg i f hf => rw [hf.par, tw_apply, hf.ofDeg.par, par_par]
  | add f g hf hg => simp [hf,hg]

theorem odd_apply (x) : (A.iHom B).odd f x = B.odd (f (A.odd x)) :=
  par_apply f 1 x

@[simp] theorem d_apply (x) :
    (A.iHom B).d f x = B.d (f x) - (A.iHom B).odd f (A.d x) := by
  rw [odd_apply]
  exact weak_d _ _

theorem d_map (x) :
    B.d (f x) = (A.iHom B).d f x + (A.iHom B).odd f (A.d x) := by simp

def eval (A B : DG) : (A.iHom B).Pair A B :=
  .mk' (fun f x => f x) (fun _ _ _ => rfl) map_add
    (fun _ _ _ _ df dx => (df.ofDeg dx).cast (add_comm ..)) d_map

@[simp] theorem eval_apply (x) : eval A B f x = f x := rfl

variable {f}

theorem cycle_iff :
    (A.iHom B).Cycle f ↔ ∀ x, B.d (f x) = (A.iHom B).odd f (A.d x) := by
  rw [Cycle,DFunLike.ext_iff]; simp [sub_eq_zero]

theorem cycle_iff' (df : (A.iHom B).Deg k f) :
    (A.iHom B).Cycle f ↔ ∀ x, B.d (f x) = tw k (f (A.d x)) := by
  simp [cycle_iff,df.odd]

/-! ## Constructors -/

/-- Degree support bound on a function. -/
def Fits (A B : DG) (s : Finset ℤ) (f : A → B) : Prop :=
  ∀ ⦃k⦄, k ∉ s → ∀ ⦃i x⦄, A.Deg i x → B.part (i+k) (f x) = 0

theorem fits_iff (s : Finset ℤ) :
    Fits A B s f ↔ ∀ k ∉ s, (A.iHom B).part k f = 0 := by
  constructor
  · intro h k hk
    exact ext_deg fun _ _ hx => (part_apply f k hx).trans (h hk hx)
  · intro h k hk i x hx
    rw [← part_apply f k hx, h k hk, zero_apply]

def mk {s : Finset ℤ} (f : A →+ B) (h : Fits A B s f) : A.iHom B :=
  ⟨f, s, fun k hk => ext_deg fun _ _ hx => (weak_part k f hx).trans (h hk hx)⟩

@[simp] theorem mk_apply {s : Finset ℤ} (f : A →+ B) (h : Fits A B s f) (x) :
    mk f h x = f x := rfl

def ofDeg (f : A →+ B) (h : OfDeg A B k f) : A.iHom B :=
  ⟨f, (weak A B).small_of_deg k (weak_deg.mpr h)⟩

@[simp] theorem ofDeg_apply (f : A →+ B) (h : OfDeg A B k f) (x) :
    ofDeg f h x = f x := rfl

@[simp] theorem deg_ofDeg (f : A →+ B) (h : OfDeg A B k f) :
    (A.iHom B).Deg k (ofDeg f h) := deg_iff.mpr h

def mkDeg (k) (f : A → B) (ha : ∀ x y, f (x+y) = f x + f y) (h : OfDeg A B k f) :
    A.iHom B := ofDeg (.mk' f ha) h

@[simp] theorem mkDeg_apply (k) (f : A → B) (ha h x) : mkDeg k f ha h x = f x := rfl
@[simp] theorem deg_mkDeg (k) (f : A → B) (ha h) : (A.iHom B).Deg k (mkDeg k f ha h) :=
  deg_iff.mpr h

/-- Degree cut. -/
def cut (k : ℤ) (f : A →+ B) : A.iHom B :=
  ⟨_, (weak A B).small_part k f⟩

theorem cut_apply (k) (f : A →+ B) {x} (hx : A.Deg i x) :
    cut k f x = B.part (i+k) (f x) := weak_part _ _ hx

@[simp] theorem deg_cut (k) (f : A →+ B) :
    (A.iHom B).Deg k (cut k f) :=
  deg_iff.mpr fun _ _ hx => by rw [cut_apply k f hx]; exact deg_part ..

def toHom (f : A.iHom B) (df : (A.iHom B).Deg k f) (cf : (A.iHom B).Cycle f) : A.Hom B k :=
  ⟨f.val, df.ofDeg, (cycle_iff' df).mp cf⟩

@[simp] theorem toHom_apply (df : (A.iHom B).Deg k f) (cf x) :
    toHom f df cf x = f x := rfl

def ofHom (f : A.Hom B k) : A.iHom B :=
  ofDeg f.toAddMonoidHom f.map_deg

@[simp] theorem ofHom_apply (f : A.Hom B k) (x) : ofHom f x = f x := rfl
@[simp] theorem deg_ofHom (f : A.Hom B k) : (A.iHom B).Deg k (ofHom f) :=
  deg_ofDeg _ _
@[simp] theorem cycle_ofHom (f : A.Hom B k) : (A.iHom B).Cycle (ofHom f) :=
  (cycle_iff' (deg_ofHom f)).mpr f.d_map
@[simp] theorem d_ofHom (f : A.Hom B k) : (A.iHom B).d (ofHom f) = 0 :=
  (cycle_ofHom f).eq

@[simp] theorem ofHom_toHom (df : (A.iHom B).Deg k f) (cf) : ofHom (toHom f df cf) = f :=
  ext fun _ => rfl

@[simp] theorem toHom_ofHom (f : A.Hom B k) (cf) :
    toHom (ofHom f) (deg_ofHom f) cf = f :=
  DFunLike.ext _ _ fun _ => rfl

/-! ## Composition -/

def id (A : DG) : A.iHom A := ofHom A.id

@[simp] theorem id_apply (A : DG) (x) : id A x = x := rfl
@[simp] theorem deg_id (A : DG) : (A.iHom A).Deg 0 (id A) := deg_ofHom _
@[simp] theorem cycle_id (A : DG) : (A.iHom A).Cycle (id A) := cycle_ofHom _
@[simp] theorem d_id (A : DG) : (A.iHom A).d (id A) = 0 := (cycle_id A).eq

theorem small_comp (g : B.iHom C) (f : A.iHom B) :
    (weak A C).Small (g.val.comp f.val) := by
  induction g using DG.induction with
  | add g h hg hh => exact hg.add hh
  | deg i g dg =>
    induction f using DG.induction with
    | add f h hf hh =>
      rw [show g.val.comp (f+h).val = g.val.comp f.val + g.val.comp h.val
        from DFunLike.ext _ _ fun _ => map_add g _ _]
      exact hf.add hh
    | deg j f df =>
      refine (weak A C).small_of_deg (j+i) (weak_deg.mpr fun _ _ hx => ?_)
      exact (dg.ofDeg (df.ofDeg hx)).cast (add_assoc ..)

def comp (g : B.iHom C) (f : A.iHom B) : A.iHom C :=
  ⟨_, small_comp g f⟩

@[simp] theorem comp_apply (g : B.iHom C) (f : A.iHom B) (x) :
    comp g f x = g (f x) := rfl

theorem deg_comp {g : B.iHom C} (dg : (B.iHom C).Deg j g) (df : (A.iHom B).Deg i f) :
    (A.iHom C).Deg (i+j) (comp g f) :=
  deg_iff.mpr fun _ _ hx => (dg.ofDeg (df.ofDeg hx)).cast (add_assoc ..)

@[simp] theorem d_comp (g : B.iHom C) (f : A.iHom B) :
    (A.iHom C).d (comp g f) =
      comp ((B.iHom C).d g) f + comp ((B.iHom C).odd g) ((A.iHom B).d f) := by
  ext x
  simp only [d_apply, comp_apply, add_apply, map_sub]
  rw [sub_add_sub_cancel]
  simp [odd_apply]

def compPair (A B C : DG) : (B.iHom C).Pair (A.iHom B) (A.iHom C) :=
  .mk' comp (fun _ _ _ => ext fun _ => rfl)
    (fun g _ _ => ext fun _ => map_add g ..)
    (fun _ _ _ _ dg df => (deg_comp dg df).cast (add_comm ..))
    d_comp

@[simp] theorem compPair_apply (g : B.iHom C) (f : A.iHom B) :
    compPair A B C g f = comp g f := rfl

theorem cycle_comp {g : B.iHom C} (cg : (B.iHom C).Cycle g) (cf : (A.iHom B).Cycle f) :
    (A.iHom C).Cycle (comp g f) :=
  (compPair A B C).cycle cg cf

variable (f)

@[simp] theorem id_comp : comp (id B) f = f := ext fun _ => rfl
@[simp] theorem comp_id : comp f (id A) = f := ext fun _ => rfl

@[simp] theorem comp_zero : comp f (0 : C.iHom A) = 0 := ext fun _ => map_zero f
@[simp] theorem zero_comp : comp (0 : B.iHom C) f = 0 := ext fun _ => rfl

theorem comp_assoc {D : DG} (h : C.iHom D) (g : B.iHom C) (f : A.iHom B) :
    comp (comp h g) f = comp h (comp g f) := ext fun _ => rfl

end iHom

/-! ## Currying -/

namespace Pair

def curry (p : A.Pair B C) : A.Hom (B.iHom C) :=
  (iHom.weak B C).lift 0 p.toAddMonoidHom
    (fun _ _ hx => by rw [add_zero]; exact iHom.weak_deg.mpr (p.ofDeg_left hx))
    (fun x => by
      rw [tw_zero_apply]
      apply DFunLike.ext
      intro y
      change (iHom.weak B C).d (p x) y = p (A.d x) y
      rw [iHom.weak_d, d_apply, odd_apply, odd_odd, add_sub_cancel_right])

@[simp] theorem curry_apply (p : A.Pair B C) (x y) : p.curry x y = p x y := rfl

end Pair

def Hom.uncurry (p : A.Hom (B.iHom C)) : A.Pair B C :=
  (iHom.eval B C).comp p B.id

@[simp] theorem Hom.uncurry_apply (p : A.Hom (B.iHom C)) (x y) : p.uncurry x y = p x y := rfl

@[simp] theorem Hom.curry_uncurry (p : A.Hom (B.iHom C)) : p.uncurry.curry = p := by ext; rfl

@[simp] theorem Pair.uncurry_curry (p : A.Pair B C) : p.curry.uncurry = p := by ext; rfl

end
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG
