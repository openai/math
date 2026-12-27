module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.TupleDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Impl.Tuple

/-!
# Positive and negative tuples

For a positive system `X : PosSys S C K`, use `X.tuple` with its
vertex maps `X.leg hi`. Universal methods `.ext`, `.hom_ext`, `.lift`;
restriction `.res` to subsystem `.sub`. Adjoining a top vertex gives
the shape `.step`, i.e. SES with multiplication condition: see Pair.
Similarly `NegSys`, with `.desc` instead of `.lift`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι T C : Type*} [LinearOrder ι] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T}

variable {K L M : Finset ι} {i j k : ι} {F G : List (Edge ι)}

namespace PosSys

lemma inhabited_table (S : Scene ι T) (C : Type*) [Category* C] [Abelian C] :
    Nonempty (Table S C) := by
  exact Impl.pos_table S C

noncomputable def table (S : Scene ι T) (C : Type*) [Category* C] [Abelian C] :
    Table S C :=
  Classical.choice (inhabited_table S C)

variable (X : PosSys S C K) {Y : Bundle S C}

def sol : X.Sol := (table S C).sol X

/-- Positive tuple. -/
def tuple : Bundle S C := X.sol.bundle

/-- Vertex leg. -/
def leg (hi : i ∈ K) : On [] X.tuple (X.v hi) := X.sol.leg hi

@[reassoc]
lemma law (hi : i ∈ K) (hj : j ∈ K) (lt : i < j) (F : List (Edge ι))
    (e : S.Covers F [(i,j)]) :
    (X.leg hi).ar F .nil ≫ (X.t hi hj lt).ar F e = (X.leg hj).ar F .nil :=
  X.sol.law hi hj lt F e

lemma ext (out : Outside K F) {f g : Y.slot F ⟶ X.tuple.slot F}
    (h : ∀ ⦃i⦄ (hi : i ∈ K),
      f ≫ (X.leg hi).ar F .nil = g ≫ (X.leg hi).ar F .nil) :
    f = g :=
  X.sol.ext out h

lemma hom_ext {f g : Y.obj ⟶ X.tuple.obj}
    (h : ∀ ⦃i⦄ (hi : i ∈ K), f ≫ (X.leg hi).hom = g ≫ (X.leg hi).hom) :
    f = g :=
  X.ext (Y := Y) .nil h

lemma isZero (X : PosSys S C ∅) : IsZero X.tuple.obj := by
  rw [IsZero.iff_id_eq_zero]
  exact X.hom_ext (Y := X.tuple) fun _ hi => by simp at hi

section
variable (out : Outside K F)
    (a : ∀ ⦃i⦄ (hi : i ∈ K), On F Y (X.v hi)) (h : X.Fits a)

/-- Map a compatible family to a single arrow on `F`. -/
def lift : On F Y X.tuple :=
  (X.sol.exists_lift out a h).choose

lemma lift_spec (hi : i ∈ K) :
    (X.lift out a h).post (X.leg hi) = a hi :=
  (X.sol.exists_lift out a h).choose_spec hi

@[reassoc (attr := simp)]
lemma lift_leg (g : S.Covers G F) (hi : i ∈ K) :
    (X.lift out a h).ar G g ≫ (X.leg hi).ar G .nil = (a hi).ar G g :=
  congrArg (fun f => f.ar G g) (X.lift_spec out a h hi)

end

@[reassoc (attr := simp)]
lemma lift_leg_hom (a : ∀ ⦃i⦄ (hi : i ∈ K), On [] Y (X.v hi)) (h : X.Fits a)
    (hi : i ∈ K) :
    (X.lift .nil a h).hom ≫ (X.leg hi).hom = (a hi).hom :=
  X.lift_leg .nil a h .refl hi

/-- Restriction to a subsystem. -/
def res (s : L ⊆ K) : On [] X.tuple (X.sub s).tuple :=
  (X.sub s).lift .nil (fun _ hi => X.leg (s hi))
    fun _ _ hi hk lt G _ => X.law (s hi) (s hk) lt G

@[reassoc (attr := simp)]
lemma res_leg (s : L ⊆ K) (hi : i ∈ L) (F : List (Edge ι)) :
    (X.res s).ar F .nil ≫ ((X.sub s).leg hi).ar F .nil = (X.leg (s hi)).ar F .nil :=
  (X.sub s).lift_leg .nil _ _ .nil hi

@[reassoc (attr := simp)]
lemma res_leg_hom (s : L ⊆ K) (hi : i ∈ L) :
    (X.res s).hom ≫ ((X.sub s).leg hi).hom = (X.leg (s hi)).hom :=
  X.res_leg s hi []

lemma res_id :
    X.res (Finset.Subset.refl K) = On.id := by
  apply On.hom_ext
  apply (X.sub (Finset.Subset.refl K)).hom_ext (Y := X.tuple)
  intro i hi
  rw [X.res_leg_hom, On.id_hom, Category.id_comp]

@[simp]
lemma res_id_hom :
    (X.res (Finset.Subset.refl K)).hom = 𝟙 X.tuple.obj := by
  rw [res_id]; rfl

lemma res_comp (s : L ⊆ K) (t : M ⊆ L) :
    On.comp (X.res s) ((X.sub s).res t) = X.res (t.trans s) := by
  apply On.hom_ext
  apply ((X.sub s).sub t).hom_ext (Y := X.tuple)
  intro i hi
  rw [On.comp_hom, Category.assoc, res_leg_hom, res_leg_hom]
  exact (X.res_leg_hom (t.trans s) hi).symm

@[reassoc]
lemma res_comp_hom (s : L ⊆ K) (t : M ⊆ L) :
    (X.res s).hom ≫ ((X.sub s).res t).hom = (X.res (t.trans s)).hom :=
  congrArg On.hom (X.res_comp s t)

lemma step_aux (w : Snoc L K j) :
    Nonempty (PShape (S.div L j) (X.res w.sub).hom (X.leg w.mem).hom) := by
  have h : Step w (X.sub w.sub).sol X.sol := (table S C).step X w
  obtain ⟨f, hf, s⟩ := h
  have eq : f = X.res w.sub := by
    apply On.hom_ext
    apply (X.sub w.sub).hom_ext (Y := X.tuple)
    intro i hi
    exact (congrArg On.hom (hf hi)).trans (X.res_leg_hom w.sub hi).symm
  exact eq ▸ s

/-- Prefix filtration SES. -/
def step (w : Snoc L K j) :
    PShape (S.div L j) (X.res w.sub).hom (X.leg w.mem).hom :=
  Classical.choice (X.step_aux w)

/-- Prescription for adding a last vertex. -/
def Cap.req {X : PosSys S C K} {V} (c : X.Cap j V) :
    PReq K j X.tuple V :=
  c.prescribe X.sol

@[simp] lemma Cap.arm {X : PosSys S C K} {V} (c : X.Cap j V) (hi : i ∈ K) :
    c.req.arm hi = (c.t hi).pre (X.leg hi) := rfl

/-- Pair for a last vertex. -/
def Cap.pair {X : PosSys S C K} {V} (c : X.Cap j V) :
    PPair c.req :=
  c.req.pair

end PosSys

namespace NegSys

lemma inhabited_table (S : Scene ι T) (C : Type*) [Category* C] [Abelian C] :
    Nonempty (Table S C) := by
  exact Impl.neg_table S C

noncomputable def table (S : Scene ι T) (C : Type*) [Category* C] [Abelian C] :
    Table S C :=
  Classical.choice (inhabited_table S C)

variable (X : NegSys S C K) {Y : Bundle S C}

def sol : X.Sol := (table S C).sol X

/-- Negative tuple. -/
def tuple : Bundle S C := X.sol.bundle

/-- Vertex leg. -/
def leg (hi : i ∈ K) : On [] (X.v hi) X.tuple := X.sol.leg hi

@[reassoc]
lemma law (hi : i ∈ K) (hj : j ∈ K) (lt : i < j) (F : List (Edge ι))
    (e : S.Covers F [(i,j)]) :
    (X.t hi hj lt).ar F e ≫ (X.leg hi).ar F .nil = (X.leg hj).ar F .nil :=
  X.sol.law hi hj lt F e

lemma ext (out : Outside K F) {f g : X.tuple.slot F ⟶ Y.slot F}
    (h : ∀ ⦃i⦄ (hi : i ∈ K),
      (X.leg hi).ar F .nil ≫ f = (X.leg hi).ar F .nil ≫ g) :
    f = g :=
  X.sol.ext out h

lemma hom_ext {f g : X.tuple.obj ⟶ Y.obj}
    (h : ∀ ⦃i⦄ (hi : i ∈ K), (X.leg hi).hom ≫ f = (X.leg hi).hom ≫ g) :
    f = g :=
  X.ext (Y := Y) .nil h

lemma isZero (X : NegSys S C ∅) : IsZero X.tuple.obj := by
  rw [IsZero.iff_id_eq_zero]
  exact X.hom_ext (Y := X.tuple) fun _ hi => by simp at hi

section
variable (out : Outside K F)
    (a : ∀ ⦃i⦄ (hi : i ∈ K), On F (X.v hi) Y) (h : X.Fits a)

/-- Map a compatible family to a single arrow on `F`. -/
def desc : On F X.tuple Y :=
  (X.sol.exists_desc out a h).choose

lemma desc_spec (hi : i ∈ K) :
    (X.desc out a h).pre (X.leg hi) = a hi :=
  (X.sol.exists_desc out a h).choose_spec hi

@[reassoc (attr := simp)]
lemma desc_leg (g : S.Covers G F) (hi : i ∈ K) :
    (X.leg hi).ar G .nil ≫ (X.desc out a h).ar G g = (a hi).ar G g :=
  congrArg (fun f => f.ar G g) (X.desc_spec out a h hi)

end

@[reassoc (attr := simp)]
lemma desc_leg_hom (a : ∀ ⦃i⦄ (hi : i ∈ K), On [] (X.v hi) Y) (h : X.Fits a)
    (hi : i ∈ K) :
    (X.leg hi).hom ≫ (X.desc .nil a h).hom = (a hi).hom :=
  X.desc_leg .nil a h .refl hi

/-- Restriction to a subsystem. -/
def res (s : L ⊆ K) : On [] (X.sub s).tuple X.tuple :=
  (X.sub s).desc .nil (fun _ hi => X.leg (s hi))
    fun _ _ hi hk lt G _ => X.law (s hi) (s hk) lt G

@[reassoc (attr := simp)]
lemma res_leg (s : L ⊆ K) (hi : i ∈ L) (F : List (Edge ι)) :
    ((X.sub s).leg hi).ar F .nil ≫ (X.res s).ar F .nil = (X.leg (s hi)).ar F .nil :=
  (X.sub s).desc_leg .nil _ _ .nil hi

@[reassoc (attr := simp)]
lemma res_leg_hom (s : L ⊆ K) (hi : i ∈ L) :
    ((X.sub s).leg hi).hom ≫ (X.res s).hom = (X.leg (s hi)).hom :=
  X.res_leg s hi []

lemma res_id :
    X.res (Finset.Subset.refl K) = On.id := by
  apply On.hom_ext
  apply (X.sub (Finset.Subset.refl K)).hom_ext (Y := X.tuple)
  intro i hi
  rw [X.res_leg_hom, On.id_hom, Category.comp_id]

@[simp]
lemma res_id_hom :
    (X.res (Finset.Subset.refl K)).hom = 𝟙 X.tuple.obj := by
  rw [res_id]; rfl

lemma res_comp (s : L ⊆ K) (t : M ⊆ L) :
    On.comp ((X.sub s).res t) (X.res s) = X.res (t.trans s) := by
  apply On.hom_ext
  apply ((X.sub s).sub t).hom_ext (Y := X.tuple)
  intro i hi
  rw [On.comp_hom, ← Category.assoc, res_leg_hom, res_leg_hom]
  exact (X.res_leg_hom (t.trans s) hi).symm

@[reassoc]
lemma res_comp_hom (s : L ⊆ K) (t : M ⊆ L) :
    ((X.sub s).res t).hom ≫ (X.res s).hom = (X.res (t.trans s)).hom :=
  congrArg On.hom (X.res_comp s t)

lemma step_aux (w : Snoc L K j) :
    Nonempty (NShape (S.div L j) (X.res w.sub).hom (X.leg w.mem).hom) := by
  have h : Step w (X.sub w.sub).sol X.sol := (table S C).step X w
  obtain ⟨f, hf, s⟩ := h
  have eq : f = X.res w.sub := by
    apply On.hom_ext
    apply (X.sub w.sub).hom_ext (Y := X.tuple)
    intro i hi
    exact (congrArg On.hom (hf hi)).trans (X.res_leg_hom w.sub hi).symm
  exact eq ▸ s

/-- Prefix filtration SES. -/
def step (w : Snoc L K j) :
    NShape (S.div L j) (X.res w.sub).hom (X.leg w.mem).hom :=
  Classical.choice (X.step_aux w)

/-- Prescription for adding a last vertex. -/
def Cap.req {X : NegSys S C K} {V} (c : X.Cap j V) :
    NReq K j X.tuple V :=
  c.prescribe X.sol

@[simp] lemma Cap.arm {X : NegSys S C K} {V} (c : X.Cap j V) (hi : i ∈ K) :
    c.req.arm hi = (c.t hi).post (X.leg hi) := rfl

/-- Pair for a last vertex. -/
def Cap.pair {X : NegSys S C K} {V} (c : X.Cap j V) :
    NPair c.req :=
  c.req.pair

end NegSys

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
