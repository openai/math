module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.Bar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.FamDia

/-!
# Topological endpoints and families of readings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar
open CategoryTheory

open ProdCat Ar

variable {B X B' X' : TopCat.{0}}
variable {x y z : X} {x' y' : X'}

abbrev Dot := TopCat.of Unit

/-- A singleton space. -/
structure IsDot (B : TopCat.{0}) : Prop where
  exists_pt : Nonempty B
  uniq : Subsingleton B

theorem isDot : IsDot Dot := ⟨inferInstanceAs (Nonempty Unit), inferInstanceAs (Subsingleton Unit)⟩

namespace IsDot

def pt (h : IsDot B) : B := h.exists_pt.some

lemma ext (h : IsDot B) (x y : B) : x = y := h.uniq.allEq _ _

lemma arrow_ext (h : IsDot B) (f g : X ⟶ B) : f = g :=
  TopCat.ext (fun _ => h.ext ..)

def term (h : IsDot B) : Limits.IsTerminal B :=
  .ofUniqueHom (fun _ => TopCat.const h.pt) (fun _ _ => h.arrow_ext ..)

lemma iso (h : IsDot B) (h' : IsDot B') (f : B ⟶ B') : IsIso f :=
  ⟨TopCat.const h.pt, h.arrow_ext .., h'.arrow_ext ..⟩

end IsDot

namespace Reader

variable {S : Reader B X} {S' : Reader B' X'}

/-- A reader over a point, with specified endpoints. -/
structure Ends (S : Reader B X) (x y : X) : Prop where
  dot : IsDot B
  a (b : B) : S.a b = x
  z (b : B) : S.z b = y

namespace Ends

def link (h : S.Ends x y) (h' : S'.Ends x' y')
    (f : X ⟶ X') (hx : f x = x') (hy : f y = y') :
    S.Link S' where
  b := TopCat.const h'.dot.pt
  x := f
  a := TopCat.ext (fun b => (congrArg f (h.a b)).trans (hx.trans (h'.a _).symm))
  z := TopCat.ext (fun b => (congrArg f (h.z b)).trans (hy.trans (h'.z _).symm))

lemma ext (h' : S'.Ends x' y') {L M : S.Link S'} (h : L.x = M.x) : L = M :=
  Link.ext (h'.dot.arrow_ext ..) h

def cmp {S' : Reader B' X} (h : S.Ends x y) (h' : S'.Ends x y) : S.Link S' :=
  h.link h' (𝟙 _) rfl rfl

@[simp] lemma cmp_self (h : S.Ends x y) : h.cmp h = S.ident := h.ext rfl

lemma eq (h : S.Ends x x) : S.a = S.z :=
  TopCat.ext (fun _ => (h.a _).trans (h.z _).symm)

end Ends

/-- A standard universal endpoint reader. -/
@[instance_reducible] def last (x : X) : Reader X X := std (TopCat.const x) (𝟙 _)

lemma total_last (x : X) : (last x).Total := ⟨rfl, fun _ _ => rfl⟩

lemma Ends.reach (h : S.Ends x y) : S.Reach (last x) :=
  ⟨total_last x, TopCat.ext h.a⟩

/-! ### Family readers -/

open TopFam (preserves_eval preserves_pull)

variable {C C' : Type} [TopologicalSpace C] [TopologicalSpace C']
variable {I J : TopFam C} {d : ℕ}

section
variable (F : Reader I J)

@[instance_reducible] def fiber (c : C) : Reader (I.eval c) (J.eval c) :=
  F.map _ (preserves_eval c)

@[instance_reducible] def pull (g : C' → C) (hg : Continuous g) : Reader (I.pull g hg) (J.pull g hg) :=
  F.map _ (preserves_pull g hg)

lemma fiber_pull (g : C' → C) (hg : Continuous g) (c : C') :
    (F.pull g hg).fiber c = F.fiber (g c) := rfl

lemma threaded (h : I.Threaded) (h' : J.Threaded) (n : Ar) :
    (F.read.obj n).Threaded :=
  F.step_induction (P := TopFam.Threaded) (fun e k => k.of_iso e.symm) h (fun _ k => k.prod h') n

lemma w_threaded (h : I.Threaded) (h' : J.Threaded) (d : ℕ) :
    (F.W d).ThreadedT := fun _ => F.threaded h h' _

lemma z_threaded (h : I.Threaded) (h' : J.Threaded) (d : ℕ) :
    (F.Z d).ThreadedT := fun _ => F.threaded h h' _

end

/-! ### Families with constant space

If the space in a family reader is constant, and the parameter a singleton,
taking total spaces also gives a reader, with parameter the base of the family.
-/

open TopFam (const constForget totalFunctor)

abbrev star (C : Type) [TopologicalSpace C] := const C Dot

/-- A reader on a constant space over base C, with varying endpoints. -/
abbrev Fan (C : Type) [TopologicalSpace C] (X : TopCat.{0}) :=
  Reader (star C) (const C X)

def starIso (C : Type) [TopologicalSpace C] : (star C).total ≅ TopCat.of C where
  hom := TopCat.ofHom ⟨_, (star C).continuous_proj⟩
  inv := TopCat.ofHom ⟨_, (TopFam.constHomeo C Dot).symm.continuous.comp
    (continuous_id.prodMk (continuous_const (y := (() : Dot))))⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

@[instance_reducible]
def onePar (f : star C ⟶ const C X) : TopCat.of C ⟶ X :=
  (starIso C).inv ≫ f.total ≫ constForget C X

def share (f : TopCat.of C ⟶ X) : star C ⟶ const C X :=
  TopFam.toConst ((starIso C).hom ≫ f)

lemma total_prod (I : TopFam C) (X : TopCat.{0}) :
    IsIso (fork (fst I (const C X)).total
      ((snd I (const C X)).total ≫ constForget C X)) := by
  let g (p : I.total × X) : (I ×ᶜ const C X).total := ⟨p.1.1, p.1.2, p.2⟩
  have h : Continuous g := (I.topPB_prod (const C X)).continuous
    continuous_fst
    ((TopFam.constHomeo C X).symm.continuous.comp
      ((I.continuous_proj.comp continuous_fst).prodMk continuous_snd))
  exact ⟨TopCat.ofHom ⟨g, h⟩, rfl, rfl⟩

variable (F : Fan C X)

@[instance_reducible] def spread : Reader (TopCat.of C) X where
  a := onePar F.a
  z := onePar F.z
  read := seq F.read (totalFunctor C)
  p n := (totalFunctor C).map (F.p n) ≫ (starIso C).hom
  q n i := (F.q n i).total ≫ constForget C X
  map_p _ := rfl
  map_q f i := by
    refine (congrArg (fun k => k.total ≫ constForget C X) (F.map_q f i)).trans ?_
    rcases f.at_ i with (_|j)|_ <;> rfl
  zero := by infer_instance
  step n := by
    have := total_prod (F.read.obj n) X
    exact IsIso.comp_isIso (f := (totalFunctor C).map
      (fork (F.read.map (drop n)) (F.q n.succ 0)))
      (h := fork (fst (F.read.obj n) (const C X)).total
        ((snd (F.read.obj n) (const C X)).total ≫ constForget C X))

def includeFiber (c : C) : (F.fiber c).Link F.spread :=
  ⟨TopCat.const (Y := TopCat.of C) c, 𝟙 X, rfl, rfl⟩

lemma incl_app (c : C) (n : Ar) :
    (F.includeFiber c).nat.app n = (F.read.obj n).incl c := by
  apply F.spread.ext
  · rw [Link.nat_p]; rfl
  · intro i
    rw [Link.nat_q]
    rfl

lemma incl_nat (c : C) (D : Dia Ar) :
    D.nat (F.includeFiber c).nat = (D.map F.read).inclT c := by
  let α : (F.fiber c).read ⟶ F.spread.read :=
    Functor.whiskerLeft F.read (TopFam.inclNat c)
  have h : (F.includeFiber c).nat = α :=
    NatTrans.ext (funext (F.incl_app c))
  exact congrArg (D.nat ·) h

lemma incl_w (c : C) (d : ℕ) :
    (F.includeFiber c).w d = (F.W d).inclT c := F.incl_nat c _

lemma incl_zz (c : C) (d : ℕ) :
    (F.includeFiber c).zz d = (F.Z d).inclT c := F.incl_nat c _

lemma fan_threaded (d : ℕ) : (F.W d).ThreadedT :=
  F.w_threaded (TopFam.fibered_const ..).threaded (TopFam.fibered_const ..).threaded d

lemma fan_z_threaded (d : ℕ) : (F.Z d).ThreadedT :=
  F.z_threaded (TopFam.fibered_const ..).threaded (TopFam.fibered_const ..).threaded d

/-- The universal endpoint family. -/
@[instance_reducible] def wind (x : X) : Fan X X :=
  std (share (TopCat.const x)) (share (𝟙 X))

@[instance_reducible] def stand (x y : X) : Reader Dot X :=
  (wind x).fiber y

lemma stands (x y : X) : (stand x y).Ends x y :=
  ⟨isDot, fun _ => rfl, fun _ => rfl⟩

lemma totalWind (x : X) : (wind x).spread.Total :=
  ⟨rfl, fun _ _ => rfl⟩

def tailwind (f : X ⟶ X') (x : X) :
    (wind x).Link ((wind (f x)).pull f f.hom.continuous) :=
  ⟨𝟙 _, (TopFam.constFunctor X).map f, rfl, rfl⟩

end Reader
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar
