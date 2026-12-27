module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Lens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Extend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Precision
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-!
# Extension by a vacuum wire and prefix cuts

For the `Region` of a walk test we set up
prefix categories via the basic base (parameter `u`).
We isolate the relation between extending in PCat
and tensoring the cut with a singleton spectator.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Region

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C}

open Log
variable {I J : Type*}

/-- The basic prefix parameters in a region. -/
abbrev base (s : Region W) (u : I → ℝ) :=
  PBase.basic W u (fun _ => s.S) (fun _ => s.closed)

variable {s t z : Region W}

lemma canReindex (h : s ≤ t) {u : I → ℝ} {v : J → ℝ} (r : J → I)
    (hp : Poly v (fun j => u (r j))) :
    (s.base u).CanReindex (t.base v) r where
  param := hp
  supp _ := h
  rate := ⟨1, fun _ => (one_mul _).ge⟩
  roof := ⟨1, fun _ => (one_mul _).ge⟩

lemma Joint.kBase (h : s.Joint t z) (u : I → ℝ) :
    Kronecker (s.base u).arch.ctrl (t.base u).arch.ctrl (z.base u).arch.ctrl :=
  Arch.kronecker _ _ _
    (canReindex h.left _ (.refl _)).arch
    (canReindex h.right _ (.refl _)).arch
    (fun _ => h.comm)

/-- A vacuum: a controlled family of idempotents. -/
structure Vacuum (s : Region W) (u : I → ℝ) where
  p : I → End W
  mem : ∀ i, p i ∈ s.S
  idem : ∀ i, p i * p i = p i
  weight : Weight u (fun _ => 0) p

variable {u : I → ℝ} {v : J → ℝ}

namespace Vacuum

variable (V : s.Vacuum u)

@[ext] lemma ext {X Y : s.Vacuum u} (h : ∀ i, X.p i = Y.p i) : X = Y := by
  cases X; cases Y
  congr
  exact funext h

/-- As an exact Arch object, singleton shape. -/
@[instance_reducible]
def obj : (s.base u).arch.Cat where
  n := 1
  e := fun i => Matrix.of fun _ _ => V.p i
  good := ⟨.const _, .const _, fun i _ _ => V.mem i,
    by obtain ⟨P,h⟩ := V.weight; exact ⟨P,fun i => h i.1⟩⟩
  idem := Control.Rel.of_eq (.const _) (.const _) (by
    ext i x y
    rw [MF.mul_apply, Matrix.mul_apply]
    change (∑ _ : Unit, V.p i * V.p i) = _
    rw [Fintype.sum_unique]
    exact V.idem _)

lemma pull_weight (r : J → I) (h : Poly v (fun j => u (r j))) :
    Weight v (fun _ => 0) (fun j => V.p (r j)) :=
  (V.weight.reindex r).mono h

@[instance_reducible]
def pull (r : J → I) (h : Poly v (fun j => u (r j))) : s.Vacuum v where
  p j := V.p (r j)
  mem _ := V.mem _
  idem _ := V.idem _
  weight := V.pull_weight r h

abbrev soft [CostLinear ℝ C] (P : Precision (s.base u)) : P.Cat :=
  P.embed.obj V.obj

end Vacuum

/-- Extending by a vacuum. The idempotent used on extension is
specified explicitly (it might not match the vacuum definitionally). -/
structure Adds (s : Region W) {t : Region W} (V : t.Vacuum u) (z : Region W)
    (p : I → End W) : Prop where
  joint : s.Joint t z
  matches_p : ∀ i, p i = V.p i

lemma Joint.adds (h : s.Joint t z) (V : t.Vacuum u) : s.Adds V z V.p :=
  ⟨h, fun _ => rfl⟩

namespace Adds

variable {V : t.Vacuum u} {p : I → End W} (h : s.Adds V z p)

lemma pull (h : s.Adds V z p) (r : J → I) (hr : Poly v (fun j => u (r j))) :
    s.Adds (V.pull r hr) z (fun j => p (r j)) :=
  ⟨h.joint, fun _ => h.matches_p _⟩

lemma can (h : s.Adds V z p) :
    (s.base u).CanExtend (z.base u) p := by
  rw [funext h.matches_p]
  exact
    { can := canReindex h.joint.left _ (.refl _)
      comm := fun _ a ha => h.joint.comm a ha _ (V.mem _)
      supp := fun _ => h.joint.right (V.mem _)
      weight := V.weight
      idem := V.idem }

variable [CostLinear ℝ C]

abbrev extend : PCat (s.base u) ⥤ PCat (z.base u) :=
  PCat.extend h.can

/-- Unitor on the cut with a vacuum spectator (right). -/
@[instance_reducible]
def unit (X : PCat (s.base u)) (d : PLevel u) :
    Proj.Relabel ((h.joint.kBase u).obj (X.cut d) V.obj) ((h.extend.obj X).cut d) where
  e _ := Equiv.prodPUnit _
  natural i x y := congrArg ((X.cut d).e i x.1 y.1 * ·) (h.matches_p i)

@[reassoc] lemma unit_natural {X Y : PCat (s.base u)} (f : X ⟶ Y) (d e : PLevel u) :
    (h.joint.kBase u).map (f.cut d e) (𝟙 V.obj) ≫ (h.unit Y e).hom =
      (h.unit X d).hom ≫ (h.extend.map f).cut d e := by
  refine (h.unit X d).square (h.unit Y e)
    ((h.joint.kBase u).mapRep (f.cut d e).rep (.id _)) ((h.extend.map f).cut d e).rep ?_
  intro i x y
  change (f.mat i x.1.val y.1.val * Formal.constRingHom W (p i)) 0 =
    V.p i ≫ f.mat i x.1.val y.1.val 0
  rw [h.matches_p]
  simp

@[reassoc] lemma unit_π (X : PCat (s.base u)) (d e : PLevel u) :
    (h.joint.kBase u).map (X.cutπ d e) (𝟙 V.obj) ≫ (h.unit X e).hom =
      (h.unit X d).hom ≫ (h.extend.obj X).cutπ d e := by
  simpa only [PCat.cutπ, CategoryTheory.Functor.map_id] using h.unit_natural (𝟙 X) d e

variable (P : Precision (s.base u)) (Q : Precision (t.base u)) (M : Precision (z.base u))
  (k : Kronecker P.base.ctrl Q.base.ctrl M.base.ctrl)

/-- Unitor on the cut (PM). -/
@[instance_reducible]
def unitPM (X : PCat (s.base u)) (d : PLevel u) :
    Proj.Relabel (k.obj (P.obj X d) (V.soft Q)) (M.obj (h.extend.obj X) d) where
  e _ := Equiv.prodPUnit _
  natural i x y := by
    let a := (X.cut d).e i x.1 y.1
    change Formal.constRingHom W (a * p i) =
      Formal.constRingHom W a * Formal.constRingHom W (V.p i)
    rw [map_mul, h.matches_p]

@[reassoc] lemma unitPM_natural {X Y : PCat (s.base u)} {f : X ⟶ Y}
    (hf : P.Ok f) (he : M.Ok (h.extend.map f)) (d e : PLevel u) :
    k.map (P.cut d e f hf) (𝟙 (V.soft Q)) ≫ (h.unitPM P Q M k Y e).hom =
      (h.unitPM P Q M k X d).hom ≫ M.cut d e (h.extend.map f) he :=
  (h.unitPM ..).square _ (k.mapRep (P.cutRep d e f hf) (.id _)) (M.cutRep _ _ _ he)
    (fun _ _ _ => congrArg (_ * Formal.constRingHom W ·) (h.matches_p _))

variable (l : Kronecker P.base.arch.ctrl Q.base.arch.ctrl M.base.arch.ctrl)

/-- Unitor in the Arch category with precision. -/
@[instance_reducible]
def unitHard (X : PCat (s.base u)) (d : PLevel u) :
    Proj.Relabel (l.obj
      (P.base.arch.fromExact.functor.obj (X.cut d))
      (Q.base.arch.fromExact.functor.obj V.obj))
      (M.base.arch.fromExact.functor.obj ((h.extend.obj X).cut d)) :=
  (h.unit X d).pull M.base.arch.fromExact

@[reassoc] lemma static_unit (X : PCat (s.base u)) (d : PLevel u) :
    (PMBase.staticKron k l _ _).hom ≫ (h.unitPM P Q M k X d).hom =
      M.base.static.functor.map (h.unitHard P Q M l X d).hom := by
  rewrite (transparency := .default) [Proj.Relabel.hom_comp, PMBase.staticRelabel_hom]
  rfl

private lemma adjust {E : Type*} [Category E] {a b c d g i : E}
    (L : a ≅ c) (R : b ≅ d) {u : c ⟶ d} {v : g ⟶ i}
    {m : c ⟶ g} {n : d ⟶ i}
    {m' : a ⟶ g} {n' : b ⟶ i}
    (hm : L.hom ≫ m = m') (hn : R.hom ≫ n = n')
    (hnat : u ≫ n = m ≫ v) :
    (L.hom ≫ u ≫ R.inv) ≫ n' = m' ≫ v := by
  rw [← hn, Category.assoc, Category.assoc, R.inv_hom_id_assoc, hnat,
      ← Category.assoc, hm]

@[reassoc] lemma static_natural {X Y : PCat (s.base u)} {f : X ⟶ Y}
    (hf : P.Ok f) (he : M.Ok (h.extend.map f)) (d e : PLevel u) :
    PMBase.staticMap k l (P.cut d e f hf) (𝟙 (V.soft Q)) ≫
        M.base.static.functor.map (h.unitHard P Q M l Y e).hom =
      M.base.static.functor.map (h.unitHard P Q M l X d).hom ≫
        M.cut d e (h.extend.map f) he :=
  adjust (PMBase.staticKron k l ..).iso (PMBase.staticKron k l ..).iso
    (h.static_unit ..) (h.static_unit ..) (h.unitPM_natural P Q M k hf he d e)

end Adds

/-- Product of vacuums. -/
structure VacJoin (X : s.Vacuum u) (Y : t.Vacuum u) (Z : z.Vacuum u) : Prop where
  joint : s.Joint t z
  eqn : ∀ i, X.p i * Y.p i = Z.p i

namespace VacJoin

variable {X : s.Vacuum u} {Y : t.Vacuum u} {Z : z.Vacuum u} (h : VacJoin X Y Z)

lemma swap (h : VacJoin X Y Z) : VacJoin Y X Z :=
  ⟨h.joint.swap, fun i => (h.joint.comm _ (X.mem i) _ (Y.mem i)).symm.eq.trans (h.eqn i)⟩

lemma pull (h : VacJoin X Y Z) (r : J → I) (hr : Poly v (fun j => u (r j))) :
    VacJoin (X.pull r hr) (Y.pull r hr) (Z.pull r hr) :=
  ⟨h.joint, fun _ => h.eqn _⟩

@[instance_reducible]
def unit : Proj.Relabel ((h.joint.kBase u).obj X.obj Y.obj) Z.obj where
  e _ := Equiv.prodPUnit _
  natural i _ _ := (h.eqn i).symm

variable [CostLinear ℝ C]
  (P : Precision (s.base u)) (Q : Precision (t.base u)) (M : Precision (z.base u))
  (k : Kronecker P.base.ctrl Q.base.ctrl M.base.ctrl)
  (l : Kronecker P.base.arch.ctrl Q.base.arch.ctrl M.base.arch.ctrl)

@[instance_reducible]
def unitPM : Proj.Relabel (k.obj (X.soft P) (Y.soft Q)) (Z.soft M) where
  e _ := Equiv.prodPUnit _
  natural i _ _ :=
    (congrArg (Formal.constRingHom W) (h.eqn i).symm).trans (map_mul ..)

@[instance_reducible]
def unitHard :
    Proj.Relabel (l.obj
      (P.base.arch.fromExact.functor.obj X.obj)
      (Q.base.arch.fromExact.functor.obj Y.obj))
      (M.base.arch.fromExact.functor.obj Z.obj) :=
  h.unit.pull M.base.arch.fromExact

@[reassoc] lemma static_unit :
    (PMBase.staticKron k l _ _).hom ≫ (h.unitPM P Q M k).hom =
      M.base.static.functor.map (h.unitHard P Q M l).hom := by
  rewrite (transparency := .default) [Proj.Relabel.hom_comp, PMBase.staticRelabel_hom]
  rfl

end VacJoin

namespace Adds

private lemma via_eq {R : I → Type*} [∀ i, Ring (R i)] {B : Control R}
    {X Y Z : Proj B} (e : Y = Z) (r : Proj.Relabel X Y) (q : Proj.Relabel X Z)
    (h : ∀ i x, HEq (r.e i x) (q.e i x)) :
    r.hom ≫ eqToHom e = q.hom := by
  subst e
  have : r = q := Proj.Relabel.ext (fun _ _ => eq_of_heq (h ..))
  simp [this]

variable [CostLinear ℝ C]
variable {t' t'' z' : Region W} {V : t.Vacuum u} {V' : t'.Vacuum u} {V'' : t''.Vacuum u}
  {p p' p'' : I → End W}
  (h : s.Adds V z p) (g : z.Adds V' z' p')
  (j : VacJoin V V' V'') (k : s.Adds V'' z' p'')

include j
lemma trans :
    h.extend ⋙ g.extend = k.extend := by
  refine (PCat.extend_comp ..).trans (PCat.extend_congr _ _ (fun i => ?_))
  rw [k.matches_p, ← j.eqn, h.matches_p, g.matches_p]

lemma trans_cut (X : PCat (s.base u)) (d : PLevel u) :
    (g.extend.obj (h.extend.obj X)).cut d = (k.extend.obj X).cut d :=
  congrArg (fun F => (F.obj X).cut d) (h.trans g j k)

/-- Extending twice or extending by the combined vacuum. -/
@[reassoc] lemma unit_trans (X : PCat (s.base u)) (d : PLevel u) :
    (g.joint.kBase u).map (h.unit X d).hom (𝟙 _) ≫
      (g.unit (h.extend.obj X) d).hom ≫
      eqToHom (h.trans_cut g j k X d) =
    ((h.joint.kBase u).assoc (g.joint.kBase u)
      (j.joint.kBase u) (k.joint.kBase u) (X.cut d) V.obj V'.obj).hom ≫
      (k.joint.kBase u).map (𝟙 _) j.unit.hom ≫ (k.unit X d).hom := by
  rw [← Category.assoc]
  simp only [← Proj.Relabel.refl_hom, Proj.Relabel.kron_hom, Proj.Relabel.hom_comp]
  exact via_eq _ _ _ (fun _ _ => by rfl)

end Adds
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Region
