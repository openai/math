module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zest.Palette
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zest.Band
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardBallast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.HubOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zest.Atrium.Atrium
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Header.HeaderLaws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap.DRExpansion

/-!
# The two palette instances

Also proves that general geometric coefficient maps preserve
the filtration by trace-dual interpolation.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Zest

open _root_.CategoryTheory CategoryTheory P2 Log SharedCat Bead WX Wide
open scoped ObjLinear _root_.Matrix
open Common Hodge

noncomputable section

variable (C : Context) (s : Spec)

local notation "W" => hub C
local notation "H" => Header.main C s
local notation "gl" => Glass.clear C.R

/-! ## Negative maps, including exactness -/

@[expose] public section
abbrev key (U : Primary) (c : ℝ) := (minus U c, (1:ℕ))
abbrev tv (U : Primary) (c : ℝ) := (H).vp gl (key U c)

/-- Negative geometric map, on gauges. -/
def glare (U V : Primary) (f : Coeff.GeoMap U.obj V.obj) (c : ℝ) :
    tv C s V c ⟶ tv C s U c :=
  (H).record gl (key V c) (key U c)
    ((W).station.eval0 ((H).cuts 1)
      (fun _ => (WAtom.coeff (minus V c) (minus U c) f.matrixᵀ).op))
end

variable (U V Z : Primary) (c : ℝ)

lemma OK (f : Coeff.GeoMap U.obj V.obj) :
    (W).station.WorksCoeff (fun _ => minus V c) (fun _ => minus U c) (fun _ => f.matrixᵀ) :=
  Station.Basic.geo (self := (W).basic) (minus V c) (minus U c) () (.const ..) f.dual
    (hub_valid C _) (hub_valid C _)

/-- Action of an ambient matrix. -/
abbrev entry (x y : Wrd Unit) (m : Matrix y.ι x.ι ℤ) :=
  deskAction C s 1 (v := x) (w := y)
    ((W).station.ofMatrix (fun _ => x) (fun _ => y) (fun _ => m))
abbrev badge : RepBy (desk C s (minus U c) 1) (tv C s U c) := (H).rep gl (key U c)

lemma entry_mul {x y z : Wrd Unit} {f : Matrix y.ι x.ι ℤ} {g : Matrix z.ι y.ι ℤ}
    (hf : (W).station.WorksCoeff (fun _ => x) (fun _ => y) (fun _ => f))
    (hg : (W).station.WorksCoeff (fun _ => y) (fun _ => z) (fun _ => g))
    {h} (e : g * f = h) :
    entry C s x y f ≫ entry C s y z g = entry C s x z h := by
  subst h
  unfold entry
  erw [← deskAction_comp, ← hg.ofMatrix_mul hf]

lemma glare_eq (f : Coeff.GeoMap U.obj V.obj) :
    glare C s U V f c =
      (badge C s V c).send (badge C s U c)
        (entry C s (minus V c) (minus U c) f.matrixᵀ) :=
  congrArg ((badge C s V c).send (badge C s U c))
    (deskAction_eq_eval C s 1 _ _ _ (OK C U V c f).has).symm

lemma drop_eq :
    drop C s U =
      (badge C s U s.hi).send (badge C s U s.lo)
        (entry C s (minus U s.hi) (minus U s.lo) 1) :=
  congrArg ((badge C s U s.hi).send (badge C s U s.lo))
    (deskAction_eq_eval C s 1 _ _ _ (ok_drop C s U).has).symm

public lemma glare_comp (f : Coeff.GeoMap U.obj V.obj) (g : Coeff.GeoMap V.obj Z.obj) :
    glare C s U Z (g.comp f) c =
      glare C s V Z g c ≫ glare C s U V f c := by
  rw [glare_eq, glare_eq, glare_eq, ← RepBy.send_comp,
    entry_mul C s (OK C V Z c g) (OK C U V c f) (Matrix.transpose_mul ..).symm]
  rfl

public lemma glare_id :
    glare C s U U (.id _) c = 𝟙 _ := by
  rw [glare_eq]
  have := (W).standard
  have e : (Coeff.GeoMap.id U.obj).matrixᵀ = 1 := Matrix.transpose_one
  erw [e, entry, Station.WorksCoeff.ofMatrix_one (S := (W).station) (hub_valid C (minus U c)),
    deskAction_id, RepBy.send_id]

public lemma glare_add (f g : Coeff.GeoMap U.obj V.obj) :
    glare C s U V (f+g) c =
      glare C s U V f c + glare C s U V g c := by
  rw [glare_eq, glare_eq, glare_eq, ← RepBy.send_add]
  have := (W).standard
  unfold entry
  erw [← deskAction_add, ← Station.WorksCoeff.ofMatrix_add (OK C U V c f) (OK C U V c g)]
  rfl

lemma ok_cut :
    (W).station.WorksCoeff (fun _ => minus U s.hi) (fun _ => minus U s.lo) (fun _ => 1) :=
  ok_drop C s U

lemma glare_nat (f : Coeff.GeoMap U.obj V.obj) :
    glare C s U V f s.hi ≫ drop C s U =
      drop C s V ≫ glare C s U V f s.lo := by
  rw [glare_eq, glare_eq, drop_eq, drop_eq, ← RepBy.send_comp, ← RepBy.send_comp,
    entry_mul C s (OK C U V _ f) (ok_cut C s U) (Matrix.one_mul _),
    entry_mul C s (ok_cut C s V) (OK C U V _ f) (Matrix.mul_one _)]

lemma glare_ses (i : U ⟶ V) (q : V ⟶ Z) (h : Coeff.Designated i.hom q.hom) :
    PairExact (glare C s V Z q.hom.geo c) (glare C s U V i.hom.geo c) := by
  rw [glare_eq, glare_eq]
  exact pairExact_representatives _ _ _
    (deskAction_ses C s (tray_sound ..) (tray_sound ..)
      ((W).ses_minus U V Z h () (c := fun _ => c) (.const ..) (hub_light C)))

/-! ## The geometric formulas -/

variable (p : Nat.Primes)

local notation "S" => Header.S H 1

@[expose] public section
abbrev sugar := (H).vp gl ((H).D U 1)
abbrev glassy (f : Coeff.GeoMap U.obj V.obj) := (H).dmap gl 1 U V f
end

lemma pos_col (f : Coeff.GeoMap U.obj V.obj) (x : U.dR p)
    {ι : Type*} [Fintype ι] (a : ι → AlgebraicClosure ℚ)
    (y) (h : f.DRFormula x a y) :
    ((H).dVP U p 1).col x ≫ (pen C s p).map (glassy C s U V f) =
      ∑ i, ((H).jetVP p 1 (GJet.embed p 1 (a i))).coeHom ≫ ((H).dVP V p 1).col (y i) :=
  (H).dVP_geo U p V 1 f x a y h

public lemma glare_col (f : Coeff.GeoMap U.obj V.obj) (x : U.dR p)
    {ι : Type*} [Fintype ι] (a : ι → AlgebraicClosure ℚ)
    (y) (h : f.DRFormula x a y) :
    (test C s U p).col x ≫ ((pen C s p).map (glare C s U V f s.hi)).op =
      ∑ i, ((H).jetVP p 1 (GJet.embed p 1 (a i))).coeHom.op ≫ (test C s V p).col (y i) := by
  apply Quiver.Hom.unop_inj
  erw [unop_sum]
  change (pen C s p).map (glare C s U V f s.hi) ≫
      ((H).nVP U p 1).row (Module.Dual.eval ℚ_[p] _ x) =
    ∑ i, ((H).nVP V p 1).row (Module.Dual.eval ℚ_[p] _ (y i)) ≫
      ((H).jetVP p 1 (GJet.embed p 1 (a i))).coeHom
  have e : (pen C s p).map (glare C s U V f s.hi) =
      (H).record ((H).G p) ((H).N V 1) ((H).N U 1)
        ((W).evalG0 ((H).G p) ((H).cuts 1)
          (fun _ => (WAtom.coeff (minus V s.hi) (minus U s.hi) f.matrixᵀ).op)) :=
    (H).push_record gl _ _ ((H).G p) ((W).rel_evalG0 _ _ _)
  erw [e, Header.nVP_row, ← Header.record_comp]
  simp only [Header.jetVP_apply, Header.nVP_row, ← Header.record_comp, ← Header.record_sum]
  exact congrArg _ (((H).chamber 1).jetNeg_geo U p V f x a y h)

@[expose] public section

def honey : Primary ⥤ (W).vp where
  obj := sugar C s
  map {A B} f := glassy C s A B f.hom.geo
  map_id _ := by
    unfold glassy Header.dmap
    rw [← ((H).load gl).map_id]
    exact congrArg _ ((H).fam.pmap_id ..)
  map_comp {A B E} f g := by
    unfold glassy Header.dmap
    rw [← Functor.map_comp]
    exact congrArg _ ((H).fam.pmap_comp A B E f.hom.geo g.hom.geo ..)

instance : (honey C s).Additive where
  map_add {A B} f g := by
    change glassy C s A B _ = glassy C s A B _ + glassy C s A B _
    unfold glassy Header.dmap
    rw [← Functor.map_add]
    exact congrArg _ ((H).fam.pmap_add A B f.hom.geo g.hom.geo ..)

def lime : Primary ⥤ (W).vpᵒᵖ where
  obj A := .op (jar C s A)
  map {A B} f := (glare C s A B f.hom.geo s.hi).op
  map_id _ := Quiver.Hom.unop_inj (glare_id ..)
  map_comp {A B E} f g :=
    Quiver.Hom.unop_inj (glare_comp C s A B E s.hi f.hom.geo g.hom.geo)

instance : (lime C s).Additive where
  map_add {A B} f g := Quiver.Hom.unop_inj (glare_add C s A B s.hi f.hom.geo g.hom.geo)

end

lemma scalar_one :
    ((H).jetVP p 1 (GJet.embed p 1 1)).coeHom = 𝟙 _ := by
  rw [map_one, map_one]; rfl

@[expose] public section

def amber : Tint (honey C s) p where
  Q := (W).vpG ((H).G p)
  pen := pen C s p
  scl := (H).vpF p S
  jet A := (H).dVP A p 1
  col {A B} f x := by
    refine (pos_col C s A B p f.hom.geo x _ _ (Coeff.GeoMap.DRFormula_geo _ _)).trans ?_
    rw [Fintype.sum_unique, scalar_one, Category.id_comp]

def leaf : Tint (lime C s) p where
  Q := ((W).vpG ((H).G p))ᵒᵖ
  pen := (pen C s p).op
  scl := .op ((H).vpF p S)
  jet A := test C s A p
  col {A B} f x := by
    refine (glare_col C s A B p f.hom.geo x _ _ (Coeff.GeoMap.DRFormula_geo _ _)).trans ?_
    rw [Fintype.sum_unique, scalar_one, op_id, Category.id_comp]

end

lemma Tint.geometric {P : Type*} [Category* P] [Preadditive P] {D : Primary ⥤ P}
    (T : Tint D p) (f : Coeff.GeoMap U.obj V.obj) (g : D.obj U ⟶ D.obj V) (j : ℕ)
    (a : AlgebraicClosure ℚ → (T.scl ⟶ T.scl))
    (col : ∀ x {ι : Type} [Fintype ι] z y, f.DRFormula x z y →
      (T.jet U).col x ≫ T.pen.map g = ∑ i : ι, a (z i) ≫ (T.jet V).col (y i)) :
    T.Filtered j g := by
  intro x hx l hl
  obtain ⟨ι,m,z,y,h,k⟩ := f.exists_drFormula_filtered x
  rw [col x z y h, Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun i _ => by
    rw [Category.assoc, Columns.col_row, hl _ (k _ hx i), zero_smul, Limits.comp_zero]

public lemma filtered_amber (f : Coeff.GeoMap U.obj V.obj) (j : ℕ) :
    (amber C s p).Filtered j (glassy C s U V f) :=
  Tint.geometric U V p _ f _ _ (fun z => ((H).jetVP p 1 (GJet.embed p 1 z)).coeHom)
    (fun x _ _ => pos_col C s U V p f x)

public lemma filtered_leaf (f : Coeff.GeoMap U.obj V.obj) (j : ℕ) :
    (leaf C s p).Filtered j (glare C s U V f s.hi).op :=
  Tint.geometric U V p _ f _ _ (fun z => ((H).jetVP p 1 (GJet.embed p 1 z)).coeHom.op)
    (fun x _ _ => glare_col C s U V p f x)

/-! ## Splitting and free descent -/

lemma peel {P : Type*} [Category* P] [Preadditive P] {A B E : P}
    {i : A ⟶ B} {q : B ⟶ E} (s : PairExact i q) :
    Splits i q ∧ Splits q.op i.op := by
  obtain ⟨j,r,z⟩ := s
  refine ⟨⟨⟨_, _, z.ip, z.ir, z.jp, z.sum⟩⟩,
    ⟨⟨j.op,r.op, Quiver.Hom.unop_inj z.ip, Quiver.Hom.unop_inj z.jp,
      Quiver.Hom.unop_inj z.ir, Quiver.Hom.unop_inj ?_⟩⟩⟩
  exact (add_comm ..).trans z.sum

lemma maple
    (i : U ⟶ V) (q : V ⟶ Z) (seq : Coeff.Designated i.hom q.hom) :
    Splits ((honey C s).map i) ((honey C s).map q) ∧
    ∃ r, r ≫ (H).asc gl 1 V ≫ (honey C s).map q = (H).asc gl 1 Z := by
  let F := (H).load gl
  have g (c) := (H).fam.pmap_exact i q seq c 1
  obtain ⟨j,_,d⟩ := g s.lo
  refine ⟨(peel ((g s.hi).map F)).1, F.map j, ?_⟩
  change F.map j ≫ F.map _ ≫ F.map ((H).fam.pmap V Z q.hom.geo s.hi 1) =
    F.map ((H).fam.asc Z 1)
  rw [← F.map_comp, ← F.map_comp, ← (H).fam.naturality, ← Category.assoc, d.jp,
    Category.id_comp]

lemma sour_split
    (i : U ⟶ V) (q : V ⟶ Z) (seq : Coeff.Designated i.hom q.hom) :
    Splits ((lime C s).map i) ((lime C s).map q) ∧
    ∃ r, r ≫ (drop C s V).op ≫ (lime C s).map q = (drop C s Z).op := by
  obtain ⟨_,r,d⟩ := glare_ses C s U V Z s.lo i q seq
  refine ⟨(peel (glare_ses C s U V Z s.hi i q seq)).2, r.op, ?_⟩
  apply Quiver.Hom.unop_inj
  change (glare C s V Z q.hom.geo s.hi ≫ drop C s V) ≫ r = drop C s Z
  rw [glare_nat, Category.assoc, d.ir, Category.comp_id]

lemma climbs :
    ((H).dVP U p 1).Lands (U.flag p 0)
      ((H).asc ((H).G p) 1 U) :=
  fun l hl => (H).asc_row U p l (fun v => hl _ v.prop)

lemma primo :
    ∃ h, ∀ p, (amber C s p).Step 0 (h ≫ (H).asc gl 1 U) := by
  let k := (H).fam.projF U ≫ (H).fam.liftF U
  refine ⟨((H).load gl).map k, fun p => ?_⟩
  let G := (H).G p
  let F := (H).load G
  unfold Tint.Step
  rw [Functor.map_comp]
  change ((H).dVP U p 1).Crop (U.flag p 0) (F.map k ≫ (H).asc G 1 U)
  refine ⟨fun x hx => ?_, (climbs C s U p).pre _⟩
  rw [← (H).fVP_incF U p ⟨x,hx⟩, Category.assoc]
  have e : (H).incF U p ≫ F.map k = F.map ((H).fam.liftF U) := by
    change F.map ((H).fam.incF U) ≫ F.map (_ ≫ _) = _
    rw [← F.map_comp, ← Category.assoc, ((H).fam.bipro U).ir, Category.id_comp]
  rw [← Category.assoc ((H).incF U p), e, (H).lift_asc]

@[expose] public section

/-- Integral step projectors and designated splittings, positive. -/
def warm : Palette (honey C s) where
  T := amber C s
  L A := (H).vp gl ((H).L A 1)
  rise := (H).asc gl 1
  split {A B E} := by exact maple C s A B E
  lands := by exact climbs C s
  base A _ := by exact primo C s A
  band A m _ := sweet C s A m

/-- Integral step projectors and designated splittings, negative. -/
def cool : Palette (lime C s) where
  T := leaf C s
  L A := .op (tv C s A s.lo)
  rise A := (drop C s A).op
  split {A B E} := by exact sour_split C s A B E
  lands := drop_lands C s
  base A h := by
    obtain ⟨i,k⟩ := mellow C s A h
    exact ⟨i.op,k⟩
  band A m _ h := by
    obtain ⟨e,k⟩ := tart C s A m h
    exact ⟨e.op,k⟩

end

end
end BSD.P4.Zest

namespace BSD.P4.Zest

open _root_.CategoryTheory CategoryTheory P2 Log SharedCat Bead WX Filter Atrium

variable (C : Context) (s : Spec) (V : Primary)

local notation "L" => plus V s.lo
local notation "D" => plus V s.hi
local notation "d" => LegTwist.base (WX.ref (hub C))
local notation "F" => family C s
local notation "G" => reps (WX.vp (hub C))
local notation "a" => WX.beadAsc (hub C) () s V

/-- Positive-side free ascent presents a split surjection onto step zero,
also viewed directly from wide sections at low cutoff. -/
public theorem wide_asc :
    ∀ᶠ t in atTop, ∃ f, IsSplitEpi f ∧
      f ≫ (G).map ((F).incF V) =
        (Γmap a).app (expand C t d) ≫ readout C s t D d ≫ (boxRep C s D).iso.hom := by
  filter_upwards [presentation C s L d] with t h
  have := h.2.1
  have m : IsSplitEpi ((G).map ((F).lowerF V)) :=
    ⟨⟨⟨(G).map ((F).liftF V), by rw [← (G).map_comp, (F).lift_lower, (G).map_id]⟩⟩⟩
  refine ⟨readout C s t L d ≫ (boxRep C s L).iso.hom ≫ (G).map ((F).lowerF V),
    by infer_instance, ?_⟩
  rw [Category.assoc, Category.assoc, ← (G).map_comp, (F).lower_inc,
    ← (boxRep_asc C s V 1).hom, ← Category.assoc, ← Category.assoc]
  have e := readout_square C s t (w := L) (v := D) (Sat.ofNat a)
    (add_zero d).le (add_zero _).le
  rw [Sat.ofNat_qslot, Sat.Γ_ofNat, Sat.Γ_ofNat] at e
  apply congrArg (· ≫ (boxRep C s D).iso.hom)
  simp at e
  exact e

end BSD.P4.Zest

end OAI.NumberTheory.BirchSwinnertonDyer
