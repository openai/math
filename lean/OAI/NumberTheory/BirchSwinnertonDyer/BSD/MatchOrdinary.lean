module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Test.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Chain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Reduce
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Axis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RectanglePt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Coherence

/-!
# Ordinary scalar motion: take all active axes first

The **pool** uses all available axes (from pad A; as usual not
zero, which is reserved). Apply the scalar result on the pool. Pull
this motion to any smaller block. We check that this still gives the
nominal on reference scalar sections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open P2 P3 P4 Log Probe SharedCat _root_.CategoryTheory CategoryTheory Limits

namespace P4.Channel
universe u
variable {L : Type u} [Ring L] {C : Type*} [Category.{u} C] [Preadditive C]
  (F : Raw L ⥤ C) {S S' : Subring L}

abbrev level (T : Subring L) := RawOver.forget T ⋙ F

omit [Preadditive C] in
lemma span_eq (i : S ≤ S') : level F S = RawOver.enlarge i ⋙ level F S' := by rfl

abbrev span [F.Additive] (i : S ≤ S') :=
  strict (level F S) (level F S') (RawOver.enlarge i) (span_eq F i)
end P4.Channel

namespace P2.Realization

variable (R : Realization) (U : R.sat.C) (m : ℕ)

abbrev gaugeFin : Raw (End (R.Wmod m)) ⥤ SliceR U :=
  R.evalMod m ⋙ R.sat.over U

abbrev gaugeOver (S : Subring (End (R.Wmod m))) :=
  RawOver.forget S ⋙ R.gaugeFin U m

abbrev gaugeOverObj (S : Subring (End (R.Wmod m))) :=
  Obj.change (R.gaugeOver U m S)

open SliceR

def gaugeOverComp [NeZero m] (s : Set ℝ) :
    (RawOver.forget (R.palette s) ⋙ R.gauge U 0) ⋙ modulo U m ≅
      R.reduceOver m s ⋙ R.gaugeOver U m (R.paletteMod m s) :=
  Functor.isoWhiskerLeft _ (R.gaugeMod U (dvd_zero m))

/-- The gauge band as link. -/
def gaugeLink (X : Raw R.A) :
    Link (modulo U m) ((R.gauge U 0).obj X) ((R.gauge U m).obj X) :=
  ⟨R.gaugeBand U (dvd_zero m) X⟩

theorem gaugeLink_down {X Y : Raw R.A} (f : (R.gauge U 0).obj X ⟶ (R.gauge U 0).obj Y) :
    (R.gaugeLink U m X).Reads (R.gaugeLink U m Y) f (gaugeDown (dvd_zero m) f) :=
  Link.reads _ _ _

end P2.Realization

namespace P3.Mask.Test
open SliceR
open Across (charts)

variable {R : Realization} {A : Finset ℝ} {U : R.sat.C} (t : Test R A U) {I : Type}

theorem TMatch.add_same (k : I → ℝ) {x y} (h : t.TMatch k x y) {v} (hv : 0 ≤ v) :
    t.TMatch k (x + v) (y + v) :=
  h.add_inc fun _ hθ => (smul_le_smul_of_nonneg_right (t.band.le_one hθ) hv).trans (one_smul _ _).le


lemma TMatch.inflate {J : Type} {B : AxBlock ℝ I} {e : I ↪ J}
    {C : AxBlock ℝ J} (s : B.Sub e C)
    {x y} (h : t.TMatch B.k x y) :
    t.TMatch C.k (x.inflate R.ref e) (y.inflate R.ref e) := by
  obtain ⟨a,b⟩ := Slope.match_twist.mp h
  refine Slope.match_twist.mpr ⟨Slope.match_pi.mpr fun j => ?_,?_⟩
  · by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      simpa [floor,deck,s.eq] using Slope.match_pi.mp a i
    · simp only [Twist.pole_inflate_outside _ _ _ hj]
      exact t.band.match_ref R.b_pos.le _
  · simp [floor,Slope.Match] at b ⊢
    intro v hv
    rw [← SeamTuple.extend_smul]
    exact SeamTuple.extend_mono e (b v hv)

abbrev Ax := Refinement.Axis 0
abbrev Seats (A : Finset ℝ) := ↥((pad A).erase 0)

/-- The full pool of axes. -/
def pool (A : Finset ℝ) : AxBlock Ax (Seats A) where
  k := ⟨fun i => ⟨i,(Finset.mem_erase.mp i.property).1⟩, by
    intro i j h; exact Subtype.ext (congrArg (fun i : Ax => i.val) h)⟩
  s := Set.univ
  mem _ := trivial

lemma lit_pool (A : Finset ℝ) : Lit (pad A) (pool A).ord.k :=
  fun i => (Finset.mem_erase.mp i.property).2

section
variable (B : AxBlock Ax I) (lit : Lit A B.ord.k)

def seating : I ↪ Seats A where
  toFun i := ⟨_, Finset.mem_erase.mpr ⟨(B.k i).property,pad_inc (lit i)⟩⟩
  inj' _ _ h := B.ord.k.injective (congrArg (fun i : Seats A => i.val) h)

lemma seated : B.Sub (seating B lit) (pool A) :=
  ⟨Set.subset_univ _,fun _ => rfl⟩

end

variable [R.World] [Finite I]

section
variable (B : AxBlock ℝ I)

variable (R) in
abbrev Xe := R.frame.mat B

variable (R U) in
abbrev Fe := filter R U B 0


abbrev OrdinaryMotion :=
  Across.One (Fe R U B) (Γ (Xe R B)) (Γ (Xe R B)) (t.TMatch B.k)

def float (lit : Lit (pad A) B.k) : t.OrdinaryMotion B :=
  Across.ofCross (t.scalar B lit)

variable [LinearOrder I]

variable (R U) in
abbrev baseF :=
  RawOver.forget (R.palette B.s) ⋙ R.gauge U 0

variable (R U) in
abbrev buoy : R.W.disc.over U ⟶ (baseF R U B).obj (vunit _) :=
  (R.gaugeUnit U 0).inv

variable (R U) in
abbrev rootPoint : (reps _).obj (R.W.disc.over U) ⟶
    (baseΓ R U B 0).obj (Twist.rectangle fun _ => R.ref) :=
  (reps _).map (R.gaugeUnit U 0).inv ≫ (Fe R U B).map (R.frame.unitPt B).val.hom

variable (R U) in
private lemma root_tile : rootPoint R U B = (unitTile R U B).inv := by
  let e := Box.window_base (r := R.ref) B.k
  have p : (Fe R U B).map (R.frame.unitPt B).val.hom ≫ (tileAt R U B (fun _ => R.ref)).hom =
      (reps _).map ((R.gauge U 0).map (R.rep.unit.hom ≫ R.rectW.map (eqToHom e.symm))) :=
    ((Fe R U B).map_comp _ (R.rectIso B (fun _ => R.ref)).hom).symm.trans
      (congrArg (Fe R U B).map (R.unit_rectIso B))
  rw [← cancel_mono (unitTile R U B).hom, Iso.inv_hom_id, rootPoint, Category.assoc,
    unitTile,tileAt',Iso.trans_hom,Iso.trans_hom,Category.assoc]
  erw [← Category.assoc ((Fe R U B).map _),p]
  let f := (R.gauge U 0).mapIso R.rep.unit
  let g := (R.gauge U 0).mapIso (R.rectW.mapIso (eqToIso e))
  rw [(R.gauge U 0).map_comp]
  change (reps _).map (R.gaugeUnit U 0).inv ≫ (reps _).map (f.hom ≫ g.inv) ≫
    (reps _).map g.hom ≫ (reps _).map (f.inv ≫ (R.gaugeUnit U 0).hom) = 𝟙 _
  simp only [← Functor.map_comp,Category.assoc,Iso.inv_hom_id_assoc,Iso.hom_inv_id_assoc,
    Iso.inv_hom_id,CategoryTheory.Functor.map_id]


abbrev Anchored :=
  Channel.Normal (F := baseF R U B) (r := t.TMatch B.k)
    (buoy R U B) t.mascot (R.frame.unitPt B)

lemma anchored_float (lit : Lit (pad A) B.k) : t.Anchored B (t.float B lit) := by
  intro h
  change rootPoint R U B ≫ _ = _ ≫ rootPoint R U B
  erw [root_tile]
  exact (unitTile R U B).inv_comp_eq.mpr <|
    ((unitTile R U B).eq_comp_inv.mpr (t.scalar_unit B lit)).trans (Category.assoc ..)

end

variable [LinearOrder I] (B : AxBlock Ax I) (lit : Lit A B.ord.k)

abbrev ontoMap := Twist.inflateMap (S := Seam) R.ref (seating B lit)

variable (R) in
abbrev boarding := RawOver.enlarge (R.palette.mono (seated B lit).ord.subset)

variable (R) in
abbrev entryTxn : Txn (Obj.change (boarding R B lit)) (ontoMap (R := R) B lit)
    (Xe R B.ord) (Xe R (pool A).ord) :=
  R.frame.grow _ (seated B lit).ord

variable (R U) in
abbrev admission :=
  Channel.span (R.gauge U 0) (R.palette.mono (seated B lit).ord.subset)

omit [R.World] [Finite I] [LinearOrder I] in
lemma onto_match {x y} (h : t.TMatch B.ord.k x y) :
    t.TMatch (pool A).ord.k (ontoMap (R := R) B lit x) (ontoMap (R := R) B lit y) :=
  TMatch.inflate t (seated B lit).ord h

/-- Integral scalar motion on sections, pulled from the full block. -/
def anchor : t.OrdinaryMotion B.ord :=
  (admission R U B lit).back (entryTxn R B lit) (t.onto_match B lit) (t.float _ (lit_pool A))

lemma seat_tracks :
    (admission R U B lit).Tracks (entryTxn R B lit) (entryTxn R B lit)
      (t.anchor B lit) (t.float _ (lit_pool A)) :=
  Channel.tracks_back _ _ (t.onto_match B lit) _

lemma anchored : t.Anchored B.ord (t.anchor B lit) := by
  let g := buoy R U (pool A).ord
  let G := baseF R U (pool A).ord
  have c : g ≫ G.map (Vec.pushIso (boarding R B lit)).hom = g :=
    (congrArg (g ≫ ·) (G.map_id _)).trans (Category.comp_id _)
  exact Channel.normal_back (F := baseF R U B.ord) (G := G) (entryTxn R B lit)
    (t.onto_match B lit) _ (buoy R U B.ord) g _ _ (Channel.span_eq (R.gauge U 0) _) _
    (R.frame.grow_unit (seated B lit).ord)
    (by rw [c]) (t.anchored_float _ (lit_pool A))

end P3.Mask.Test
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
