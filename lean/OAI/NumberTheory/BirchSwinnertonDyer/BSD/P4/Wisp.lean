module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Dolphin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Link
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Contact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Bow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings.Drift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reflex.Spatter

/-!
# Betti columns

Compatibility of contacted columns in the finite-prime realization.

-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category

namespace BSD.P4.Landing.Knot

open Depth SharedCat

variable {D : Type*} [Category* D] [Preadditive D] [RankCat D] [IntegralCat D]
  {T : TameSys D} {r : Regime}
  [T.Law] [T.RankComplete] [T.integral.RankComplete]
  {C : Type*} [Category* C] [Abelian C]
  [HasColimitsOfShape ℕ C] [HasLimitsOfShape ℕᵒᵖ C] [HasExactColimitsOfShape ℕ C]
  {p : ℕ} {K : Keel C (SCat T r) p}
  (x y : Knot (SCat.forget T r) K.rev)

local notation "Q" => Frac.functor (some p)

abbrev frac : Knot (SCat.forget T r) (K.rev ⋙ Q) := x.post Q

/-- Lift a potent arrow to a rational arrow into a lattice. -/
lemma draw (d : K.Tie y.i) {f : x.weak ⟶ y.weak} (h : f.Potent) :
    ∃ a, x.frac.Lash y.frac f a := by
  have : IsIso y.frac.i := d.hull.isIso
  refine ⟨x.frac.i ≫ (K.rev ⋙ Q).map (f.raiseStrong h) ≫ inv y.frac.i,
    f.raiseStrong h, rfl, ?_⟩
  rw [assoc, assoc, IsIso.inv_hom_id, comp_id]

end BSD.P4.Landing.Knot

namespace BSD.P4.Basin

open SharedCat P3.Raw Landing Shore Sound Soundings Reflex

variable (B : Basin) {Y : Primary} (p : Nat.Primes)

local notation "D" => Sheet.base B.toContext

abbrev filament := (shoaling B.R).obj (D).candle

def win : Torch B.toContext p ⟶ (keel B.R p).rev.obj B.filament :=
  (lk D p).hom ≫ line p (D).candle

lemma win_tie : (keel B.R p).Tie (B.win p) :=
  (coral_tie p (D).candle).pre (lk D p)

abbrev flareKnot : Knots B.R p :=
  ⟨B.filament, _, B.win p, (B.win_tie p).mono⟩

def lucid : Torch B.toContext p ⟶ (power B.R p).obj (D).lamp :=
  limMap ((Functor.isoWhiskerLeft (powerTower p) (D).lit).hom)

@[reassoc]
lemma lucid_π (n : ℕᵒᵖ) :
    B.lucid p ≫ sampleπ p (D).lamp n =
      lamp.π p (D).W n.unop ≫ ((D).litAt ((powerTower p).obj n)).hom :=
  limMap_π ((Functor.isoWhiskerLeft (powerTower p) (D).lit).hom) n

lemma lucid_opening :
    B.lucid p ≫ (opening B.R p).hom.app (D).lamp = (lk D p).hom := by
  apply limit.hom_ext (F := (currents B.R p).obj ((heart B.R).obj (D).lamp))
  intro n
  erw [assoc, opening_π, lucid_π_assoc, lk_π, lkAt_hom, ← streamCore_hom]
  rfl

lemma lucid_win :
    B.lucid p ≫ (shell p (D).lamp).i = B.win p := by
  change _ ≫ (_ ≫ line p (D).candle) = _
  erw [← assoc, lucid_opening]
  rfl

lemma lash_send {X : SeaL B.R} (f : (D).candle ⟶ X) :
    (B.flareKnot p).Lash (coral p X) ((fog B.R).map f)
      ((lk D p).hom ≫ (surfaced B.R p).map f) := by
  have l : (B.flareKnot p).Lash (coral p (D).candle) (𝟙 _) (lk D p).hom :=
    ⟨𝟙 _, CategoryTheory.Functor.map_id .., by erw [CategoryTheory.Functor.map_id, comp_id]⟩
  exact (l.comp (coral_map p f)).congr (id_comp _) rfl

variable (m : Marking Y)

abbrev penline : (D).candle ⟶ (B.lane m.E 1).B :=
  m.inkB D (B.rock_valid B.bow) ≫ (B.draw m.E).carry.betti

lemma penline_tip : B.penline m =
    m.inkB D (B.rock_valid (shoreTip B)) ≫ (float B m.E).betti := by
  have y : m.inkB D (B.rock_valid B.bow) ≫ (B.cArr m.E B.bow_cell rfl).carry.betti =
      m.inkB D (B.rock_valid B.bowCell) := by
    have g := B.rock_steer B.bow_cell rfl
    have t := m.inkB_ferry D (B.rock_valid B.bow) (B.rock_valid B.bowCell) g.via rfl rfl
    rw [Ribbon.Valid.ferry_steer] at t
    exact t
  erw [penline, draw, Calm.comp_carry, comp_betti, ← assoc, y]
  rfl

def wickArch : Torch B.toContext p ⟶ (surfaced B.R p).obj (B.lane m.E 1).B :=
  (lk D p).hom ≫ (surfaced B.R p).map (B.penline m)

def wickTip : Torch B.toContext p ⟶ (surfaced B.R p).obj (B.lane m.E 1).B :=
  (lk D p).hom ≫ (surfaced B.R p).map
    (m.inkB D (B.rock_valid (shoreTip B)) ≫ (float B m.E).betti)

lemma wickTip_eq : B.wickTip p m = B.wickArch p m := by
  rw [wickArch,penline_tip]
  rfl

/-- Definitionally the Sextant `whorl`. -/
abbrev wisp : Torch B.toContext p ⟶ (veil (B.pair m.E) p).complex.X 1 :=
  B.wickTip p m ≫ biprod.inr

variable {m} (t : m.Contact (Sheet.base B.toContext) (B.rock_valid B.bow))

abbrev swipe := t.b ≫ (fog B.R).map (B.draw Y).carry.betti

abbrev wan :=
  t.y ≫ (fog B.R).map ((B.fits_draw m.E).pays_zero 0 0).sectionMap

private lemma cohere_aux {C C' : Type*} [Category* C] [Category* C'] [Preadditive C']
    (F : C ⥤ C') {T U V A B K L : C}
    (σ : K ⟶ L) (β : K ⟶ A) (β' : L ⟶ B)
    (f : A ⟶ B) (hσ : σ ≫ β' = β ≫ f)
    (g : U ⟶ V) (i : U ⟶ A) (i' : V ⟶ B) (comm : g ≫ i' = i ≫ f)
    (x : F.obj T ⟶ F.obj U) (y : F.obj T ⟶ F.obj K) (w : T ⟶ A)
    (e : x ≫ F.map i = y ≫ F.map β - F.map w) :
    (x ≫ F.map g) ≫ F.map i' = (y ≫ F.map σ) ≫ F.map β' - F.map (w ≫ f) := by
  rw [assoc, ← F.map_comp, comm, F.map_comp, ← assoc, e, Preadditive.sub_comp,
    assoc, assoc, ← F.map_comp, ← F.map_comp, ← F.map_comp, hσ]

lemma cohere :
    B.swipe t ≫ (fog B.R).map (B.laneCoeff m.ι 1).betti =
      B.wan t ≫ (fog B.R).map ((B.lane m.E 1).β 0 0) - (fog B.R).map (B.penline m) := by
  have e :
      (B.draw Y).carry.betti ≫ (B.laneCoeff m.ι 1).betti =
      ((B.rock_valid B.bow).coeff m.ι).carry.betti ≫ (B.draw m.E).carry.betti :=
    by
      have l := congrArg (fun f => f.carry.betti) (B.draw_coeff m.ι)
      simp only [Calm.comp_carry, comp_betti] at l
      exact l
  exact cohere_aux (fog B.R) _ _ _ _ ((B.fits_draw m.E).pays_zero 0 0).sectionMap_β
    _ _ _ e _ _ _ t.b_i

local notation "Φ" => Frac.functor (some p.val)

private lemma fogpot {X Y : L B.R} (f : X ⟶ Y) :
    ((fog B.R).map f).Potent :=
  Depth.potent_forget ((shoaling B.R).map f)

lemma exists_dye :
    ∃ a, (B.flareKnot p).frac.Lash (coral p (B.lane Y 1).B).frac (B.swipe t) a :=
  Knot.draw _ _ (coral_tie ..) (t.b_potent.comp (B.fogpot _))

def dye : (Φ).obj (Torch B.toContext p) ⟶ (Φ).obj ((surfaced B.R p).obj (B.lane Y 1).B) :=
  (B.exists_dye p t).choose

def bleu : (Φ).obj (Torch B.toContext p) ⟶ (Φ).obj ((veil (B.pair Y) p).complex.X 1) :=
  B.dye p t ≫ (Φ).map biprod.inr

lemma lash_dye :
    (B.flareKnot p).frac.Lash (coral p (B.lane Y 1).B).frac
      (B.swipe t) (B.dye p t) :=
  (B.exists_dye p t).choose_spec

lemma potent_wan : (B.wan t).Potent := t.y_potent.comp (B.fogpot _)

open Splice P3.Paired

abbrev veilInc (m : Marking Y) :
    veil (B.pair Y) p ⟶ veil (B.pair m.E) p :=
  (Pair.mapFunctor ℤ (betti B.R ⋙ surfaced B.R p)).map (B.pairs.map m.ι)

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
