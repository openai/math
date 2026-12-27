module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Recall
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.PlotShows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Compat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.DeskBasics

/-!
# Betti rows on a bead: formulas

Verified first in hard precision. Transferred to real VP by
recovery (`Rill.shine`) and zoom. This implements the comparison
of `Psi`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory P2 Log P3.Vol

variable {C : Context}

namespace WX

open Bead LegTwist SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {W : WX C} {N : W.α → ℝ}

local notation "Q" => Glass.rat C.R

/-! ## Comparing global recipes -/

abbrev ray (C : Context) (s : Spec) {τ υ : ℕ} {x y : Wrd Unit}
    (f : (family C s).word x τ 0 ⟶ (family C s).word y υ 0) :
    (hub C).RayHom (keel C s τ x) (keel C s υ y) :=
  (hub C).toReal.map (((Glass.rat C.R).pushVP (hub C)).map f)

namespace Radiant

variable (h : W.Radiant N) (r : W.I) (s : Spec)
variable {τ υ : ℕ} {x y : Wrd Unit}

/-- Hard formula at a bead. -/
abbrev Streams (f : h.pearl r s τ x ⟶ h.pearl r s υ y)
    (a : (hub C).RayHom (keel C s τ x) (keel C s υ y)) :=
  Shine N (h.jewel r s τ x) (h.jewel r s υ y) f
    ((W.beadStep h.light r).pullReal a)

private abbrev tray (x : Wrd Unit) (τ : ℕ) :=
  W.stage Q (h.strip r s τ) (W.foilWord r x)

private lemma streams_pushed (g : h.tray r s x τ ⟶ h.tray r s y υ)
    (f : (family C s).word x τ 0 ⟶ (family C s).word y υ 0)
    (e : (h.jewel r s τ x).Rel (h.jewel r s υ y)
      ((Γmap g).app (base W.ref)) ((W.beadFun h.light r Q).map f)) :
    h.Streams r s ((W.shPrec N).map g) (ray C s f) := by
  rw [Streams, ray, Step.pullReal_map]
  exact Gleam.pushed N g e

-- As in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.HeaderEval`.
private lemma run_zero {x y : W.α → Wrd W.I}
    (f : ∀ i, WOp (x i) (y i)) (ps) :
    (W.runG Q ps 0 f).nat = QSlot.map ps (W.pushXMap Q (W.station.evalX 0 f).nat) := by
  rw [runG, Sat.nat_qslot]
  congr 1
  change ((W.shelf [] x).castSat (W.shelf [] y) (.clear _) Q (W.station.evalX 0 f)).nat = _
  rw [← Tray.castSat_nat, Tray.castHom_dab]
  simp only [Tray.castSlot, shelf, Dab.slot_nil]

abbrev pattern (W : WX C) (r : W.I) (x y : Wrd Unit)
    (M : Matrix y.ι x.ι ℤ) (i) : WOp (W.foilWord r x i) (W.foilWord r y i) :=
  (WAtom.coeff (W.foilWord r x i) (W.foilWord r y i) M).op

abbrev limn (τ : ℕ) (x y : Wrd Unit) (M : Matrix y.ι x.ι ℤ) :
    h.pearl r s τ x ⟶ h.pearl r s τ y :=
  W.mural N _ (pattern W r x y M)

private lemma streams_limn (M : Matrix y.ι x.ι ℤ)
    (f : (family C s).word x τ 0 ⟶ (family C s).word y τ 0)
    (e : (h.jewel r s τ x).Rel (h.jewel r s τ y)
      (W.beadAction h.light r s Q τ (W.beadMatrix r x y M))
      ((W.beadFun h.light r Q).map f)) :
    h.Streams r s (h.limn r s τ x y M) (ray C s f) := by
  rw [limn, mural, run_zero]
  exact h.streams_pushed r s _ f e

variable (τ)

abbrev uniqueUnit (c) :=
  h.limn r s τ (plus .unit c) 1 1

lemma streams_uniqueUnit (c) :
    h.Streams r s (h.uniqueUnit r s τ c) (ray C s ((family C s).punit c τ).hom) :=
  h.streams_limn r s 1 _ (W.beadBoxRep_punit h.light r s c τ W.loose_rat)

lemma bar_uniqueUnit (c i) :
    W.bar N (h.strip r s τ) r .unit (fun _ => c) i = h.uniqueUnit r s τ c :=
  (h.mast r s τ).bar_unit h.light (.const ..)
    (W.beadPlus_unit_out h.light r c) (by simp) i

abbrev carveGeo (V Y : Primary) (f : V.obj.GeoMap Y.obj) (c) :=
  h.limn r s τ (plus V c) (plus Y c) f.matrix

lemma streams_carveGeo (V Y : Primary) (f : V.obj.GeoMap Y.obj) (c) :
    h.Streams r s (h.carveGeo r s τ V Y f c)
      (ray C s ((family C s).pmap V Y f c τ)) :=
  h.streams_limn r s (x := plus V c) (y := plus Y c) f.matrix _
    (W.beadBoxRep_pmap h.light r s V Y f c τ W.loose_rat)

lemma carveGeo_bar (V Y : Primary) (f : V.obj.GeoMap Y.obj) (c i)
    (φ : V.obj.ι → LocallyConstant ArchSector ℤ)
    (lab : ∀ j γ, φ j γ = f.conj γ.gal i j) :
    h.carveGeo r s τ V Y f c ≫ W.bar N _ r Y (fun _ => c) i =
      ∑ j, W.bar N _ r V (fun _ => c) j ≫ W.zone N _ r (φ j) :=
  (h.mast r s τ).bar_geo h.light V Y (.const ..) (.const ..)
    (W.beadPlus_geo h.light r V Y f c) f (by simp) i φ lab

abbrev carveAsc (V : Primary) :=
  h.limn r s τ (plus V s.lo) (plus V s.hi) 1

lemma streams_carveAsc (V : Primary) :
    h.Streams r s (h.carveAsc r s τ V)
      (ray C s ((family C s).asc V τ)) :=
  h.streams_limn r s 1 _ (W.beadBoxRep_asc h.light r s V τ W.loose_rat)

lemma carveAsc_bar (V : Primary) (i) :
    h.carveAsc r s τ V ≫ W.bar N _ r V (fun _ => s.hi) i =
      W.bar N _ r V (fun _ => s.lo) i :=
  (h.mast r s τ).bar_inc h.light V (.const ..) (.const ..)
    (W.beadPlus_cutoff h.light r s V) (by simp) i

/-! ### Shortening -/

lemma restrict_strip (w : W.α → Wrd W.I) :
    QSlot.Restr (W.XQ w) (h.strip r s 2) (h.strip r s 1) := by
  intro p hm
  obtain rfl := List.mem_singleton.mp hm
  exact (QSlot.killed _ (List.mem_singleton_self _)).mono (W.beadCut_le_two ..)

lemma chisel_strip : W.Chisel N (h.strip r s 2) (h.strip r s 1) :=
  WX.chisel N (fun _ _ => h.restrict_strip r s _)

include h in
lemma valid_foil (x : Wrd Unit) : W.Valid (W.foilWord r x) :=
  C.model.valid h.light W.allows (.const ..)

abbrev prickle (x : Wrd Unit) : h.pearl r s 2 x ⟶ h.pearl r s 1 x :=
  (h.chisel_strip r s).edge (h.valid_foil r x)

lemma streams_prickle (x : Wrd Unit) :
    h.Streams r s (h.prickle r s x) (ray C s ((family C s).short x)) := by
  rw [prickle, Chisel.edge_rat _ _ (h.restrict_strip r s _)]
  exact h.streams_pushed r s _ _ (W.beadBoxRep_short h.light r s x W.loose_rat)

lemma prickle_bar (V : Primary) (c i) :
    W.bar N _ r V (fun _ => c) i ≫ h.prickle r s 1 =
      h.prickle r s (plus V c) ≫ W.bar N _ r V (fun _ => c) i :=
  ((W.good_bar h.light r V (.const ..) i).edge (h.mast r s 2) (h.chisel_strip r s)).symm

end Radiant

/-! ## From hard formulas to real formulas -/

lemma Radiant.Streams.glint {s : Spec} {τ υ : ℕ} {x y : Wrd Unit} {f}
    {a : (hub C).RayHom (keel C s τ x) (keel C s υ y)}
    (e : (hub C).resonant.Streams () s f a) :
    Glint (octave C s τ x) (octave C s υ y) f a := e

variable (C) (s : Spec) (τ : ℕ)

lemma sluice_unit (i) :
    (sluice C s τ .unit i).sound = ray C s ((family C s).punit s.hi τ).hom :=
  (sluice C s τ .unit i).glint.eq ((hub C).resonant.streams_uniqueUnit () s τ s.hi).glint
    ((hub C).resonant.bar_uniqueUnit () s τ s.hi i)

lemma sluice_geo (V Y : Primary) (f : V.obj.GeoMap Y.obj) (i)
    (φ : V.obj.ι → LocallyConstant ArchSector ℤ)
    (lab : ∀ j γ, φ j γ = f.conj γ.gal i j) :
    ray C s ((family C s).pmap V Y f s.hi τ) ≫ (sluice C s τ Y i).sound =
      ∑ j, (sluice C s τ V j).sound ≫ (ripple C s τ (φ j)).sound := by
  have h := (hub C).resonant
  exact ((h.streams_carveGeo () s τ V Y f s.hi).glint.comp
    (sluice C s τ Y i).glint).eq
    (.sum fun j => (sluice C s τ V j).glint.comp (ripple C s τ (φ j)).glint)
    (h.carveGeo_bar () s τ V Y f s.hi i φ lab)

lemma sluice_short (V : Primary) (i) :
    (sluice C s 2 V i).sound ≫ ray C s ((family C s).short 1) =
      ray C s ((family C s).short _) ≫ (sluice C s 1 V i).sound := by
  have h := (hub C).resonant
  exact ((sluice C s 2 V i).glint.comp (h.streams_prickle () s 1).glint).eq
    ((h.streams_prickle () s _).glint.comp (sluice C s 1 V i).glint)
    (h.prickle_bar () s V s.hi i)

lemma keel_concrete (x) : (keel C s τ x).IsConcrete :=
  (Glass.rat C.R).map.isConcrete _ ((family C s).word_concrete ..)

lemma keel_concrete_real (x) :
    ((hub C).toReal.obj (keel C s τ x)).IsConcrete :=
  (hub C).toReal_concrete (keel_concrete C s τ x)

end WX

/-! ## Pointwise -/

namespace Bead.PsiImpl

open WX

variable (B : Bead C)

abbrev spot : (hub C).arch.Virtual ⥤ Raw (End C.R.W.arch) :=
  VP.eval B.x

abbrev psi (V : Primary) (i : V.obj.ι) (τ : ℕ) :
    (B.D V τ).real ⟶ (B.S τ).real :=
  (spot B).map (sluice C B.toSpec τ V i).sound

abbrev psiInv (V : Primary) (i : V.obj.ι) (τ : ℕ) :
    (B.S τ).real ⟶ (B.D V τ).real :=
  (spot B).map (current C B.toSpec τ V i).sound

abbrev scope (φ : LocallyConstant ArchSector ℤ) (τ : ℕ) :
    (B.S τ).real ⟶ (B.S τ).real :=
  (spot B).map (ripple C B.toSpec τ φ).sound

lemma chart (V : Primary) (τ) :
    BiChart (fun i => psi B V i τ) (fun i => psiInv B V i τ) :=
  (sluice_chart C B.toSpec τ V).map (spot B)

lemma psiInv_psi (V : Primary) (i j : V.obj.ι) (τ) :
    psiInv B V i τ ≫ psi B V j τ = if i = j then (𝟙 _) else 0 :=
  (chart B V τ).col_row i j

lemma sum_psi_psiInv (V : Primary) (τ) :
    ∑ i, psi B V i τ ≫ psiInv B V i τ = 𝟙 _ :=
  (chart B V τ).sum

lemma psi_unit (i τ) : psi B .unit i τ = (B.Dunit τ).hom.real :=
  congrArg (spot B).map (sluice_unit C B.toSpec τ i)

lemma psi_short (V : Primary) (i : V.obj.ι) :
    psi B V i 2 ≫ B.shortS.real = (B.shortD V).real ≫ psi B V i 1 :=
  congrArg (spot B).map (sluice_short C B.toSpec V i)

lemma dmap_psi (V W : Primary) (f : V.obj.GeoMap W.obj) (i : W.obj.ι) (τ)
    (φ : V.obj.ι → LocallyConstant ArchSector ℤ)
    (lab : ∀ j γ, φ j γ = f.conj γ.gal i j) :
    (B.dmap V W f τ).real ≫ psi B W i τ =
      ∑ j, psi B V j τ ≫ scope B (φ j) τ :=
  (congrArg (spot B).map (sluice_geo C B.toSpec τ V W f i φ lab)).trans
    ((spot B).map_sum _ _)

variable (C)

abbrev Tracks {X Y : C.model.axes → Raw (End C.R.W.arch)} (f : ∀ x, X x ⟶ Y x) :=
  (archPlot C.R.W.arch).Shows (Budget.basic 0)
    (fun x : C.model.axes => C.R.paletteReal.live (C.model.pool x)) f

lemma tracks_sound {s : Spec} {τ : ℕ} {x y : Wrd Unit} (z : Rill C s τ x y) :
    Tracks C z.sound.raw :=
  z.sound.shows (keel_concrete_real C s τ x) (keel_concrete_real C s τ y)

lemma shows_psi (s : Spec) (V : Primary) (i : V.obj.ι) (τ) :
    Tracks C (fun x => psi (s.on C x) V i τ) :=
  tracks_sound C (sluice C s τ V i)

lemma shows_psiInv (s : Spec) (V : Primary) (i : V.obj.ι) (τ) :
    Tracks C (fun x => psiInv (s.on C x) V i τ) :=
  tracks_sound C (current C s τ V i)

lemma shows_scope (s : Spec) (φ : LocallyConstant ArchSector ℤ) (τ) :
    Tracks C (fun x => scope (s.on C x) φ τ) :=
  tracks_sound C (ripple C s τ φ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.PsiImpl
