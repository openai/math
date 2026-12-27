module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Color
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Color
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Calibration
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.ArchUnique
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Chroma.ChromaDeck

/-!
# Matching the arch prefix

Cross from the rosy arch insertion test to the explicit colored readout equations.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra

open _root_.CategoryTheory CategoryTheory Limits
open BSDSpec Laurent Ports

namespace Chroma

section

open Thermo

variable {P : Plaza} {L : Alphabet P}
  {C : Chamber L} {D : Dock C.Z}
  {M : Menu} {S : Finset Nat.Primes}
  {N : Lookout L} {s : Scene M S}
  {A : Chronicle N.rig s.W} {I : Inventory M S C D s.W.V}
  (e : Entry N s A I)
  (a : Test) (ha : N.fits a) (r : ℝ)
  (X Y : M.Entries S)
  (i : (M.systemOf X).ι) (j : (M.systemOf Y).ι)
  (U : Zone (s.W.ref s.arch)) (k : ℤ) (p : Nat.Primes) (n : ℕ)

private abbrev into (f) :=
  A.act (.laur s.arch) N.base ⟨N.shape a ha,trivial⟩ (salt p n) (snow X p n) f ≫
  e.enter X a ha r s.arch p n

private lemma into_iff {f g}
    (hf : Rosy s (N.shape a ha) (M.systemOf X) p n i f)
    (hg : Rosy s (N.shape a ha) (M.systemOf Y) p n j g)
    {T : P.Δ} (x : T ⟶ (I.L X a r s.arch).tape p n)
    (y : T ⟶ (I.L Y a r s.arch).tape p n) :
    BSDSpec.Libra.Color e a ha r X Y i j U k p n x y ↔
      Leans (into e a ha r X p n f)
        (A.spot s.arch N.base (N.shape a ha) (salt p n) U ≫ into e a ha r Y p n g)
        ((I.L Y a r s.arch).depth p n k) x y := by
  constructor
  · rintro ⟨f',g',hf',hg',w⟩
    obtain rfl := P4.Spec.Cure.rosy hf hf'
    obtain rfl := P4.Spec.Cure.rosy hg hg'
    exact w
  · exact fun w => ⟨f,g,hf,hg,w⟩

end

open P4 Spec Pin Wide Isobar Blush
open P3.Raw

section Isobar
open P3.Spec History

variable {C : Context} {I : Finset ℝ} {S : Finset Nat.Primes}
    {live : ↑I ⊆ C.model.axes} {d : Page I} {D : Sheet C}
    (e : sheet C live d = D)
    (a : Laurent.Shape I)
    (U : Zone ((scene S).W.ref (scene S).arch))
    (X : Primary) (r : ℝ) (p : Nat.Primes) (n : ℕ)

local notation "ρ" => Isobar.star S live a
local notation "∞ₛ" => Ports.Scene.arch (scene S)
local notation "A" => chronicle S live

private abbrev adjust : (A).L ∞ₛ d a (Snow p n) ≅ (glacier D ρ p n).L :=
  eqToIso (congrArg (fun D => (glacier D ρ p n).L) e)

@[reassoc]
private lemma adjust_wet (i) :
    (A).act (.laur ∞ₛ) d ⟨a,trivial⟩ (Snow p n) (frost X p n) (rosy a X p n i) ≫
      wet e X r a ∞ₛ p n =
    (adjust (S := S) e a p n).hom ≫ (melt D ρ X r p n i).mapL := by
  subst D
  erw [wet_refl]
  exact (melt_L (sheet C live d) ρ X r p n i).trans (Category.id_comp _).symm

@[reassoc]
private lemma adjust_pupil :
    (A).spot ∞ₛ d a (Snow p n) U ≫ (adjust (S := S) e a p n).hom =
    (adjust (S := S) e a p n).hom ≫
      (pupil D ρ p n (zone (v := ∞ₛ) U)).mapL := by
  subst D
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  exact spot_eq_eye ..

end Isobar

/-! Now at base and with tapes. -/

variable (B : Basin) (S : Finset Nat.Primes) (I : Finset ℝ) (live : ↑I ⊆ B.model.axes)
    (a : Test) (ha : (lookout B I live).fits a) (r : ℝ) (X Y : menu.Entries S)
    (i : (X.obj : Primary).obj.ι) (j : (Y.obj : Primary).obj.ι)
    (U : Zone ((scene S).W.ref (scene S).arch))
    (k : ℤ) (p : Nat.Primes) (n : ℕ)

local notation "C" => B.toContext
local notation "e" => entry B S I live
local notation "N" => lookout B I live
local notation "α" => Lookout.shape N a ha
local notation "sq" => sheet_base B I live
local notation "ρ" => Isobar.star S live α
local notation "∞ₛ" => Ports.Scene.arch (scene S)
local notation "A" => book B I live S
local notation "D" => Sheet.base C
local notation "adj" => adjust (S := S) sq α p n
local notation "Z" => P3.Spec.zone (v := ∞ₛ) U

private lemma into_eq :
    into e a ha r X p n (rosy α X.obj p n i) =
    (adj).hom ≫ (melt D ρ X.obj r p n i).mapL ≫
      (Afloat.gust C (berth B X.obj a r) north p n).hom :=
  adjust_wet_assoc (S := S) sq α X.obj r p n i _

private lemma spot_into :
    (A).spot ∞ₛ (N).base α (Snow p n) U ≫
      into e a ha r X p n (rosy α X.obj p n i) =
    (adj).hom ≫ ((pupil D ρ p n Z).mapL ≫ (melt D ρ X.obj r p n i).mapL) ≫
      (Afloat.gust C (berth B X.obj a r) north p n).hom := by
  rw [into_eq, Category.assoc]
  exact adjust_pupil_assoc sq α U p n _

public abbrev region :=
  P3.Spec.zone (v := ∞ₛ) U

public abbrev site :=
  ((route B).obj a).val

public theorem here : Rect.Here C (site B a).face :=
  (strut_valid B a).1

/-- Arch expansion of the page, read via jets. -/
public abbrev archJet (b : Pole (Place ℚ)) (hb : 0 ≤ -b north)
    (hx : (page C (site B a) r X.obj).High b) :=
  let L := Afloat.lake C (berth B X.obj a r) p n
  L.jetRead north hx hb ≫ (L.band north).jetι 0 ≫
    (Afloat.gust C (berth B X.obj a r) north p n).hom

private lemma archJet_glass (b hb hx) :
    archJet B S a r X p n b hb hx =
      glass D ρ X.obj r p n b hb hx ≫
        (Afloat.gust C (berth B X.obj a r) north p n).hom :=
  (Category.assoc ..).symm

/-- Cross between the two arch prefix test predicates. -/
public theorem match_color [Subsingleton (X.obj : Primary).obj.ι]
    (b : Pole (Place ℚ)) (hb : 0 ≤ -b north)
    (hx : (page C (site B a) r X.obj).High b) (hy : (page C (site B a) r Y.obj).High b)
    (f : (Pin.eval C p n).obj ((page C (site B a) r X.obj).E b) ⟶
         (Pin.eval C p n).obj ((page C (site B a) r Y.obj).E b)) :
    BSDSpec.Libra.Color e a ha r X Y i j U k p n
      (archJet B S a r X p n b hb hx) (f ≫ archJet B S a r Y p n b hb hy) ↔
    colored C (site B a) (here B a) r b hb X.obj Y.obj hx hy i j (region S U) k p n f := by
  refine (into_iff e a ha r X Y i j U k p n
    (Glaze.heat_color S live α X.obj p n i) (Glaze.heat_color S live α Y.obj p n j) _ _).trans ?_
  refine Iff.trans ?_ (deck D ρ X.obj Y.obj r p n b hb hx hy i j Z k f)
  refine transport (adj).hom
    (Afloat.gust C (berth B X.obj a r) north p n).hom
    (Afloat.gust C (berth B Y.obj a r) north p n).hom
    (into_eq B S I live a ha r X i p n) (spot_into B S I live a ha r Y j U p n)
    (Afloat.depth_gust ..) (archJet_glass B S I live a ha r X p n b hb hx) ?_
  rw [archJet_glass B S I live a ha]
  exact (Category.assoc ..).symm

end Chroma

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
