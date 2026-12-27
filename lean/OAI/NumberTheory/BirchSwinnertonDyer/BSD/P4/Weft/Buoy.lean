module
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Algebra.Category.Grp.Abelian
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Lamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Taut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Sweep.Swept

/-!
# Bin markings on lanes and their prefixes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft

open _root_.CategoryTheory CategoryTheory Limits

open Rope Shore Log P5.Delta

set_option maxHeartbeats 25000

namespace Sweep

variable {ι : Type} {k : Schedule ι}
  {P : Config}
  {C : Type*} [Category* C] [Preadditive C] {X : Sys P C}
  {R : ℤ → C}
  (s : Sweep k X) {L : Lines X R} (h : L.Taut)

include h

def tint (_h : L.Taut) (i : ℤ) (x : k.Bin) : R i ⟶ R i :=
  L.desc (fun j => (s.cellMark 0 i j).cut x ≫ L.give i j)

@[reassoc]
private lemma give_tint (i j x) :
    L.give i j ≫ tint s h i x = (s.cellMark 0 i j).cut x ≫ L.give i j := by
  rw [tint, h.give_desc, ← (s.twine_residual 0 i j).comm_assoc, h.residual_give]

/-- Marking on lanes: descended from their cells. -/
@[instance_reducible]
def pennant (h : L.Taut) (i : ℤ) : Mark k (R i) where
  cut := tint s h i
  sum := h.ext <| fun j => by
    simp only [Preadditive.comp_sum, give_tint, ← Preadditive.sum_comp, Mark.sum,
      Category.id_comp, Category.comp_id]
  idem x := h.ext <| fun j => by rw [give_tint_assoc, give_tint, Mark.idem_assoc]
  orth d := h.ext <| fun j => by
    rw [give_tint_assoc, give_tint, Mark.orth_assoc _ d, zero_comp, comp_zero]

lemma twine_give (i j) :
    Twine (s.cellMark 0 i j) (s.pennant h i) (L.give i j) :=
  fun x => (give_tint s h i j x).symm

lemma twine_take (i j) :
    Twine (s.pennant h i) (s.cellMark 0 i j) (L.take i j) :=
  fun x => h.ext fun r => by
    rw [← (s.twine_give h i r).comm_assoc]
    obtain rfl | d := eq_or_ne r j
    · rw [h.diag, h.diag_assoc, (s.twine_residual 0 i r).comm]
    · rw [h.off d, h.off_assoc d, zero_comp, comp_zero]

end Sweep

universe v
section
variable (C : Type*) [Category.{v} C] [Preadditive C]

def shadow : C ⥤ Cᵒᵖ ⥤ AddCommGrpCat.{v} := preadditiveYoneda

instance : (shadow C).Faithful := inferInstanceAs (preadditiveYoneda.Faithful)

instance : (shadow C).Additive where
  map_add {X Y} f g := by
    ext Z z
    exact Preadditive.comp_add _ _ _ _ _ _
end

/-- Certified downstairs cuts through a detecting functor. -/
@[instance_reducible]
def Mark.test {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
    {ι : Type} {k : Schedule ι} {X : C} {Y : D}
    (c : k.Bin → (X ⟶ X)) (F : C ⥤ D) [F.Additive] [F.Faithful]
    (y : Mark k Y) (p : Y ⟶ F.obj X) [Epi p]
    (h : ∀ x, y.cut x ≫ p = p ≫ F.map (c x)) : Mark k X where
  cut := c
  sum := by
    apply F.map_injective
    rw [F.map_sum, F.map_id, ← cancel_epi p, Preadditive.comp_sum]
    simp_rw [← h, ← Preadditive.sum_comp, y.sum, Category.id_comp, Category.comp_id]
  idem _ := by
    apply F.map_injective
    rw [F.map_comp, ← cancel_epi p, ← Category.assoc, ← h, Category.assoc,
      ← h, y.idem_assoc]
  orth d := by
    apply F.map_injective
    rw [F.map_comp, F.map_zero, ← cancel_epi p, ← Category.assoc, ← h, Category.assoc,
      ← h, y.orth_assoc d, zero_comp, comp_zero]

variable {C : Type*} [Category* C] [Abelian C] [HasLimitsOfSize.{0,0} C]
variable (s : Setting) (T : Cash s ⥤ C) [T.Additive]

open P3.Paired

abbrev load (i : ℤ) : sea s := (s.B.enter s.hs s.hy).R i

abbrev bundle (i) := (float s T).obj (load s i)

abbrev falls : Pair C ℤ := (s.B.enter s.hs s.hy).map (float s T)

abbrev wharf : Lines (rigging s) (load s) :=
  s.B.rlines s.hs s.hy

abbrev routes : Lines (fleet s T) (bundle s T) :=
  (wharf s).trim.map (float s T)

lemma taut : (routes s T).Taut :=
  (s.B.rtaut s.hs s.hy).map _

lemma realizes : (program P₀).Realizes (falls s T) (routes s T) :=
  ((s.B.rcanon s.hs s.hy).map (float s T)).realizes

abbrev berth (i) := (load s i).band s.p
abbrev parcel (i) (d e : ℝ) := (berth s i).B d e
abbrev packet (i) (d e : ℝ) := ((load s i).floorBand 0 s.p).B d e

abbrev pay (i) {d : ℝ} (hd : d = 0) (e : ℝ) :
    bundle s T i ⟶ T.obj (parcel s i d e) :=
  Inlet.port T s.hp (load s i) hd e

abbrev stop (i : ℤ) (j : Center i) := P₀.cell 0 i j

section

variable (i : ℤ) (j : Center i) (n : ℕ)

open Lamp

abbrev table := ((flot s (stop i j)).floorBand 0 s.p).B foot (rim n)

lemma berth_give (x) : ((wharf s).give i j).under.Allows s.p x x :=
  (s.B.fits_give D₀ s.Y j).carry_allows (by simp)

lemma berth_take (x) : ((wharf s).take i j).under.Allows s.p x x :=
  (s.B.fits_take D₀ s.Y j).carry_allows (by simp [Design.bill])

def send :
    (basin s (stop i j)).B foot (rim n) ⟶ parcel s i foot (rim n) :=
  (((wharf s).give i j).under.band s.p).app (berth_give ..) (berth_give ..)

def fetch :
    parcel s i foot (rim n) ⟶ (basin s (stop i j)).B foot (rim n) :=
  (((wharf s).take i j).under.band s.p).app (berth_take ..) (berth_take ..)

lemma integral_send : ∃ f : table s i j n ⟶ packet s i foot (rim n),
    (rat s.R).map f = send s i j n :=
  ⟨_, (((s.B.give D₀ s.Y j).rep 0).band_zero_app (berth_give ..) (berth_give ..)).symm⟩

lemma integral_fetch : ∃ f : packet s i foot (rim n) ⟶ table s i j n,
    (rat s.R).map f = fetch s i j n :=
  ⟨_, (((s.B.take D₀ s.Y j).rep 0).band_zero_app (berth_take ..) (berth_take ..)).symm⟩

abbrev boat : bundle s T i ⟶ (fleet s T).obj (stop i j) :=
  (float s T).map ((wharf s).take i j)

lemma routes_take :
    (routes s T).take i j = boat s T i j ≫ (fleet s T).residual 0 i j :=
  ((float s T).map_comp ((wharf s).take i j) _).trans
    (congrArg (boat s T i j ≫ ·) ((rigging s).map_residual ..))

lemma give_pay :
    (routes s T).give i j ≫ pay s T i foot_eq (rim n) =
      look T (stop i j) n ≫ T.map (send s i j n) :=
  Inlet.map_port T s.hp foot_eq ((wharf s).give i j) (berth_give ..) (berth_give ..)

lemma boat_look :
    boat s T i j ≫ look T (stop i j) n =
      pay s T i foot_eq (rim n) ≫ T.map (fetch s i j n) :=
  Inlet.map_port T s.hp foot_eq ((wharf s).take i j) (berth_take ..) (berth_take ..)

end

namespace Lamp

variable {s} (b : Lamp s)

abbrev flag (i) : Mark s.k (bundle s T i) :=
  (b.dial T).pennant (taut s T) i

lemma flag_cut (i x) : (b.flag T i).cut x =
    ∑ j, boat s T i j ≫ (b.watch T (stop i j)).cut x ≫ (routes s T).give i j := by
  change ∑ j, (routes s T).take i j ≫ _ ≫ _ = _
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [routes_take, Category.assoc,
    ← ((b.dial T).twine_residual 0 i j).comm_assoc, (taut s T).residual_give]

def border (i n) (x : s.k.Bin) :
    parcel s i foot (rim n) ⟶ parcel s i foot (rim n) :=
  ∑ j, fetch s i j n ≫ (b.meridian (stop i j) n).cut x ≫ send s i j n

lemma integral_border (i n x) :
    ∃ f : packet s i foot (rim n) ⟶ packet s i foot (rim n),
      (rat s.R).map f = b.border i n x := by
  choose v hv using fun j => integral_fetch s i j n
  choose w hw using fun j => b.digits (stop i j) n x
  choose m hm using fun j => integral_send s i j n
  refine ⟨∑ j, v j ≫ w j ≫ m j, ?_⟩
  simp only [(rat s.R).map_sum, (rat s.R).map_comp, hv, hw, hm, border]

lemma border_flag (i n x) :
    (b.flag T i).cut x ≫ pay s T i foot_eq (rim n) =
      pay s T i foot_eq (rim n) ≫ T.map (b.border i n x) := by
  rw [flag_cut, Preadditive.sum_comp, border, T.map_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Category.assoc, Category.assoc, give_pay, (b.watch_look T (stop i j) n).comm_assoc,
    ← Category.assoc, boat_look, Category.assoc, T.map_comp, T.map_comp]
  rfl

@[instance_reducible]
def buoy (i n) : Mark s.k (parcel s i foot (rim n)) :=
  Mark.test _ (shadow (Cash s)) _ _ (b.border_flag (shadow _) i n)

/-! Also on reindexed intervals `[d,e)` with d=foot and e=rim n. -/

def hem (i) {d e : ℝ} (hd : d = foot) {n : ℕ} (he : e = rim n) :
    Mark s.k (parcel s i d e) :=
  hd.symm ▸ he.symm ▸ b.buoy i n

lemma twine_pay (i) {d e : ℝ} (hd : d = foot) {n} (he : e = rim n) :
    Twine (b.flag T i) ((b.hem i hd he).map T)
      (pay s T i (hd.trans foot_eq) e) := by
  subst d e
  exact b.border_flag T i n

lemma integral_hem (i) {d e : ℝ} (hd : d = foot) {n} (he : e = rim n) (x) :
    ∃ f : packet s i d e ⟶ packet s i d e,
      (rat s.R).map f = (b.hem i hd he).cut x := by
  subst d e
  exact b.integral_border i n x

/-! ## Wound system on the same lanes -/

variable (u : Wheel C)

abbrev gale := (b.dial T).wind u

abbrev paths := (b.dial T).lines u (routes s T)

lemma wave_laws : (b.gale T u).Laws := (b.dial T).laws u (laws s T)

lemma wave_split : (b.gale T u).Split := (b.dial T).split u (split s T)

lemma sound : (program P₀).Sound (b.gale T u) :=
  program_sound (b.wave_laws T u) (b.wave_split T u)

lemma fits : (b.paths T u).Fits :=
  (b.dial T).fits u (taut s T).fits

/-- Tail pair wound by a central unit. -/
abbrev wave := (b.sound T u).pair (b.fits T u)

lemma wave_realizes : (program P₀).Realizes (b.wave T u) (b.paths T u) :=
  (b.sound T u).realizes (b.fits T u)

end Lamp

abbrev eddy : Blocks (bundle s T) :=
  (falls s T).blocks - Blocks.basic _

namespace Lamp

variable {s} (b : Lamp s) (u : Wheel C)

abbrev surge : Blocks (bundle s T) :=
  (b.wave T u).blocks - Blocks.basic _

lemma flow (t : Tag) (i : ℤ) :
    Flow (b.flag T i) (b.flag T (t.dst i)) u 9 (7 * P₀.T)
      ((eddy s T).get t i)
      ((b.surge T u).get t i) := by
  rw [eddy, surge, (realizes s T).blocks, (b.wave_realizes T u).blocks]
  simp only [Script.blocks, add_sub_cancel_left]
  exact (b.dial T).flow_perturbation u (program_quality P₀) (routes s T)
    (b.flag T) ((b.dial T).twine_give (taut s T))
    ((b.dial T).twine_take (taut s T)) t i

end Lamp
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft
