module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.RawEq
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin.Ports

/-!
# Witt scalar at a passive width
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat Track QSlot Refinement Common.Hodge
open scoped Cut RootOrder

variable {p : Nat.Primes}

attribute [local irreducible] QSlot
open Log

variable {R : Realization} [R.World] {z : ℝ} (M : Refinement R z p p)
  (n : ℕ)
local notation "W" => R.framem (p.val ^ n)

section
variable {I : Type} [Finite I] [LinearOrder I] (B : AxBlock (Axis z) I)
  {U : Plain I} (u : U.Green)

abbrev midst :=
  (M.ordinarySide n).here (u.wide.on B R.ref_nn)

theorem glass_knotAll (a : SeatTone p) :
    (reps _).map ((visor M n B).map
      ((M.knotAllClear n B.s a).center.app (midst M n B u))) ≫ (glass R p p n B u).hom =
      (glass R p p n B u).hom ≫ (wave R p n B.booth a).app (hang R.ref U) := by
  have t : Firm R.ref (sprLo R B U) := (Firm.of_green _ u).inflate _ R.ref_nn
  have s : Sees R.ref B (sprLo R B U) (.witt rfl a) (hang R.ref U) (.witt rfl a) :=
    ⟨big_booth B rfl,rfl⟩
  have w := t.ready rfl a
  have e : (visor M n B).map ((M.knotAllClear n B.s a).center.app (midst M n B u)) =
      (s.gleamHere R n w).coeHom := by
    refine Proj.Hom.raw_ext ((M.beats n t (u.wide.on B R.ref_nn) a).trans ?_)
    rw [shine_eq R n w s]
    rfl
  rw [e]
  apply (cancel_epi ((W).atIso (loc R B u)).hom).mp
  erw [← Category.assoc]
  erw [← emit_rule _ (glow R n B.booth (s.on w)),Category.assoc,glass_in,glass_in_assoc]
  exact glow_π R n B.booth (s.on w)

end

open _root_.MeasureTheory MeasureTheory
variable (B : AxBlock (Axis z) Unit)
  {U : Plain Unit}

local notation "P" => peer M n B
local notation "F" => Obj.change (M.agreeOver n B)
local notation "S" => M.agreeTxn n B

variable (u : U.Green) (a : AInf p)

local notation "κ" => M.kappa n B a

private theorem rawK (x) : (κ).app ((reps _).obj x) =
    (reps _).map ((M.knotAllClear n B.s (SimpleFunc.const ℝ a)).center.app x) := by
  refine (CatCenter.resp_reps (M.kappaRaw_clear n B.s a).center x).symm.trans ?_
  suffices ∀ y, y = M.knotAll n (SimpleFunc.const ℝ a) → ∀ h : Clear y (M.palettePlus n B.s),
      h.center = (M.knotAllClear n B.s (SimpleFunc.const ℝ a)).center by
    rw [this _ (by rw [M.kappaRaw_eq,M.knot_const])]
  rintro _ rfl _
  rfl

theorem glassκ :
    (P).map ((κ).app ((reps _).obj (midst M n B u))) ≫ (glass R p p n B u).hom =
      (glass R p p n B u).hom ≫ (Daylight.witt R p n B.booth a).app (hang R.ref U) := by
  rw [rawK, ← Daylight.signal_const, ← wave_eq]
  exact glass_knotAll M n B u _

private theorem run {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D)
    (c : CatCenter C) {x y z : C} {w : D} (f : x ⟶ y) (g : y ⟶ z)
    {h : L.obj z ⟶ w} {i : w ⟶ w}
    (k : L.map (c.app z) ≫ h = h ≫ i) :
    L.map (c.app x) ≫ L.map f ≫ L.map g ≫ h = (L.map f ≫ L.map g ≫ h) ≫ i := by
  rw [← Category.assoc _ (L.map g), ← Category.assoc, ← L.map_comp, ← L.map_comp,
      ← c.naturality, L.map_comp, Category.assoc, k, ← Category.assoc]

include u
theorem eye_witt :
    Matches M n B (U := U) ((κ).app _)
      ((Daylight.witt R p n B.booth a).app (hang R.ref U)) := by
  unfold Matches eye
  rw [curtain_at M n B u]
  have k := run P (κ) ((S).app U).inv ((F).map ((W).atIso (viaLoc R B u)).hom)
    (glassκ M n B u a)
  exact k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin
