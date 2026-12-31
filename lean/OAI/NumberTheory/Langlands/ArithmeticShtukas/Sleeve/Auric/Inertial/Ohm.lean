module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Reactor
public import OAI.NumberTheory.Langlands.WaterwayHop
public import OAI.NumberTheory.Langlands.Porosity
import OAI.NumberTheory.Langlands.LatticeModifications.LineWalletHarp

/-! # Voltage charges and boosts for a station -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications PIT Supply Emission Years
open Reservoir UpperHalfPlane _root_.CategoryTheory
open scoped Water CloudYears

variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι} {A : ι → Cloud}
    {U : UFrame ι} [∀ i, QLinear (A i).C]


namespace Auric.Inertial

variable {x : Auric K S A U} (X : x.Inertial)
variable {a : Cinch A} {ν : Tuck A}

def Ceiling (w : Width) (c : ℝ) : Prop :=
  ∀ v, |X.fee w v| ≤ c * ((x.dial w).price I).mass v

variable {X} {w : Width} {b c : ℝ}

theorem Ceiling.softer (h : X.Ceiling w c) (le : c ≤ b) : X.Ceiling w b :=
  fun v => (h v).trans (mul_le_mul_of_nonneg_right le (Price.mass_nonneg _ _))

theorem Ceiling.inside (h : X.Ceiling w c) (v) :
    |(X.davit w).y v| ≤ c * ((X.davit w).P I).mass v := by
  rw [← ((X.davit w).view I).mass]
  exact h _

theorem Ceiling.lower [Shuttle.TicketLaw] (h : X.Ceiling w b)
    (good : ∀ v, |(X.davit w).y v| ≤ c * ((X.davit w).P I).mass v) :
    X.Ceiling w c :=
  (X.ship.porous w).refine_bound (X.pos.slice I)
    (y := fun v => |X.fee w v|)
    (fun _ _ _ e => by rw [X.charge w e]; exact abs_add_le _ _) h good

variable (X) (s : x.Slots a ν)

def ohm (s : x.Slots a ν) : (x.cinch a).Inertial where
  toBright := X.toBright.cinch s.valid
  fee w v := X.fee w ((x.enlarge a w).obj v)
  charge w _ _ _ h := X.charge w (by obtain ⟨_, _, t⟩ := h; exact ⟨_, _, (x.enlarge a w).exact t⟩)

theorem ohm_shrink [ShrinkLaw] (w v) :
    (X.ohm s).fee w ((x.shrink a ν w).obj v) = X.fee w v :=
  (X.charge w).iso (s.back X.toBright w v).some

variable {X}

theorem Ceiling.ohm [EnlargeLaw] (h : X.Ceiling w c) : (X.ohm s).Ceiling w c := by
  intro v
  have e := (s.shows_enlarge X.toBright w I).mass v
  rw [one_mul] at e
  rw [← e]
  exact h _

theorem ceiling_of_ohm [ShrinkLaw] (h : (X.ohm s).Ceiling w c) : X.Ceiling w c := by
  intro v
  have e := (s.shows_shrink X.toBright w I).mass v
  rw [one_mul] at e
  rw [← e, ← X.ohm_shrink s]
  exact h _

theorem Balanced.ohm [EnlargeLaw] [DayLaw] (h : X.Balanced) :
    (X.ohm s).Balanced where
  widens le v := ((X.charge _).iso (across (s.enlarge_sq X.toBright le) v)).trans
    (h.widens le _)
  bounded := by
    obtain ⟨c, hc⟩ := h.bounded
    exact ⟨c, fun w => Ceiling.ohm s (hc w)⟩


theorem weight (U : UFrame ι) {r : ℝ} (hr : 0 ≤ r) :
    ∃ a : (⟨A⟩ : River ι).thread U, Bench.Thread.wt a = r :=
  (U.brew (⟨A⟩ : River ι).P).W.has_rank _ hr

def Calibrated (X : x.Inertial) :=
  ∀ (w) (a : (⟨A⟩ : River ι).thread U), 0 < Bench.Thread.wt a → ∀ v,
    X.fee w (((X.ship.actor w).actor a).h.obj v) =
      Bench.Thread.wt a * X.fee w v

theorem Calibrated.layers (g : X.Calibrated) (m : Mesh) (mw : w.val ≤ m.w) :
    (X.davit w).loom.Layers m (X.davit w).y := by
  let f := X.ship.flotilla w
  refine f.bay.layers (X.pos.slice I) f.still m mw _ ?_
  intro d v
  have e := ((⟨A⟩ : River ι).bell U d).rock.wt₁
  exact (g _ ((⟨A⟩ : River ι).bell U d).a (by rw [e]; exact one_pos) v.val).trans (by rw [e, one_mul]; rfl)

variable [ShrinkLaw] [DayLaw]

theorem Calibrated.ribbon (g : X.Calibrated) (w a) (ha : 0 < Bench.Thread.wt a) :
    X.Whirls X (X.ribbon w a) (Bench.Thread.wt a) :=
  X.hopping.ribbon w a (fun v =>
    ((X.charge w).iso (DG.DMap.objMk _ _)).trans (g w a ha v)) ha

/-- Scale-one boost via shrinking slots at the incoming width, ribbon,
    then pushing to the outgoing width. At the target the image
    thus comes from the incoming width. -/
theorem Calibrated.boost (g : (X.ohm s).Calibrated) (h : (X.ohm s).Balanced)
    {d} (le : d < w) :
    ∃ (F : (X.davit d).Act ⥤ ((X.ohm s).davit w).Act), ∃ i,
      Whirl F i 1 ∧ (X.ohm s).Boosted F := by
  have pos : 0 < w.val / d.val := div_pos w.prop d.prop
  obtain ⟨b, hb⟩ := weight (A := A) U pos.le
  obtain ⟨_, f₁⟩ := X.hopping.shrink s (X.ohm s) d (X.ohm_shrink s d)
  obtain ⟨_, f₂⟩ := g.ribbon d b (hb.symm ▸ pos)
  obtain ⟨_, f₃⟩ := (X.ohm s).hopping.tack h le.le
  have step := (f₁.comp f₂).comp f₃
  rw [hb, one_mul, ← inv_div w.val d.val, mul_inv_cancel₀ pos.ne'] at step
  refine ⟨_, _, step, step.swings.passes, step.swings.spreads,
    d, le, fun u => ⟨_, f₃.swings.agree _⟩⟩

open Mountain

omit [WaterLaw] [ShrinkLaw] [DayLaw] in
private theorem scalary_iso {C : TriCat.{0}} {P : ℝ → Price C} {F G : C ⥤ C} {r : ℝ}
    (h : Scalary P F r) (e : F ≅ G) : Scalary P G r where
  pos := h.pos
  exact := h.exact.of_iso e
  showAt u hu :=
    let d := (h.showAt u hu).display
    ⟨h.pos, h.exact.of_iso e,
      fun _ => ((P u).Z_iso (e.symm.app _)).trans (d.charge _),
      fun _ _ i => (P u).high_iso (d.high i) (e.app _),
      fun _ _ i => (P u).low_iso (d.low i) (e.app _)⟩
  charge g _ b v := (g.iso (e.symm.app v)).trans (h.charge g b v)
  rank Q p b _ _ f := by
    rw [← h.rank Q p b f]
    apply Q.rk_square p (u := b.A.map (e.hom.app _)) (v := b.T.map (e.hom.app _))
    unfold Bow.act
    rw [Category.assoc, ← b.β.naturality, ← Functor.map_comp_assoc,
      e.hom.naturality, Functor.map_comp_assoc]

omit [ShrinkLaw] [DayLaw] in
theorem Balanced.calibrated (h : X.Balanced) : X.Calibrated := by
  intro w b hb
  obtain ⟨_, m⟩ := h.bounded
  exact ((X.ship.sweet w).scalary .direct b hb (fun _ => (x.dial w).price I)).charge
    (X.charge w) (m w)

theorem Balanced.spun (h : X.Balanced) : X.Spun := by
  intro w r hr
  obtain ⟨b, rfl⟩ := weight (A := A) U hr.le
  exact ⟨b, h.calibrated.ribbon w b hr,
    scalary_iso ((X.ship.sweet w).scalary .direct b hr _) (DG.DMap.hMk _).symm⟩

end Auric.Inertial
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve
