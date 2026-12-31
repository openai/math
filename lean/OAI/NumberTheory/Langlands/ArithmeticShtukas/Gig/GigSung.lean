module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Soundcheck.Stems.Sung
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Rotates
import OAI.NumberTheory.Langlands.Donor.CycloArtin
import OAI.NumberTheory.Langlands.WireSys.FlagLift

/-!
# Singing at the gig

The sample of a rotating wave in the arithmetic determines a flag
at the joined level.
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open CategoryTheory.Langlands

open EN ArithmeticIntersections Arith FundamentalCurve

variable {B : Base} [HaveSun] [B.R.Full] {T : Tower B} [Evaluators T.K]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]

variable {d : Donor T.K} {F : TFun B.R.N (FB C)} (w : Gig d F)

@[expose] def stems : w.check.Stems where
  lag i := i.1
  amp i := d.chi i.2
  z_eq _ := rfl
  rung := rung d

variable [VelocityKit.{0}] [T.D.sub.sys.Complete]
  {K : LabelKit} {N₀ : Sky K B.R}
  (G : GLift N₀) (t : PosReal)
  (e : (B.prime d.p).Eval)
  (draw : ∀ {A}, State (N₀.fiber e) A → (LForm.base (F ((G.regs t).onNeutral A))).Cell)

/-- Sample hears the printed generic flag. -/
@[expose] def Hears : Prop :=
  ∀ {A} (x : State N₀.gen A)
    (f : T.D.sub.sys.Flag ((G.regs t).onNeutral A)),
    T.D.sub.incl.flag f = G.flag t x →
      ∀ r : ℝ, 0 ≤ r →
        ((LForm.base _).velocity (w.still.flag f)).ray 0 r =
        draw (N₀.fiberSun e (dilate r x))

variable [(T.atLevel d.joined).sys.Complete]

theorem sung (hr : Rotates T G) (hh : w.Hears G t e draw) :
    w.stems.Sung B N₀ e ((G.regs t).onNeutral ·) draw := by
  intro E n ζ hζ A x hx hfix
  obtain ⟨f,hf⟩ := hr t E x hx
  let a := GalCompact.artin T.K E
  let i := (T.atLevel d.joined).incl
  have mem (r : ℝ) : (T.atLevel (d.rung n)).mem (f.ge r) := by
    intro g hg
    change ((T.D.action.act (1,g)).flag f).ge r = f.ge r
    have hz : T.D.sub.incl.flag ((T.D.action.act (1,g)).flag f) =
        T.D.sub.incl.flag ((T.D.action.act 1).flag f) := by
      rw [hf, hf, map_one, show TimeGroup.map a (1,g) = 1 * (1,a g) from (one_mul _).symm,
        hfix 1 (a g) (d.artin_root_fixed g E hζ.pow_eq_one hg)]
    apply T.D.sub.incl.injective
    have h := congrArg (fun F => F.ge r) hz
    rw [WireSys.Emb.ge_flag, WireSys.Emb.ge_flag, T.D.action.act_one] at h
    exact h
  obtain ⟨f',he⟩ := i.exists_flag_eq f (fun r _ =>
    ⟨⟨_, T.atLevel_anti (d.joined_rung n) (mem r)⟩, rfl⟩)
  refine ⟨f', fun r => ?_, ?_⟩
  · change (T.atLevel (d.rung n)).mem ((i.flag f').ge r)
    rw [he]
    exact mem r
  intro j
  refine ⟨GalCompact.artin T.K E (move j).2, ?_, fun r hr => ?_⟩
  · rw [← map_inv, d.artin_root _ E hζ.pow_eq_one]
    have heq : d.chi (move j).2⁻¹ = w.stems.amp j := by
      change d.chi (((j.2 : T.K)⁻¹) * d.F.2 ^ j.1)⁻¹ = d.chi (j.2 : T.K)
      rw [map_inv, map_mul, map_inv, map_zpow, d.chi_F, one_zpow, mul_one, inv_inv]
    rw [← heq]
    rfl
  · have hm : (move j).1 = Multiplicative.ofAdd (w.stems.lag j * logPrime d.p) := by
      apply Multiplicative.toAdd.injective
      change (1 * d.F.1 ^ j.1).toAdd = j.1 * Real.log _
      simp [d.time]
    rw [← hm]
    have hmove := hf (move j)
    rw [← he] at hmove
    exact hh _ _ hmove _ hr

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
