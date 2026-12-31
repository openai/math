module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Mixed.Bill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Zone.Paired
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge

/-!
# Mixed-row assembly

ADS hcell. The remaining exact slot formulas for the bill follow
from the single-site grid formulas (through the short grid `readZ`).
Then assemble the mixed-row theory `IrregularTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Mixed

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section

open ZoomCalc Pack Hunt
open scoped Matrix ComplexConjugate

variable [Request] [Design] [Block] [Loom] [Through]

open Stitch

omit [Request] [Design] [Block] [Loom] [Through] in
theorem mill [a : Rack] [b : CLogTheory] [c : RibbonTheory] : Mill := ⟨a,b,c⟩

omit [Through] in
private theorem read_grid [Mill] {f : Word × Word → KC}
    (h : LiftsOn f (Zone.mesh ×ˢ Zone.mesh))
    (s : ∀ u v, f (u,v) ≠ 0 → Short u ∧ Short v) :
    (∫ᶻ u, (∫ᶻ v, f (u,v) ∂gridZ) ∂gridZ) = readBoth f := by
  trans (∫ᶻ u, (∫ᶻ v, f (u,v) ∂readZ) ∂gridZ)
  · refine integralZ_congr' (fun u hu => gridZ_eq_readZ ?_ (fun v _ g => (s u v g).2))
    exact h.comp ((LiftsOn.const u).pair .id) (fun _ hv => ⟨gridZ_word.mp hu,hv⟩)
  · refine gridZ_eq_readZ (.integralZ_finite (h.mono (fun _ a => ⟨a.1,int_readZ a.2⟩))) ?_
    intro u _ hu
    by_contra hn
    have e (v) : f (u,v) = 0 := by_contra fun g => hn (s u v g).1
    exact hu (by simp only [e,integralZ_zero])

variable [Mill] [FitTheory] [MomentTheory] [CellarTheory]
variable [ThroughTheory] [SingleTheory] [KBridgeTheory]

theorem Desk.account (D : Desk) : D.Account where
  flat {z w X} hz hw hx := by
    obtain ⟨e,l⟩ := Zone.flat_grid 0 hx hw.int hz
    change LiftsOn (flats z w X) (Zone.mesh ×ˢ Zone.mesh) at l
    change kip2 z (afG 0 X w) =
        (∫ᶻ u, (∫ᶻ v, flats z w X (u,v) ∂gridZ) ∂gridZ) at e
    refine ⟨l.mono (fun _ a => ⟨int_readZ a.1,int_readZ a.2⟩), e.trans (read_grid l ?_)⟩
    intro u v hn
    change (0 : K)^afGap w u v • Fabric.flat.box (X u) (X v) _ _ ≠ 0 at hn
    have n q := (hx.band q).nice
    have b := fabric_core .flat
    constructor
    · apply hx.short; intro g; exact hn (by rw [g,(b.fst (n _) hz (n _)).zero,smul_zero])
    · apply hx.short; intro g; exact hn (by rw [g,(b.snd (n _) hz (n _)).zero,smul_zero])
  tide {z x} hz hx := by
    have smooth : RegularZ D.r D.lampPot Set.univ :=
      have h := ((CellarTheory.sky D.ready.deck bot_le).pot D.ready.fits).reg
      ⟨h.lifts.ofK, fun y hy _ a b => (h.hol y hy a b).ofK⟩
    have diff : D.driftPot - D.lampPot =
        fun n => (Through.val 0 (budρ 0 D.lamp.X) n : KC) := by
      funext n
      rw [Pi.sub_apply,Desk.driftPot,Desk.lampPot,Bud.pot,Bud.ρ,D.ready.lam,← KC.ofK_sub,
        sub_sub_sub_cancel_right,sub_sub_cancel]
    have h := D.lamp_plain
    have r : EvenZ D.r (budρ 0 D.lamp.X) :=
      (SingleTheory.moments.fits (D.ready.deck.housed bot_le) (lam := 0)
        (fun hn => False.elim (hn rfl)) D.ready.fits.X).first
    obtain ⟨e,l⟩ := Zone.through_grid 0 h r hx hz
    refine ⟨l.mono (fun _ => int_readZ), ?_⟩
    rw [← kip2_sub_right, ← (dens_laws.weight_lin hx).sub D.pot_reg.smoothZ smooth.smoothZ,diff,e]
    refine gridZ_eq_readZ l (fun v _ hn => h.short (fun g => hn ?_))
    change (0 : K)^satDeg v • Fabric.through.box x (D.lamp.X v) z (D.lamp.X v) = 0
    rw [g,((fabric_core .through).snd hx hz RadNice.locus.zero).zero,smul_zero]

/-- Mixed sector of KT inversion. -/
theorem theory [CoverTheory] [ReleaseTheory] [HighCellarTheory] [TubeTheory]
    [QuadTheory] [Echo.Rays.RowSeparation] [OfficeTheory] :
    IrregularTheory :=
  irregular (fun D => Desk.rebate D.account)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Mixed.mill
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Mixed.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Mixed
