module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Stripe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ScoutHeader
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ScoutTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarRelay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Readout

Instantiation of the collar accuracy theorem, in the gauge of a
desk (`Shuttle`) with no closure offset and large rim.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal sequence of lemmas sharing theory assumptions.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
section
open ZoomCalc AxK Ext Wave Wave.Lab Echo
open scoped Matrix
open Cal KCanvas Ext.EE.Spot Filter
open Kiosk Scroll

variable [Request] [Design] [Block] [Loom] [Tidy]
variable [ArcTheory] [ElemTheory] [AxK.Theory] [AFTheory]
variable [BellTheory] [TidyTheory] [Tip.TiltTheory]
variable [GenericTheory] [Cal.ZoomTheory]
variable [TransferTheory] [FilterTheory]
variable [SS.ToolsTheory]
variable [Kin.BridgeTheory]
variable [KmanTheory] [PaletteTheory] [Transit]
variable [SecNorm] [SolverOps] [SolverTheory]
variable [WAction.Theory] [Collar.Theory] [EE.Theory]
variable [PictureTheory] [Kin.CovTheory]
variable [Hyp.API] [Hyp.ZoomAPI] [Collar.ShiftAPI]
variable [Neck.ExpansionTheory] [Neck.NeckTheory] [Neck.FamilyTheory]
variable [SS.EarOpsTheory]
variable [GaussTheory]
variable [Feedback] [RelayTheory]

namespace Shuttle

structure Seeking (R : Shuttle) : Prop where
  zero : R.offset = 0
  thick : R.rim = leaf

def sample (R : Shuttle) (i : Mark) : Scroll where
  g := R.reading i
  a := R.bezel i
  sheet := squash ftn (R.refPane i)

variable {R : Shuttle} {x : KV 4}

lemma book_high (hx : x ∈ book) : High leaf (ftn • x) := by
  have h : High (leaf-life) x := hx
  zprice [h]

namespace Seeking
open scoped RealArith
variable (b : R.Seeking)
include b

lemma squash_disc (hx : x ∈ book) : ftn • x ∈ disc (2*R.k) 0 := by
  rw [mem_disc,sub_zero]
  exact (book_high hx).mono (by rw [← b.thick]; fare)

lemma step_eq : R.step = mon (-Scroll.wide) := by
  rw [step,b.thick,Scroll.wide,neg_sub,mon_sub]

lemma circuit_disc : circuit ⊆ disc (2*R.k-life) 0 := by
  intro t h
  have k : High (leaf-life) t := h
  rw [mem_disc,sub_zero]
  exact k.mono (by rw [← b.thick]; fare)

lemma yard (hx : x ∈ path R.q) : x ∈ R.yard :=
  ⟨hx.1, by rw [←squish_rad,b.thick]; exact high_rad.mpr (book_high hx.2).ksp⟩

lemma time (i) (hx : x ∈ path R.q) :
    Hol (fun T => R.reading i (ktx T (ksp x))) circuit := by
  obtain ⟨d,H⟩ := hoop (b.yard hx)
  refine (H.reading_hol hx.1 i).comp (fun _ a _ => a.ktx (.const _)) (fun T h => ⟨?_,?_⟩)
  · have k := b.circuit_disc h
    have m := b.circuit_disc (show x 0 ∈ circuit from High.apply hx.2 0)
    exact (mem_disc.mp k).sub_trans ((mem_disc.mp m).sub_symm)
  · rw [ksp_ktx,sub_self]; exact .zero

lemma thick_rad (hx : x ∈ book) : High R.rim (srad (ftn • x)) := by
  rw [b.thick]; exact high_rad.mpr (book_high hx).ksp

lemma book_glow (hx : x ∈ book) : ftn • x ∈ glow :=
  (b.thick_rad hx).mono R.rpos.le

lemma sheet_close (hx : x ∈ book) (i) :
    High 0 (R.refPane i (ftn • x) - keta 4) :=
  (ref_eta (by fare) (b.thick_rad hx).price i).high (by fare)

lemma inner (hx : x ∈ path R.q) (h : Price (-leaf) (srad x)) (i) :
    Price Scroll.small (R.reading i x - R.q.g x) := by
  obtain ⟨_,H⟩ := hoop (b.yard hx)
  exact (H.gap (by rarith [H.rad.price_iff.mp h,b.thick,R.rpos]) hx.1 i).mono
    (by unfold Scroll.small; fare)

lemma outer (hx : x ∈ path R.q) (h : Price (life - 2*leaf) (srad x)⁻¹) (i) :
    Price (life - 10*lumen) (R.reading i x - R.refPane i (ftn • x)) := by
  obtain ⟨_,H⟩ := hoop (b.yard hx)
  have e := H.exterior (by rarith [H.rad.inv.price_iff.mp h,b.thick,R.rpos]) i
  exact (e.mono (by fare)).sub_trans ((R.frame_gap H.squish
    (((book_high hx.2).price.mono (show 0 ≤ leaf by price [])).apply 0) i).mono (by fare))

lemma valid (i) : (R.sample i).Valid R.q where
  lifts := (R.reading_lifts i).mono (fun _ => b.yard)
  hol _ h := reading_analytic (b.yard h) i
  time _ := b.time i
  symm _ h := (hoop (b.yard h)).choose_spec.symmetric h.1 i
  even x h := by
    change EvenAt (R.reading i) x
    rw [EvenAt,reading_mirror (b.yard h),dye_parity,mir]
  vacuum _ h := (reading_air (b.yard h) i).ricci
  neck T _ n := by rw [← b.step_eq]; exact R.reading_both i T n
  close _ h := (close (b.yard h) i).high R.kpos
  inner _ h g := b.inner h g i
  outer _ h g := b.outer h g i
  adjustment T _ := R.shape_reg (slid i T)
  cost T _ n := (R.shape_price (slid i T) n).mono (by unfold Scroll.small; fare)
  parity T _ n := R.shape_neg (slid i T) n
  wide_a n := (R.shape_hol _ n).comp (slid_hol i) ((R.slid_wide i 0).mono_left b.circuit_disc)
  rates T _ := by
    change (R.bezel i T).2 = _
    rw [bezel_rates,b.zero,neg_zero,zero_mul,zero_div]
  gap T _ := (R.screen_laws i T).1
  msg T _ := (R.screen_laws i T).2
  sheet_symm _ h := (R.good_spring i).air (glow_lt (b.book_glow h)) |>.metric.isSymm
  sheet_lifts := (R.good_spring i).raw_regular.lifts.comp
    ((LiftsOn.const ftn).smul .id) (fun _ h => subset_kThick (b.book_glow h))
  sheet_hol := ((R.good_spring i).raw_regular.hol 0 (axis_zero ▸ axis_glow 0)).comp
    ((Hol.const ftn).smul .id) (fun _ => b.squash_disc)
  sheet_close _ h := b.sheet_close h i

end Seeking

variable (R)

lemma print (i) :
    (R.sample i).printInk =
      Spectrum.observe (R.rose i) (lamp R.g₀ (R.hand i)) := by
  have z : ftn • (0 : KV 4) ∈ glow := by rw [smul_zero, ← axis_zero]; exact axis_glow _
  have h : IsMetricAt (R.refPane i) (ftn • (0 : KV 4)) :=
    ((R.good_spring i).air (glow_lt z)).metric
  rw [← R.ref_flash,printInk,show (R.sample i).sheet = squash ftn (R.refPane i) from rfl,
    squash_curv h.nice,squash_hess h,smul_zero,flash]
  congr 1
  refine Prod.ext ?_ ?_
  · ext
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 (mon_pos _).ne')
  · funext _ _
    ext
    exact mul_div_cancel_left₀ _ (pow_ne_zero 4 (mon_pos _).ne')

def find (T φ : K) : Mark :=
  (R.clock 1 (ftn*T), φ + R.angle 1 (ftn*T))

lemma find_hand (T φ) : R.hand (R.find T φ) = ftn*T :=
  R.lab_clock .one _

lemma find_bearing (T φ) : R.bearing (R.find T φ) = φ := by
  rw [bearing,find_hand,find]
  exact add_sub_cancel_right _ _

lemma find_rose (T φ) : R.rose (R.find T φ) = R.Q * turntable φ := by
  rw [rose,find_bearing]

lemma slid_zero (i : Mark) : slid i 0 = i := by rw [slid,mul_zero,add_zero]

lemma find_trace (b : R.Seeking) (ok : R.reader.Ok) (T φ) :
    traceJets R.w R.reader (R.sample (R.find T φ)).g 0 =
      rawJets R.w R.reader R.pair T φ := by
  dsimp only [sample]
  rw [R.trace_reading b.zero ok.test, stampT, phaseT, slid_zero,find_hand,find_bearing,
    mul_div_cancel_left₀ _ (mon_pos _).ne']

def scan (T φ) := Spectrum.observe (turntable (-φ))
  (R.reader.decode (rawJets R.w R.reader R.pair T φ))

def target (T) := Spectrum.observe R.Q (lamp R.g₀ (ftn*T))

def allowance := life - (10:ℝ)^40 * lumen

def Certified (R : Shuttle) : Prop :=
  ∀ s : Scroll, s.Valid R.q →
    Price allowance (R.reader.decode (traceJets R.w R.reader s.g 0) - s.printInk)

lemma scan_close (b : R.Seeking) (ok : R.reader.Ok) (h : R.Certified) (T φ) :
    Price allowance (R.scan T φ - R.target T) := by
  have a := observe_price (turn_price (-φ)) (h _ (b.valid (R.find T φ)))
  rw [R.find_trace b ok,R.print,find_rose,find_hand,observe_sub,observe_mul,mul_assoc,
    ← turn_add,add_neg_cancel,turn_zero,mul_one] at a
  exact a

lemma scan_lifts (ok : R.reader.Ok) (T) : Lifts (R.scan T) := by
  have j := turn_lifts.comp (LiftsOn.id.neg (U := Set.univ)) (fun _ _ => Set.mem_univ _)
  have t : Lifts (fun φ => (turntable (-φ))ᵀ) := .matrix fun _ _ => j.entry _ _
  have h : Lifts (fun φ => R.reader.decode (rawJets R.w R.reader R.pair T φ)) :=
    RelayTheory.frame_lifts R.worthy ok R.inside.wide R.nearPilot
  exact ((t.mul h.fst).mul j).pair (.pi fun i => .pi fun l => .sum fun k _ => .sum fun u _ =>
    ((j.entry k i).mul (j.entry u l)).smul ((t.mul ((h.snd.apply k).apply u)).mul j))

lemma post [IntegrationTheory] (b : R.Seeking) (ok : R.reader.Ok)
    (h : R.Certified) (T) :
    Price (life - 10^100*lumen) (auspice R.w R.reader R.pair T - R.target T) := by
  have p : ExactPrice 0 (2 * K.pi) := by zprice []
  have a : Price 0 (boxZ 0 (2*K.pi)).mass := by
    rw [boxZ_mass_k,sub_zero]; exact p.price
  have l := (R.scan_lifts ok T).sub (LiftsOn.const (R.target T))
  have e := psmulr (show Price 0 (2*K.pi)⁻¹ by zprice [])
    (price_integralZ_finite a (l.mono (Set.subset_univ _))
      (fun φ _ => R.scan_close b ok h T φ))
  rw [integralZ_sub,integralZ_const,boxZ_mass_k,sub_zero,smul_sub,smul_smul,
    inv_mul_cancel₀ p.ne_zero,one_smul] at e
  exact e.mono (by unfold allowance; fare)

end Shuttle

theorem mkScoutTheory [IntegrationTheory] [AccuracyTheory] : ScoutTheory where
  scout q worthy := by
    obtain ⟨r,ok,h⟩ := AccuracyTheory.accurate q worthy
    refine ⟨r,ok,?_⟩
    intro k P σ p b a base run inside clean T
    let R : Shuttle :=
      ⟨k,P,σ,p,q,b,a,r,0,.zero,leaf,by price [base.ceiling],le_rfl,base,run,inside,clean⟩
    exact R.post ⟨rfl,rfl⟩ ok h T

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Bridge.mkScoutTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge
