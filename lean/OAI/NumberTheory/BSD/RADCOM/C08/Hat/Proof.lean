module
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.HatTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.StableTask
public import OAI.NumberTheory.BSD.RADCOM.ST.Services
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
public import OAI.NumberTheory.BSD.RADCOM.C07.PrSlot.Task
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.Task
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Theory
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.SectionTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.PhaseTask
public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorTask
import OAI.NumberTheory.BSD.RADCOM.C08.Hat.Cross
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Stable
import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Slice
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Action
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Generic

/-!
# Degree identity on stable cuts. End of hat proof

The degree bound on endpoint steps is now applied to the strands
of a stable, tight cut. We meet or join the kernel endpoints with
this cut. For moments we need control of step rates. We first
record why one can restrict to frequency-cutoff subboxes: when the kernel
intersection doesn't change over an interval, the rate difference
is preserved. This also handles intervals in a diamond relation.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Arr OAI.NumberTheory.HeckeWeil.AR

/-- Diamond witness: advancing from a to b is accomplished by
adjoining c; kernel intersects c inside a. -/
theorem diamond_bound {W : Coh} [W.Here] {X Y : W.C.Radial} {P : Set Nat.Primes}
    {B : Box} (x : X.IsFlow P) (y : Y.FlowsIn P B)
    {f} (r : X.IsHom Y f)
    {a b c : ℝ → W.G.Cut} (sa : X.Stable P a) (sc : X.Stable P c)
    (join : b = a ⊔ c)
    (ker : ∀ w, c w ⊓ (W.η.arr (f w)).ker ≤ a w) (u) :
    X.rate b - X.rate a ≤ B.nuHi * (len (b u) - len (a u)) := by
  have si := x.stable_inf sa sc
  have i := (y.rate_interval (r.stable_map x y.toIsFlow si)
    (r.stable_map x y.toIsFlow sc) (fun w => map_mono _ inf_le_right) u).2
  have loi := r.rate_balance x y.toIsFlow si y.stable_bot
  have loc := r.rate_balance x y.toIsFlow sc y.stable_bot
  have eq w : a w ⊓ c w ⊓ (W.η.arr (f w)).ker = c w ⊓ (W.η.arr (f w)).ker :=
    (inf_assoc ..).trans (inf_of_le_right (ker w))
  simp only [bot_sup_eq, comap_bot, eq] at loi loc
  have l := (sc.reg u).le
  have l' := (si.reg u).le
  rwₒ [len_map, len_map, gap_eq, gap_eq, eq] at i
  rw [show b = fun w => a w ⊔ c w from join]
  linear_combination i + loc - loi + x.rate_inf_add_sup sa sc -
    B.nuHi * len_val (a u) (c u)

end OAI.NumberTheory.BSD.RADCOM.Renew

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF.HatBase
open Sheet Arr OAI.NumberTheory.HeckeWeil.AR Coh Renew Filter Topology

set_option linter.unusedSectionVars false

variable [EvalTheory] [ST.UpgradeService]
  [KernelTheory] [PrSlotTheory] [InputThm] [C08.CoreTheory] [C08.SectionTheory]
  [C08.PhasePriceTheory] [C08.SectionDiagTheory] [TensorPressureTheory]
  {W : Coh} [W.Here] [W.Scaled] [W.TorComplete]
  {S : GoodSet} {G : QGroup}
  {R : Rotation (W.evalBase S) G} [R.rotor.Law] [R.rotor.HasTapes]
  {F : PhaseRF W S G} (h : F.HatBase R) {B : Box} {L M : Profile G}
  {A : W.C.Ob} {X : W.G.Cut} (c : R.rotor.action.Code A X)

local notation "T" => track F B.profile
local notation "J" => F.fam.slot B
local notation "K" => F.slotKer B

include h

/-- Thin steps fit below a frequency cutoff. -/
theorem cutoff {ε : ℝ} (e : 0 < ε) :
    ∃ δ > 0, ∀ {L M z}, (T).Step L M z δ →
      ∃ D : Box, D ≤ B ∧ D.nuHi ≤ z.R + ε ∧ M ≤ L ⊔ D.profile := by
  obtain ⟨d,dpos,a⟩ := Metric.uniformContinuousOn_iff.mp
    ((T).top.isCompact_closure_support.uniformContinuousOn_of_continuous
      Z.continuous_R.continuousOn) ε e
  refine ⟨d/2,half_pos dpos,?_⟩
  intro L M z t
  have pos : 0 < z.R + ε := add_pos z.R_pos e
  have lo : B.lo < Real.log (z.R + ε) := by
    rw [← Real.exp_lt_exp, Real.exp_log pos]
    exact (B.nuLo_lt_R (B.support_profile_subset t.pt)).trans (lt_add_of_pos_right _ e)
  let I : Band := ⟨B.lo,min B.hi (Real.log (z.R + ε)), lt_min B.lo_lt_hi lo,
    (sub_le_sub_right (min_le_left ..) _).trans B.small⟩
  let D := B.withBand I
  refine ⟨D, ⟨⟨le_rfl,min_le_left ..⟩,le_rfl⟩,
    (Real.exp_le_exp.mpr (min_le_right ..)).trans (Real.exp_log pos).le, ?_⟩
  intro x
  rcases le_or_gt (M x) (L x) with l|l
  · exact le_max_of_le_left l
  have mx := (T).top.mem_support.mpr (((L.nonneg x).trans_lt l).trans_le (t.hi.le x))
  have hi := a x (subset_closure mx) z (subset_closure t.pt)
    ((t.thin.dist_le (by rw [Profile.sub_apply_of_le t.le]; exact sub_pos.mpr l)).trans_lt
      (half_lt_self dpos))
  have xlt : x.t < Real.log (z.R + ε) := by
    rw [Real.dist_eq] at hi
    rw [← Real.exp_lt_exp, Real.exp_log pos, add_comm]
    exact sub_lt_iff_lt_add.mp (abs_lt.mp hi).2
  have s := B.support_profile_subset mx
  have q : x ∈ I.strip := ⟨s.1,lt_min s.2 xlt⟩
  exact le_max_of_le_right ((t.hi.le x).trans ((B.profile_le x).trans (D.profile_of_mem q).ge))

local notation "U" w:max => F.boxHat R B w A X
local notation "Y" => R.rotor.action.tr A X
local notation "ν" => W.deg A X
local notation "GJ" w:max => W.η.ob (F.fam.S B w)
local notation "GA" => W.η.ob A

include c

theorem strand_moment (u) (a : Profile G → ℝ → W.G.Cut)
    (s : Strand T (GJ u) GA (U u) (fun L => a L u) (len X) Y)
    (sta : ∀ {L}, (T).Node L → (J).Stable S (a L))
    (proj : ∀ {L M}, (T).Span L M →
      ∃ b, (J).Stable S b ∧ a L = a M ⊔ b ∧
        (∀ w, b w ≤ K w L) ∧ (∀ w, b w ⊓ K w M ≤ a M w)) :
    Moment T (fun L => a L u) (fun z => z.R * ν) (fun L => ν * (J).rate (a L)) := by
  intro ε he
  have nn : 0 ≤ -ν := neg_nonneg.mpr (c.neutral.le c.reg)
  let d := ε / (-ν + 1)
  have dp : 0 < d := by unfold d; positivity
  obtain ⟨δ,pos,l⟩ := h.cutoff (B := B) dp
  refine ⟨δ,pos,?_⟩
  intro L M z t
  obtain ⟨D,g,hi,incl⟩ := l t
  obtain ⟨b,st,join,bl,bm⟩ := proj t.toSpan
  have bound := diamond_bound (h.rf.flow B) (h.rf.flowsIn D) (h.rf.res_hom B D)
    (sta t.hi) st join (fun w => by
      refine le_trans (le_inf inf_le_left ?_) (bm w)
      rw [← h.k.slotKer_subbox g]
      apply le_trans _ (h.k.slotKer_anti _ _ incl)
      rw [h.k.slotKer_sup]
      exact inf_le_inf (bl w) le_rfl) u
  have gap := s.gap_le t.toSpan
  rw [gap_of_ge (s.anti t.toSpan)] at gap
  have l0 := sub_nonneg.mpr (len_mono (s.anti t.toSpan))
  have eq : d * (-ν + 1) = ε := div_mul_cancel₀ _ (by positivity)
  have dl : d * -ν ≤ ε := by linear_combination eq + dp.le
  linear_combination mul_le_mul_of_nonneg_left
    (bound.trans (mul_le_mul_of_nonneg_right hi l0)) nn +
    mul_le_mul_of_nonneg_right dl l0 + ε * gap

theorem web_box (u) : Web T (GJ u) GA (U u) (K u) (len X) Y := by
  have s := h.web (h.mark_box B) c u
  rwa [h.ps.PS_box, h.endpoint_box] at s

local notation "isTight" u:max x:max => Renew.Tight (GJ u) GA (len X) (U u) x

theorem tight_slotKer (u) (l : (T).Node L) : isTight u (K u L) :=
  (h.web_box c u).tight ((h.induces_box B u).length c) l

omit c in
theorem stable_slotKer (l : (T).Node L) :
    (J).Stable S (fun w => K w L) where
  reg w := (show F.Test L from l.test).regular.reg B w
  map_eq hp _ _ e := h.k.map_slotKer_rad B hp e L

omit c in
theorem speed_box (B) :
    (F.fam.slot B).speed = F.fam.ρ * (B.profile (G := G)).comass := by
  have d := h.d_PS (h.mark_box B) 0 1
  rw [zero_add, one_mul, h.ps.PS_box, h.ps.PS_box] at d
  exact sub_eq_of_eq_add' d

/-- Meet and join give opposite inequalities on the score. -/
theorem tight_degree {x : ℝ → W.G.Cut} (sx : (J).Stable S x)
    (u) (tx : isTight u (x u)) :
    W.deg (F.fam.S B u * A) (atCut GA (U u) (x u)) =
      len X * W.deg (F.fam.S B u) (x u) + ν * (J).rate x := by
  have flow := h.rf.flow B
  have s := h.web_box (B := B) c u
  have p := s.balanced
  have d := h.induces_box B u
  let score (y : ℝ → W.G.Cut) :=
    W.deg (F.fam.S B u * A) (atCut GA (U u) (y u)) -
      len X * W.deg (F.fam.S B u) (y u) - ν * (J).rate y
  suffices score x = 0 by exact sub_eq_zero.mp (by rwa [← sub_sub])
  have chain (a : Profile G → ℝ → W.G.Cut)
      (t : Strand T (GJ u) GA (U u) (fun L => a L u) (len X) Y)
      (ta : ∀ {L}, (T).Node L → isTight u (a L u))
      (sta : ∀ {L}, (T).Node L → (J).Stable S (a L))
      (proj : ∀ {L M}, (T).Span L M →
        ∃ b, (J).Stable S b ∧ a L = a M ⊔ b ∧
          (∀ w, b w ≤ K w L) ∧ (∀ w, b w ⊓ K w M ≤ a M w)) :
      score (a 0) ≤ score (a B.profile) := by
    exact (t.degree p c.bundle (d.reg c) (fun l => (sta l).reg u) ta
      (bounds_nat c T) (h.strand_moment c u a t sta proj) : _)
  have le w : x w ≤ (GJ w).full := (sx.reg w).le
  apply le_antisymm
  · have bot : score (fun _ => ⊥) = 0 := by
      unfold score
      rw [flow.rate_bot, at_bot, d.bundle.deg_bot, (d.bundle.mul c.bundle).deg_bot]
      ring
    have k := chain (fun L w => K w L ⊓ x w) (s.meet tx.le)
      (fun l => (p.square (h.tight_slotKer c u l) tx).1)
      (fun l => flow.stable_inf (h.stable_slotKer l) sx)
      (fun sp => ⟨_,flow.stable_inf (h.stable_slotKer sp.lo) sx,
        (sup_of_le_right (fun w => inf_le_inf (h.k.slotKer_anti B w sp.le) le_rfl)).symm,
        fun _ => inf_le_left, fun _ => le_inf inf_le_right (inf_le_of_left_le inf_le_right)⟩)
    simpa only [h.k.slotKer_zero, inf_of_le_right (le _), h.k.slotKer_box, bot_inf_eq, bot] using k
  · have top : score (fun w => (GJ w).full) = 0 := by
      unfold score
      rw [at_full s.le, W.deg_full, Table.rate_full, d.deg c, h.speed_box]
      ring
    have k := chain (fun L w => K w L ⊔ x w) (s.join p tx (h.tight_slotKer c u))
      (fun l => (p.square (h.tight_slotKer c u l) tx).2.1)
      (fun l => flow.stable_sup (h.stable_slotKer l) sx)
      (fun sp => ⟨_,h.stable_slotKer sp.lo, ?_, fun _ => le_rfl,
        fun _ => le_sup_of_le_left inf_le_right⟩)
    · simpa only [h.k.slotKer_zero, sup_of_le_left (le _), h.k.slotKer_box, bot_sup_eq, top] using k
    · funext w
      rw [Pi.sup_apply, sup_right_comm _ (x w) _, sup_of_le_right (h.k.slotKer_anti _ _ sp.le)]

theorem exit_loss (m : F.Mark B L) (u) :
    W.cutLoss (F.prExit B L u * A.id) (U u) ⊥ = 0 := by
  have d v : W.d (F.PS B L v) = W.d (F.fam.S B v) - W.deg (F.fam.S B v) (K v L) :=
    (m.regular.reg B v).d_post
  have rate : (J).rate (fun v => K v L) =
      F.fam.ρ * (B.profile (G := G)).comass - F.fam.ρ * L.comass := by
    have speed := h.d_PS m 0 1
    rw [zero_add, d, d] at speed
    rw [Table.rate, ← h.speed_box, Table.speed]
    linear_combination -speed
  have n : (T).Node L := ⟨m.toTest,m.le⟩
  have td := h.tight_degree c (h.stable_slotKer n) u (h.tight_slotKer c u n)
  have i := h.induces m u
  have o := F.prExit_on B L u
  rwₒ [W.cutLoss_eq (o.mul (show A.id :ₒ A ⟶ A by wt)), sup_bot_eq,
    (i.bundle.mul c.bundle).deg_bot, h.exit_hat m c, i.deg c, d,
    (h.induces_box B u).deg c, ← Arr.ker, W.η.arr_mul, W.η.arr_id,
    ker_mul_id, h.ps.eta_exit_ker m.regular, ← Renew.atCut, td, rate]
  ring

theorem exit (m : F.Mark B L) (u) :
    (F.prExit B L u * A.id).map (W.sat (F.fam.S B u * A) (U u)) =
      W.sat (F.PS B L u * A) (F.hat R B L u A X) := by
  have o := (F.prExit_on B L u).mul (show A.id :ₒ A ⟶ A by wt)
  have b := (h.induces m u).bundle.mul c.bundle
  have a := (h.induces_box B u).reg c
  have s := (W.cutLoss_eq_zero o a b.reg_bot).mp (h.exit_loss c m u)
  rw [b.sat_bot, sup_bot_eq] at s
  exact (s.sat_eq ((a.eta_map_sat o.src).trans (h.exit_hat m c u))).symm

theorem system : CutSystem F A (len X) Y (fun D w => F.boxHat R D w A X) where
  coeff := c.neutral
  reg z := (c.tr z).reg
  len_Y := c.core.len_tr
  stable := h.stable_box c
  len_U D w := (h.induces_box D w).length c
  res l w := h.res_hat c l w
  cross hp _ hd _ _ b w := h.cross c hp hd b w
  leak := h.leak_box c

variable [StableRankTheory]

theorem stable_tight {x} (s : F.Stable B x) (u) : isTight u (x u) := by
  have l := (s.reg u).le
  refine ⟨l, ((h.web_box c u).balanced.len_le l).antisymm ?_⟩
  rw [mul_comm]
  exact StableRankTheory.le h (h.system c) s u

omit c in
theorem law : F.HatLaw R where
  indu m w := h.induces m w
  eval m w _ _ a := (h.gather m a).approx w
  len_evaluated m w _ _ a := h.len_evaluated m a w
  stable m _ _ a := h.stable m a
  exit m w _ _ a := h.exit a m w
  res l w _ _ a := h.res_hat a l w
  cross hp _ hd _ _ b w _ _ a := h.cross a hp hd b w
  hom h' _ f D w _ _ a := h.hom_hat a h' f D w
  tight s w _ _ a := by
    rw [inf_comm]
    exact h.tight_degree a s.toStable w (h.stable_tight a s w)

end OAI.NumberTheory.BSD.RADCOM.PhaseRF.HatBase

namespace OAI.NumberTheory.BSD.RADCOM.Renew
open PhaseRF Coh

public theorem hatTheory [EvalTheory] [ST.UpgradeService]
    [KernelTheory] [PrSlotTheory] [InputThm] [C08.CoreTheory] [C08.SectionTheory]
    [C08.PhasePriceTheory] [C08.SectionDiagTheory] [TensorPressureTheory]
    [StableRankTheory] :
    HatTheory where
  law h := by
    let := Rotation.rotor_law h.rotation_haar
    let := h.hasTapes
    exact HatBase.law h

end OAI.NumberTheory.BSD.RADCOM.Renew
