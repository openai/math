module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Work

/-!
# Patch budget

In direction i, if the step is away from the opposite slot (!i,p),
the rate integrated over that slot's patch is bounded by patch mass
times charge change. We compute in the corner, where patches are
available. Indeed, we can reduce after pushing because rates are
insensitive to finite-gap changes.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Section Fam Model _root_.MeasureTheory _root_.Filter
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

variable {p : Nat.Primes} {M N : F.Model} {i : Bool} {d : B.D}

local notation "ν" => legMeasure G p
local notation "μ" => phaseMeasure G p

namespace Scan
variable [F.Sound] [AxisAPI] [RRAPI]
variable {j : PhasePair G p → Gap F} {J : Gap F}

/-- Budget in a full-phase workspace. -/
lemma budget (s : Scan J j) (full : B.m p = (inferInstance : MeasurableSpace (Phase G p)))
    (h : Step d M N) (hm : M.FiniteChi) (hn : N.FiniteChi)
    (off : B.strip (!i) p d = 0) {Q} (hq : MeasurableSet Q) :
    (∫⁻ z in (eye (!i)) ⁻¹' Q, toll j i M N z ∂ν)
      ≤ e+ (N.charges i - M.charges i) * μ Q := by
  have hq' : MeasurableSet[B.m p] Q := by rwa [full]
  let t := Mask.patch hq' 1
  have ht : 0 ≤ t := (Mask.patch hq').nonneg zero_le_one
  let q := B.ax (!i) (B.prime p t)
  have qval : (q : B.D) = B.lane (!i) p t := rfl
  have disj : d ⊓ (q : B.D) = 0 := by
    rw [qval, B.lane_inf _ _ h.nonneg ht, off, inf_eq_left.mpr ht,map_zero]
  have cost := s.cost_stamp (stamp_reduction hm hn
    (F.rr.regular_bot.cell F.rr.regular_top bot_le) h.le h.near disj)
  rw [F.ax.sect_all, F.ax.sect_all, charges_all, charges_all, sup_comm] at cost
  refine le_trans ?_ (cost.trans_eq ?_)
  · rw [← lintegral_indicator ((measurable_eye _) hq)]
    apply lintegral_mono_ae
    filter_upwards [s.axial_uniform (!i) (B.prime p t)] with z hz
    by_cases e : eye (!i) z ∈ Q
    · rw [Set.indicator_of_mem (Set.mem_preimage.mpr e)]
      refine loss_anti_gap _ _ _ ?_
      simpa [q,t,e] using hz N.val
    rw [Set.indicator_of_notMem (mt Set.mem_preimage.mp e)]
    exact bot_le
  · have n := F.ax.charges_mono h.le i
    have a : polar (N.charges - M.charges) (B.D.deg q)
        = (N.charges i - M.charges i) * (μ).real Q := by
      rw [qval,B.deg_lane]
      cases i <;> simp [polar,wp,t,integral_indicator hq]
    rw [a, ENNReal.ofReal_mul (sub_nonneg.mpr n),
        ofReal_measureReal (measure_ne_top _ _)]

end Scan

variable [F.Sound] [BasicAPI] [AxisAPI]

lemma Step.push (h : Step d M N) (w : Corner F p) :
    Step (B.push p d) (w.inc.push M) (w.inc.push N) :=
  ⟨(B.push p).nonneg h.nonneg,w.inc.push_mono h.le,
    (w.inc.push_mono h.bound).trans_eq (w.twist_push ..)⟩

lemma toll_corner (w : Corner F p)
    {j : PhasePair G p → Gap F} {J} (s : Scan J j)
    {j' : PhasePair G p → Gap w.world} {J'} (s' : Scan J' j')
    (eq : ∀ z x y, j' z (w.inc.hom x) (w.inc.hom y) = j z x y)
    (h : Step d M N) (hm : M.FiniteChi) (hn : N.FiniteChi)
    (off : B.strip (!i) p d = 0) :
    toll j i M N =ᵐ[ν] toll j' i (w.inc.push M) (w.inc.push N) := by
  filter_upwards [s'.finite (w.inc.stamp_push hm),
    s'.finite (w.inc.stamp_push hn)] with z zx zy
  have e (a) :
      reduction (j' z) ((B.corner p).pole (!i) p a) (w.inc.hom M.val) (w.inc.hom N.val) =
      reduction (j z) (B.pole (!i) p a) M.val N.val := by
    rw [← B.pushP_pole]
    unfold reduction loss
    rw [← eq,SupHomClass.map_sup,w.inc.cut]
  refine (e _).symm.trans (RegularRed.ext (s'.cut z) ?_
    (s'.regular (h.push w) (by simp [off]) z)
    (w.world.le_bd _) (w.world.le_bd _) zx zy)
  intro a ha
  rw [e,s.regular h off z a ha,rate,rate,e]

namespace Deck

variable [RRAPI] {c : Corners F} {R : Radar F} (k : Deck c R) (hp : p ∈ B.good)

include k hp

lemma budget (h : Step d M N) (hm : M.FiniteChi) (hn : N.FiniteChi)
    (off : B.strip (!i) p d = 0)
    {Q} (hq : MeasurableSet Q) :
    (∫⁻ z in (eye (!i)) ⁻¹' Q, toll (R.j p) i M N z ∂ν)
      ≤ e+ (N.charges i - M.charges i) * μ Q := by
  let w : Corner F p := c.atPrime ⟨p,hp⟩
  obtain ⟨_,_,s,eq⟩ := k.survey.corner ⟨p,hp⟩
  rw [lintegral_congr_ae (ae_restrict_of_ae
    (toll_corner w (k.scan hp) s eq h hm hn off))]
  rw [← w.inc.charges_push M, ← w.inc.charges_push N]
  exact s.budget (B.corner_m p) (h.push w)
    (w.inc.finite_push hm) (w.inc.finite_push hn)
    (by simp [off]) hq

lemma budget_all (h : Hop d M N) (off : B.strip (!i) p d = 0) :
    (∫⁻ z, toll (R.j p) i M N z ∂ν)
      ≤ e+ (logPrime p) * e+ (N.charges i - M.charges i) := by
  rw [mul_comm]
  simpa [phaseMeasure_univ] using
    k.budget hp h.toStep h.left.adm.finite h.right.adm.finite off MeasurableSet.univ

end Deck

end OAI.NumberTheory.Langlands.BlochKato.Transverse
