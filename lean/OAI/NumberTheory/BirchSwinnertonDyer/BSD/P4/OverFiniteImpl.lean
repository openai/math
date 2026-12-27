module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Over
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GlassAQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.OverImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfMetric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PaletteClosed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.CoeffMod.AdicIso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Red
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Continuous

/-!
# Armed finite windows

* At each level m = p^k, use the complete extended metric
  given by entropy length; rank bound by log m times arithmetic
  rank. Thus arbitrarily small tails suffice to separate, assemble,
  and recognize closed supports. Here assembly uses no plot.
* Form the integral tower, still unrestricted assembly.
* Rational tower is the rational span, with local denominator
  plot. We use the (real-name) live palette obtained from
  plus support; closure here uses both levelwise rank closedness
  and saturation.

Published via `OverFinite`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Pack.Cut
open _root_.CategoryTheory CategoryTheory SharedCat Filter Topology

open scoped ERankMetric ENNReal

variable {D : Type*} [Category* D] [Abelian D] [LengthInf D]
    {X : D} {C : Cut (End X)}

/-- Arbitrarily small tails. -/
def Dropping (C : Cut (End X)) := ∀ ε : ℝ≥0∞, 0 < ε → ∃ n, erk (C.tail n) < ε

lemma dist_tail {n} {x y : End X} (h : ∀ i, i < n → C.e i * x = C.e i * y) :
    edist x y ≤ erk (C.tail n) := by
  rw [edist_end_eq_erk]
  have e : x - y = C.tail n * (x - y) :=
    C.eq_tail_mul (fun i hi => by rw [mul_sub,h i hi,sub_self])
  change erk (x - y : End X) ≤ _
  rw [e]
  exact erk_comp_le_right _ _

namespace Dropping
variable (h : C.Dropping)
include h

lemma sep : C.Separates := by
  intro x y he
  by_contra hne
  obtain ⟨n,hn⟩ := h (edist x y) (pos_iff_ne_zero.mpr (mt edist_eq_zero.mp hne))
  exact hn.not_ge (dist_tail (fun _ _ => he _))

lemma cauchyStage (x) : CauchySeq (C.stage x) := by
  rw [EMetric.cauchySeq_iff]
  intro ε hε
  obtain ⟨n,hn⟩ := h ε hε
  refine ⟨n, fun m hm k hk => lt_of_le_of_lt (dist_tail ?_) hn⟩
  intro i hi
  rw [C.mul_stage x (hi.trans_le hm), C.mul_stage x (hi.trans_le hk)]

lemma tendstoStage {x a} (ha : C.Has x a) : Tendsto (C.stage x) atTop (𝓝 a) := by
  rw [EMetric.tendsto_nhds]
  intro ε hε
  obtain ⟨n,hn⟩ := h ε hε
  filter_upwards [eventually_ge_atTop n] with m hm
  refine lt_of_le_of_lt (dist_tail ?_) hn
  intro i hi
  rw [C.mul_stage x (hi.trans_le hm), ha.piece]

lemma closed (s : Subring (End X)) (hs : IsClosed (s : Set (End X))) :
    C.Closed s := by
  intro he x a ha hx
  exact hs.mem_of_tendsto (h.tendstoStage ha) (Eventually.of_forall fun _ =>
    s.sum_mem fun i _ => s.mul_mem (he i) (hx i))

lemma full [CompleteSpace (End X)] : C.Full where
  sep := h.sep
  has x := by
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (h.cauchyStage x)
    have l n : C.e n * a = C.e n * x n := tendsto_nhds_unique_of_eventuallyEq
      (ha.const_mul _) tendsto_const_nhds ((eventually_gt_atTop n).mono fun _ => C.mul_stage x)
    exact Has.to_pack (X := a) ⟨l⟩

end Dropping
end BSD.P4.Pack.Cut

namespace BSD.P4.Pack
open P3 Log

variable {p : Nat.Primes} {d : FDiagram p} (T : FTower d)

theorem isSpan : RatSpan.IsSpan T.fi.subtype where
  inj := Subtype.val_injective
  clr x :=
    let ⟨k,hk⟩ := T.clear x
    ⟨_,pow_pos p.prop.pos k,⟨_,hk⟩,rfl⟩

namespace Cut

variable {C : Cut T.Fi}

theorem full_tower (h : ∀ k, (C.map (T.red k)).Full) : C.Full where
  sep := fun _ _ he => T.red_ext fun k => (h k).sep fun n => by
    rw [map_e,← map_mul,← map_mul,he]
  has x := by
    let y k := (C.map (T.red k)).pack (fun n => T.red k (x n))
    have a k : (C.map (T.red k)).Has _ (y k) := (h k).has _
    have cp : d.Compatible y := by
      intro i j hij
      apply (h i).sep
      intro n
      rw [(a i).piece]
      simp only [map_e, ← T.red_red hij]
      rw [← map_mul,← map_mul]
      exact congrArg _ ((a j).piece n)
    obtain ⟨X,hX⟩ := T.exists_lift cp
    exact Has.to_pack (X := X) ⟨fun n => T.red_ext fun k => by
        rw [map_mul,map_mul,hX]
        exact (a k).piece n⟩

theorem closed_support {s : ∀ k, Subring (d.R k)} (hs : T.Saturated s)
    (h : ∀ k, (C.map (T.red k)).Closed (s k)) :
    (C.map T.fi.subtype).Closed (T.support s).toSubring := by
  apply Closed.rational (isSpan T)
  · intro he x X hx hm
    apply (hs.iff X).mpr
    intro k
    exact h k (fun n => (hs.iff _).mp (he n) k) (hx.map _)
      (fun n => (hs.iff _).mp (hm n) k)
  · intro n hn x hx
    change x ∈ T.support s
    have ne : (n : ℚ_[p]) ≠ 0 := by exact_mod_cast hn.ne'
    rw [← inv_smul_smul₀ ne x,Nat.cast_smul_eq_nsmul]
    exact (T.support s).smul_mem hx _

theorem closed_fi (h : C.Full) :
    (C.map T.fi.subtype).Closed T.fi := by
  simpa only [Subring.range_subtype] using h.closed_range T.fi.subtype
    (h.sep.rational (isSpan T))

end Cut

theorem builds_tower {I : Sort*} {C : I → Cut T.Fi}
    (h : ∀ i, (C i).Full) :
    Builds (Plot.localDenom T.fi) (fun i => (C i).map T.fi.subtype) := by
  apply ((Cut.full_iff C).mp h).rational (isSpan T)
  · rw [Subring.range_subtype]
    exact fun h => h
  · exact fun _ => trivial
  · intro _ _ _ _ _ _ _ h
    simpa only [Subring.range_subtype] using! h

end BSD.P4.Pack

namespace BSD.P4.Pool
open _root_.CategoryTheory CategoryTheory SharedCat Pack P3 P3.Vol

open scoped ERankMetric
open CoeffMod Filter Topology

private theorem red_le (R : P2.Realization) (x : R.A) (m : ℕ) [NeZero m] :
    erk (R.reduce m x).coeHom ≤
      ENNReal.ofReal ((R.W.logRankA R.W_dim).scalar x * Real.log m) := by
  have e := adicIso_natural R.coeff R.coeff (R.actCoeff x).coeHom m
  rw [R.actCoeff_app, R.act_Z_apply, R.actCoeff_app, R.act_cyc] at e
  rw [Lat.logRankA_scalar, ← erk_epi_comp (adicIso R.coeff m).hom,
    ← e, erk_comp_mono]
  exact Lat.Hom.erk_red_map_le _ (R.W.integral_actA x) m (NeZero.pos m)

variable {C : Context} (P : Pool C) (t : Tint)

private theorem drops (m : ℕ) [NeZero m] :
    ((P.win.cut t).map (C.R.reduce m)).Dropping := by
  obtain ⟨k,-,h⟩ := (tight C).decay
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-n) * Real.log m))
      atTop (𝓝 0) := by
    simpa only [zero_mul, ENNReal.ofReal_zero] using!
      ENNReal.tendsto_ofReal ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        tendsto_natCast_atTop_atTop).mul_const (Real.log m))
  intro ε hε
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨k * n, ?_⟩
  rw [Cut.map_tail]
  exact lt_of_le_of_lt ((red_le C.R _ m).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (h (P,t) n)
      (Real.log_nonneg (by exact_mod_cast NeZero.one_le (n := m)))))) hn

variable (p : Nat.Primes)

private theorem red_eq (k : ℕ) :
    ((P.win.cut t).map (C.R.afi p)).map (C.R.redF p k) =
      (P.win.cut t).map (C.R.reduce (p.val ^ k)) := by
  ext
  exact C.R.redF_afi ..

private theorem full_fi : ((P.win.cut t).map (C.R.afi p)).Full := by
  apply Cut.full_tower (C.R.tower p)
  intro k
  change (((P.win.cut t).map (C.R.afi p)).map (C.R.redF p k)).Full
  rw [red_eq]
  exact (drops P t _).full

theorem closedFi : ((P.win.finite p).cut t).Closed (C.R.fi p) :=
  Cut.closed_fi (C.R.tower p) (full_fi P t p)

private theorem closedPlus (S) :
    ((P.win.finite p).cut t).Closed (C.R.paletteFPlus p S) := by
  refine Cut.closed_support (C := (P.win.cut t).map (C.R.afi p)) (C.R.tower p)
    (C.R.FsupportPlus_saturated p S) (fun k => ?_)
  change (((P.win.cut t).map (C.R.afi p)).map (C.R.redF p k)).Closed (C.R.modPlus p k S)
  rw [red_eq]
  exact (drops P t _).closed _ ((C.R.refine p).palettePlus_rankClosed k _)

theorem armedF (C : Context) (p : Nat.Primes) :
    Armed (C.R.plotF p) (C.R.paletteFPlus p).live
      (fun P : Pool C => P.win.finite p) where
  builds := builds_tower (C.R.tower p) (fun P : Pool C × Tint => full_fi P.1 P.2 p)
  e P t n := C.R.le_paletteFPlus_live p _ ((C.R.af_mem_paletteF p _).mpr
    ((armedRational C).e P t n))
  d P n := C.R.le_paletteFPlus_live p _ ((C.R.af_mem_paletteF p _).mpr
    ((armedRational C).d P n))
  closed P _ _ t := closedPlus P t p _

end BSD.P4.Pool

end OAI.NumberTheory.BirchSwinnertonDyer
