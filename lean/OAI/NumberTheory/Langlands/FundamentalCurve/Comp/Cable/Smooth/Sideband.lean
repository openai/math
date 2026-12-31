module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Tone
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Coupon
import OAI.Combinatorics.Langlands.GapSup

/-! Low probes and the receiver rank upper bound. -/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)

open Audit
variable [Venue B] {t} {U : t.Voice} {u v w ρ : ℝ}

open Filter _root_.Topology

namespace Smooth

open Combinatorics.Langlands

variable (f : Smooth U ρ)
include f

lemma gain {β : ℝ} (b : 1 < β)
    (W : ℕ → ℝ) (I : ℕ → Box L) (hw : Tendsto W atTop atTop)
    (li : ∀ n, (I n).band.len=L) (hi : ∀ n, (I n).band.hi ≤ -W n)
    (m : ∀ n, t.mass (I n) = β*W n)
    (pay : ∀ n, Bill (t.T (W n)) (note U (I n) (W n)) 1) (J) :
    Tendsto (fun n => gap (note U J (W n)) (note U (I n) (W n))) atTop (𝓝 0) := by
  have p := t.law.pos
  have g := t.law.g_pos
  have y := zero_lt_one.trans b
  obtain ⟨α,r,a⟩ := exists_between (show 1/β < 1 by rwa [div_lt_one y])
  obtain ⟨δ,d,N,c⟩ := t.bridges p (lt_trans (by positivity) r) a
  have tiny (K : Box L) (k : K.band.len ≤ δ) :
      Tendsto (fun n => gap (note U K (W n)) (note U (I n) (W n))) atTop (𝓝 0) := by
    obtain ⟨C,h⟩ := f.probes K
    let R := (α*β-1)*K.band.upper
    have rp : 0 < R := mul_pos (sub_pos.mpr ((div_lt_iff₀ y).mp r)) K.band.upper_pos
    have age : Tendsto (fun n => δ*(I n).age) atTop atTop := by
      apply Tendsto.const_mul_atTop d
      have e : (fun n => (I n).age) = fun n => β*W n*t.g/L := by
        funext n
        have mn := m n
        rw [Reed.mass,Box.mass,li,div_eq_iff g.ne'] at mn
        exact (eq_div_iff p.ne').mpr mn
      rw [e]
      exact ((hw.const_mul_atTop y).atTop_mul_const g).atTop_div_const p
    have z := tendsto_const_nhds.div_atTop (a:=C+1) (hw.const_mul_atTop rp)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
    · exact .of_forall fun _ => gap_nonneg ..
    · filter_upwards [hw.eventually h, age.eventually (eventually_ge_atTop K.age),
        hw.eventually (eventually_ge_atTop (N-K.band.hi)),hw.eventually (eventually_gt_atTop 0)]
        with n hn ag i pw
      rw [le_div_iff₀ (mul_pos rp pw),mul_comm _ (R*W n)]
      have j := hn _ _ _ (pay n) (c (I n) K (li n) k ag (by linarith [hi n]))
      rwa [show α*t.mass (I n)*K.band.upper-W n*K.band.upper=R*W n by rw [m]; unfold R; ring] at j
  obtain ⟨s,h,k⟩ := FBand.exists_partition_small J.band.lt.le p d
  have z : Tendsto (fun n => ∑ i ∈ s,
      gap (note U (J.withBand i) (W n)) (note U (I n) (W n))) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum s (fun i m => tiny (J.withBand i) (k i m)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
  · exact .of_forall fun _ => gap_nonneg ..
  · filter_upwards [hw.eventually (eventually_ge_atTop (t.mass J))] with n i
    rw [←f.chop h i]
    exact gap_sup_left ..

lemma dry {s : Span B} {J v} (hu : 0 ≤ u) (uv : u ≤ v) (d : t.Hears s J v) (uw : u ≤ w)
    {x c} (b : Bill (t.T w) x c) :
    gap (sample U s J u v) (s.sp (t.T u) ((t.early u w).pull x)) ≤
      s.time * gap (note U J w) x + c := by
  apply (miss_pull (t.neutral hu) (t.neutral (hu.trans uw)) b (t.front u w) s _).trans
  rw [f.pad d hu uv uw rfl]
  refine add_le_add ((gap_mono_left ((f.feed_tail s J (hu.trans uw) (by linarith)).trans
    (s.move (show _ ≤ note U J w from le_rfl))) _).trans ?_) le_rfl
  simpa [Venue.weight] using (B.prime s.r).canSpec.gap_sp_le s.a s.b (t.T w) (note U J w) x

lemma cap' (hu : 0 < u) {β : ℝ} (b : 1 < β) :
    rk (tone U u u) ≤ β*(u*ρ) := by
  let W (n : ℕ) := n.succ*u
  have hw : Tendsto W atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hu
  let err (n : ℕ) := 1/((n:ℝ)+1)
  have y := zero_lt_one.trans b
  have uw (n) : u ≤ W n := le_mul_of_one_le_left hu.le (by norm_cast; omega)
  have supply (n : ℕ) := f.faint (mul_pos y (hu.trans_le (uw n))) (hu.le.trans (uw n))
    (show 0 < err n by unfold err; positivity)
  choose I l i m p using supply
  have E : Tendsto err atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have a := t.neutral hu.le
  apply Squelch.cap (echoes U u u) a atTop
    (fun n => (t.early u (W n)).pull (note U (I n) (W n)))
  · intro c hc
    filter_upwards [E.eventually (gt_mem_nhds hc)] with n h
    exact bill_pull a (t.neutral (hu.le.trans (uw n))) ((p n).weaken h.le) (t.front u (W n))
  · rintro s _ ⟨J,v,k,d,rfl⟩ c hc
    have z := ((f.gain b W I hw l i m (fun n => (p n).weaken
      ((div_le_one (by positivity)).mpr (by linarith))) J).const_mul s.time).add E
    rw [mul_zero, add_zero] at z
    filter_upwards [z.eventually (gt_mem_nhds hc)] with n h
    exact (f.dry hu.le k (d.longer (by linarith)) (uw n) (p n)).trans h.le
  · apply Eventually.of_forall
    intro n
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<n.succ by positivity)
    apply (f.snippet (I n) n.succ hu.le le_rfl).trans
    rw [m]; unfold W; exact le_of_eq (by ring)

lemma cap (hu : 0 ≤ u) : rk (tone U u u) ≤ u*ρ := by
  rcases hu.eq_or_lt with e|p
  · subst u; rw [zero_rank,zero_mul]
  have h : Tendsto (fun x => x*(u*ρ)) (𝓝[>] 1) (𝓝 (1*(u*ρ))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _)
  rw [one_mul] at h
  exact ge_of_tendsto h (eventually_mem_nhdsWithin.mono fun _ r => f.cap' p r)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Smooth
