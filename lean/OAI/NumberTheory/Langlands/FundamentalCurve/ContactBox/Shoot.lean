module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Sector
public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactArc
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveMixed
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.CompactDates
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.WireSys.WireBasic

/-!
# Two auxiliary rails, chosen with primes different from the target
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open ArithmeticIntersections Arith Tower.Level
open scoped Ac

variable [HaveMixed] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}

structure Shoot (L : T.Level) where
  r : ℝ → ℝ
  tape (k) : Tape B.P (r k)
  label (k) : (tape k).Label L.K
  hl (k) : L.IsTape (label k)
  χ : L.CompactPt
  pin : ℝ → Bool → Nat.Primes
  uses k b : pin k b ∈ (tape k).uses
  diff k : pin k false ≠ pin k true
  away k b : some (pin k b) ≠ χ.label

namespace Shoot

open scoped NNReal
open _root_.MeasureTheory

variable (m : Shoot L) (k : ℝ)

abbrev μ := L.compactLaw m.χ.label
abbrev arc := (m.hl k).arc m.χ.label

def rail (w : ℝ≥0) (b : Bool) (a : ℝ≥0) :=
  L.unary.map ((m.hl k).rad (m.pin k b) a w) ⊤

abbrev wire := (m.hl k).wire

def drum : Drum L.unary m.wire L.K where
  clear := L.constants
  rail c b a := m.rail c.tag c.width.toNNReal b a.toNNReal
  film c A := (m.hl c.tag).kernel c.width.toNNReal A.pr

abbrev reel := m.drum.reel m.arc m.μ

omit [HaveMixed] [T.Valid] in
lemma clear (w b a) : L.constants.mem (m.rail k w b a) :=
  L.constants.map _ L.constants.top

omit [HaveMixed] in
lemma exists_shoot [HaveAtlas] (x : L.CompactPt) : ∃ m : Shoot L, m.χ = x := by
  obtain ⟨A,h,k⟩ := HaveAtlas.valid T
  have f : (some ⁻¹' {x.label}).Finite :=
    (Set.finite_singleton _).preimage (fun _ _ _ _ => Option.some.inj)
  obtain ⟨p,hp⟩ := f.exists_notMem
  obtain ⟨q,hq⟩ := (f.insert p).exists_notMem
  refine ⟨⟨_,_,_,fun _ => A.proj_isTape L,x, (fun _ b => cond b q p),
    (by intro _ _; rw [A.uses]; trivial), (fun _ => Ne.symm (fun h => hq (.inl h))), ?_⟩,rfl⟩
  exact fun _ => fun | false => hp | true => fun h => hq (.inr h)

private lemma date_const (v) (w : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) (hle : c ≤ w) :
    Arc.EndDate (L.compactLaw v) w (fun _ => c) :=
  ⟨fun _ => hc, measurable_const, integrable_const _, by simpa⟩

variable [HaveCompactArc]

lemma arc_mult (v) : ((m.hl k).arc v).mult = (m.tape k).mult :=
  ((m.hl k).arcLaws v).mult

lemma mult_pos : 0 < (m.tape k).mult := (m.arc_mult k none) ▸
  (((m.hl k).arcLaws none).shows (date_const _ 0 le_rfl le_rfl)).mult_pos


lemma mass (w) : L.unary.mass ((m.hl k).wire w) = (m.tape k).mult * w := by
  rw [(((m.hl k).arcLaws none).shows (date_const _ w le_rfl w.property)).mass,m.arc_mult]

lemma rail_prime {w a : ℝ≥0} (b) (h : a ≤ w) :
    m.rail k w b a = ((m.hl k).arc (some (m.pin k b))).kernel w (fun _ => (w:ℝ) - a) :=
  (((m.hl k).arcLaws _).prime_kernel (m.uses k b) rfl h).symm

lemma rank {w a : ℝ≥0} (b) (h : a ≤ w) : rk (m.rail k w b a) = (m.tape k).mult * a := by
  rw [m.rail_prime k b h, (((m.hl k).arcLaws _).shows (date_const _ w
    (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h)) (sub_le_self _ a.property))).rk_kernel,
    m.arc_mult]
  simp

lemma rail_kernel {w a : ℝ≥0} (b) (h : a ≤ w) {v} (hne : some (m.pin k b) ≠ v)
    {d} (hd : Arc.EndDate (L.compactLaw v) a d)
    (e : ∫ x, d x ∂(L.compactLaw v) = a) :
    IsCompl (m.rail k w b a) (((m.hl k).arc v).kernel w d) := by
  have top : m.rail k w b a ⊔ ((m.hl k).arc v).kernel w d = ⊤ := by
    let I := tUnit B.R.N
    have f := (((m.hl k).arcLaws v).transport hd h (m.uses k b) hne).fills I
    have u : L.unary.ten.lcyl I (m.rail k w b a ⊔ ((m.hl k).arc v).kernel w d) = ⊤ := by
      rw [rail,TensorPP.lcyl_sup, TensorPP.lcyl_map, TensorPP.lcyl_top]
      exact f
    have l (x : L.unary.pred ((m.hl k).wire w)) : rk (L.unary.ten.lcyl I x) = rk x := by
      refine (rank_iso _ (tBraid _ _) _).trans ?_
      rw [L.unary.rk_cyl,L.unary.mass_unit,mul_one]
    refine eq_of_le_of_rk_ge le_top ?_
    rw [← l,← l (m.rail k .. ⊔ _),u,TensorPP.lcyl_top]
  refine ⟨disjoint_iff.mpr (eq_of_le_of_rk_ge bot_le ?_).symm,codisjoint_iff.mpr top⟩
  have hw : Arc.EndDate (L.compactLaw v) w d :=
    { hd with fits := hd.fits.trans (NNReal.coe_le_coe.mpr h)}
  have g := rk_sup_add_rk_inf (m.rail k w b a) (((m.hl k).arc v).kernel w d)
  rw [top,L.unary.rk_top,m.mass,m.rank k b h,(((m.hl k).arcLaws v).shows hw).rk_kernel,
    e,m.arc_mult,mul_sub] at g
  rw [RankPP.rk_bot]
  linarith

lemma ready : m.drum.Ready where
  mass {c} hc := by rw [m.mass,Real.coe_toNNReal _ hc.le]; exact mul_pos (m.mult_pos c.tag) hc
  clear {c} _ _ _ := m.clear c.tag _ _ _
  rk_rail {c} hc b _ ha le := by
    change rk (rev (m.rail c.tag _ _ _)) = _
    rw [rk_rev,m.rank c.tag b (Real.toNNReal_le_toNNReal le),
      L.unary.rk_top,m.mass,Real.coe_toNNReal _ hc.le,
      Real.coe_toNNReal _ ha,← mul_sub,mul_div_mul_left _ _ (m.mult_pos c.tag).ne']
  compl {c} hc a b ha hb e := by
    change IsCompl (m.rail c.tag _ _ a.toNNReal) (m.rail c.tag _ _ b.toNNReal)
    have u : (c.width.toNNReal : ℝ) - b.toNNReal = a.toNNReal := by
      rw [Real.coe_toNNReal _ hc.le,Real.coe_toNNReal _ hb,Real.coe_toNNReal _ ha]
      linarith
    rw [m.rail_prime c.tag true (Real.toNNReal_le_toNNReal (by linarith)),u]
    exact m.rail_kernel c.tag false (Real.toNNReal_le_toNNReal (by linarith))
      (fun g => m.diff c.tag (Option.some.inj g))
      (date_const _ _ a.toNNReal.property le_rfl) (by simp)

lemma rail_residue {x : L.CompactPt} (hx : x.label = m.χ.label) {w a : ℝ≥0}
    (b) {f : Profile L.K} (he : f.mass = a) (hf : f.mass ≤ w) :
    IsCompl (m.rail k w b a) (x.residue ((m.hl k).kernel w f)) := by
  rw [((m.hl k).arcLaws _).kernel hf (x := x) rfl]
  exact m.rail_kernel k b (NNReal.coe_le_coe.mp (he ▸ hf)) (hx.symm ▸ m.away k b)
    (x.endDate he.le) ((x.integral_fiber f).trans he)

lemma runs : m.drum.Runs m.μ m.arc (fun x => x.read) where
  good ω := (L.compactCalendar.tangent ω).good
  shows k := ((m.hl k).arcLaws _).shows
  kernel k := ((m.hl k).arcLaws _).constant_kernel
  wind k := ((m.hl k).arcLaws _).constant_wCut
  cylinder k := ((m.hl k).arcLaws _).clear

lemma valid : m.reel.Valid := m.runs.valid m.ready

end Shoot

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
