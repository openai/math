module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Neutral
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Transform
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Calls
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Clamp
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Attainment
import OAI.NumberTheory.BSD.RADCOM.Pressure.Objective

namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Clamp
open Energy OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter Set Deg

variable {b : Blocks} {v : Dims b} {L : Type*} [RankLat L]

private theorem call_le {d e : Deg L ℝ} (hd : d.EFin) (he : e.EFin)
    (sub : ∀ x, d.Reg x → e.Reg x ∧ d.deg x ≤ e.deg x) (eq : d.deg ⊤ = e.deg ⊤)
    (ele : e.energy ≤ d.energy) : e.H ≤ d.H := by
  have ch (t) : d.H t ≤ e.H t := by
    refine (hd.feasible.H_le_iff).mpr fun x hx => ?_
    exact le_trans (sub_le_sub_right (sub x hx).2 _) (he.score_le_H t (sub x hx).1)
  have ph (t) : d.put t ≤ e.put t := by
    unfold put score
    rw [eq]
    gcongr
    exact ch t
  rw [← he.coe_s, ← hd.coe_s, EReal.coe_le_coe_iff] at ele

  intro t
  rw [← he.slope_call, ← hd.slope_call, hd.slope_eq_of_s he rfl ch ph ele]

variable {d : Deg L (Form v)} {X X' Y : Form v}
variable (hd : d.EIGood 0) (hneg : ∀ x, d.Reg x → d.deg x ≤ 0) (h0 : d.deg ⊤ = 0)
variable (hx : 0 ≤ X) (hy : 0 ≤ Y)
include hd hneg h0 hx hy

private theorem iso_call {ι : Type} [Fintype ι] {k : ι → L} {c : ι → ℝ}
    (hk : ∀ i, d.Reg (k i)) (hz : ∀ i, Y.dot (d.deg (k i)) = 0) (hc : 0 ≤ c) :
    (d.side (fun i => indic (k i)) (X,c)).H ≤
      (d.side (fun i => indic (k i)) (X+Y,c)).H := by
  let f i := indic (k i)
  have ha : 0 ≤ (X,c) := ⟨hx,hc⟩
  have hb : 0 ≤ ((Y,0) : Side v ι) := ⟨hy, le_rfl⟩
  refine call_le (hd.side f ⟨add_nonneg hx hy,hc⟩) (hd.side f ha) ?_ ?_ ?_
  · intro x hx
    refine ⟨hx, ?_⟩
    have g := Form.monotone_dot hy (hneg x hx)
    simpa [deg_side] using g
  · rw [deg_side, deg_side, h0, map_zero, map_zero]
  · have adj : d.adjust 0 f (X,c) (Y,0) 0 0 = 0 := by
      simp [adjust, Deg.cross, payment_apply, f, hd.fd_indic, hz]
    have ie := hd.ineq (fun i => hd.finReg_indic (hk i)) (Compatible.pure ha hb)

    rwa [adj, EReal.coe_zero, add_zero, Prod.mk_add_mk, add_zero] at ie

section
variable (pd : (X + Y).PD)
variable {lo hi K : L} {r : ℝ} (le : lo ≤ hi)
  (hl : d.Reg lo) (hu : d.Reg hi) (hk : d.Reg K)
  (zl : Y.dot (d.deg lo) = 0) (zu : Y.dot (d.deg hi) = 0)
  (zk : Y.dot (d.deg K) = 0) (hr : 0 ≤ r)
include pd le hl hu hk zl zu zk hr

private theorem interval_call :
    (((d.test X).charge (indic K) r).restrict (· ∈ Icc lo hi)).H ≤
      (((d.test (X+Y)).charge (indic K) r).restrict (· ∈ Icc lo hi)).H := by
  have w := ((hd.testPD pd).charge (indic K) hr).full.weak
  have f := ((hd.test hx).charge (indic K) hr).feasible
  refine w.restrict_le_of_clamp hl hu le f ⟨lo,hl,le_rfl,le⟩ (fun n hn => ?_)
  let k := ![K,lo,hi]
  let c := ![r,n,n]
  have ident (Z : Form v) :
      ((d.test Z).charge (indic K) r).charge (clampFlag lo hi) n =
        d.side (fun i => indic (k i)) (Z,c) := by
    ext x
    · rfl
    · simp [deg_charge, deg_test, deg_side, pair_clampFlag le, pair_indic,
        k, c, Fin.sum_univ_succ]
      ring
  rw [ident, ident]
  exact iso_call hd hneg h0 hx hy (by intro i; fin_cases i <;> assumption)
    (by intro i; fin_cases i <;> assumption) (by intro i; fin_cases i <;> assumption)

omit hd hneg h0 hx hy pd le hl hu hk zl zu zk hr in
private theorem greatest {e g : Deg L ℝ} (he : e.ClosedLaw) (hg : g.Sortable)
    (sub : ∀ x, e.Reg x → g.Reg x ∧ e.deg x ≤ g.deg x)
    (calls : g.H ≤ e.H) (t : ℝ) :
    ∃ y, g.Opt t y ∧ e.deg y = g.deg y ∧ ∀ x, g.Opt t x → x ≤ y := by
  have both (t) : g.Opt t (e.hi t) ∧ e.deg (e.hi t) = g.deg (e.hi t) := by
    obtain ⟨reg, eq⟩ := he.hi_opt t
    obtain ⟨gr, le⟩ := sub _ reg
    have cmp : e.score t (e.hi t) ≤ g.score t (e.hi t) := sub_le_sub_right le _
    have b := hg.score_le_H t gr
    have ge : g.H t ≤ e.score t (e.hi t) := eq.symm ▸ calls t
    exact ⟨⟨gr, b.antisymm (ge.trans cmp)⟩, sub_left_inj.mp (cmp.antisymm (b.trans ge))⟩
  refine ⟨e.hi t,(both t).1,(both t).2, fun x hx => ?_⟩
  apply ge_of_tendsto (he.hi_left t)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hg.opt_le (both s).1 hx hs

private theorem exists_best (t : ℝ) :
    ∃ x, Best ((d.test X).restrict (· ∈ Icc lo hi)) K r t x ∧
      Y.dot (d.deg x) = 0 := by
  let g := ((d.test X).charge (indic K) r).restrict (· ∈ Icc lo hi)

  let e := ((d.test (X+Y)).charge (indic K) r).restrict (· ∈ Icc lo hi)
  have he : e.ClosedLaw :=
    ((hd.testPD pd).charge _ hr).full.closedLaw.restrict_Icc ⟨lo,hl,le_rfl,le⟩
  have hg : g.Sortable := by
    have fin := (hd.test hx).charge (indic K) hr
    exact Sortable.restrict_Icc ⟨fin.feasible,fin.sup,fin.inf,fin.supermod⟩ ⟨lo,hl,le_rfl,le⟩
  have sub x (reg : e.Reg x) : g.Reg x ∧ e.deg x ≤ g.deg x := by
    have h := Form.monotone_dot hy (hneg x reg.1)
    exact ⟨reg, by simpa [e,g, deg_charge, deg_test] using h⟩
  obtain ⟨x, hx', eq, ma⟩ := greatest he hg sub
    (interval_call hd hneg h0 hx hy pd le hl hu hk zl zu zk hr) t
  have ident y :
      prize ((d.test X).restrict (· ∈ Icc lo hi)) K r t y = g.score t y := by
    simp only [prize, g, score, deg_restrict, deg_charge, pair_indic, smul_eq_mul]
    ring
  refine ⟨x, ⟨hx'.1, ?_, ?_⟩, ?_⟩
  · intro y reg
    rw [ident, ident, hx'.2]
    exact hg.score_le_H t reg
  · intro y reg ge
    rw [ident, ident, hx'.2] at ge
    exact ma y ⟨reg, (hg.score_le_H t reg).antisymm ge⟩
  · simpa [e,g, deg_charge, deg_test] using eq

public theorem common (hx' : 0 ≤ X') (pd' : (X' + Y).PD)
    (agree : ∀ D : Form v, D ≤ 0 → Y.dot D = 0 → X.dot D = X'.dot D) (t : ℝ) :
    ∃ x, Best ((d.test X).restrict (· ∈ Icc lo hi)) K r t x ∧
      Best ((d.test X').restrict (· ∈ Icc lo hi)) K r t x ∧
      Y.dot (d.deg x) = 0 := by
  obtain ⟨x,bx,zx⟩ := exists_best hd hneg h0 hx hy pd le hl hu hk zl zu zk hr t
  obtain ⟨y,by',zy⟩ := exists_best hd hneg h0 hx' hy pd' le hl hu hk zl zu zk hr t
  have ident w (reg : d.Reg w) (zero : Y.dot (d.deg w) = 0) :
      prize ((d.test X).restrict (· ∈ Icc lo hi)) K r t w =
      prize ((d.test X').restrict (· ∈ Icc lo hi)) K r t w := by
    unfold prize score
    rw [deg_restrict, deg_restrict, deg_test, deg_test, agree _ (hneg w reg) zero]
  have ex := ident x bx.reg.1 zx
  have ey := ident y by'.reg.1 zy
  have eq : x = y := le_antisymm
    (by'.greatest bx.reg (by rw [← ex, ← ey]; exact bx.max by'.reg))
    (bx.greatest by'.reg (by rw [ex,ey]; exact by'.max bx.reg))
  exact ⟨x, bx, eq.symm ▸ by', zx⟩

end

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Clamp
