module
public import OAI.NumberTheory.EllipticRank.Low.Total
public import OAI.NumberTheory.EllipticRank.Low.Glaze
public import OAI.NumberTheory.EllipticRank.Low.Cross
public import OAI.NumberTheory.EllipticRank.Low.Envelope

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

theorem Tune.span_sumOn {G L : Scale} {t : Tune G L} {P : NSA.Obj.{0}} {s : HFinset P}
    [G.Light s] [L.Light s] {F : P → G.R} {f : P → L.R}
    (hF : Legal F) (hf : Legal f) (e : ∀ p, t.Span (F p) (f p)) :
    t.Span (Scale.sumOn s F) (Scale.sumOn s f) := by
  have sub : ∀ i, i ∈ HFinset.pred s ↔ i ∈ s := fun _ => HFinset.mem_pred
  rw [← Scale.sum_subtype sub hF, ← Scale.sum_subtype sub hf, Span, div_eq_inv_mul,
      ← Scale.sum_mul _ (by legal)]
  apply Tune.fix_sum (t := t) (by legal)
  intro i
  rw [← div_eq_inv_mul]; exact e _

namespace Booth
variable (b : Booth) {a c : b.W}

def Bid (u : b.C.Zone a) (x : b.L.R) :=
  ∃ U, b.s.spool.Cheap U ∧ Screens U u ∧ b.t.Span (b.total U) x

def pct := b.L.res b.Q.δ.val

theorem fix_pct : b.t.Fix b.Q.δ b.pct := Scale.res_approx b.discount
theorem pct_nonneg : 0 ≤ b.pct := b.t.fix0.le b.fix_pct b.Q.δ_nonneg

theorem bid_nonneg {u : b.C.Zone a} {x} (k : b.Bid u x) : 0 ≤ x :=
  let ⟨_,_,_,s⟩ := k
  b.t.zero.le s (b.total_nonneg _)

theorem bid_prod {u : b.C.Zone a} {v : b.C.Zone c} {x y} (k : b.Bid u x) (h : b.Bid v y) :
    ∃ z, b.Bid (u.prod v) z ∧ z ≤ x+y := by
  obtain ⟨U,hU,e,s⟩ := k
  obtain ⟨V,hV,d,r⟩ := h
  have le := b.total_lag (U.prod V)
  rw [b.total_prod] at le
  have w := ((s.add r).fits.of_le (b.total_nonneg _) le).span
  exact ⟨_,⟨_,
    Spool.lag_prod (fun i : Probe.solo => i) (fun _ => a) (fun _ => c) hU hV (by is_internal),
    (e.prod d).lag (b.s.spool.prod hU.script hV.script), w⟩,
    w.le (s.add r) le⟩

theorem bid_grade {u : b.C.Zone a} {x} (f : b.reel.sig.Arr a c) (k : b.Bid u x) :
    ∃ y z, b.Bid (u.ker f) y ∧ b.Bid (u.image f) z ∧ y+z ≤ x ∧
    y+z+back b.bar u f ≤ (1+b.pct)*x := by
  obtain ⟨U,hU,e,s⟩ := k
  obtain ⟨i,j⟩ := hU.io f
  obtain ⟨h,g⟩ := b.total_grade U f
  have w : b.t.Span (b.voucher U f) (back b.bar u f) :=
    Tune.span_sumOn (by legal) (by legal)
      fun p => (b.money.times (e.image f).dim).sub ((b.red_screen p e).image f).dim
  have le := add_le_add (b.total_lag (U.ker f)) (b.total_lag (U.image f))
  have le' := le.trans h
  have si := (s.fits.of_le (b.total_nonneg _)
    ((le_add_of_nonneg_left (b.total_nonneg _)).trans le')).span
  have sj := (s.fits.of_le (b.total_nonneg _)
    ((le_add_of_nonneg_right (b.total_nonneg _)).trans le')).span
  refine ⟨_,_,⟨_, j, (e.ker f).lag (b.s.spool.ker f hU.script), sj⟩,
    ⟨_, i, (e.image f).lag (b.s.spool.image f hU.script), si⟩,
    (sj.add si).le s le',?_⟩
  exact ((sj.add si).add w).le ((b.t.fix1.add b.fix_pct).times s)
    ((add_le_add le le_rfl).trans g)

end Booth
