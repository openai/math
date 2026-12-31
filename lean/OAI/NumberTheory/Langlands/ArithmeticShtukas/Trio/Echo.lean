module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadChamber
import OAI.NumberTheory.Langlands.TrialBasic

/-!
# Echoing static readings
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio

open CategoryTheory.Langlands
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] (c : Trio) {X Y Z : c.B.R.N}

abbrev root : c.Pt := ⟨_,Cyc.good_base _ 0⟩
abbrev val (z : c.Pt) := Cyc.v z.val
lemma val_pos (z) : 0 < c.val z := c.D.pos z
lemma val_root : c.val c.root = c.d.P := by
  change Cyc.v (Cyc.base _ _) = _
  rw [Cyc.v_base, zpow_zero, one_mul]
  rfl

lemma at_root (x : c.J.sys.pred X) (t) :
    c.f.cut c.root.val t x = c.s.cut t (c.J.incl x) := by
  change genRed _ (c.f.genCut (Cyc.base _ _) x) = _
  rw [c.chorus.sample, zpow_zero, c.T.D.action.act_one_app]
  rfl

abbrev Score (X) := PPTrial c.J.sys.pred ℝ X

def live (z : c.Pt) {t} (ht : 0 < t) (w : c.Score X) : Sb (c.ev t X) :=
  w.read (S := (c.rankPP t).toRawPP) (fun x => c.L.cut ht (c.f.cut z.val _ x))
    (fun a => (tau (a*c.val z) _).range)

def static [HaveTight] (r : ℝ) (w : c.Score X) : (c.read r).pred X :=
  (c.read r).trial w c.J.incl.app (fun a => a*c.d.P)

lemma live_rate (z : c.Pt) (b : ℝ) (ht : 0 < b*c.val z) (w : c.Score X) :
    rk (c.live z ht w) = rk (c.f.trial z.val b w) := by
  let h : (c.winEv _).pp.Hom (c.ev (b*c.val z)).pp :=
    (c.L.link ht).e.hom.pull c.G.toAF
  have e : c.L.cut ht (c.f.trial z.val b w) = c.live z ht w := by
    refine h.app_read_of w (fun _ => rfl) ?_
    intro Y a
    change (c.L.link ht).e.sb (tau (a*c.val z) _).range = (tau _ _).range
    rw [← Mor.push_top, Porthole.Emb.push]
    exact (congrArg₂ Mor.push (c.L.map_tau ht (a*c.val z) (c.G Y))
      (c.L.link ht).e.app_top).trans (Mor.push_top _)
  rw [← e]
  exact c.L.len_cut ht _

def rate (z : c.Pt) := c.val z / c.d.P
lemma rate_pos (z) : 0 < c.rate z := div_pos (c.val_pos z) c.d.P_pos

variable [HaveTight]

lemma root_static (b) (w : c.Score X) :
    rk (c.f.trial c.root.val b w) = rk (c.static (b*c.d.P) w) := by
  have e (t : ℝ) :
      rk (w.read (S := (c.winEv t).rankPP.toRawPP)
        (fun x => c.f.cut c.root.val t x)
        (fun a => (tau (a*c.d.P) _).range)) =
      rk (c.static t w) := by
    simp only [c.at_root]
    exact (c.staged t w c.J.incl.app (fun a => a*c.d.P)).trans (WinRead.chamber_val ..).symm
  change rk (w.read (S := (c.winEv (b*c.val c.root)).rankPP.toRawPP)
    (fun x => c.f.cut c.root.val _ x) (fun a => (tau (a*c.val c.root) _).range)) = _
  rw [c.val_root]
  exact e _

lemma echo_rank (z) {t} (ht : 0 < t) (w : c.Score X) :
    rk (c.live z ht w) = c.rate z * rk (c.static (t / c.rate z) w) := by
  have hv := (c.val_pos z).ne'
  obtain ⟨b,rfl⟩ : ∃ b, t = b*c.val z := ⟨_,(div_mul_cancel₀ _ hv).symm⟩
  have e : b*c.val z / c.rate z = b*c.d.P := by rw [rate]; field_simp
  rw [e, live_rate, ← root_static, rate, ← c.val_root]
  rw [div_mul_eq_mul_div, mul_comm (c.val z), ← div_mul_eq_mul_div]
  exact (div_eq_iff hv).mp (c.chorus.law z.property c.root.property b w)

abbrev refRead (z) (t) := c.read (t / c.rate z)

/-- Static and active trials struck together. -/
def Echo (z) {t} (ht : 0 < t) (x : (c.refRead z t).pred X)
    (u : Sb (c.ev t X)) : Prop :=
  ∃ w, x = c.static _ w ∧ u = c.live z ht w

variable (z : c.Pt) {t : ℝ} (ht : 0 < t)

lemma echo {x : c.S.pred X} (hx : c.J.mem x) :
    c.Echo z ht ((c.refRead z t).sp x) (c.sp z ht x) :=
  ⟨.cut (c.lift x), congrArg (fun p => (c.refRead z t).sp p) (c.incl hx).symm, rfl⟩

lemma echo_top : c.Echo z ht (⊤ : (c.refRead z t).pred X) ⊤ := ⟨.top,rfl,rfl⟩
lemma echo_bot : c.Echo z ht (⊥ : (c.refRead z t).pred X) ⊥ := ⟨.bot,rfl,rfl⟩

lemma echo_mark (a) : c.Echo z ht ((c.refRead z t).mark a X) (tau (a*c.rate z) _).range := by
  have hp := c.d.P_pos.ne'
  use .mark (a/c.d.P)
  constructor
  · change _ = (c.refRead z t).mark ((a/c.d.P)*_) _
    rw [div_mul_cancel₀ _ hp]
  · change (tau _ _).range = (tau ((a/c.d.P)*c.val z) _).range
    rw [rate, ← mul_div_assoc, div_mul_eq_mul_div]

namespace Echo
variable {c z ht} {x y : (c.refRead z t).pred X} {p q : Sb (c.ev t X)}

lemma sup (e : c.Echo z ht x p) (f : c.Echo z ht y q) :
    c.Echo z ht (x ⊔ y) (p ⊔ q) := by
  obtain ⟨a,rfl,rfl⟩ := e
  obtain ⟨b,rfl,rfl⟩ := f
  exact ⟨a.sup b,rfl,rfl⟩

lemma map (e : c.Echo z ht x p) (f : Mor X Y) :
    c.Echo z ht ((c.refRead z t).map f x) (((c.ev t).map f).push p) := by
  obtain ⟨a,rfl,rfl⟩ := e
  exact ⟨a.map f,rfl,rfl⟩

lemma pre (e : c.Echo z ht x p) (f : Mor Y X) :
    c.Echo z ht ((c.refRead z t).pre f x) (((c.ev t).map f).pull p) := by
  obtain ⟨a,rfl,rfl⟩ := e
  exact ⟨a.pre f,rfl,rfl⟩

lemma rank (e : c.Echo z ht x p) : rk p = c.rate z * rk x := by
  obtain ⟨a,rfl,rfl⟩ := e
  exact c.echo_rank ..

lemma le (e : c.Echo z ht x p) (f : c.Echo z ht y q) (h : x ≤ y) : p ≤ q := by
  apply sup_eq_right.mp
  symm
  refine eq_of_le_of_rk_ge le_sup_right ?_
  rw [(e.sup f).rank, f.rank, sup_eq_right.mpr h]

lemma eq (e : c.Echo z ht x p) (f : c.Echo z ht y q) (h : x = y) : p = q :=
  le_antisymm (e.le f h.le) (f.le e h.ge)

end Echo

omit [HaveTight] in
include ht in
lemma ref_pos : 0 < t/c.rate z := div_pos ht (c.rate_pos z)
lemma ref_good (t : ℝ) : (c.refRead z t).Good (t/c.rate z) :=
  (Tower.Level.evalRead_tangent ..).good _

lemma sp_top : c.sp z ht (⊤ : c.S.pred X) = ⊤ :=
  (c.echo z ht c.J.top).eq (c.echo_top z ht) (c.ref_good z _).sp_top

lemma rk_sp {x : c.S.pred X} (hx : c.J.mem x) : rk (c.sp z ht x) = t * rk x := by
  rw [(c.echo z ht hx).rank, (c.ref_good z t).rk_sp, max_eq_left (c.ref_pos z ht).le,
    ← mul_assoc, mul_div_cancel₀ _ (c.rate_pos z).ne']

lemma sp_mono {x y : c.S.pred X} (hx : c.J.mem x) (hy : c.J.mem y) (h : x ≤ y) :
    c.sp z ht x ≤ c.sp z ht y :=
  (c.echo z ht hx).le (c.echo z ht hy) ((c.ref_good z _).obs.mono h)

lemma rank_G (X) : c.A.W.rank (c.G X) = c.S.mass X := by
  have h := c.rk_sp c.root one_pos (X := X) c.J.top
  rw [sp_top, one_mul] at h
  refine Eq.trans ?_ h
  change _ = (len _).sb (⊤ : Sb (c.A.W.eval 1 _))
  rw [Length.sb_top, Wires.len_eval, max_eq_left zero_le_one, one_mul]

lemma dist_sp {x y : c.S.pred X} (hx : c.J.mem x) (hy : c.J.mem y) :
    dist (c.sp z ht x) (c.sp z ht y) ≤ t * dist x y := by
  change rdist _ _ ≤ _ * rdist x y
  rw [rdist_eq,rdist_eq,mul_sub, ← c.rk_sp z ht (c.J.sup hx hy), ← c.rk_sp z ht (c.J.inf hx hy)]
  exact sub_le_sub (rk_mono (sup_le
    (c.sp_mono z ht hx (c.J.sup hx hy) le_sup_left)
    (c.sp_mono z ht hy (c.J.sup hx hy) le_sup_right)))
    (rk_mono (le_inf
      (c.sp_mono z ht (c.J.inf hx hy) hx inf_le_left)
      (c.sp_mono z ht (c.J.inf hx hy) hy inf_le_right)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
