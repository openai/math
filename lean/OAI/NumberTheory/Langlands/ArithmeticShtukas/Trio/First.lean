module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Echo
import OAI.CategoryTheory.Langlands.GenRedGap
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic

/-!
# First-order inequality from residue readings
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio

open CategoryTheory.Langlands
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] (c : Trio) {X Y Z : c.B.R.N}

variable [HaveTight]

lemma tangent : WinRead.Tangent c.read c.lvl.constants (fun x => c.residue x) :=
  Tower.Level.evalRead_tangent ..

lemma residue_rank (x : c.S.pred X) : rk (c.residue x) = rk x :=
  c.tangent.rank x

lemma first (z : c.Pt) {t} (ht : 0 < t)
    (f : Mor X Y) {x : c.S.pred X} (hx : c.J.mem x) :
    t * rk (c.S.map f (c.residue x)) ≤ rk (((c.ev t).map f).push (c.sp z ht x)) := by
  apply (le_div_iff₀' ht).mp
  have h : Tendsto (fun d => rk ((c.read d).map f ((c.read d).sp x)) / d)
      (𝓝[>] 0) (𝓝 (rk (c.S.map f (c.residue x)))) :=
    c.tangent.term_rk (.map f (.var x)) id
  refine le_of_tendsto h ?_
  let g := (c.G.seq c.F).map f
  let k (u : ℝ) := gap (((win u).map g).push (genRed u (c.generic z x))) (genRed u ⊥) / u
  have e (u) (hu : 0 < u) :
      k u = rk (((c.ev u).map f).push (c.sp z hu x)) / u := by
    unfold k
    rw [genRed_bot, gap_eq, sup_bot_eq,
      show rk (⊥ : Sb (c.winEv u Y)) = 0 from Length.sb_bot .., sub_zero]
    change rk (((win u).map (c.F.map (c.G.map f))).push (c.view z u x)) / u = _
    refine congrArg (· / u) ?_
    refine (c.L.len_cut hu _).symm.trans ?_
    rw [c.L.cut_push hu]
    rfl
  have mono : Monotone k := mono_gap_push_genRed ..
  filter_upwards [Ioc_mem_nhdsGT (c.ref_pos z ht)] with d hd
  let u := c.rate z * d
  have hu : 0 < u := mul_pos (c.rate_pos z) hd.1
  rw [← e t ht]
  apply le_trans _ (mono ((le_div_iff₀' (c.rate_pos z)).mp hd.2))
  change _ ≤ k u
  rw [e u hu, ((c.echo z hu hx).map f).rank]
  unfold refRead
  dsimp only [u]
  rw [mul_div_mul_left _ _ (c.rate_pos z).ne', mul_div_cancel_left₀ _ (c.rate_pos z).ne']

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
