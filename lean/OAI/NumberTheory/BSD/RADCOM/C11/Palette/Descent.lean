module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Diag
public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorTask
import OAI.NumberTheory.BSD.RADCOM.C12.Nearest.Transfer
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkTensor

/-!
# Out-clear cylinder descent

Needed for the prefix implication with a pad spectator.
Here it matters that we have a two-level system: the fixed leg
is itself diagonal.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Diag
open Sheet Coh Filter

universe u
variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
variable {W V D : Coh} [W.Here] [V.Here] [D.Here]

public class OutDescent (F : W.Strong V) (L : Joint U V D) : Prop where
  wit {P Q : Pack F L} {x} : P.NL → Q.NL → 0 < P.base.rk → x ≤ Q.base.full →
    (P * Q).Wit (P.base.full * x) → Q.Wit x

variable {κ : Type*} [Small.{1} κ] {Uj : Ultrafilter κ} {J : Joint Uj W V}
variable [TensorPressureTheory]

/-- Inner estimate on the base system. -/
private theorem close_cylinder (δ : J.Const) {A B : W.C.Ob}
    (ha : W.Neutral A) (hb : W.Neutral B)
    {y} (hy : W.Clear (A * B) y) {x} (hx : x ≤ (δ.g.ob (W.η.ob B)).full)
    {ε : ℝ}
    (h : dist ((δ.g.ob (W.η.ob A)).full * x) (δ.g.cut y) < ε) :
    ∃ z, W.Clear B z ∧
      dist ((δ.g.ob (W.η.ob A)).full * δ.g.cut z) (δ.g.cut y) < 2 * ε := by
  let X := W.η.ob A
  let Y := W.η.ob B
  obtain ⟨xs,hxs⟩ := (δ.link Y).cut_surj hx
  have hy' : y ≤ (X * Y).full := by
    have := hy.reg.le
    rwa [W.η.ob_mul (W.η.dom_all A) (W.η.dom_all B)] at this
  have ly := δ.const_cut hy'
  rw [δ.link_mul] at ly
  have la : (δ.link X).Cut (fun _ => X.full) (δ.g.ob X).full := .full (δ.link X)
  obtain ⟨j,hj,hd⟩ := (hxs.host.and (((la.mul hxs).dist ly).eventually_lt_const h)).exists
  change xs j ≤ Y.full at hj
  change dist (X.full * xs j) y < ε at hd
  obtain ⟨z,hz,hnear⟩ := W.exists_nearestClear hb (xs j)
  refine ⟨z,hz,?_⟩
  have eq := tendsto_nhds_unique ((la.mul (δ.const_cut hz.reg.le)).dist ly) tendsto_const_nhds
  rw [eq]
  change dist (X.full * z) y < _
  refine lt_of_le_of_lt (dist_triangle _ (X.full * xs j) _) ?_
  rw [two_mul]
  refine add_lt_add ?_ hd
  rw [dist_comm, Cut.dist_mul_left le_rfl hj hz.reg.le, hnear]
  change W.r A * W.clearDist B (xs j) < _
  rw [← W.clearDist_full_mul ha hb hj]
  exact lt_of_le_of_lt (W.clearDist_le hy _) hd

public theorem outDescent_const [FreeUl U] [Pack.Theory.{u}]
    (δ : J.Const) (L : Joint U V D) :
    OutDescent δ.toStrong L where
  wit {P Q x} hp hq hpos hx h := by
    refine hq.closed.closure_subset ?_
    rw [Metric.mem_closure_iff]
    intro ε hε
    let d := P.base.rk * ε / 3
    have dpos : 0 < d := div_pos (mul_pos hpos hε) (by norm_num)
    obtain ⟨xs,hxs⟩ := Q.g.cut_surj (u := x)
      (show x ≤ Q.b.g.tgt.full by rw [← Q.b.eta_tgt]; exact hx)
    obtain ⟨ys,hys,hclear⟩ := (hp.mul hq).wit_iff.mp h
    have la : P.g.Cut (fun i => (P.g.src i).full) P.base.full := by
      rw [show P.base = P.g.tgt from P.b.eta_tgt]
      exact .full _
    have close := ((la.mul hxs).dist hys).eventually_lt_const (show _ < d by rwa [dist_self])
    let Goal (i : ι) (z : W.G.Cut) := W.Clear (Q.n i) z ∧ δ.g.cut z ≤ (Q.g.src i).full ∧
      dist ((P.g.src i).full * δ.g.cut z) (δ.g.cut (ys i)) < 2 * d
    have ev : ∀ᶠ i in U, ∃ z, Goal i z := by
      filter_upwards [P.ae, P.b.eta_src, Q.ae, Q.b.eta_src, hxs.host, hclear, close]
        with i pa ep qa eq hj hy hd
      have ex : P.g.src i = δ.g.ob (W.η.ob (P.n i)) := ep.symm.trans pa.2
      have ey : Q.g.src i = δ.g.ob (W.η.ob (Q.n i)) := eq.symm.trans qa.2
      change dist ((P.g.src i).full * xs i) (δ.g.cut (ys i)) < d at hd
      rw [ex] at hd
      rw [ey] at hj
      obtain ⟨z,hz,hzd⟩ := close_cylinder δ pa.1 qa.1 hy hj hd
      refine ⟨z,hz,?_,by rwa [ex]⟩
      rw [ey]
      exact (δ.const_cut hz.reg.le).le_full
    let zs i := Classical.epsilon (Goal i)
    have hzs : ∀ᶠ i in U, Goal i (zs i) := ev.mono fun _ hi => Classical.epsilon_spec hi
    let z := Q.g.cut fun i => δ.g.cut (zs i)
    have lz : Q.g.Cut (fun i => δ.g.cut (zs i)) z := Q.g.cut_self (hzs.mono fun _ hi => hi.2.1)
    have hz := hq.wit_of_cut lz (hzs.mono fun _ hi => hi.1)
    refine ⟨z,hz,?_⟩
    have bound : dist (P.base.full * z) (P.base.full * x) ≤ 2 * d :=
      le_of_tendsto ((la.mul lz).dist hys) (hzs.mono fun _ hi => hi.2.2.le)
    rw [dist_comm, Cut.dist_mul_left le_rfl hx hz.le] at bound
    apply (mul_lt_mul_iff_right₀ hpos).mp
    exact lt_of_le_of_lt bound (by dsimp [d] at dpos ⊢; linarith only [dpos])

end OAI.NumberTheory.BSD.RADCOM.Diag
