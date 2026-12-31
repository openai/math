module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Fix
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Chair -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Step -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI

-- internal

/-!
# Polynomial estimates and correction [V L7, M7]

The poly costs are for the same evolution over one block and, in the
frozen case, also over any interval of length at most the period.
A smoothed splitting of a long (fixed-length) iterate is included in
the form of a high-tail estimate and a Bellman-type estimate.

The correction problem varies forcing or profile; pinning is by the
linearized short return.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
set_option synthInstance.maxSize 512
noncomputable section

-- begin internal

section
open scoped Accelerate FastAdditive BoardMemo
open Set Filter Topology Scale
open Source (Config)

variable {c : Config} {s : Stage} {K : Scale} {p q : ℋ (Play c)} {m : Bool}
variable [c.Ready]

/-! ## Stability transfer -/

theorem Pin.rescue_tiny (pin : Pin K p) (hp : Ev p.Host)
    {x : ℋ (Space c (work c))} {z : ℋ ℂ} (hz : Ev (‖z‖ ≤ 1))
    (hx : Tiny K (level c) (work c) (x.val - z • p.mon x.val)) : K.Negl x := by
  obtain ⟨M, hM, hm⟩ := pin
  refine (hM.mul_negl hx.norm).mono_norm ?_
  evt [hp, hm, hz]
  rw [← hp.mono_val work_working x]
  exact hm z hz x

open Chair in
theorem Pin.setup (pin : Pin K p) {C : Chair c 0} {F}
    (h : C.game.Model K p 0 F) : C.Setup K p F := by
  refine ⟨h, fun {y} _ hg => ?_⟩
  let x : ℋ (Seat c 0 (work c)) := dropSeat atHigh.1 y
  change K.Negl (C.J F atWork 0 x) at hg
  change K.Negl x
  have ha : K.Negl (Leaf.inc x.1) := by
    refine pin.rescue_tiny h.host_ev (z := 1) (Ev.all (by simp)) ?_
    refine (tiny_leaf.mpr hg.fst).congr ?_
    evt [h.jac atWork] with he
    have ez : C.control x.2 = 0 := by
      rw [← C.send, show x.2 = 0 by exact Subsingleton.elim _ _, map_zero, Drive.zero]
    rw [(he x).1, ez, one_smul]
    rfl
  have ha' : K.Negl x.1 := ha.mono_left (Ev.all le_rfl)
  exact ha'.prodMk (Negl.zero.congr (Ev.all (Subsingleton.elim _ _)))

/-- Pinning gives stability through the monad: test a hypothetical
guest eigenvector by boosting its regularity. -/
theorem Venue.stable (hp : Venue K s p m) (pin : Pin K p) (g : Guest K p m q) :
    Ev q.Stable := by
  have hq := (hp.transfer g).1
  suffices test : Ev (∀ z : ℂ, ‖z‖ ≤ 1 → ∀ x : Space c (work c),
      ‖x‖ = 1 → x.val ≠ z • q.mon x.val) by
    evt [hq.host_ev, test] with hq test
    refine hq.stable_iff_no_eigen.mpr fun z hz x he => ?_
    by_contra hx
    have hn := norm_pos_iff.mp (zero_lt_one.trans_le hz)
    let v := (‖x‖⁻¹ : ℂ) • x
    have e : v = z⁻¹ • q.mono (work c) v := by
      unfold v
      rw [map_smul, he, smul_comm z⁻¹, inv_smul_smul₀ hn]
    refine test z⁻¹ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz) v (norm_smul_inv_norm hx) ?_
    rw [← hq.mono_val work_working v]
    exact congrArg HScale.Space.val e
  simp only [Ne, Ev.forall_iff, Ev.imp_iff]
  intro z hz x hx he'
  have hm : Mild K (level c) (work c) x.val :=
    .bd (hx.mono fun hx => x.bd.mono hx.le) (K.const_bd _).modt

  have wk := work_working (c := c)
  have hi := workHi_working (c := c)
  have le : work c < workHi c := by costs c []
  have hhigh : Mild K (level c) (workHi c) x.val :=
    ((hq.contract_mon wk).smul hz).boost ((hq.contract_mon hi).smul hz)
      le.le hm.has (hm.lower (Nat.zero_le _))
      (.congr .zero (he'.mono fun e => (sub_eq_zero.mpr e).symm))
  have hd := hp.loss g hi hhigh le
  have hn : K.Negl x := by
    refine pin.rescue_tiny hp.host_ev hz
      ((hd.smul ((K.const_bd _).modt.mono_norm hz)).congr ?_)
    evt [he']
    rw [smul_sub, ← he']
  evt [hx, hn.norm.cv.eventually (gt_mem_nhds zero_lt_one)] with hx h
  exact h.ne hx

/-! ## Polynomial correction -/

namespace PolyHost

variable (hp : PolyHost K s p) (pin : Pin K p) {u : ℋ (Feed ℝ)} (hu : Retune K p u)
include hp pin hu

theorem repair :
    (∃ q, Corrected K s p u q) ∧
    (∀ q : ℋ (Play c), Edited K p u q → Corrected K s p u q) ∧
    (∀ q q' : ℋ (Play c), Edited K p u q → Edited K p u q' → Ev (q.Twin q')) := by
  have tw : Tweak K p false u :=
    ⟨hu.speed.mono fun h _ => h, hu.valid, hu.small⟩
  obtain ⟨B, hb, hb'⟩ := tw.drive hp.venue
  obtain ⟨x, hx, hx'⟩ := hb' B (Subset.refl _) _ le_rfl
  -- Solve a knob-free periodic problem.
  let C : Chair c 0 := ⟨Grid.empty c, s, false, B, 0, fun _ => Drive.zero false⟩
  let a : ℋ C.Ask := (x, 0)
  obtain ⟨F, h⟩ := (Chair.valid (C := C) hp.venue hb).model
  obtain ⟨f, g⟩ := (pin.setup h).solution
  have ha : K.Negl a := hx.prodMk Negl.zero

  have hf : Ev (a.1.send C.move = u - p.feed) :=
    hx'.mono fun h => eq_sub_iff_add_eq'.mpr h.symm
  have he : Ev (Cyl.Periodic (a.1.send C.move).force C.s.L) := by
    evt [hf, h.stage, h.host_ev, hu.echo] with hf hs hp he
    change p.toStage = C.s at hs
    rw [hf, ← hs]
    exact Function.Periodic.sub he hp.solves.periodic.force
  have feed : Ev (∀ w, p.feed + a.1.send C.move + C.control w = u) := by
    evt [hf]
    intro w
    rw [hf, show C.control w = 0 from rfl, add_zero, add_sub_cancel]
  have contest (q : ℋ (Play c)) (hq : Edited K p u q) : C.Contest K p a 0 q := by
    refine ⟨?_, Negl.zero, hq.close⟩
    evt [hq.stage, hq.feed, hq.candidate, feed] with hs hf hc feed
    exact ⟨hs, hf.trans (feed _).symm, hc, Subsingleton.elim _ _⟩

  have fix (q : ℋ (Play c)) (hq : Edited K p u q) : Corrected K s p u q := by
    have guest := g.guest ha (contest _ hq)
    obtain ⟨v, w⟩ := hp.venue.transfer guest
    exact ⟨hq, v.toPolyHost, hp.venue.stable pin guest, fun t => (w t).norm⟩
  refine ⟨?_, fix, fun _ _ hq hq' =>
    (g.twins ha (contest _ hq) (contest _ hq')).mono And.right⟩
  obtain ⟨q, hq⟩ := g.realize ha he
  exact ⟨q, fix q ⟨hq.trial.mono fun e => e.stage,
    hq.trial.mp (feed.mono fun hf e => e.feed.trans (hf _)),
    hq.trial.mono fun e => e.candidate, hq.path⟩⟩

end PolyHost

end

-- end internal

public section

open Set Filter
open Source (Config)

namespace PolyHost

variable {K : Scale} {s : Stage} {c : Config} [c.Ready]
  {p : ℋ (Play c)} (hp : PolyHost K s p)
include hp

theorem host : Ev p.Host := /-impl-/
  hp.host_ev

theorem state (t : ℋ ℝ) : K.Modt ((p.state t).norm (high c)) := /-impl-/
  (hp.prepare.state t).norm

theorem cost {B : Set (X 3)} (hB : Box B) {k : ℕ} (hk : Working c k) :
    ∃ M : ℋ ℝ, K.Modt M ∧ Ev (p.Cost false B k M) := /-impl-/
  hp.venue.cost hB hk

/-- Small term of the iterate splitting, by **input** cutoff. -/
theorem high_pass (free : Bool) {k : ℕ} (hk : Working c k)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ R : ℋ ℝ, K.Modt R ∧
      Ev (1 ≤ R ∧ (level c).Op k (level c) k
        (fun x => (p.prop free 0 p.L 0)^[n] (x - (level c).cut R x)) ε) := /-impl-/
  (hp.contract free hk).high_pass hε

theorem squeeze (free : Bool) {k : ℕ} (hk : Working c k)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ M : ℋ ℝ, K.Modt M ∧
      Ev (∀ x : State c, x.Has k →
        ((p.prop free 0 p.L 0)^[n] x).norm k ≤ ε * x.norm k + M * x.norm 0) := /-impl-/
  (hp.contract free hk).squeeze hε

variable (pin : Pin K p) {u : ℋ (Feed ℝ)} (hu : Retune K p u)
include pin hu

theorem correct : ∃ q : ℋ (Play c), Corrected K s p u q := /-impl-/
  (hp.repair pin hu).1

theorem corrected {q : ℋ (Play c)} (hq : Edited K p u q) :
    Corrected K s p u q := /-impl-/
  (hp.repair pin hu).2.1 _ hq

theorem unique {q q' : ℋ (Play c)} (hq : Edited K p u q) (hq' : Edited K p u q') :
    Ev (q.Twin q') := /-impl-/
  (hp.repair pin hu).2.2 _ _ hq hq'

end PolyHost
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
