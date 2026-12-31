module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Predict.Spec
import OAI.MathematicalPhysics.NewtonianGravity.One.Predict.Accuracy
import OAI.MathematicalPhysics.NewtonianGravity.NC.RawQ
import OAI.MathematicalPhysics.NewtonianGravity.IndexNC
import OAI.MathematicalPhysics.NewtonianGravity.Three.SettingNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.List
import OAI.MathematicalPhysics.NewtonianGravity.NC.Product
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary
import OAI.MathematicalPhysics.NewtonianGravity.Est

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Predict

open Set Filter NC
open Three (Dim Knobs)

section
variable {D : Dim} {r : ℕ} {d : Design D r}
variable {α β : Type} {C : Ctx α} {m : Mode}
variable {x : α → World d} {t : α → ℕ}

/-! ## Computable choices -/

section
variable {ι : Type} [Encode ι] [Encode β]

/-- Ability to predict in any NC context at these funds. -/
def Accessible (fund : World d → ι → ℕ) (ans : World d → ι → β) : Prop :=
  ∀ ⦃α : Type⦄ ⦃C : Ctx α⦄ ⦃x : α → World d⦄ ⦃i : α → ι⦄,
    Stock .nc C x (fun a => fund (x a) (i a)) → Runs .nc C i →
    Runs .nc C (fun a => ans (x a) (i a))

namespace Accessible
variable (fund : World d → ι → ℕ)

private def ticket (y : World d × ι) :=
  let t := fund y.1 y.2
  (t, y.1.bundle t, y.2)

-- Charge also for encoding size: no need here to prove length bounds
-- or impose any size restriction on indices.
private def all : Ctx (World d × ι) where
  n y := fund y.1 y.2 + (code (ticket fund y)).size
  inp y := code (ticket fund y)
  l := comap Prod.fst d.worlds
  small := IsPoly.self.mono (Eventually.of_forall fun _ => Nat.le_add_left ..)

variable {fund}

private lemma ticket_runs :
    Runs .nc (all fund) (ticket fund) :=
  Runs.of_encode Runs.inp

private lemma universal (enough : ∀ x i, x.n₀ ≤ fund x i) :
    Stock .nc (all fund) Prod.fst (fun y => fund y.1 y.2) where
  late := tendsto_comap
  poly := IsPoly.self.mono (Eventually.of_forall fun _ => Nat.le_add_right ..)
  funds := ticket_runs.fst
  data := ticket_runs.snd.fst
  rich := Eventually.of_forall fun _ => enough ..

private lemma feed_ticket {g : World d × ι → β} (hg : Runs .nc (all fund) g)
    {i : α → ι} (s : Stock m C x (fun a => fund (x a) (i a))) (hi : Runs m C i) :
    Runs m C (fun a => g (x a, i a)) := by
  have tk : Runs m C (fun a => ticket fund (x a, i a)) := s.funds.pair (s.data.pair hi)
  exact hg.feed (p := fun a => (x a, i a)) (tendsto_comap_iff.mpr s.late) (s.poly.add tk.small)
    (s.funds.add tk.encode.size) tk.encode

/-- To make an accessible choice satisfying some criterion eventually,
it suffices to have computations satisfying that criterion. -/
lemma choose (good : World d → ι → β → Prop)
    (enough : ∀ x i, x.n₀ ≤ fund x i)
    (step : ∀ {α : Type} {C : Ctx α} {x : α → World d} {i : α → ι},
      Stock .nc C x (fun a => fund (x a) (i a)) → Runs .nc C i →
      ∃ g, Runs .nc C g ∧ ∀ᶠ a in C.l, good (x a) (i a) (g a)) :
    ∃ ans, Accessible fund ans ∧ ∀ᶠ x in d.worlds, ∀ i, good x i (ans x i) := by
  obtain ⟨g, hg, h⟩ := step (i := Prod.snd) (universal enough) ticket_runs.snd.snd
  exact ⟨fun x i => g (x, i), fun _ _ _ _ s hi => feed_ticket hg s hi,
    (eventually_comap.mp h).mono fun x h i => h (x, i) rfl⟩

variable {ans : World d → ι → β}

/-- Runtime access in any mode. -/
lemma play (h : Accessible fund ans) (enough : ∀ x i, x.n₀ ≤ fund x i)
    {i : α → ι} (s : Stock m C x (fun a => fund (x a) (i a))) (hi : Runs m C i) :
    Runs m C (fun a => ans (x a) (i a)) :=
  feed_ticket (h (i := Prod.snd) (universal enough) ticket_runs.snd.snd) s hi

/-- Same data, same answer. -/
lemma invariant (h : Accessible fund ans) (enough : ∀ x i, x.n₀ ≤ fund x i) :
    ∃ T ∈ d.worlds, ∀ ⦃x⦄, x ∈ T → ∀ ⦃y⦄, y ∈ T → ∀ i,
      fund x i = fund y i →
      x.bundle (fund x i) = y.bundle (fund x i) →
      ans x i = ans y i := by
  obtain ⟨S, hS, eq⟩ := (h (i := Prod.snd) (universal enough) ticket_runs.snd.snd).local
  have event : ∀ᶠ x in d.worlds, ∀ i, (x, i) ∈ S :=
    (eventually_comap.mp (show ∀ᶠ y in (all fund).l, y ∈ S from hS)).mono
      fun x h i => h (x, i) rfl
  refine ⟨_, event, ?_⟩
  intro x hx y hy i e b
  have tk : ticket fund (x, i) = ticket fund (y, i) := by
    dsimp only [ticket]
    rw [b, e]
  have en : (all fund).n (x, i) = (all fund).n (y, i) :=
    congrArg₂ Nat.add e (congrArg (fun t => (code t).size) tk)
  exact eq (x, i) (hx i) (y, i) (hy i) en (congrArg code tk)

end Accessible
end

/-! ## Spending stock -/

def Design.depth (d : Design D r) (t : ℕ) := 8 * d.H * t

namespace Stock
variable (s : Stock m C x t)
include s

lemma lift {E : Ctx β} {p : β → α} (e : Ext C E p) :
    Stock m E (fun b => x (p b)) (fun b => t (p b)) :=
  ⟨s.late.comp e.tendsto, e.poly s.poly, s.funds.lift e, s.data.lift e, e.tendsto.eventually s.rich⟩

lemma ready : ∀ᶠ a in C.l, (x a).Ready := s.late.eventually d.ready

lemma theme : ∀ᶠ a in C.l, (x a).song.toTheme = d.t := s.late.eventually d.theme

lemma center_poly : C.Poly (fun a => (x a).n₀) := s.poly.mono s.rich

lemma known :
    Song.Known m C (fun a => (x a).song) (fun a => d.depth (t a)) where
  runs_c := s.data.snd.fst
  poly_c := s.center_poly.mono (s.ready.mono fun _ h => (x _).fit_depth h.step 0)
  runs_depth := (Runs.const _).mul s.funds
  poly_depth := (IsPoly.const _).mul s.poly
  runs_take := s.data.snd.snd.snd.fst

lemma prog : Runs m C (fun a => (x a).prog) := s.data.fst

lemma seed : Runs m C (fun a => (x a).seed) := s.data.snd.snd.fst

lemma store : Runs m C (fun a => (x a).store (5000 * t a)) := s.data.snd.snd.snd.snd

omit s in
lemma of_known (h : Song.Known m C (fun a => (x a).song) (fun a => d.depth (t a)))
    (late : Tendsto x C.l d.worlds) (prog : Runs m C (fun a => (x a).prog))
    (seed : Runs m C (fun a => (x a).seed))
    (fund : Runs m C t) (poly : C.Poly t)
    (rich : ∀ᶠ a in C.l, (x a).n₀ ≤ t a)
    (store : Runs m C (fun a => (x a).store (5000 * t a))) :
    Stock m C x t :=
  ⟨late, poly, fund, prog.pair (h.runs_c.pair (seed.pair (h.runs_take.pair store))), rich⟩

lemma trim {u} (fund : Runs m C u)
    (rich : ∀ᶠ a in C.l, (x a).n₀ ≤ u a)
    (le : ∀ᶠ a in C.l, u a ≤ t a) :
    Stock m C x u := by
  have cut := s.known.mono ((Runs.const (8 * d.H)).mul fund)
    (le.mono fun _ h => Nat.mul_le_mul_left _ h)
  refine of_known cut s.late s.prog s.seed fund (s.poly.mono le) rich ?_
  have cost : Runs m C (fun a => 5000 * u a + 1) := by nc
  refine (s.store.take cost).congr (le.mono fun a h => ?_)
  rw [World.store, World.store, ← List.map_take, List.take_range,
    min_eq_left (Nat.succ_le_succ (Nat.mul_le_mul_left _ h))]

variable {i : α → ℤ}

lemma n (hi : Runs m C i) : Runs m C (fun a => (x a).song.n (i a)) :=
  s.known.n s.theme hi

lemma center : Runs m C (fun a => (x a).n₀) := s.n (Runs.const 0)

lemma central : Stock m C x (fun a => (x a).n₀) :=
  s.trim s.center (Eventually.of_forall fun _ => le_rfl) s.rich

lemma low (hi : Runs m C i) : Runs m C (fun a => (x a).low (i a)) :=
  d.k.runs_yawBits (s.n hi)

lemma stage (hi : Runs m C i) : Runs m C (fun a => (x a).stage (i a)) := by
  unfold World.stage
  nc [s.n hi, s.center]

lemma yawBudget (hi : Runs m C i) : Runs m C (fun a => (x a).yawBudget (i a)) := by
  unfold World.yawBudget
  nc [s.center, s.low hi]

lemma high {e} (he : Runs m C e) : Runs m C (fun a => (x a).high (e a)) :=
  s.n he.near

lemma n_poly (le : ∀ᶠ a in C.l, (i a).natAbs ≤ d.depth (t a)) :
    C.Poly (fun a => (x a).song.n (i a)) := by
  have l : C.Poly (fun a => (x a).song.l) :=
    (IsPoly.const d.t.l).mono (s.theme.mono fun _ h => (congrArg Theme.l h).le)
  exact l.mul (s.known.poly_c.add (s.known.poly_depth.mono le))

lemma low_poly (le : ∀ᶠ a in C.l, (i a).natAbs ≤ d.depth (t a)) :
    C.Poly (fun a => (x a).low (i a)) :=
  d.k.poly_yawBits (s.n_poly le)

end Stock

/-! ## Floors and local calls -/

lemma access {k : ℕ} [Encode β] [Inhabited β] {f : α → Fin k → β}
    (hf : Runs m C (fun a => List.ofFn (f a))) {i} (hi : Runs m C i) :
    Runs m C (fun a => f a (i a)) := by
  refine (hf.getElem!_list hi.finVal).congr (Eventually.of_forall fun a => ?_)
  rw [getElem!_pos _ _ (by rw [List.length_ofFn]; exact (i a).isLt), List.getElem_ofFn]

lemma bit_power (hc : Runs m C (fun a => (x a).n₀)) (pc : C.Poly (fun a => (x a).n₀))
    {u} (hu : Runs m C u) (pu : C.Poly u) :
    RunsQ m C (fun a => 2 ^ (x a).bits (u a)) := by
  unfold World.bits World.vault
  nc

namespace Stock
variable (s : Stock m C x t)
include s

lemma mass_q {u} (hu : Runs m C u) (le : ∀ᶠ a in C.l, u a ≤ 5000 * t a)
    {i} (hi : Runs m C i) :
    RunsQ m C (fun a => (x a).mass (u a) (i a)) := by
  have list : Runs m C (fun a => List.ofFn ((x a).floors (u a))) := by
    refine (s.store.getElem!_list hu).congr (le.mono fun a h => ?_)
    unfold World.store
    rw [getElem!_pos _ _ ?_, List.getElem_map, List.getElem_range]
    rw [List.length_map, List.length_range]; exact Nat.lt_succ_of_le h
  have pu := ((IsPoly.const 5000).mul s.poly).mono le
  unfold World.mass
  nc [access list hi, bit_power s.center s.center_poly hu pu]

lemma mass {u} (hu : Runs m C u) (le : ∀ᶠ a in C.l, u a ≤ 5000 * t a) :
    RunsR m C (fun a => (x a).mass (u a)) :=
  RunsR.pi fun i => (s.mass_q hu le (Runs.const i)).runsR

end Stock

namespace Stock
variable (s : Stock .nc C x t)
include s

lemma can :
    d.M.CanPlay d.m d.δ C (fun a => (x a).song) (fun a => d.depth (t a)) :=
  d.playable (d.tendsto_song.comp s.late) s.known

variable {i : α → ℤ} (hi : Runs .nc C i)
variable (in_depth : ∀ᶠ a in C.l, (i a).natAbs ≤ d.depth (t a))
include hi in_depth

lemma site : Runs .nc C (fun a => d.M.site (x a).song (i a)) :=
  (s.can.command hi in_depth).fst

lemma header : Runs .nc C (fun a => (x a).header (i a)) := by
  have cmd := s.can.command hi in_depth
  exact Three.Header.runs_mk cmd.snd.fst cmd.snd.snd.fst s.prog
    (cmd.fst.finite d.M.microcode)
    ((s.known.msg (by nc) in_depth).pair
      (s.known.runs_c.pair (hi.pair (s.seed.pair (cmd.fst.pair cmd.snd.snd.snd))))).encode

lemma coarse : RunsR .nc C (fun a => (x a).coarse (i a)) := by
  refine RunsR.pi (fun b => RunsR.switch (x := fun a j =>
    (d.M.rule j).coarse ((x a).song.n (i a)) ((x a).header (i a)) b)
    (fun j => ?_) (s.site hi in_depth))
  exact (d.valid.place j).runs_coarse (s.n_poly in_depth) (s.n hi) (s.header hi in_depth)
    (Runs.const _)

variable (pay : ∀ᶠ a in C.l, (x a).low (i a) ≤ 5000 * t a)
include pay

lemma setting {yaw} (hy : Runs .nc C yaw) :
    Runs .nc C (fun a => (x a).setting (i a) (yaw a)) := by
  let bits a := d.k.massBits ((x a).song.n (i a))
  have factor : RunsQ .nc C (fun a => 2 ^ bits a) := by
    unfold bits
    nc [s.n_poly in_depth, s.n hi]
  let f (a : α) : Mass (Fin 3) := fun j =>
    (x a).mass ((x a).low (i a)) (d.M.triple (d.M.site (x a).song (i a)) j)
  have m j : RunsQ .nc C (fun a => f a j) :=
    s.mass_q (s.low hi) pay ((s.site hi in_depth).finite (fun r => d.M.triple r j))
  have total : RunsQ .nc C (fun a => (f a).total) := by
    simp only [Mass.total, Mass.weight, Fin.sum_univ_three]
    nc
  have digit j : Runs .nc C (fun a => ⌊2 ^ bits a * (f a j / (f a).total)⌋₊) := by nc
  have turn : Runs .nc C (fun a => yaw a % 2 ^ (x a).low (i a)) := by
    nc [s.low hi, s.low_poly in_depth]
  exact Three.Setting.runs_mk (s.header hi in_depth) (digit 0) (digit 1) turn

lemma full (y : α → Trial) (hy : Runs .nc C (fun a => y a (i a))) :
    RunsR .nc C (fun a => (x a).full (y a) (i a)) := by
  refine RunsR.pi (fun b => RunsR.switch (x := fun a j =>
    (d.M.rule j).full ((x a).song.n (i a)) ((x a).setting (i a) (y a (i a))) b)
    (fun j => ?_) (s.site hi in_depth))
  exact (d.valid.place j).runs_full (s.n_poly in_depth) (s.n hi)
    (s.setting hi in_depth pay hy) (Runs.const _)

end Stock

/-! ## Funding a basic call -/

/-- Stock, a call budget u which it covers, and access to all yaw values
relevant at that budget. -/
structure Purse (C : Ctx α) (x : α → World d) (t : α → ℕ) (y : α → Trial) (u : α → ℕ) : Prop
    extends Stock .nc C x t where
  budget : Runs .nc C u
  covers : ∀ᶠ a in C.l, u a ≤ 4 * t a
  yaw_access {β : Type} {E : Ctx β} {p : β → α} {i} : Ext C E p → Runs .nc E i →
    (∀ᶠ a in E.l, (x (p a)).low (i a) ≤ 1000 * u (p a)) →
    Runs .nc E (fun a => y (p a) (i a))

structure Box (C : Ctx α) (p : α → Duo) : Prop where
  run : RunsR .nc C p
  bound : ∀ᶠ a in C.l, ‖p a‖ ≤ 1

lemma Box.lift {p} (h : Box C p) {E : Ctx β} {g : β → α} (e : Ext C E g) :
    Box E (fun a => p (g a)) :=
  ⟨h.run.lift e, e.tendsto.eventually h.bound⟩

variable {p : α → Duo} {y : α → Trial} {u : α → ℕ}

namespace Purse
variable (h : Purse C x t y u)
include h

lemma lift {E : Ctx β} {g : β → α} (e : Ext C E g) :
    Purse E (fun a => x (g a)) (fun a => t (g a)) (fun a => y (g a)) (fun a => u (g a)) :=
  ⟨h.toStock.lift e, h.budget.lift e, e.tendsto.eventually h.covers,
    fun f => h.yaw_access (e.trans f)⟩

lemma budget_poly : C.Poly u := ((IsPoly.const 4).mul h.poly).mono h.covers

lemma budget_mass : RunsR .nc C (fun a => (x a).mass (u a)) :=
  h.mass h.budget (h.covers.mono fun _ le => le.trans (Nat.mul_le_mul_right _ (by decide)))

lemma wide {i} (hi : Runs .nc C i)
    (le : ∀ᶠ a in C.l, (i a).natAbs ≤ d.depth (t a)) :
    RunsR .nc C (fun a => (x a).wide (u a) (y a) (i a)) := by
  have test : Runs .nc C (fun a => (x a).low (i a) ≤ 1000 * u a) := by nc [h.low hi, h.budget]
  apply RunsR.cases test
  · let S := {a | (x a).low (i a) ≤ 1000 * u a}
    have e := Ext.on C S
    have fit : ∀ᶠ a in (C.on S).l, (x a).low (i a) ≤ 1000 * u a :=
      (C.eventually_on).mpr (Eventually.of_forall fun _ h => h)
    have pay := (C.eventually_on (s := S) (p := fun a => (x a).low (i a) ≤ 5000 * t a)).mpr
      (h.covers.mono fun _ cov fit =>
        le_trans fit ((Nat.mul_le_mul_left _ cov).trans (by
          rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide))))
    have ia := hi.lift e
    exact ((h.toStock.lift e).full ia (e.tendsto.eventually le) pay y
      (h.yaw_access e ia fit)).congr (fit.mono fun _ fit => (ite_eq_left fit).symm)
  · refine ((h.coarse hi le).lift (Ext.on C _)).congr ?_
    exact C.eventually_on.mpr (Eventually.of_forall fun _ miss => (ite_eq_right miss).symm)

variable (hp : Box C p)
include hp

lemma step {e : α → Edge} (he : Runs .nc C e)
    (le : ∀ᶠ a in C.l, (e a).i + 1 ≤ d.depth (t a))
    {z} (hz : RunsR .nc C z) :
    let argLocal a :=
      arg (e a) ((x a).mass (u a)) ((x a).wide (u a) (y a)) (p a) (z a)
    RunsR .nc C (fun a => d.M.inc (x a).song (e a) (argLocal a)) ∧
    RunsR .nc C (fun a => d.M.longitude (x a).song (e a) (argLocal a)) := by
  intro l
  have near := h.wide he.near (le.mono fun _ le =>
    by rw [Edge.natAbs_near]; exact Nat.le_of_lt le)
  have far := h.wide he.far (le.mono fun _ le => by rwa [Edge.natAbs_far])
  exact h.can.step he ((h.budget_mass.pair (near.pair far)).pair (hp.run.pair hz)) le
    ((h.ready.and hp.bound).mono fun _ ok => ok.1.adm _ _ _ ok.2 _)

/-- Arbitrary fixed number of finite Green iterations. -/
lemma iterations (k : ℕ) {s i} (hs : Runs .nc C s) (hi : Runs .nc C i) :
    RunsR .nc C (fun a => Green.approx (d.M.U (x a).song (s a))
      (d.M.increments (x a).song ((x a).mass (u a)) ((x a).wide (u a) (y a)) (p a) (s a))
      (d.H * u a) k (i a)) := by
  induction k generalizing α with
  | zero => exact RunsR.zero
  | succ k ih =>
    simp only [Green.approx_succ, Green.finiteUpdate]
    apply RunsR.sum_range
    · nc [h.budget]
    · exact ((IsPoly.const d.H).mul h.budget_poly).mono
        (Eventually.of_forall fun _ => Nat.sub_le ..)
    intro β E g ex k' hk lt
    have f := h.lift ex
    have s' := hs.lift ex
    have i' := hi.lift ex
    have j := i'.add hk
    have le : ∀ᶠ a in E.l, i (g a) + k' a + 1 ≤ d.depth (t (g a)) := by
      filter_upwards [lt, f.covers] with a lt cov
      refine le_trans (Nat.lt_sub_iff_add_lt'.mp lt) ((Nat.mul_le_mul_left d.H cov).trans ?_)
      rw [← Nat.mul_assoc, Nat.mul_comm d.H]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    have ratio := f.can.ratio (s'.mkEdge i') j (le.mono fun _ h => ⟨Nat.le_add_right .., h⟩)
    have hp' := hp.lift ex
    have z := ih f hp' s' (j.add (Runs.const 1))
    have inc := (f.step hp' (s'.mkEdge j) le z).1
    exact inc.fst.pair (ratio.real_mul inc.snd)

lemma basic {s i} (hs : Runs .nc C s) (hi : Runs .nc C i) :
    RunsR .nc C (fun a => (x a).basic (u a) (y a) (p a) (s a) (i a)) :=
  h.iterations hp d.H hs hi

lemma ask {e} (he : Runs .nc C e) :
    RunsR .nc C (fun a => (x a).ask (u a) (y a) (p a) (e a)) :=
  h.basic hp he.edge_side (he.edge_i.add (Runs.const _))

end Purse

/-! ## Yaw and pose oracles -/

lemma World.Ready.yaw_depth {w : World d} (r₀ : w.Ready) (i) {t}
    (le : w.yawBudget i ≤ 4 * t) :
    i.natAbs + 1 ≤ d.depth t := by
  have lt : i.natAbs + 1 ≤ w.song.n i := by
    have : 1 ≤ w.song.c := le_trans (by decide) r₀.big
    rw [Nat.add_comm]
    exact (Nat.add_le_add_right this _).trans (w.fit_depth r₀.step i)
  refine (lt.trans (w.n_le_H_yaw i)).trans ((Nat.mul_le_mul_left _ le).trans ?_)
  rw [← Nat.mul_assoc, Nat.mul_comm d.H]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

lemma Stock.depth_pos (s : Stock m C x t) :
    ∀ᶠ a in C.l, 1 ≤ d.depth (t a) := by
  filter_upwards [s.ready, s.rich] with a h rich
  exact Nat.mul_pos (Nat.mul_pos (by decide) d.H_pos) (h.n₀_pos.trans_le rich)

lemma Purse.yaw {i}
    (h : Purse C x t y (fun a => (x a).yawBudget (i a))) (hi : Runs .nc C i) (hp : Box C p) :
    RunsR .nc C (fun a => (x a).yaw (y a) (p a) (i a)) := by
  have le s : ∀ᶠ a in C.l, (edgeAt (i a) s).i + 1 ≤ d.depth (t a) := by
    filter_upwards [h.ready, h.covers] with a r cov
    exact (Nat.succ_le_succ (edgeAt_i_le ..)).trans (r.yaw_depth _ cov)
  have lam s :=
    let e := hi.edgeAt (Runs.const s)
    (h.step hp e (le s) (h.ask hp e)).2.apply s
  exact (lam .future).sub (lam .past)

namespace Tri

lemma run_clamp {z} (hz : RunsR m C z) :
    RunsR m C (fun a => clamp (z a)) := by
  exact (hz.min RunsQ.one.runsR).max RunsQ.one.runsR.neg

private lemma run_turn {d : α → Duo → Duo}
    (hd : ∀ {u}, Box C u → RunsR .nc C (fun a => d a (u a))) (hp : Box C p) :
    RunsR .nc C (fun a => turn (d a) (p a)) := by
  let q a := clamp ((p a).1 - (d a (p a)).1)
  have q' := run_clamp (hp.run.fst.sub (hd hp).fst)
  let f a u := (d a (q a, u)).2
  have eval {u} (hu : RunsR .nc C u) (le : ∀ᶠ a in C.l, |u a| ≤ 1) :
      RunsR .nc C (fun a => f a (u a)) :=
    (hd ⟨q'.pair hu, le.mono fun _ h => max_le (abs_clamp _) h⟩).snd
  have z := eval RunsR.zero (Eventually.of_forall fun _ => by norm_num)
  have o := eval RunsQ.one.runsR (Eventually.of_forall fun _ => by norm_num)
  have v := eval hp.run.snd (hp.bound.mono fun _ h => (max_le_iff.mp h).2)
  have dn : RunsR .nc C (fun a => den (f a)) := (o.sub z).max RunsQ.one.runsR
  have inv := dn.real_inv ((Guarded.const zero_lt_one).mono
    (Eventually.of_forall fun _ => (den_ge_one _).trans (le_abs_self _)))
  simp only [turn, vertical, div_eq_mul_inv]
  exact q'.pair (run_clamp (((dn.real_mul hp.run.snd).sub v).real_mul inv))

lemma run_approx {d : α → Duo → Duo}
    (hd : ∀ {u}, Box C u → RunsR .nc C (fun a => d a (u a))) (k : ℕ) :
    Box C (fun a => approx (d a) k) := by
  refine ⟨?_, Eventually.of_forall fun _ => approx_box _ _⟩
  induction k with
  | zero => exact RunsR.zero
  | succ k ih =>
    simp only [approx_succ]
    exact run_turn hd ⟨ih, Eventually.of_forall fun _ => approx_box _ _⟩

end Tri

lemma Purse.pose (h : Purse C x t y (fun a => (x a).n₀)) :
    Box C (fun a => (x a).pose (y a)) := by
  unfold World.pose
  refine Tri.run_approx (fun hp => ?_) d.H
  exact h.can.center (h.budget_mass.pair (hp.run.pair
    (RunsR.pi fun s => h.basic hp (Runs.const s) (Runs.const 0)))) h.depth_pos
    ((h.ready.and hp.bound).mono fun _ ok => ok.1.center _ ok.2 _)

end

section
variable {D : Dim} {r : ℕ} {d : Design D r}
variable {α : Type} {C : Ctx α} {m : Mode}
variable {x : α → World d} {t : α → ℕ}

/-! ## Building a plan -/

namespace Build

abbrev central (x : World d) (_ : α) := x.n₀

abbrev CanYaw (y : World d → Trial) := Accessible central y

abbrev CanPose (p : World d → RWord) :=
  Accessible central (fun x (_ : Unit) => p x)

/-- Pose argument available in any stock. -/
def Paid (p : World d → Duo) : Prop :=
  ∀ ⦃α : Type⦄ ⦃C : Ctx α⦄ ⦃x : α → World d⦄ ⦃t⦄, Stock .nc C x t →
    Box C (fun a => p (x a))

variable {y : World d → Trial}

lemma paid_word {p : World d → RWord} (hp : CanPose p) : Paid (fun w => unpose (p w)) := by
  intro _ _ _ _ s
  have word := hp (i := fun _ => ()) s.central (Runs.const _)
  have pose := RunsR.unword (X := Duo) word
  exact ⟨(Tri.run_clamp pose.fst).pair (Tri.run_clamp pose.snd),
    Eventually.of_forall fun _ => unpose_box _⟩

lemma purse (hy : CanYaw y) (s : Stock .nc C x t)
    {u} (hu : Runs .nc C u) (small : ∀ᶠ a in C.l, u a ≤ 4 * t a) :
    Purse C x t (fun a => y (x a)) u :=
  ⟨s, hu, small, fun e hi _ => hy (s.lift e).central hi⟩

lemma paid_pose (hy : CanYaw y) : Paid (fun w => w.pose (y w)) :=
  fun _ _ _ _ s => (purse hy s s.center
    (s.rich.mono fun _ le => le.trans (Nat.le_mul_of_pos_left _ (by decide)))).pose

lemma rounded {i : α → ℤ} (low : Runs .nc C (fun a => (x a).low (i a)))
    (poly : C.Poly (fun a => (x a).low (i a))) {θ : α → ℝ} (h : RunsR .nc C θ) :
    ∃ z, Runs .nc C z ∧ ∀ᶠ a in C.l, (x a).Points (i a) (z a) (θ a) := by
  have value : RunsR .nc C (fun a => θ a * 2 ^ (x a).low (i a) / (2 * Real.pi)) :=
    RunsR.div_const (by nc) (by nc)
  obtain ⟨k, hk, close⟩ := value.intNear
  refine ⟨fun a => (k a % ((2 ^ (x a).low (i a) : ℕ) : ℤ)).toNat, by nc, ?_⟩
  filter_upwards [close] with a e
  apply World.round_yaw
  rw [abs_sub_comm]
  exact e.trans (by est)

/-- Round yaw commands within budget, in a consistent way at fixed funds
 per index. This step will be used at all early stages and again for the
 entire tail. -/
lemma commands {fund : World d → ℤ → ℕ} (rich : ∀ w i, w.n₀ ≤ fund w i) (hy : CanYaw y)
    {p} (hp : Paid p) :
    ∃ z, Accessible fund z ∧ ∀ᶠ w in d.worlds, ∀ i, w.yawBudget i ≤ 4 * fund w i →
      w.Points i (z w i) (w.yaw (y w) (p w) i) := by
  refine Accessible.choose (fun w i z => _ → w.Points i z _) rich ?_
  intro α C x i s hi
  let j a := if (x a).yawBudget (i a) ≤ 4 * fund (x a) (i a) then i a else 0
  have hj : Runs .nc C j := by unfold j; nc [s.yawBudget hi, s.funds]
  have small : ∀ᶠ a in C.l, (x a).yawBudget (j a) ≤ 4 * fund (x a) (i a) := by
    refine Eventually.of_forall fun a => ?_
    unfold j; split
    · assumption
    · exact ((x a).yaw_le 0).trans ((rich _ _).trans (Nat.le_mul_of_pos_left _ (by decide)))
  have yaw := (purse hy s (s.yawBudget hj) small).yaw hj (hp s)
  have poly := s.low_poly (i := j) ((s.ready.and small).mono fun _ h => (Nat.le_succ _).trans
    (h.1.yaw_depth _ h.2))
  obtain ⟨z, hz, ok⟩ := rounded (s.low hj) poly yaw
  exact ⟨z, hz, ok.mono fun a ok cover => (show j a = i a from ite_eq_left cover) ▸ ok⟩

/-- Inductively build early stages. -/
lemma through (j : ℕ) (le : j ≤ d.stages) :
    ∃ y, CanYaw y ∧ ∀ᶠ w in d.worlds, w.Early j (y w) := by
  induction j with
  | zero =>
    exact ⟨fun _ _ => 0, fun _ _ _ _ _ _ => Runs.const _,
      Eventually.of_forall fun _ _ h => False.elim ((Nat.not_lt_zero _) h)⟩
  | succ j ih =>
    obtain ⟨y, hy, ok⟩ := ih (Nat.le_of_lt le)
    obtain ⟨z, hz, new⟩ := commands (fund := central) (fun _ _ => le_rfl) hy (paid_pose hy)
    refine ⟨fun w i => if w.stage i = j then z w i else y w i, ?_, ?_⟩
    · intro _ _ _ _ s hi
      nc [hz s hi, hy s hi, s.stage hi]
    · filter_upwards [d.ready, ok, new] with w r old upd
      refine old.succ (fun _ h => ite_eq_right h.ne) (fun i e => ?_)
      rw [ite_eq_left e]
      exact upd i (r.early_budget (e.trans_lt le))

lemma approximate {z : α → Duo} (hz : RunsR .nc C z) {f} (poly : C.Poly f) :
    ∃ w, Runs .nc C w ∧ ∀ᶠ a in C.l, dist (z a) (unword Duo (w a)) ≤ ((2 : ℝ) ^ f a)⁻¹ := by
  obtain ⟨k, le⟩ := poly
  obtain ⟨w, hw, h⟩ := hz k
  exact ⟨w, hw, (h.and le).mono fun _ h => h.1.trans
    (inv_anti₀ (pow_pos zero_lt_two _) (pow_le_pow_right₀ one_le_two h.2))⟩

lemma freeze (hy : CanYaw y) :
    ∃ p, CanPose p ∧ ∀ᶠ w in d.worlds,
      ‖unpose (p w) - w.pose (y w)‖ ≤ ((2 : ℝ) ^ (10 * w.n₀))⁻¹ := by
  obtain ⟨g, hg, ok⟩ := Accessible.choose (fund := central)
    (fun w (_ : Unit) b => dist (w.pose (y w)) (unword Duo b) ≤ ((2 : ℝ) ^ (10 * w.n₀))⁻¹)
    (fun _ _ => le_rfl) (fun s _ => approximate (paid_pose hy s).run
      ((IsPoly.const 10).mul s.center_poly))
  refine ⟨fun w => g w (), ?_, ok.mono fun w h =>
    (unpose_error _ (w.pose_box _)).trans (h ())⟩
  exact fun _ _ _ _ s _ => hg (i := fun _ => ()) s (Runs.const _)

/-- Final yaw commands, after freeze. -/
lemma finish (hy : CanYaw y) {p : World d → Duo} (hp : Paid p) :
    ∃ Y, Accessible World.yawBudget Y ∧ ∀ᶠ w in d.worlds,
      w.Agrees d.stages (Y w) (y w) ∧
      ∀ i, d.stages ≤ w.stage i → w.Points i (Y w i) (w.yaw (y w) (p w) i) := by
  obtain ⟨z, hz, h⟩ := commands (fund := World.yawBudget) (fun _ _ => le_max_left ..) hy hp
  refine ⟨fun w i => if w.stage i < d.stages then y w i else z w i, ?_, ?_⟩
  · intro _ _ _ _ s hi
    nc [s.stage hi, hy s.central hi, hz s hi]
  · filter_upwards [h] with w ok
    refine ⟨fun _ lt => ite_eq_left lt, fun i ge => ?_⟩
    rw [ite_eq_right (not_lt.mpr ge)]
    exact ok i (Nat.le_mul_of_pos_left _ (by decide))

lemma request (hy : Accessible World.yawBudget y) (s : Stock .nc C x t)
    {i} (hi : Runs .nc C i) (le : ∀ᶠ a in C.l, (x a).low (i a) ≤ t a) :
    Runs .nc C (fun a => y (x a) (i a)) :=
  hy (s.trim (s.yawBudget hi) (Eventually.of_forall fun _ => le_max_left ..)
    ((s.rich.and le).mono fun _ h => max_le h.1 h.2)) hi

abbrev expense (w : World d) (e : Edge) := w.cost e.src

lemma cost_rich (w : World d) (i) : w.n₀ ≤ w.cost i :=
  (w.n₀_le _).trans (Nat.le_mul_of_pos_left _ (by decide))

/-- Final states: high budget calls with access to ready commands. -/
lemma far (hy : Accessible World.yawBudget y) {p : World d → Duo} (hp : Paid p) :
    ∃ f, Accessible expense f ∧ ∀ᶠ w in d.worlds, ∀ e,
      dist (w.ask (w.high e) (y w) (p w) e) (unword Duo (f w e)) ≤
        ((2 : ℝ) ^ (10 * w.high e))⁻¹ := by
  refine Accessible.choose (fun w e f => dist _ (unword Duo f) ≤ _)
    (fun w e => cost_rich w e.src) ?_
  intro α C x e s he
  let u a := (x a).high (e a)
  have bill a : 1000 * u a ≤ expense (x a) (e a) :=
    Nat.mul_le_mul_left _ ((x a).high_le .future)
  have purse : Purse C x (fun a => expense (x a) (e a)) (fun a => y (x a)) u := {
    toStock := s
    budget := s.high he
    covers := Eventually.of_forall fun a => (Nat.le_mul_of_pos_left _ (by decide)).trans
      ((bill a).trans (Nat.le_mul_of_pos_left _ (by decide)))
    yaw_access := fun g hi le => request hy (s.lift g) hi
      (le.mono fun _ h => h.trans (bill _))
  }
  exact approximate (purse.ask (hp s) he) ((IsPoly.const 10).mul purse.budget_poly)

lemma stamp (P : Plan d) (hy : Accessible World.yawBudget P.yaw)
    (hf : Accessible expense P.far) :
    Accessible World.cost P.stamp := by
  intro α C x i s hi
  have le a : (x a).yawBudget (i a) ≤ (x a).cost (i a) :=
    ((x a).yaw_le _).trans (Nat.le_mul_of_pos_left _ (by decide))
  have low a : (x a).low (i a) ≤ (x a).cost (i a) :=
    (le_max_right ..).trans (le a)
  have depth := s.ready.mono (fun a h => (Nat.le_succ _).trans
    (h.yaw_depth _ ((le a).trans (Nat.le_mul_of_pos_left _ (by decide)))))
  have far := hf (i := fun a => edge (i a)) (x := x) (by simpa only [expense, src_edge]) hi.edge
  exact (s.setting hi depth (Eventually.of_forall fun a =>
    (low a).trans (Nat.le_mul_of_pos_left _ (by decide)))
    (request hy s hi (Eventually.of_forall low))).pair far

lemma feasible (d : Design D r) : ∃ P : Plan d, P.Feasible := by
  obtain ⟨y, hy, early⟩ := through d.stages le_rfl
  obtain ⟨p, hp, pose⟩ := freeze hy
  obtain ⟨Y, hY, tail⟩ := finish hy (paid_word hp)
  obtain ⟨f, hf, state⟩ := far hY (paid_word hp)
  let P : Plan d := ⟨p, Y, f⟩
  refine ⟨P, ?_, fun s => hp (i := fun _ => ()) s (Runs.const _), fun s hi => stamp P hY hf s hi⟩
  filter_upwards [early, pose, tail, state] with w e pk tk fk
  exact {
    early := e.of_agrees tk.1
    box := unpose_box _
    freeze := ⟨y w, tk.1, pk⟩
    tail := fun i hi => ⟨y w, tk.2 i hi⟩
    far := fun i => by rw [norm_sub_rev, ← dist_eq_norm]; exact fk i
  }

end Build

/-! ## Reference properties -/

namespace Plan.Feasible

variable {P : Plan d} (h : P.Feasible)
include h

lemma can_pose : Build.CanPose P.pose :=
  fun _ _ _ _ s _ => h.pose s

lemma can_stamp : Accessible World.cost P.stamp :=
  fun _ _ _ _ s hi => h.stamp s hi

lemma follow_cast : ∀ᶠ x in d.worlds,
    let A := P.cast x.song x.prog
    x.Follows A.pose (P.yaw x) (A.far x.ζ) := by
  obtain ⟨T, ht, pose⟩ := Accessible.invariant h.can_pose (fun _ _ => le_rfl)
  have reset : ∀ᶠ x in d.worlds, x ∈ T ∧ x.reset 0 ∈ T :=
    (d.eventually_worlds _).mpr (((d.eventually_worlds _).mp ht).mono
      fun _ h g le ζ => ⟨h g le ζ, h g le 0⟩)
  filter_upwards [h.follows, reset] with x ok r
  intro A
  have pose : A.pose = unpose (P.pose x) :=
    congrArg unpose (pose r.1 r.2 () rfl (x.bundle_center 0)).symm
  have far : A.far x.ζ = fun e => unword Duo (P.far x e) := by
    funext e
    change unword Duo (P.far x (edge e.src)) = _
    rw [e.edge_src]
  rw [pose, far]
  exact ok

lemma good : ∀ᶠ w in songs d.t d.J, ∀ g ≤ w.c, (P.cast w g).Good d.M w d.m d.k g := by
  filter_upwards [(d.eventually_worlds _).mp
    (d.ready.and (h.follow_cast.and d.counts))] with w ok
  intro g le
  have ok := ok g le
  let y ζ := P.yaw ⟨w, g, ζ⟩
  exact {
    box := unpose_box _
    tracks := fun ζ => (ok ζ).1.tracks (ok ζ).2.1
    header := fun _ _ => rfl
    fits := fun i ζ => (ok ζ).1.fits i (y ζ i)
    mass := fun i ζ => ((ok ζ).1.setting i (y ζ i)).2
    yaw := fun i ζ => (ok ζ).1.points (ok ζ).2.1 i
    count := (ok 0).2.2
    empty := World.cuts_zero (d := d) ⟨w, g, 0⟩
  }

end Plan.Feasible

/-! ## Recovering the floor tables

This uses the seed in low budgets, and the dither with a guard otherwise.
We work at focus size f. Precision in measurements is controlled by f;
for budgets using the dither we will have cuts for those measurements
at this focus.
-/

namespace World
variable (x : World d)

private theorem seed_margin (b : ℝ) :
    let shift := halfShift (seedBit b)
    |(⌊b + shift⌋ : ℝ) - (b + (shift - 1 / 2))| ≤ 1 / 4 := by
  dsimp only
  have l := Int.fract_nonneg b
  have u := Int.fract_lt_one b
  have e := Int.floor_add_fract b
  simp only [halfShift, seedBit, Bool.cond_decide]
  split
  · rename_i h
    rcases h with h | h
    · have k : ⌊b + 1 / 2⌋ = ⌊b⌋ := Int.floor_eq_iff.mpr ⟨by est [e, l], by est [e, h]⟩
      rw [k]
      est [e, h, l]
    · have k : ⌊b + 1 / 2⌋ = ⌊b⌋ + 1 := by
        rw [Int.floor_eq_iff, Int.cast_add, Int.cast_one]
        exact ⟨by est [e, h], by est [e, u]⟩
      rw [k, Int.cast_add, Int.cast_one]
      est [e, h, u]
  · rename_i h
    rw [add_zero]
    est [e, not_or.mp h]

private theorem line_margin (b z r : ℝ) (hz : |z| ≤ 10) (hr : r ≤ 1)
    (gap : r ≤ |z - 80 * (1 / 2 - Int.fract b)|) :
    let k : ℤ := if 80 * (1 / 2 - Int.fract b) ≤ z then 1 else 0
    |(⌊b⌋ : ℝ) + k - (b + z / 80)| ≤ 1 / 2 - r / 80 := by
  dsimp only
  split
  · rename_i h
    rw [Int.cast_one]
    est [gap, h, hz, hr, Int.floor_add_fract b, Int.fract_lt_one b]
  · rename_i h
    rw [Int.cast_zero]
    est [gap, h, hz, hr, Int.floor_add_fract b, Int.fract_nonneg b]

def score (s : ℕ) (i : D.Body) (b z : ℝ) :=
  2 ^ x.bits s * b +
  if s ≤ x.vault then halfShift (x.mask i) - 1 / 2 else z / 80

/-- Focus f pays to recover through funds t. -/
structure Pay (f t : ℕ) : Prop where
  size : x.n₀ ≤ f
  rich : x.n₀ ≤ t
  cap : t ≤ 2000 * f
  mild : |x.ζ| ≤ 10
  line {s} : x.vault < s → s ≤ 5000 * t → ∀ i, ((2 : ℝ) ^ f)⁻¹ ≤ |x.ζ - x.line s i|

lemma pay_center (f) (hf : x.n₀ ≤ f) (hz : x.ζ = 0) : x.Pay f x.n₀ where
  size := hf
  rich := le_rfl
  cap := hf.trans (Nat.le_mul_of_pos_left _ (by decide))
  mild := by est [hz]
  line lt le := False.elim
    (lt.not_ge (le.trans (Nat.mul_le_mul_right _ (by decide))))

lemma pay_cost {i j} (big : 8 ≤ x.song.c) (near : (i - j).natAbs ≤ 8) (mild : |x.ζ| ≤ 10)
    (clear : Clear (x.cuts i) x.ζ (x.song.L i)⁻¹) :
    x.Pay (x.song.n i) (x.cost j) where
  size := x.n₀_le i
  rich := Build.cost_rich x j
  cap := (Nat.mul_le_mul_left _ (x.n_neighbor big near)).trans (Nat.mul_assoc ..).ge
  mild := mild
  line lt le _ := clear _ (x.line_mem lt (le.trans (x.paid_neighbor big near)))

namespace Pay
variable {x} {f t s : ℕ}

lemma margin (h : x.Pay f t) (le : s ≤ 5000 * t) (i : D.Body) :
    |(x.floors s i : ℝ) - x.score s i (d.m i) x.ζ| ≤ 1 / 2 - ((2 : ℝ) ^ f)⁻¹ / 80 := by
  have hr : ((2 : ℝ) ^ f)⁻¹ ≤ 1 := by power_bound pb; est
  rw [floors, score, ← raw]
  split
  · rename_i hs
    rw [x.raw_zero hs]
    exact (seed_margin _).trans (by est [hr])
  · rename_i hs
    rw [Int.cast_add]
    exact line_margin _ _ _ h.mild hr (h.line (lt_of_not_ge hs) le i)

lemma bit_cost (h : x.Pay f t) (le : s ≤ 5000 * t) :
    x.bits s ≤ 200 * 10 ^ 9 * f := by
  rw [bits, Nat.mul_assoc]
  refine Nat.mul_le_mul_left _ (max_le (Nat.mul_le_mul_left _ h.size) ?_)
  refine le.trans ((Nat.mul_le_mul_left _ h.cap).trans ?_)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

/-- Error budget in the integer extraction, after accounting for both
measurement errors. -/
lemma measure (h : x.Pay f t) (le : s ≤ 5000 * t) (i : D.Body)
    {n : ℕ} (npos : 1 ≤ n) (pay : f ≤ 2 * n) {b z : ℝ}
    (hb : |d.m i - b| ≤ ((2 : ℝ) ^ n) ^ (-microscope))
    (hz : |x.ζ - z| ≤ ((2 : ℝ) ^ n) ^ (-microscope)) :
    ((2 : ℝ) ^ ((n + 2) ^ 3))⁻¹ ≤ 1 / 2 - |(x.floors s i : ℝ) - x.score s i b z| := by
  have p : (1 : ℝ) ≤ n := by exact_mod_cast npos
  have fn : (f : ℝ) ≤ 2 * n := by exact_mod_cast pay
  have cost : (x.bits s : ℝ) ≤ 200000000000 * f := by exact_mod_cast h.bit_cost le
  let r := ((2 : ℝ) ^ f)⁻¹ / 200
  have eps : ((2 : ℝ) ^ ((n + 2) ^ 3))⁻¹ ≤ r := by
    power_bound pb
    · exact pow_pos zero_lt_two _
    · est
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    est [fn, p]
  rw [microscope, ← Real.rpow_natCast_mul zero_le_two] at hb hz
  have noise : |2 ^ x.bits s * (d.m i - b)| + |x.ζ - z| ≤ r := by
    power_bound pb [hb, hz]
    · exact pow_pos zero_lt_two _
    · est
    est [p, fn, cost]
  have score_dist : |x.score s i (d.m i) x.ζ - x.score s i b z| ≤ r := by
    rw [score, score]
    split <;> est [noise]
  refine eps.trans ?_
  have m := h.margin le i
  unfold r at score_dist ⊢
  est [m, score_dist]

end Pay
end World

namespace Runtime

lemma score (center : Runs m C (fun a => (x a).n₀))
    (poly : C.Poly (fun a => (x a).n₀))
    (seed : Runs m C (fun a => (x a).seed))
    {s} (hs : Runs m C s) (ps : C.Poly s) (i : D.Body)
    {b z} (hb : RunsR m C b) (hz : RunsR m C z) :
    RunsR m C (fun a => (x a).score (s a) i (b a) (z a)) := by
  have mask : Runs m C (fun a => (x a).mask i) :=
    access (Runs.of_encode seed) (Runs.const i)
  have half : RunsR m C (fun a => World.halfShift ((x a).mask i)) :=
    RunsR.switch (x := fun _ => World.halfShift) (by
      intro v; cases v
      · exact RunsR.zero
      · change RunsR _ _ (fun _ => 1 / 2)
        nc) mask
  unfold World.score World.vault
  nc [(bit_power center poly hs ps).runsR]

def View (m : Mode) (C : Ctx α) (ζ : α → ℝ) : Prop :=
  ∃ z, RunsR m C z ∧ ∀ᶠ a in C.l, |ζ a - z a| ≤ ((2 : ℝ) ^ C.n a) ^ (-microscope)

def depth (d : Design D r) := 8 * d.H * 2000

/-- Given measurements, recover all the needed exact operands. -/
lemma restore {f : α → ℕ}
    (known : Song.Known m C (fun a => (x a).song) (fun a => depth d * f a))
    (late : Tendsto x C.l d.worlds)
    (bound : ∀ᶠ a in C.l, f a ≤ 2 * C.n a)
    (prog : Runs m C (fun a => (x a).prog)) (seed : Runs m C (fun a => (x a).seed))
    (mass : Approx m C microscope (fun _ => d.m))
    (view : View m C (fun a => (x a).ζ))
    (ht : Runs m C t)
    (pay : ∀ᶠ a in C.l, (x a).Pay (f a) (t a)) :
    Stock m C x t := by
  have center := known.n (late.eventually d.theme) (Runs.const 0)
  have pf := ((IsPoly.const 2).mul IsPoly.self).mono bound
  have poly := pf.mono (pay.mono fun _ h => h.size)
  have pt := ((IsPoly.const 2000).mul pf).mono (pay.mono fun _ h => h.cap)
  have cover : ∀ᶠ a in C.l, d.depth (t a) ≤ depth d * f a :=
    pay.mono fun _ h => (Nat.mul_le_mul_left _ h.cap).trans (Nat.mul_assoc ..).ge
  refine Stock.of_known (known.mono ((Runs.const _).mul ht) cover) late prog seed ht pt
    (pay.mono fun _ h => h.rich) ?_
  -- Restore the store using random access to scores.
  obtain ⟨w, hw, ew⟩ := mass
  have mass := RunsR.unword (X := Mass D.Body) hw
  obtain ⟨z, hz, ez⟩ := view
  unfold World.store
  refine Runs.list (by nc) (by nc) ?_
  intro β E p e s hs le
  refine Runs.ofFn_fixed fun i => ?_
  have fits : ∀ᶠ a in E.l, s a ≤ 5000 * t (p a) :=
    le.mono fun _ h => Nat.le_of_lt_succ h
  have ps := ((IsPoly.const 5000).mul (e.poly pt)).mono fits
  have sc := score (center.lift e) (e.poly poly) (seed.lift e) hs.up ps i
    ((mass.apply i).lift e) (hz.lift e)
  refine sc.int_of_near ⟨3, ?_⟩
  have pos : ∀ᶠ a in C.l, 1 ≤ C.n a := by
    filter_upwards [late.eventually d.ready, pay, bound] with a r h le
    exact Nat.pos_of_ne_zero (right_ne_zero_of_mul
      (r.n₀_pos.trans_le (h.size.trans le)).ne')
  filter_upwards [e.tendsto.eventually ew, e.tendsto.eventually ez, e.tendsto.eventually pay,
    e.tendsto.eventually pos, e.tendsto.eventually bound, fits] with a em ez h pos le budget
  rw [Ctx.eps, Ctx.mag, ← e.n a]
  rw [dist_eq_norm] at em
  exact h.measure budget i pos le ((norm_le_pi_norm _ i).trans em) ez

end Runtime

/-! ## Recovery and conclusion -/

open OAI.MathematicalPhysics.NewtonianGravity.One.Predict.Runtime in
lemma Plan.Feasible.recover {P : Plan d} (h : P.Feasible) :
    P.cast.Recover d.m d.t d.J (depth d) := by
  intro α m C w i g late bound known _ prog seed mass
  let f a := (w a).n (i a)
  let x (ζ : α → ℝ) a : World d := ⟨w a, g a, ζ a⟩
  have goes ζ : Tendsto (x ζ) C.l d.worlds :=
    d.tendsto_worlds late (bound.mono fun _ h => h.1)
  have pay : ∀ᶠ a in C.l, f a ≤ 2 * C.n a := bound.mono fun _ h => h.2
  have theme : ∀ᶠ a in C.l, (w a).toTheme = d.t := (goes 0).eventually d.theme
  constructor
  · have s : Stock m C (x 0) (fun a => (x 0 a).n₀) := by
      have view : View m C 0 := ⟨_, RunsR.zero, Eventually.of_forall fun a => by
        rw [Pi.zero_apply, sub_self, abs_zero]
        positivity⟩
      exact restore known (goes 0) pay prog seed mass view
        (known.n theme (Runs.const 0))
        (Eventually.of_forall fun a => (x 0 a).pay_center _ ((x 0 a).n₀_le (i a)) rfl)
    exact Accessible.play h.can_pose (fun _ _ => le_rfl) s (Runs.const ())
  · intro j ζ hj view guards
    have s : Stock m C (x ζ) (fun a => (x ζ a).cost (j a)) := by
      obtain ⟨_, hw, ew⟩ := view
      refine restore known (goes ζ) pay prog seed mass ⟨_, RunsR.unword hw, ew⟩
        ((Runs.const _).mul (known.n theme hj)) ?_
      filter_upwards [(goes ζ).eventually (tendsto_atTop.mp d.tends_c 8), guards] with a big ok
      exact (x ζ a).pay_cost big ok.1 ok.2.1 ok.2.2
    exact h.can_stamp.play Build.cost_rich s hj

open OAI.MathematicalPhysics.NewtonianGravity.One.Predict.Runtime in
lemma Plan.Feasible.access {P : Plan d} (h : P.Feasible) :
    P.cast.Access d.m d.t d.J (depth d) := by
  have hd : 0 < depth d := by
    have := d.enough.pos
    unfold depth
    positivity
  refine ⟨hd, h.recover, ?_⟩
  obtain ⟨S, hs, pose⟩ := Accessible.invariant h.can_pose (fun _ _ => le_rfl)
  obtain ⟨T, ht, stamp⟩ := h.can_stamp.invariant Build.cost_rich
  rw [eventually_songs]
  have both : ∀ᶠ x in d.worlds, x ∈ S ∧ x ∈ T := inter_mem hs ht
  rw [d.eventually_worlds, eventually_songs] at both
  filter_upwards [both, eventually_ge_atTop 8] with c ok big
  rintro ⟨t, c', b, m⟩ ⟨rfl, pre, hc : c' = c⟩ g hg i ⟨t', z, b', m'⟩ pre' same
  subst c'
  cases same.theme
  cases same.c
  let w : Song r := ⟨d.t, c, b, m⟩
  let w' : Song r := ⟨d.t, c, b', m'⟩
  let x ζ : World d := ⟨w, g, ζ⟩
  let y ζ : World d := ⟨w', g, ζ⟩
  have hx ζ : x ζ ∈ S ∧ x ζ ∈ T := ok _ ⟨rfl, pre, rfl⟩ _ hg ζ
  have hy ζ : y ζ ∈ S ∧ y ζ ∈ T := ok _ ⟨rfl, pre', rfl⟩ _ hg ζ
  have data ζ {f} (le : f ≤ 2000 * w.n i) : (x ζ).bundle f = (y ζ).bundle f := by
    have bound : 8 * d.H * f ≤ depth d * w.n i :=
      (Nat.mul_le_mul_left _ le).trans (mul_assoc ..).ge
    have tk : (x ζ).song.take _ = (y ζ).song.take _ := (same.mono bound).take
    rw [World.bundle, World.bundle, tk]; rfl
  refine ⟨?_, rfl, rfl, ?_⟩
  · have paid := ((x 0).n₀_le i).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2000))
    exact congrArg unpose (pose (hx 0).1 (hy 0).1 () rfl (data 0 paid))
  · intro j ζ ζ' near cellEq
    refine stamp (hx ζ).2 (hy ζ').2 j rfl ?_
    have paid : (x ζ).cost j ≤ 2000 * w.n i :=
      (Nat.mul_le_mul_left _ ((x ζ).n_neighbor big near)).trans (mul_assoc ..).ge
    exact ((x ζ).bundle_reset ((x ζ).paid_neighbor big near) cellEq).trans
      (data ζ' paid)

lemma valid (d : Design D r) : ∃ A : Predictor D r, A.Valid d.M d.m d.t d.J d.k := by
  obtain ⟨P, h⟩ := Build.feasible d
  refine ⟨P.cast, h.good, ?_, _, h.access⟩
  intro ε hε
  exact ((d.eventually_worlds _).mp (d.close ε hε)).mono
    fun w ok g le ζ => ok g le ζ (P.yaw ⟨w, g, ζ⟩)

end

public theorem spec : Spec := by
  intro D r M m t J k pos total step slow h
  obtain ⟨δ, p, play, C, c, ρ, q, C₀, c₀, ρ₀, q₀, b⟩ := h.solver
  exact valid ⟨M, m, t, J, k, pos, total, step, slow, h, δ, p, play, C, ρ, C₀, ρ₀, c, q, c₀, q₀, b⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Predict
