module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Rudder.Table
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Pitch
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Ascent
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke.Energy
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Tread
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.LeafOps

/-!
# Casting on the workspace

Flight transfer. Extending the single-angle apertures from their sectors
to the global workspace and rebasing them onto the **absolute** cleared
layer, at zero probe mode.

* Cutoff and extension from the sectors.
* Re-issue score and aperture gates.
* Run these apertures on the new workspace and show the slots are tied
  in the lanes. Entrywise matches on deformation-gradient and vorticity
  suffice: notably the velocity-gradient part of the deformation need not
  match. See `Tie` through `ties`.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.Relay.Rudder

open Analysis.AsymptoticField Set Filter PressureFeedback SymbolAlgebra NonlinearStack
open DifferentialLayer
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params]

/-!
## Extension at the table

Overlap with an old world. All widths can worsen.
Symbols can be brought in by cutoff, preserving prices and lane data.
-/

/-- Cutoff and extension property. -/
structure Extension (g : Deck) (w' w : World Index) (ψ : AsymptoticVector3 → 𝓡) : Prop where
  lanes : g.lanes ⊆ w'.W
  times : w.U ⊆ w'.U
  launch : w.start = w'.start
  widths : w.dirs ⊆ w'.dirs
  one {x} : x ∈ g.lanes → ψ x = 1
  old {x} : x ∈ w.W → ψ x ≠ 0 → x ∈ w'.W
  size {x} : x ∈ w.W → ‖ψ x‖ ≤ 1
  nice {E : Type} {E₀ : ℕ → Type} [Model E E₀]
      [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
      {f k : Relay.Pt → E} :
    w'.Nice f → (∀ q ∈ w.S, k q = ψ q.2.1 • f q) → w.Nice k

variable {e : Ship} {g : Deck} {b : ℝ} {w : World Index}
variable {w' : World Index}

omit [Params] in
lemma Extension.cutover {ψ} (h : Extension g w' w ψ)
    {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    {old new : Relay.Pt → E}
    (h' : w'.Nice old) (he : EqOn new old (w.S ∩ w'.S))
    (hz : ∀ q ∈ w.S, q.2.1 ∉ g.lanes → new q = 0) : w.Nice new := by
  apply h.nice h'
  intro q hq
  by_cases hn : q.2.1 ∈ g.lanes
  · rw [h.one hn, one_smul]
    exact he ⟨hq, h.times hq.1, h.lanes hn, trivial⟩
  by_cases hc : ψ q.2.1 = 0
  · rw [hc, zero_smul, hz _ hq hn]
  rw [← he ⟨hq, h.times hq.1, h.old hq.2.1 hc, trivial⟩, hz _ hq hn, smul_zero]

section

variable (h : Table e g b w) (room : Within g w') (hb : w'.bt ≤ b)
include h room hb

lemma widths : w.dirs ⊆ w'.dirs := by
  rw [h.dirs]
  intro x hx
  refine ⟨hx.1.1.trans (Real.exp_le_exp.mpr (neg_le_neg hb)), ?_⟩
  simp only [World.cap, Prod.norm_def, max_le_iff,
    pi_norm_le_iff_of_nonneg zero_le_one, Pi.mul_apply, norm_mul]
  have aux {y z : 𝓡} {a : ℝ} (y' : ‖y‖ ≤ exp a) (z' : ‖z‖ ≤ exp (-a)) :
      ‖y‖ * ‖z‖ ≤ 1 :=
    (mul_le_mul y' z' (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add,
      add_neg_cancel, Real.exp_zero])
  exact ⟨fun j => aux (room.dx j) (hx.1.2 j), fun i => aux (room.da i) (hx.2 i)⟩

end

/-- Caution: near internality/regularity need not be local on general
regions. Use the given mask to build both an inner cutoff (specifying how
to transfer) and a regular two-way cover (transfer vs zero). -/
lemma Table.extension (h : Table e g b w) (ok : w'.OK)
    (r : Within g w') (hb : w'.bt ≤ b) :
    ∃ ψ, Extension g w' w ψ := by
  have wide := widths h r hb
  have times : w.U ⊆ w'.U := by
    rw [h.sea]
    rintro t ⟨s, hs, k⟩
    simpa using ok.u_add (r.times hs) (k.trans_le (Real.exp_le_exp.mpr (neg_le_neg hb)))
  -- We don't multiply directly by φ: use a step that blanks
  -- even on an open region, so the new symbol is locally zero there.
  obtain ⟨φ, reg, jet, one, zero⟩ := r.margin
  rw [← h.W] at reg jet zero
  let ψ (x) := cstep ((φ x + φ x) - 1)
  refine ⟨ψ, r.lanes, times, h.start.trans r.start.symm, wide, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp [ψ, one x hx]
  · intro x hx hn
    contrapose! hn
    exact cstep_zero_of_nonpos (sub_nonpos.mpr (by simp [zero x ⟨hx, hn⟩]))
  · exact fun _ => (cjet_cstep _).norm
  intro E E₀ _ _ _ _ f k hf he
  let mask (q : Relay.Pt) := φ q.2.1 + φ q.2.1
  have mr : RegularOn mask w.S := (reg.add reg).comp (.fst (.snd .id)) (fun _ hq => hq.2.1)
  have pr := (mr.sub (RegularOn.const 1)).cstep
  have pj (q) (hq : q ∈ w.S) : JetBound w.dirs (fun z => ψ z.2.1) q 1 := by
    apply (cjet_cstep _).comp_ball
    have j : JetBound w.dirs (fun z => φ z.2.1) q 1 := by
      refine (jet _ hq.2.1).comp (f := fun q : Relay.Pt => q.2.1) ?_
      rw [h.dirs]
      let L : Relay.Pt →L[𝓡] AsymptoticVector3 :=
        (ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.snd ..)
      exact PositiveOrderJetBound.of_clm L zero_mem_dirs (fun _ hx =>
        ⟨norm_zero.trans_le (Real.exp_pos _).le, hx.1.2⟩)
    simpa using (j.add j).sub (.const 1)
  -- Regularity by splitting on mask, with overlap (0, 1).
  have blank {q} (lt : mask q < 1) : ψ q.2.1 = 0 :=
    cstep_zero_of_nonpos (sub_nonpos.mpr lt.le)
  have nil : EqOn k (fun _ => 0) {q ∈ w.S | mask q < 1} :=
    fun q hq => by rw [he q hq.1, blank hq.2, zero_smul]
  have sub : {q ∈ w.S | 0 < mask q} ⊆ w'.S := by
    rintro q ⟨hq, pos⟩
    refine ⟨times hq.1, by_contra (fun hn => pos.ne ?_), trivial⟩
    simp [mask, zero _ ⟨hq.2.1, hn⟩]
  constructor
  · exact regularOn_split h.world.open_S.uniqueDiffOn mr.ni mr.continuousOn zero_lt_one
      ((RegularOn.const 0).congr nil)
      (((pr.mono inter_subset_left).smul (hf.reg.mono sub)).congr (fun q hq => he q hq.1))
  · intro i q hq
    rw [he _ (by simpa [ea] using hq), he q hq, show (q + ea i).2.1 = q.2.1 by simp [ea]]
    rcases lt_or_ge (mask q) 1 with hm | hm
    · rw [blank hm, zero_smul, zero_smul]
    · rw [hf.loops i q (sub ⟨hq, zero_lt_one.trans_le hm⟩)]
  · obtain ⟨C, j⟩ := hf.jet
    refine ⟨max (1 * C) ‖(0 : E)‖, fun q hq => ?_⟩
    rcases lt_or_ge (mask q) 1 with hm | hm
    · have op := mr.continuousOn.isOpen_inter_preimage h.world.open_S (isOpen_Iio' 1)
      exact ((JetBound.const 0).congr
        (nil.eventuallyEq_of_mem (op.mem_nhds ⟨hq, hm⟩))).mono (le_max_right ..)
    · have k := (pj q hq).smul ((j q (sub ⟨hq, zero_lt_one.trans_le hm⟩)).mono_set wide)
      exact (k.congr (eventually_of_mem (h.world.open_S.mem_nhds hq) he)).mono (le_max_left ..)

/-!
## Bearing the apertures

Reuse old gates on the new workspace; outside lanes enforce the gate
for every slot shift. Use deck phase; phase gradients agree on lanes.
-/

def flag (e : Ship) (g : Deck) (w : World Index) (s' : Score w' 16) :
    Banner Index 16 where
  W := w.W
  dx := w.dx
  da := w.da
  slot := s'.slot
  ell := FinalInsertion.Master.ell
  theta := e.reed.phase
  grad := e.reed.grad
  core := g.core
  gate i a := {x | (x.1 ∉ g.lanes ∧ s'.Here i a) ∨ (x ∈ s'.gate i a ∧ x ∈ w'.W ×ˢ univ)}

variable {s' : Score w' 16} {f' : Flight w' 16}

section

lemma gates (h : Table e g b w) (o : s'.OK) :
    (flag e g w s').Gates where
  shift _ hg := hg.elim And.right (fun m => o.shift m.2.1 m.1)
  gate i a := by
    apply IsOpen.inter _ (h.world.open_W.prod isOpen_univ)
    exact ((h.yard.lanes.compl.isOpen.preimage continuous_fst).inter
      (isOpen_const (p := s'.Here i a))).union (o.gate i a)
  cylinder _ hg match' := hg.imp id (fun m => ⟨o.cylinder m.2.1 m.1 match', m.2.1, trivial⟩)

variable [Separated p]

lemma surface (h : Table e g b w) (o : Depot e g s' f') :
    FinalInsertion.Surface e.reed (flag e g w s') where
  ready := h.yard.reed
  gates := gates h o.ok
  slot := o.slot
  ell := rfl
  theta := rfl
  grad := rfl
  radius x hx := h.yard.radius x (h.W ▸ hx)
  dx := h.world.dx
  da := h.world.da
  dx_size i := by
    change ‖w.dx i‖ ∈ _
    rw [h.dx i, mem_Icc, Real.one_le_exp_iff, Real.exp_le_exp]
    split <;> constructor <;> separate
  dx_z := (Real.exp_le_exp.mpr (by separate : p.B 811 ≤ vert)).trans_eq
    (by simpa [flag] using (h.dx 2).symm)
  da_size i := by
    change ‖w.da i‖ ∈ _
    rw [h.da, Deck.angleRate, FinalInsertion.Master.ceiling, mem_Icc, Real.one_le_exp_iff]
    have : 17 ≤ i ↔ ¬ i.val < 17 := not_lt.symm
    simp only [this, ite_not]
    split <;> rw [Real.exp_le_exp] <;> constructor <;> separate
  w_add := h.world.w_add
  ne := h.world.ne
  core := h.world.open_W.inter h.yard.core.compl.isOpen

/-- Reissue score: matching gates on the overlap and no activation
off lanes. Geometry (`Bearing`); the strokes come later. -/
lemma Table.raise
    (h : Table e g b w) (o : Depot e g s' f') :
    ∃ s : Score w 16, Bearing e g b s ∧
      ∀ x, x.1 ∈ w.W → x.1 ∈ w'.W → ∀ i a, x ∈ s.gate i a ↔ x ∈ s'.gate i a := by
  let bnr := flag e g w s'
  let s := bnr.score w 1
  have surf := surface h o
  have fit : bnr.Fits w := ⟨surf.ok, h.world, rfl, fun _ => le_rfl, rfl⟩
  -- Gates on overlap: by construction in lanes; off lanes because
  -- the old score is inactive there already.
  have gate (x) (hx : x.1 ∈ w.W) (hx' : x.1 ∈ w'.W) (i a) :
      x ∈ s.gate i a ↔ x ∈ s'.gate i a := by
    refine ⟨?_, fun m => Or.inr ⟨m, hx', trivial⟩⟩
    rintro (⟨n, ha⟩ | m)
    · by_contra hg
      exact n (o.active i x hx' (h.W ▸ hx) ⟨a, ha, hg⟩)
    · exact m.1
  have fee : p.B 803 ≤ Flight.entry := by separate
  have cost i : s.Cost i Flight.entry (p.B 824) :=
    fit.cost (surf.fast i _ fee) (surf.slow (fun j => (surf.dx_size j).2) i _
      (by separate) (by split <;> separate))
  have probe' : s'.slot probe = last := by rw [o.slot]; rfl
  have solo : Flight.Solo s probe := by
    refine ⟨fit.score zero_lt_one, probe', ?_, ?_, ?_, cost,
      fun i => surf.dual fit i _ fee, by decide⟩
    · intro x hx a
      by_cases m : x.1 ∈ g.lanes
      · have hx' := o.room.lanes m
        exact (gate x hx hx' _ _).mpr (o.quiet x hx' a)
      refine Or.inl ⟨m, fun k hn => Pi.single_eq_of_ne ?_ _⟩
      rintro rfl
      exact hn probe'
    · intro k
      rw [h.da, Deck.angleRate, Real.exp_le_exp]
      split <;> separate
    · intro k j
      exact (le_mul_of_one_le_right (norm_nonneg _) (surf.da_size k).1).trans
        ((cost _).fast k j rfl)
  refine ⟨s, ⟨h, solo, o.slot, rfl, h.yard.phase.symm, rfl, rfl, ?_, ?_⟩, gate⟩
  · rintro i x _ ⟨a, ha, na⟩
    by_contra hn
    exact na (.inl ⟨hn, ha⟩)
  · intro i x hx t ht
    exact funext fun j => fit.grad_apply 1 i j (show (t, x) ∈ w.S from ⟨ht, hx, trivial⟩)

end

/-! ## Flight transfer -/

open Screen

/-- The static crossing from the old (primed) to new (unprimed) apertures. -/
structure Crossing (e : Ship) (g : Deck) (b : ℝ) (s' : Score w' 16)
    (f' : Flight w' 16) (s : Score w 16) where
  ψ : AsymptoticVector3 → 𝓡
  mask : Extension g w' w ψ
  src : Depot e g s' f'
  tgt : Bearing e g b s
  gate (x) : x.1 ∈ w.W → x.1 ∈ w'.W → ∀ i a, x ∈ s.gate i a ↔ x ∈ s'.gate i a

namespace Crossing
variable {s : Score w 16} (h : Crossing e g b s' f' s)

include h

lemma overlap : Overlap s s' g.lanes where
  ok := h.tgt.ok
  ok' := h.src.ok
  loc := h.tgt.lane
  sub := h.mask.lanes
  times := h.mask.times
  region := h.tgt.yard.lanes.isOpen
  launch := h.mask.launch
  same_slot := h.tgt.slot.trans h.src.slot.symm
  same_ell := h.tgt.ell.trans h.src.ell.symm
  diag := by funext j; rw [Score.diag, Score.diag, h.tgt.d0, h.src.d0]
  grad k := sameV.mpr fun _ hq =>
    (h.tgt.grad k _ (h.tgt.lane hq.2.1) _ hq.1).trans
      (h.src.grad k _ hq.2.1 _ (h.mask.times hq.1)).symm

/-! ### Reissuing symbols of the apertures -/

def re (a : w'.Sym) : w.Sym :=
  w.write fun q => h.ψ q.2.1 * a (w'.here q)

lemma val (a) : ∀ q ∈ w.S, h.re a (w.here q) = h.ψ q.2.1 * a (w'.here q) :=
  fun _ hq =>
    h.tgt.world.write_apply (h.mask.nice (h.src.ok.world.nice a) (fun _ _ => rfl)) hq

lemma same (a) : Same g.lanes (h.re a) a :=
  fun q hq => by rw [h.val a q (h.overlap.first hq), h.mask.one hq.2.1, one_mul]

lemma cost (a) : ‖h.re a‖ ≤ ‖a‖ := by
  refine h.tgt.world.norm_le.mpr fun q hq => ?_
  rw [h.val a q hq, norm_mul]
  simpa using mul_le_mul (h.mask.size hq.2.1) (a.norm_apply_le _) (norm_nonneg _) zero_le_one

lemma source {q} (hq : q ∈ w.S) (ne : h.ψ q.2.1 ≠ 0) : q ∈ w'.S :=
  ⟨h.mask.times hq.1, h.mask.old hq.2.1 ne, trivial⟩

lemma avg (k a) : A.avg k (h.re a) = h.re (A.avg k a) := by
  refine h.tgt.world.ext fun q hq => ?_
  rw [h.tgt.world.avg _ _ hq, h.val _ _ hq]
  have eval (t : 𝓡) :
      h.re a (w.here (q + t • ea k)) = h.ψ q.2.1 • a (w'.here (q + t • ea k)) := by
    rw [h.val _ _ (by simpa [ea] using hq)]
    simp [ea]
  simp_rw [eval]
  by_cases ne : h.ψ q.2.1 = 0
  · simp [ne]
  have m := h.source hq ne
  rw [h.src.ok.world.avg _ _ m]
  exact intervalIntegral_smul ((h.src.ok.world.reg a).ni.comp (by fun_prop)
    (fun _ _ => by simpa [ea] using m)) _

lemma cell_avg (i a) : (s.cell i).avg (h.re a) = h.re ((s'.cell i).avg a) := by
  rw [s.avg_eq, s'.avg_eq, h.overlap.angles]
  induction (s'.angles i).toList with
  | nil => rfl
  | cons _ _ ih => rw [World.avgList_cons, World.avgList_cons, ih, h.avg]

lemma pref {n a} (ha : s'.stack.pref n a) : s.stack.pref n (h.re a) := by
  refine ⟨fun k hk => (h.avg k a).trans (congrArg _ (ha.1 k (h.overlap.same_slot ▸ hk))),
    fun q hq i v gate => ?_⟩
  rw [h.val _ (q.1, q.2.1, q.2.2 + v) ⟨hq.1, hq.2.1, trivial⟩, h.val _ _ hq]
  by_cases ne : h.ψ q.2.1 = 0
  · simp [ne]
  have m := h.source hq ne
  rw [ha.2 _ m _ _ ((h.gate _ hq.2.1 m.2.1 i v).mp gate)]

lemma fixed {a} (ha : A.start a = a) : A.start (h.re a) = h.re a := by
  refine h.tgt.world.ext fun q hq => ?_
  rw [h.tgt.world.initial _ hq, h.val _ (w.start, q.2) ⟨h.tgt.world.start, hq.2⟩, h.val _ _ hq]
  by_cases ne : h.ψ q.2.1 = 0
  · simp [ne]
  rw [h.mask.launch, ← h.src.ok.world.initial _ (h.source hq ne), ha]

/-! ### The new cups

Aperture data except for deformation by cutoff from primed. Slot by
slot: using the actual incoming deformation, calculate the new stroke
and proceed to the next deformation. All of this is for the leading
motion (no small-gap errors).
-/

def launchVec (i) := h.re ∘ f'.m i

def aperture (i : Slot 16) (G : DifferentialLayer.Defo w.Sym) : SingleAngleGeometry w where
  tick := (f'.cup i).tick
  k := h.re ∘ (f'.cup i).k
  r := h.re ∘ (f'.cup i).r
  F := G
  P := (f'.cup i).P.map h.re
  small := 0

def node : Node 16 → DifferentialLayer.Defo w.Sym :=
  Fin.induction (clearF s e) fun i G => G + (h.aperture i G).offset (h.launchVec i)

abbrev cup (i) := h.aperture i (h.node i.castSucc)

def flight : Flight w 16 := ⟨h.node, h.cup, h.launchVec⟩

lemma link (i : Slot 16) :
    h.node i.succ = h.node i.castSucc + (h.cup i).offset (h.launchVec i) :=
  Fin.induction_succ ..

lemma here (i a) : s.Here i a ↔ s'.Here i a := by simp [Score.Here, h.overlap.same_slot]

lemma active {x} (hx : x.1 ∈ w.W) (hx' : x.1 ∈ w'.W) (i) :
    s.Active i x ↔ s'.Active i x := by simp [Score.Active, h.here, h.gate x hx hx']

lemma launch (i) : SingleAngleGeometry.Launch s i (h.launchVec i) where
  mean := by
    have zero : h.re 0 = 0 := h.tgt.world.ext fun q hq => by rw [h.val 0 q hq]; simp
    exact funext fun j =>
      (h.cell_avg i _).trans ((congrArg _ (congrFun (h.src.path.launch i).mean j)).trans zero)
  loc j := by
    refine ⟨h.pref ((h.src.path.launch i).loc j).1, fun q hq off => ?_⟩
    rw [launchVec, Function.comp_apply, h.val _ _ hq]
    by_cases ne : h.ψ q.2.1 = 0
    · simp [ne]
    have m := h.source hq ne
    have inactive : ¬ s'.Active i q.2 := fun a =>
      off (h.tgt.core.symm ▸ h.tgt.yard.lanes_core (h.tgt.active i _ hq.2.1
        ((h.active hq.2.1 m.2.1 i).mpr a)))
    exact mul_eq_zero_of_right _ (congrFun ((h.src.path.slot h.src.ok i).dormant
      m.2.1 inactive m.1).1 j)

/-- Induction invariant: two deformation fields have the same
deformation-gradient and beta/spin on the lanes. Their velocity-gradient
parts needn't match. Also the level-dependence of both components. -/
structure Tie (j) : Prop where
  F {x} : x.1 ∈ g.lanes → EqOn (w.pathM x (h.node j).1) (w'.pathM x (f'.F j).1) w.U
  B {x} : x.1 ∈ g.lanes → EqOn (w.pathM x (DifferentialLayer.beta (h.node j)))
    (w'.pathM x (DifferentialLayer.beta (f'.F j))) w.U
  pref : DifferentialLayer.DPred (s.stack.pref j) (h.node j)

lemma acrossV {x} (l : x.1 ∈ g.lanes) (a) :
    EqOn (w.pathV x (h.re ∘ a)) (w'.pathV x a) w.U :=
  fun _ ht => funext fun _ => h.same _ _ ⟨ht, l, trivial⟩

lemma acrossP {x} (l : x.1 ∈ g.lanes) (i) :
    EqOn (w.pathM x (h.cup i).P) (w'.pathM x (f'.cup i).P) w.U :=
  fun _ ht => Matrix.ext fun _ _ => h.same _ _ ⟨ht, l, trivial⟩

section

variable {i : Slot 16} (tie : h.Tie i.castSucc)
include tie

/-- Active aperture: matching to reference. -/
theorem match_active {x} (l : x.1 ∈ g.lanes) (a : s'.Active i x) :
    EqOn (w.pathM x (h.cup i).F.1) (w'.pathM x (f'.cup i).F.1) w.U ∧
    EqOn (w.pathM x (DifferentialLayer.beta (h.cup i).F))
      (w'.pathM x (DifferentialLayer.beta (f'.cup i).F)) w.U := by
  have e := (h.src.path.suits i).agree (h.mask.lanes l) a
  refine ⟨(tie.F l).trans fun _ ht => (e _ (h.mask.times ht)).1,
    (tie.B l).trans fun _ ht => ?_⟩
  have k := e _ (h.mask.times ht)
  rw [World.path_beta, World.path_beta, World.pathF, World.pathF, k.1, k.2]

lemma geometry {x} (hx : x.1 ∈ w.W) (a : s.Active i x) : (h.cup i).Here s i x := by
  have l := h.tgt.active i x hx a
  have hx' := h.mask.lanes l
  have act := (h.active hx hx' i).mp a
  have old := (h.src.path.cup i).here hx' act
  obtain ⟨fe, be⟩ := h.match_active tie l act
  have ke : EqOn (w.pathV x (h.cup i).k) (w'.pathV x (f'.cup i).k) w.U := h.acrossV l _
  refine ⟨?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨z, tick, rule, wave⟩ := old.character
    refine ⟨z, tick, fun v e q =>
      (h.gate x hx hx' i v).mpr (rule v ((h.here i v).mp e) q), fun t ht => ?_⟩
    rw [ke ht, ← wave t (h.mask.times ht), h.overlap.angles]
    refine Finset.sum_congr rfl fun k _ => congrArg (_ • ·) ?_
    exact sameV.mp (h.overlap.same_wave k) _ ⟨ht, l, trivial⟩
  · have re : w.pathV x (h.cup i).r t = w'.pathV x (f'.cup i).r t := h.acrossV l _ ht
    rw [ke ht, re, old.dual t (h.mask.times ht)]
  · rw [fe ht, old.det t (h.mask.times ht)]
  · refine (h.acrossP l i ht).trans ((old.proj t (h.mask.times ht)).trans ?_)
    have k := ke ht
    have m := fe ht
    unfold World.pathV at k ⊢
    unfold World.pathM at m
    simp [SingleAngleGeometry.K, SingleAngleGeometry.cof, k, m]
  · have z : w.pathM x (h.cup i).small t = w'.pathM x (f'.cup i).small t := by
      rw [h.src.path.zero]
      simp [World.pathM, cup, aperture]
    rw [ke ht, be ht, z]
    exact old.small t (h.mask.times ht)

lemma good : (h.cup i).Good s i where
  tick := by rw [h.overlap.same_slot]; exact (h.src.path.cup i).tick
  k _ := h.pref ((h.src.path.cup i).k _)
  fixed := funext fun j => h.fixed (congrFun (h.src.path.cup i).fixed j)
  r _ := h.pref ((h.src.path.cup i).r _)
  F := tie.pref
  P _ _ := h.pref ((h.src.path.cup i).P _ _)
  small := (h.tgt.ok.pref_inv (i := i) (Nat.le_succ _)).zeroM
  here := h.geometry tie

lemma station : (h.cup i).Station s i :=
  ⟨h.good tie, h.tgt.ok, SingleAngleGeometry.settles_zero rfl⟩

/-! ### The steps match -/

variable {x : Venue Index} (l : x.1 ∈ g.lanes)
include l

omit tie in
lemma ticked :
    EqOn (w.pathV x ((h.cup i).d ∘ h.launchVec i)) (w'.pathV x ((f'.cup i).d ∘ f'.m i)) w.U :=
  fun _ ht => funext fun _ => h.overlap.same_da (h.same _) _ _ ⟨ht, l, trivial⟩

/-- At an active aperture, both instantaneous tangent solves are
defined by the matching matrices. At inactive ones they both see null
launch. Thus not only the velocity but also the shear agrees. -/
lemma velocity :
    EqOn (w.pathV x ((h.cup i).v (h.launchVec i))) (w'.pathV x ((f'.cup i).v (f'.m i))) w.U ∧
    EqOn (w.pathV x ((h.cup i).n (h.launchVec i))) (w'.pathV x ((f'.cup i).n (f'.m i))) w.U := by
  have z : (h.cup i).small = 0 := rfl
  simp_rw [SingleAngleGeometry.v, SingleAngleGeometry.n, SingleAngleGeometry.instant z, SingleAngleGeometry.instant (h.src.path.zero i)]
  have step {u u'} (eq : EqOn (w.pathV x u) (w'.pathV x u') w.U)
      (quiet : ¬ s'.Active i x → ∀ t ∈ w.U, w'.pathV x u' t = 0) :
      EqOn (w.pathV x ((h.cup i).L *ᵥ u)) (w'.pathV x ((f'.cup i).L *ᵥ u')) w.U := by
    intro t ht
    have e := eq ht
    unfold World.pathV at *
    rw [A.vec_mulVec, A.vec_mulVec, e]
    by_cases a : s'.Active i x
    · have m := (h.match_active tie l a).1 ht
      have v := h.acrossP l i ht
      unfold World.pathM at m v
      simp [SingleAngleGeometry.L, SingleAngleGeometry.cof, v, m]
    · rw [quiet a t ht, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have dormant {t} a (ht : t ∈ w.U) :=
    (h.src.path.slot h.src.ok i).dormant (h.mask.lanes l) a (h.mask.times ht)
  exact ⟨step (h.acrossV l _) (fun a _ ht => (dormant a ht).1),
    step (h.ticked l) (fun a _ ht => (dormant a ht).2.1)⟩

lemma move :
    Stroke.Match w.U
      ((h.cup i).move (h.launchVec i) (h.node i.castSucc) x)
      ((f'.cup i).move (f'.m i) (f'.F i.castSucc) x) where
  F := tie.F l
  k := (h.acrossV l _ h.tgt.world.start).trans (congrArg _ h.mask.launch)
  n := (h.velocity tie l).2

end

omit h [Params] in
lemma update_beta {u : SingleAngleGeometry w} {m F G x i t}
    (r : u.Tread s i m F G x) (ht : t ∈ w.U) :
    w.pathM x (DifferentialLayer.beta G) t = w.pathM x (DifferentialLayer.beta F) t +
      DB.wedge (w.pathV x (u.d ∘ m) t) (u.move m F x).k := by
  rw [World.path_beta, World.path_beta, World.pathF, r.child ht, r.rate ht, r.tangent.beta_child ht]
  rfl

/-! ### Running the induction -/

lemma ties [Separated p] (j) : h.Tie j := by
  induction j using Fin.induction with
  | zero =>
    have agree {Y : Tx → AsymptoticMatrix3} {M M'} (m : Plate M (aside Y) (w := w))
        (n : ∀ x, x.1 ∈ g.lanes → ∀ t ∈ g.span, w'.pathM x M' t = Y (t, x.1))
        {x} (l : x.1 ∈ g.lanes) :
        EqOn (w.pathM x M) (w'.pathM x M') w.U :=
      h.tgt.unique
        (Beat.of_nice (h.tgt.world.nice_mat M) (h.tgt.lane l) subset_rfl subset_rfl)
        (Beat.of_nice (h.src.ok.world.nice_mat M') (h.mask.lanes l) h.mask.times h.mask.widths)
        (fun _ ht =>
          (m _ ⟨h.tgt.board.span ht, h.tgt.lane l, trivial⟩).trans (n x l _ ht).symm)
    exact ⟨agree h.tgt.frame h.src.root, agree h.tgt.B h.src.B, h.tgt.root.pref⟩
  | succ i tie =>
    have old {x : Venue Index} (l : x.1 ∈ g.lanes) := h.src.path.tread h.src.ok i (h.mask.lanes l)
    have st := h.station tie
    have new {x : Venue Index} (l : x.1 ∈ g.lanes) :
        (h.cup i).Tread s i (h.launchVec i) (h.node i.castSucc) (h.node i.succ) x :=
      st.tread (h.launch i) st.self (h.link i) (h.tgt.lane l)
    refine ⟨fun {x} l t ht => ?_, fun {x} l t ht => ?_, ?_⟩
    · rw [(new l).child ht, (old l).child (h.mask.times ht), ← h.mask.launch]
      exact (h.move tie l).child h.tgt.world.ord h.tgt.world.start ht
    · -- No need to match the cups' deformations on inactive apertures.
      -- The beta update depends only on k and the ticking launch (both match).
      rw [update_beta (new l) ht, update_beta (old l) (h.mask.times ht),
        tie.B l ht, (h.move tie l).k, h.ticked l ht]
    · rw [h.link]
      exact Flight.next_pref st (h.launch i)

lemma ticket : h.flight.Ticket where
  k i j := (h.cost _).trans (h.src.ticket.k i j)
  P i j k := (h.cost _).trans (h.src.ticket.P i j k)
  m i j := (h.cost _).trans (h.src.ticket.m i j)

lemma ready [Separated p] : h.flight.Ready s probe where
  path := ⟨h.launch, fun _ => h.good (h.ties _), fun _ => rfl,
    fun _ => (h.station (h.ties _)).self, h.link⟩
  actual _ := rfl
  ticket := h.ticket
  root := h.tgt.root
  solo := h.tgt.solo

lemma velocities [Separated p] (x) (l : x.1 ∈ g.lanes) :
    MatchesLane f' h.flight x := by
  have step (i) := h.move (i := i) (h.ties _) l
  constructor
  · intro i
    simpa only [Flight.v, flight] using (h.velocity (i := i) (h.ties _) l).1
  · intro i
    simpa only [Flight.stroke, SingleAngleGeometry.move, flight] using (step i).k
  · intro i
    simpa only [Flight.stroke, SingleAngleGeometry.move, flight] using (step i).n

end Crossing

/-- Transfer of the leading flight to the new workspace, including
its bridge `Cast` back to the old, for a sufficiently large rate. -/
public lemma Table.castFlight [Separated p]
    (t : Table e g b w) (o : Depot e g s' f') (hb : w'.bt ≤ b) :
    ∃ s : Score w 16, ∃ f,
      Cast e g b g.stop s' f' s f ∧ Rig e g b s f := by
  obtain ⟨s, h, gate⟩ := t.raise o
  obtain ⟨ψ, r⟩ := t.extension o.ok.world o.room hb
  have normal {x} (hx : x ∈ g.lanes) (i θ) {u} (hu : u ∈ w.U) :
      w.pathV (x, θ) (s.wave i) u = e.reed.normal i (x 2) := by
    rw [← t.yard.normal (FinalInsertion.Phrase.works t.yard.reed) hx i]
    rw [← h.grad i (x, θ) (t.lane hx) u hu]
    funext j
    change (s.wave i j) _ = FinalInsertion.Master.pitch i * s.phase.grad i j _
    simp [Score.wave, Score.diag, h.d0, h.slot, h.ell, FinalInsertion.Master.pitch]
  let X : Crossing e g b s' f' s := ⟨ψ, r, o, h, gate⟩
  refine ⟨s, X.flight, ?_, h, X.ready, rfl⟩
  exact {
    floor := {
      board := t.board
      ready := X.ready
      slot := h.slot
      ell := h.ell
      normal := normal }
    overlap := X.overlap
    widths := r.widths
    cutover := r.cutover
    F _ hl j := (X.ties j).F hl
    B _ hl j := (X.ties j).B hl
    matchesLane := X.velocities
    gate _ hl := gate _ (t.lane hl) (r.lanes hl) }

end PressureFeedback.Relay.Rudder

end

end OAI.MathematicalPhysics.NavierStokes
