module

public import OAI.NumberTheory.BSD.C10.Scan.Analysis
public import OAI.NumberTheory.BSD.C10.Mold.Direct

public import OAI.NumberTheory.BSD.C10.Scan.Basic
public import OAI.NumberTheory.BSD.C10.Scan.Gate
public import OAI.NumberTheory.BSD.C10.Sec.ActualAPI
public import OAI.NumberTheory.BSD.C10.Outer.Snapshot
public import OAI.NumberTheory.BSD.C10.Outer.Grow
public import OAI.NumberTheory.BSD.C08.Slot.CoreProof
import OAI.NumberTheory.BSD.C10.Outer.Scope

/-!
# Slice calculations

Smallness, pressure, lifts, shadow estimate on an Ind slice with extra
inner index. Direct sum operations. The shadow lower bound adds since
passing to the associated graded target can only decrease a shadow when
all other targets are split.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Filter Topology

namespace OAI.NumberTheory.BSD.C10.Scan

variable {G : PhaseGroup} {D : Deck G}

abbrev Ribbon {G : PhaseGroup} (D : Deck G) (x : Ind → D.A.N.Obj) :=
  ∀ i, ℕ → Mold D (x i)

variable {x : Ind → D.A.N.Obj}

structure Small (r : Ribbon D x) (f : Facet) (v : ℝ) : Prop where
  good (i j) : (r i j).Good
  hor : f = .hor → ∀ i, Tendsto (fun j => len (r i j).cut) free (𝓝 (x i).vol)
  len_lim : Tendsto (fun p => len (r p.1 p.2).cut) ju.toFilter (𝓝 v)
  mom_lim : Tendsto (fun p => (r p.1 p.2).mom) ju.toFilter (𝓝 0)

def WLim (r : Ribbon D x) (t : ℝ) (p : ∀ i, Penalty (x i).Cut) (w : ℝ) : Prop :=
  Tendsto (fun k => (r k.1 k.2).W t (p k.1)) ju.toFilter (𝓝 w)

def Rec (r : Ribbon D x) (f : Facet) (b : ∀ i, (x i).Cut) (w : ℝ) : Prop :=
  Nonempty (SliceLift r f b w)

def ShLower (r s : Ribbon D x) (t l : ℝ) (p : ∀ i, Penalty (x i).Cut) (w : ℝ) : Prop :=
  ∀ C : ∀ i, ℕ → (x i).Cut,
    RLim.Lower ju.toFilter (fun k =>
      sh (r k.1 k.2).W len t l (p k.1) (C k.1 k.2) +
      sh (s k.1 k.2).W len t l (p k.1) (C k.1 k.2)) w

variable {ι : Type} [Fintype ι]
  {y : ι → Ind → D.A.N.Obj}
  {d : ∀ i, Direct (x i) (fun a => y a i)}
  {r : Ribbon D x} {u : ∀ a, Ribbon D (y a)}
  (h : ∀ i j, (r i j).IsSum (d i) (fun a => u a i j))
  {w : ι → ℝ} {f : Facet}

include h

theorem Small.sum (hu : ∀ a, Small (u a) f (w a)) :
    Small r f (∑ a, w a) where
  good i j := (h i j).good (fun a => (hu a).good _ _)
  hor e i := by
    simp_rw [fun j => (h i j).len_eq, (d i).vol_eq]
    exact tendsto_finsetSum _ fun a _ => (hu a).hor e i
  len_lim := by
    simp_rw [(h _ _).len_eq]
    exact tendsto_finsetSum _ fun a _ => (hu a).len_lim
  mom_lim := by
    simp_rw [(h _ _).mom_eq (fun a => ((hu a).good _ _).good)]
    simpa using tendsto_finsetSum Finset.univ fun a _ => (hu a).mom_lim

theorem Rec.sum {b : ∀ a i, (y a i).Cut} (hu : ∀ a, Rec (u a) f (b a) (w a)) :
    Rec r f (fun i => (d i).cut (fun a => b a i)) (∑ a, w a) := by
  let L a := Classical.choice (hu a)
  refine ⟨{
    cut i j := ((d i).map D.A.nG).cut (fun a => (L a).cut i j)
    code i j := D.code_direct (d i) (fun a => (L a).code i j)
    le i j := by
      rw [(h i j).cut]
      exact Direct.cut_mono _ (fun a => (L a).le i j)
    ver hf i j := congrArg _ (funext fun a => (L a).ver hf i j)
    hor hf i := ?_
    close := ?_
    lower := ?_
  }⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    simp_rw [← (d i).cut_map, Direct.dist_cut]
    simpa using tendsto_finsetSum Finset.univ fun a _ =>
      tendsto_iff_dist_tendsto_zero.mp ((L a).hor hf i)
  · simp_rw [← (d _).cut_map, Direct.dist_cut]
    simpa using tendsto_finsetSum Finset.univ fun a _ => (L a).close
  · simp_rw [(h _ _).d_eq (fun a => ((L a).code _ _).good)]
    exact lower_sum (fun a => (L a).lower)

variable {α : Type*} {t l : ℝ} {p : Penalty α}
  {b : ∀ a i, α → (y a i).Cut}

theorem WLim.sum (hu : ∀ a, WLim (u a) t (fun i => p.push (b a i)) (w a)) :
    WLim r t (fun i => p.push fun z => (d i).cut (fun a => b a i z)) (∑ a, w a) := by
  unfold WLim
  simp_rw [(h _ _).W_split]
  exact tendsto_finsetSum _ fun a _ => hu a

omit h

section Fin
variable {X : D.A.N.Obj} {Y : ι → D.A.N.Obj} {d : Direct X Y}
  {M : Mold D X} {N : ∀ a, Mold D (Y a)}
  (g : M.IsSum d N) (t l : ℝ) (p : Penalty α) (A : ∀ a, α → (Y a).Cut)
include g

private theorem sh_split (c : ∀ a, (Y a).Cut) :
    sh M.W len t l (p.push fun z => d.cut (fun a => A a z)) (d.cut c) =
      ∑ a, sh (N a).W len t l (p.push (A a)) (c a) := by
  unfold sh
  rw [g.W_split t p A, g.W_split (t-l) p A, g.W_eq, d.len_cut]
  · simp [Penalty.push_push, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  · intro C hC
    rw [Penalty.mem_add, Penalty.mem_one, Penalty.mem_push] at hC
    rcases hC with rfl | ⟨z, -, rfl⟩ <;> apply d.split_cut

variable [LinearOrder ι]

private theorem sum_sh_le (C : X.Cut) :
    (∑ a, sh (N a).W len t l (p.push (A a)) ((d.proj a).map (d.blocks.grade C))) ≤
      sh M.W len t l (p.push fun z => d.cut (fun a => A a z)) C := by
  rw [← sh_split g, ← d.eq_cut_proj (d.blocks.split_grade C)]
  unfold sh
  rw [d.blocks.len_grade]
  apply add_le_add_left
  apply sub_le_sub le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (g.W_grade t _).trans_eq ?_
  simp [Penalty.push_push, (d.split_cut _).grade]

end Fin

include h

theorem ShLower.sum {s : Ribbon D x} {v : ∀ a, Ribbon D (y a)}
    (k : ∀ i j, (s i j).IsSum (d i) (fun a => v a i j))
    (hu : ∀ a, ShLower (u a) (v a) t l (fun i => p.push (b a i)) (w a)) :
    ShLower r s t l (fun i => p.push fun z => (d i).cut (fun a => b a i z)) (∑ a, w a) := by
  let : LinearOrder ι := WellOrderingRel.isWellOrder.linearOrder
  intro C
  have H := lower_sum fun a => hu a fun i j =>
    ((d i).proj a).map ((d i).blocks.grade (C i j))
  refine H.mono (.of_forall fun ⟨i, j⟩ => ?_) le_rfl
  dsimp only
  rw [Finset.sum_add_distrib]
  exact add_le_add (sum_sh_le (h i j) ..) (sum_sh_le (k i j) ..)

end OAI.NumberTheory.BSD.C10.Scan

namespace OAI.NumberTheory.BSD.C10.Scan

variable {G : PhaseGroup} {D : Deck G}
  {α : Type} [Preorder α] [(atTop : Filter α).NeBot]
  {x : ExtInd α → D.A.N.Obj}
  {H V : ∀ i, ℕ → Mold D (x i)} {t l : ℝ} {p : ∀ i, Penalty (x i).Cut} {b : ℝ}

/-- For the shadow comparison, the scalar test function is allowed to
depend on the selection; the quadrature limit is taken first. -/
theorem twoSh_via_quad {Ω : Sample} {q : ℕ → Sample.Quad Ω} (hq : Sample.QuadLimit q)
    (hs : ∀ᶠ s in (ExtInd.sel α).toFilter, ∃ F : Ω → ℝ, Continuous F ∧ b ≤ Ω.mean F ∧
      ∀ n, ShLower (fun i => H (s,n,i)) (fun i => V (s,n,i))
        t l (fun i => p (s,n,i)) ((q n).mean F)) :
    TwoSh H V t l p b := by
  intro ε hε
  apply eventually_of_selections
  intro C
  rw [eventually_joint, eventually_pu]
  filter_upwards [hs] with s h
  obtain ⟨F, hc, hb, hn⟩ := h
  have hl : b - ε < Ω.mean F := (sub_lt_self _ hε).trans_le hb
  filter_upwards [((hq hc).eventually (lt_mem_nhds hl)).filter_mono free_le] with n h
  exact (hn n (fun i j => C ⟨(s,n,i),j⟩) _ h).mono fun _ hi => hi.le

end OAI.NumberTheory.BSD.C10.Scan

end
end

/-!
# Skimming at one slice

Given a snapshot at a doubly-extended stage and a single quadrature,
the requirements on a scan over the raw piece, just over Ind.

We separate this from the whole outer realization; here we can make
assertions about the specific rendered representatives. Furthermore,
we use the gates to query from *any* earlier stage with embedding into
the initial word stage. We never need to lift a penalty to this initial
stage prior to making the assertions: we just need a spectator slot
extending the desired coefficient by an auxiliary with unit limiting
volume. This simplifies our remaining passages to quadrature limit
in that we keep the original-stage integrands.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Transport
open scoped Transport.External

namespace OAI.NumberTheory.BSD.C10.Scan


section
variable {e : Engine} {Ω : Sample}

/-- How to read a stage in a snapshot. -/
structure Observe {I : Idx} (s : XStage .unit Ω) (B E : e.External)
    (t : XStage I (Ω.pow I)) (F : e.External) where
  step : t.Emb (s.pow I)
  amp : F.Slot (Snapshot.ampPow B I ⊗ₓ E)
  backed : ∃ U, amp.Backed U ∧ U.lim.vol = 1

namespace Observe

variable {I : Idx} {s : XStage .unit Ω} {B E : e.External}
  {t : XStage I (Ω.pow I)} {F : e.External} (o : Observe s B E t F)
  (K : Keys s)

/-- Gates reading t. -/
def early : Gate t (K.v.pow I) :=
  (K.earlyGate I).pre o.step

def gate (f : I → Facet) : Gate t (K.h.pow I) :=
  (K.across f).pre o.step

theorem gate_ver :
    o.gate K (fun _ => .ver) = (o.early K).post (K.lateGate I).step :=
  rfl

theorem gate_hor :
    o.gate K (fun _ => .hor) = (K.lateGate I).pre (o.early K).step :=
  rfl

/-- Advance template for evaluation. -/
def advance (a : Formula e t.cfg F) :
    Formula e (K.h.pow I).cfg (Snapshot.ampPow B I ⊗ₓ E) :=
  ((a.tr o.step.hom).grow o.amp).tr (K.ext.pow I).hom

variable {q : Ω.Quad} (v : Snapshot e K.h B q)
  {Y : Ind → e.C.Obj} (d : ∀ i, v.Split i (Y i))

def render (i) (a : Formula e t.cfg F) :
    (Obj.tensor (fun _ : I => Y i) ⊗ₒ E.fin i).Cut :=
  v.render I E i (d i) (o.advance K a)

end Observe

/-- Pointwise pressure in stage. -/
def pointW {I : Idx} {E : e.External} (s : XStage I Ω) (t : ℝ)
    (p : Penalty (Formula e s.cfg E)) (x : QCol I) (ω : Ω) : ℝ :=
  s.p.W (s.X ω) (s.B * x) t p

end

variable {G : PhaseGroup} {D : Deck G} {A : Actual D} {Ω : Sample}
  {s : XStage .unit Ω} (K : Keys s) {q : Ω.Quad} {B : A.engine.External}
  (v : Snapshot A.engine K.h B q)
  {Y : Ind → D.A.N.Obj} (d : ∀ i, v.Split i (Y i))

/-- Run over a slice. -/
abbrev mini (σ : Scan D Y) {I : Idx}
    (E : A.engine.External) (c : I → Pick G Ind) :
    Ribbon D (fun i => Obj.tensor (fun _ : I => Y i) ⊗ₒ E.fin i) :=
  fun i => σ.run c (E.fin i) i

/-- Scan requirements at an observation. -/
structure Read (σ : Scan D Y) {I : Idx} {t : XStage I (Ω.pow I)}
    {E F : A.engine.External} (o : Observe s B E t F) : Prop where
  pressure (c : I → Pick G Ind) (l : ℝ) (p : Penalty (Formula A.engine t.cfg F)) :
    WLim (σ.mini E c) l (fun i => p.push (o.render K v d i))
      ((q.pow I).mean (pointW t l p (probes c indFilter)))
  lifts (c : I → Pick G Ind) (f : Facet) (hf : ∀ k, (c k).mode = f)
      (a : Formula A.engine t.cfg F) (g : Ω.pow I → ℝ)
      (hg : ∀ x, t.p.HasLift (t.X x) (t.B * probes c indFilter) a (g x)) :
    Rec (σ.mini E c) f (fun i => o.render K v d i a) ((q.pow I).mean g)
  shadow (T : Test A.engine t F) :
    ShLower (σ.mini E (plains .hor T.x)) (σ.mini E (plains .ver T.x)) T.level T.l
      (fun i => T.p.push (o.render K v d i)) ((q.pow I).mean (T.shadow (o.early K)))

/-- Scan requirements at a snapshot. -/
structure Skim (σ : Scan D Y) : Prop where
  small (f x) : Small (σ.raw f x) f 1
  zero (f i j) : σ.raw f 0 i j = Mold.blank D _
  ver (x i j) : σ.raw .ver x i j = σ.raw .ver x i 0
  read {I : Idx} {t : XStage I (Ω.pow I)}
      {E F : A.engine.External} (o : Observe s B E t F) : σ.Read K v d o

end OAI.NumberTheory.BSD.C10.Scan

/-!
## Placing samples

We ultimately have to read a pressure at one sample (Spot) through a
slot placement; the template cost has to be weighted by exactly the
quadrature weight. We give slot data and verify relevant properties.
-/

namespace OAI.NumberTheory.BSD.C10.Scan
variable {e : Engine} {Ω : Sample}

/-- After slot placement, weight w relative to normalized costs.
Here Y is the sample section, and X the coefficient-augmented section
(or possibly Y itself). -/
def Weighs {X Z : e.External} (Y : e.External) (a : X.Slot Z) (w : ℝ) : Prop :=
  ∃ U, a.Backed U ∧ Y.lim.vol * U.lim.vol = w

def placed {I : Idx} {s t : XStage I Ω} {E Z : e.External}
    (r : Spot t) (a : (r.sec e ⊗ₓ E).Slot Z) (g : s.Emb t)
    (i) (b : Formula e s.cfg E) : (Z.fin i).Cut :=
  (a.fin i).cut (r.stare g i b)

variable {q : Ω.Quad} {B : e.External} {s : XStage .unit Ω}

section Single

variable (v : Snapshot e s B q) (b : q.idx)

abbrev site : Spot s := ⟨q.point b, v.model b⟩

def siteSlot : ((site v b).sec e).Slot (v.part b) :=
  (External.Slot.left _ _).comp (.left _ _)

open External.Slot in
theorem siteWeighs : Weighs (v.siteSec b) (siteSlot v b) (q.wt b) := by
  refine ⟨_, (backed_left ..).comp (backed_left ..), ?_⟩
  rw [External.tens_lim, TensorVol.vol_tens, v.vol_amp, one_mul]
  exact v.vol_wt _

end Single

variable {I : Idx} {t : XStage I (Ω.pow I)} {E F : e.External}

abbrev panel (v : Snapshot e s B q) (I : Idx) (a : I → q.idx) :
    Spot (s.pow I) :=
  ⟨(q.pow I).point a, v.merge I a⟩

def panelSlot (v : Snapshot e s B q) (I : Idx) (a : I → q.idx) (E : e.External) :
    ((panel v I a).sec e).Slot (v.block I a E) :=
  (v.scope I a E).comp (.left _ _)

namespace Observe

variable (o : Observe s B E t F) (K : Keys s)

def last : t.Emb (K.h.pow I) := o.step.trans (K.ext.pow I)

variable (v : Snapshot e K.h B q) (a : I → q.idx)

def slot :
    ((panel v I a).sec e ⊗ₓ F).Slot (v.block I a E) :=
  (v.scope I a E).comp ((External.Slot.id _).tens o.amp)

theorem slot_left :
    (o.slot K v a).comp (.left _ _) = panelSlot v I a E := by
  simp [slot, panelSlot, External.Slot.comp_assoc]

open External.Slot in
theorem weighs :
    Weighs ((panel v I a).sec e) (o.slot K v a) ((q.pow I).wt a) := by
  obtain ⟨U,hb,hv⟩ := o.backed
  refine ⟨_, (v.backed_scope ..).comp (((backed_id _).tens hb).iso U.unitLeft), ?_⟩
  rw [External.tens_lim, TensorVol.vol_tens, hv, one_mul]
  exact v.vol_wtPow ..

/-- Rendered image in a single quadrature summand. -/
abbrev localCut := placed (panel v I a) (o.slot K v a) (o.last K)

private theorem fragment (i) (b : Formula e t.cfg F) :
    (v.fragment I a E (o.advance K b)).fin i = o.localCut K v a i b := by
  rw [Snapshot.fragment, advance, Formula.eval_tr, Formula.eval_grow,
    ← External.Slot.comp_cut]
  rfl

variable {Y : Ind → e.C.Obj} (d : ∀ i, v.Split i (Y i))

theorem render_eq :
    o.render K v d = fun i b =>
      (v.wordDirect I E i (d i)).cut fun a => o.localCut K v a i b := by
  funext i b
  simp_rw [render, Snapshot.render, fragment]

end Observe
end OAI.NumberTheory.BSD.C10.Scan

/-!
## Pin compatibility for merged model
-/

namespace OAI.NumberTheory.BSD.C10.Scan

variable {e : Engine} {Ω : Sample} {s : XStage .unit Ω} {B : e.External}
  {q : Ω.Quad} (v : Snapshot e s B q) (I : Idx) (a : I → q.idx)

abbrev subcfg (j : I) : (site v (a j)).q.cfg.Hom (panel v I a).q.cfg :=
  Config.inc I (fun j => (v.model (a j)).q.cfg) j

theorem subcfg_sep (j) : (subcfg v I a j).Separated :=
  (Config.cover_inc I (fun j => (v.model (a j)).q.cfg)).separated j

theorem subcfg_anc (p : I → Pins s) (j : I) :
    (subcfg v I a j).anc ((site v (a j)).anc (p j) ()) =
      (panel v I a).anc (Pins.word p) j :=
  Eq.symm (congrArg (fun f => f.anc ((p j).anc ()))
    (PConfig.Model.single_merge_view I (fun j => v.model (a j)) j))

open Slot in
theorem panelSlot_sub [e.Coherent] (E : e.External) (i : Ind) (j : I) :
    ((panelSlot v I a E).fin i).comp (e.secSlotFin (subcfg_sep v I a j) i) =
      (left _ _).comp
        ((single (fun j => (v.part (a j)).fin i) j).comp ((siteSlot v (a j)).fin i)) := by
  rw [panelSlot, External.Slot.comp_fin, comp_assoc]
  simp only [siteSlot, External.Slot.comp_fin, External.Slot.left_fin]
  exact v.fin_scope_sec I a E i j

end OAI.NumberTheory.BSD.C10.Scan
