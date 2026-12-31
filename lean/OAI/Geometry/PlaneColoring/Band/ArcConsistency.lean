module

public import OAI.Geometry.PlaneColoring.Band.Projections
public import OAI.Geometry.PlaneColoring.Band.RawRay
public import OAI.Geometry.PlaneColoring.Band.RayEscape
public import OAI.Geometry.PlaneColoring.Band.LinkRestriction
public import OAI.Geometry.PlaneColoring.Book.Base

/-!
# Arc consistency on edge rows

Uniform batching of three symbol challenges: aim for a zone,
meet a compulsory mark (vertex or gate), or make progress escaping
a signature cell. The presentation here aids factoring the search
for possible witness ray `y`:

* a mode-dependent key of `y` has a prescribed value, possibly computed
  from an additional small index (for vertex marks, a pipe index in the
  marked set, which typically is sparse).
* the relative gap of `y` to our symbol `x` is constrained using just the
  two zone labels and a few bits of control.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band.ArcConsistency
open Book Pipes Angular SIMD

/-- Static part of the play (which action, but not which mark or zone).
If `node`: vertex mark on endpoint `side`. Else if `esc`: escape on
side `side`. Else: zone if `side` is false and gate (positive wish
zero) otherwise. -/
structure Mode where
  side : Bool
  esc : Bool
  node : Bool
deriving DecidableEq, Repr, Inhabited, Codec

abbrev Key := BitVec 12
abbrev Idx := BitVec 10

structure Pool where
  node : Bool
  mask : BitVec 24
deriving DecidableEq, Repr, Inhabited, Codec

structure Query where
  pool : Pool
  fixed : Key
  ty : Ty
  rot : GI
deriving DecidableEq, Repr, Inhabited, Codec

/-- Sparse set of indices. -/
def hit (d : Tree) (p : Pool) (i : Idx) : Bool :=
  if p.node then d.masks.row (p.mask ++ i).toNat else i == 0

def key (q : Query) (i : Idx) : Key :=
  if q.pool.node then q.rot.inv.q (q.ty ++ i)
  else q.fixed

variable (A : Atlas)
variable (w : RayId → Wants) (d : Tree)

def zone (x : RayId) := (A.ray x).d
def sig (x : RayId) (side : Bool) := raySig A default x side

def escKey (x : RayId) (side : Bool) : Key :=
  let s := sig A x side
  0#1 ++ s.1 ++ s.2 ++ cell (zone A x) side

/-- Response key. -/
def value (m : Mode) (y : RayId) : Key :=
  if m.node then (A.ray y).q m.side
  else if m.esc then escKey A y (!m.side)
  else if m.side then 0 else (zone A y).setWidth 12

/-- Eligibility as a response. -/
def ok (m : Mode) (y : RayId) : Bool :=
  if m.node then true
  else if m.esc then
    !(isOpenGap (zone A y)) || sig A y m.side != sig A y (!m.side)
  else if m.side then wantsBit (w y) 0 else true

/-- The marks and zones are extra parameters of the play. -/
def query (m : Mode) (k : Link) (x : RayId) (a : Mark) (z : GapI) : Query :=
  if m.node then
    ⟨⟨true, (d.get a).mask⟩, 0, k.sp.ty m.side, (k.port m.side).g⟩
  else
    let fixed :=
      if m.esc then escKey A x m.side
      else if m.side then 0 else z.setWidth 12
    ⟨⟨false, 0⟩, fixed, 0, 0⟩

def aim (zx z : GapI) := addCode z zx.flip

def enabled (m : Mode) (k : Link) (a : Mark) (z : GapI) : Bool :=
  if m.node then d.mark (k.port m.side).i a
  else if m.esc then true
  else if m.side then wantsBit k.gate.pos 0
  else z.valid

def twice (m : Mode) (a : Mark) := m.node && d.twice a

/-- Constraint on relative gap. -/
def fits (m : Mode) (b : Bool) (zx zy δ : GapI) : Bool :=
  feasible zx δ zy &&
    if m.node then !b || δ != 0
    else if m.esc then
      shortGap δ m.side &&
        (isOpenGap δ || (!(isOpenGap zx) && !(isOpenGap zy)))
    else if m.side then true else δ == aim zx zy

private lemma aim_valid (u v : GapI) (hu : u.valid) (hv : v.valid) :
    (aim u v).valid ∧ feasible u (aim u v) v := by
  revert u v; decide

private lemma rebuild (q : Q) : (q.ty ++ q.idx) = q := by
  unfold Q.ty Q.idx
  exact BitVec.extractLsb'_append_extractLsb'

variable {H : Cover} {s : Score H} {d : Tree}
variable (p : PreferredFrames d s)
variable [Sound] [Census s] [SweepHypotheses s] [A.Correct] [A.Good s]

local notation "T" => edgeSetup A p w

omit [SweepHypotheses s] in
private lemma pair_feasible {k x δ y} (hp : (T).Pair k x δ y) :
    feasible (zone A x) δ (zone A y) := by
  have h := ((T).pair_facts _ _ _ _ hp).2.2.2.2
  rw [Params.compat] at h
  exact (Bool.or_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2
    |>.resolve_left (by intro e; cases e)

private lemma mark {k x} (h : (T).Sym k x) (m : EdgeMark) (he : (T).mark k m) :
    ∃ y δ, (T).Pair k x δ y ∧ (T).hit k m y ∧
      (!(T).twice k m || δ != 0) := by
  let r : Demand EdgeMark := ⟨0, m, 0, 0, 0, ⟨0,0⟩⟩
  obtain ⟨y,δ,hp,hy⟩ := (T).sym_demand _ _ r h
  obtain ⟨ht,hg⟩ := hy he
  refine ⟨y,δ,hp,ht,?_⟩
  change goodGap (if (T).twice k m then 1 else 0) δ at hg
  revert hg
  cases (T).twice k m
  · simp
  · exact id

theorem arc (k : Link) (x : RayId) (m : Mode) (a : Mark) (z : GapI) :
    (T).Sym k x →
    ∃ y δ i, (T).Pair k x δ y ∧
      (enabled d m k a z →
        hit d (query A d m k x a z).pool i ∧
        key (query A d m k x a z) i = value A m y ∧
        ok A w m y ∧
        fits m (twice d m a) (zone A x) (zone A y) δ) := by
  intro h
  by_cases he : enabled d m k a z = true
  swap
  · exact ⟨_,_,0,(T).sym_diag _ _ h, fun he' => (he he').elim⟩

  obtain ⟨side,esc,node⟩ := m
  cases node
  swap
  · -- Vertex mark.
    obtain ⟨y,δ,hp,hm,ht⟩ := mark A w p h ⟨false,0,side,a⟩ he
    let g := (k.port side).g
    let t := k.sp.ty side
    let q := (A.ray y).q side
    refine ⟨y,δ,(g.q q).idx,hp, fun _ => ⟨hm,?_,rfl,?_⟩⟩
    · change g.inv.q (t ++ (g.q q).idx) = q
      have hq : q.valid ∧ q.ty = t ∧ g.stab t :=
        ray_legal A p w k y side ((T).pair_facts _ _ _ _ hp).2.1
      have et : (g.q q).ty = t := by rw [GI.ty_q]; exact hq.2.1
      rw [← et, rebuild]
      exact Projections.inv_q hq.1 (by rw [hq.2.1]; exact hq.2.2)
    · rw [fits, Bool.and_eq_true]
      exact ⟨pair_feasible A w p hp, ht⟩

  cases esc
  swap
  · -- Escape. Signature must change if new zone is open.
    obtain ⟨y,δ,hp,hs,hg,hc,hcheck,hn⟩ :=
      (T).sym_exit (raySig A) (raySig_regular A p w) _ _ side h
    change sig A y (!side) = sig A x side at hs
    have hex (hδ : ¬ isOpenGap δ) :
        isOpenGap (zone A x) = false ∧ isOpenGap (zone A y) = false := by
      obtain ⟨hx,hy⟩ := hcheck hδ
      rw [exactZone, Bool.and_eq_true, Bool.not_eq_true'] at hx hy
      exact ⟨hx.1,hy.1⟩
    refine ⟨y,δ,0,hp,fun _ => ⟨rfl,?_,?_,?_⟩⟩
    · change escKey A x side = escKey A y (!side)
      have ec : cell (zone A y) (!side) = cell (zone A x) side := congr_arg Cells.a hc
      simp only [escKey, hs, ec]
    · simp [ok, hs]
      cases hy : isOpenGap (zone A y)
      · exact .inl rfl
      right
      apply hn
      constructor
      · by_contra hδ
        exact Bool.false_ne_true ((hex hδ).2.symm.trans hy)
      · rw [Params.isOpenZone, Bool.and_eq_true]
        exact ⟨hy,rfl⟩
    · simp only [fits, Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
           Bool.not_eq_true']
      exact ⟨pair_feasible A w p hp,hg,or_iff_not_imp_left.mpr hex⟩

  cases side
  · -- Zone.
    let zx := zone A x
    have hz : (T).validZone k ⟨z,0⟩ := by
      change (z.valid && true) = true
      rw [Bool.and_true]
      exact he
    have hx := ((T).sym_facts _ _ h).2
    change (zx.valid && true) = true at hx
    rw [Bool.and_true] at hx
    obtain ⟨hd,hf⟩ := aim_valid zx z hx he
    obtain ⟨y,hy⟩ := (T).sym_zone _ _ ⟨z,0⟩ (aim zx z) h
    obtain ⟨hp,ey,_⟩ := hy ⟨hz,by
      rw [Params.compat, Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨hd,hf⟩,rfl⟩⟩
    have eq : zone A y = z := congr_arg Zone.da ey
    refine ⟨_,_,0,hp,fun _ => ⟨rfl,?_,rfl,?_⟩⟩
    · exact congr_arg (BitVec.setWidth 12) eq.symm
    · simp [fits, eq]
      exact ⟨hf,rfl⟩
  · -- Positive gate bit.
    obtain ⟨y,δ,hp,hm,_⟩ := mark A w p h ⟨true,0,false,a⟩ he
    refine ⟨y,δ,0,hp,fun _ => ⟨rfl,rfl,hm,?_⟩⟩
    rw [fits, Bool.and_eq_true]
    exact ⟨pair_feasible A w p hp,rfl⟩

end OAI.Geometry.PlaneColoring.Band.ArcConsistency

namespace OAI.Geometry.PlaneColoring.Band.ArcConsistency
open Book Pipes Angular

def core (d : Tree) (s : Spine) : Link :=
  ⟨s, .root d (s.ty false), .root d (s.ty true), .any⟩

def half (d : Tree) (s : Spine) (r : Bool) (u : Port) : Link :=
  let k := core d s
  ⟨s, if r then k.p0 else u, if r then u else k.p1, .any⟩

variable {H : Cover} {s : Score H} {d : Tree}
variable (A : Atlas) (p : PreferredFrames d s) (w : RayId → Wants)
variable [Sound] [Census s] [A.Correct] [A.Good s] [d.Good]

/-- Project the response pipe and the dyad starting at the pivot angle,
without changing node frame further (cf. `Projections.sym_node`). -/
theorem pivot (k : Link) (y : RayId) (r : Bool) :
    (edgeSetup A p w).Sym k y →
      p.node.Pair (k.port r).i ((k.port r).g.q (k.sp.pivot r))
        ((k.port r).g.gap ((A.ray y).gap r)) (portPipe A k r y) ∧
      p.node.Sym (k.port r).i (portPipe A k r y) ∧
      (edgeSetup A p w).Sym (half d k.sp r (k.port r)) y := by
  intro hy
  have limb : (edgeSetup A p w).Sym (half d k.sp r (k.port r)) y := by
    have e := sym_slice A p w k y (!r) r false hy
    cases r <;> exact e
  obtain ⟨e, a, h, rfl⟩ := edge_sym_iff.mp hy
  have hd := h.docks r
  rw [h.pipe]
  refine ⟨PreferredFrames.node_pair.mpr ⟨_, e.angle r, a, hd.fit, ?_, ?_, rfl⟩,
    PreferredFrames.node_sym.mpr ⟨_, a, hd.fit, rfl⟩, limb⟩
  · rw [PreferredFrames.docks.dst, View.pipe_turn, Edge.pipe, h.sp]
  · rw [PreferredFrames.docks.dst, View.gap_turn, Atlas.ray_rid, Edge.gap_ray]

end OAI.Geometry.PlaneColoring.Band.ArcConsistency

namespace OAI.Geometry.PlaneColoring.Band.ArcConsistency
open Book Pipes Angular

def has (m : BitVec 12) (δ : GapI) : Bool :=
  m.getLsbD δ.toNat

def narrow (x y : RayId) (r : Bool) (m : BitVec 12) :=
  m &&& Base.gaps ((base.ray x).q r) ((base.ray y).q r)

variable {H : Cover} {s : Score H} {d : Tree}
variable (p : PreferredFrames d s) (w : RayId → Wants)
variable [Sound] [Census s] [base.Correct] [base.Good s] [d.Good]

/-- Specialize to the concrete atlas: the gap test at either endpoint
can be applied to a mask, preserving the true gap. -/
theorem trim (k : Link) (x : RayId) (δ : GapI) (y : RayId)
    (r : Bool) (m : BitVec 12) :
    (edgeSetup base p w).Pair k x δ y →
    (has m δ →
      (narrow x y r m != 0) ∧ has (narrow x y r m) δ) := by
  intro h hy
  have hp := (pair_port base p w k x δ y r h).1
  have hit : has (narrow x y r m) δ = true := by
    rw [has, narrow, BitVec.getLsbD_and, Bool.and_eq_true]
    exact ⟨hy, ((Bool.and_eq_true _ _).mp hp).2⟩
  refine ⟨?_, hit⟩
  have hz : has 0 δ = false := by simp [has]
  simpa using show narrow x y r m ≠ 0 from fun e =>
    Bool.false_ne_true (((congrArg (fun u => has u δ) e).trans hz).symm.trans hit)

end OAI.Geometry.PlaneColoring.Band.ArcConsistency
