module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CGSpec
import OAI.MathematicalPhysics.NewtonianGravity.Three.CG.Synthesis
import OAI.MathematicalPhysics.NewtonianGravity.Three.Budget
import OAI.MathematicalPhysics.NewtonianGravity.Three.ProgramNC
import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model.Weight
import OAI.MathematicalPhysics.NewtonianGravity.Three.GPredFlow
import OAI.MathematicalPhysics.NewtonianGravity.NC.Field

/-!
# Protected-tick compiler theorem

We complete the compiler theorem. The remaining obligation is prediction.

This file prices the log and frame constructions. Lengths in the
digital tower are late-short, so we can cheaply sum over a whole
traversal and even form a BCH truncation with all its entries.

We work at an outer filter, through families of late parameter
choices. Early choices (such as truncation orders) can be large
without spoiling cheapness. Late choices (such as segment counts)
can vary without bound in these families; in particular our method
does *not* unroll the locality expansions.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CG

open Filter NC Cal Mask
open scoped FastCore

section

variable {κ : Type} {o : Outer κ} {ι δ : κ → Type} {C : ∀ j, Ctx (ι j)} {C' : ∀ j, Ctx (δ j)}
  {D : Dim} {n : ∀ j, ι j → ℕ}

/-- Context for column traversals. -/
abbrev rows {ι : Type} (C : Ctx ι) (n : ι → ℕ) :=
  C.widen (fun i => Fin (n i)) (fun _ => Fin.val)

abbrev Rows (C : ∀ j, Ctx (ι j)) (n : ∀ j, ι j → ℕ) := fun j => rows (C j) (n j)

theorem rows_big (h : o.Big C) (n : ∀ j, ι j → ℕ) : o.Big (Rows C n) := h.widen ..

theorem address (hs : o.Short C n) :
    ∀ᶠ j in o.l, Runs .nc (rows (C j) (n j)) (fun z => z.2.val) := by
  refine (hs 1 one_pos).mono fun j hj => Runs.widen ?_
  refine hj.mono fun i hi v => v.isLt.le.trans ?_
  refine Nat.le_trans ?_ (Nat.pow_le_pow_right (by decide)
    (Nat.le_self_pow (by decide) ((C j).n i)))
  rw [Real.rpow_one] at hi
  exact_mod_cast hi

structure Count (o : Outer κ) (C : ∀ j, Ctx (ι j)) (n : ∀ j, ι j → ℕ) : Prop where
  short : o.Short C n
  runs : ∀ᶠ j in o.l, Runs .nc (C j) (n j)

theorem Count.free (h : Count o C n) : o.Free C n := .of_nc h.runs

theorem cheap_collect {H : ∀ j, NHam D (Rows C n j).l}
    (h : PolyCheap o (Rows C n) H) (hn : Count o C n) (big : o.Big C) :
    PolyCheap o C (fun j => collect (H j)) :=
  h.aggregate (fun _ _ => .refl _) hn.free hn.short
    (.const (fun _ => by change NCConst (1 : ℝ); nc) big) big

theorem cheap_mask {H : ∀ j, NHam D (C j).l} {a : ∀ j, ι j → Bool}
    (h : PolyCheap o C H) (ha : o.Free C a) (big : o.Big C) :
    PolyCheap o C (fun j => mask (a j) (H j)) := by
  unfold mask indicator
  exact h.scale (.ite (ha.eq (by nc)) (by nc) (by nc) big) big

/-! ## Frames -/

def FrameCheap (o : Outer κ) (C : ∀ j, Ctx (ι j)) (F : ∀ j, Frame D (C j).l) :=
  GCheap o C (fun j => (F j).val.toG)

variable {F G : ∀ j, Frame D (C j).l}

theorem FrameCheap.one (big : o.Big C) : FrameCheap o C (fun j => (1 : Frame D (C j).l)) :=
  GCheap.ident big

theorem FrameCheap.mul (h : FrameCheap o C F) (h' : FrameCheap o C G) (big : o.Big C) :
    FrameCheap o C (fun j => F j * G j) :=
  GCheap.comp h h' big

theorem FrameCheap.pull (h : FrameCheap o C F) (big : o.Big C')
    {p : ∀ j, δ j → ι j} (e : o.Ext C C' p)
    (t : ∀ j, Tendsto (p j) (C' j).l (C j).l) :
    FrameCheap o C' (fun j => pullFrame (t j) (F j)) :=
  GCheap.reidx h big e t

/-! ## Affordable kit -/

namespace Kit

structure Affordable (o : Outer κ) (C : ∀ j, Ctx (ι j)) (a : ∀ j, Kit D (C j).l) : Prop
    extends Model.OnBudget o C (fun j => (a j).M) where
  η : o.Cheap C (fun j => (a j).η)
  dep : ∃ d, ∀ j, (a j).depth = d
  ord : ∃ d, ∀ j, (a j).trunc = d

namespace Affordable

variable {a : ∀ j, Kit D (C j).l} (h : Affordable o C a) {H : ∀ j, NHam D (C j).l}
include h

theorem pull (v : ∀ j, View (C j).l (C' j).l)
    (e : o.Ext C C' (fun j => (v j).map)) :
    Affordable o C' (fun j => (a j).pull (v j)) :=
  ⟨h.toOnBudget.reindex e (fun j => (v j).tend), h.η.lift e, h.dep, h.ord⟩

private theorem time (b : Cmd D.d) : o.Cheap C (fun j i => b.time ((a j).η i)) := by
  have := h.big
  cases b with
  | hatch => exact .const (show ∀ _ : κ, NCConst (0 : ℝ) from by nc) h.big
  | negSmall => exact h.η.neg h.big
  | letter b =>
    by_cases e : b = .small
    · simpa only [Cmd.time, Letter.time, ite_eq_left e] using h.η
    · simp only [Cmd.time, Letter.time, ite_eq_right e, eq_ratCast]
      nc

private theorem fixed (b : Cmd D.d) :
    PolyCheap o C (fun j => (a j).M.fixed (a j).η b) := by
  unfold Model.fixed Shape.ham
  refine PolyCheap.nmono h.s h.inv b.shape.index ?_ h.big
  have q : NCConst (b.shape.coeff : ℝ) := by nc
  exact ((GCheap.const (h.time b) h.big).const_smul (fun _ => q) h.big).congr
    (.of_forall fun _ => Rat.cast_smul_eq_qsmul ..)

private theorem ad {b} (hb : o.Free C b) :
    PolyCheap o C (fun j => (a j).ad (b j)) := by
  have := h.big
  refine PolyCheap.neg (PolyCheap.sum (fun u _ => ?_) h.big) h.big
  exact (h.fixed u).scale (.ite (hb.eq (by nc)) (by nc) (by nc) h.big) h.big

theorem turn (hc : PolyCheap o C H) {b} (hb : o.Free C b) :
    PolyCheap o C (fun j => (a j).turn (b j) (H j)) := by
  obtain ⟨d, e⟩ := h.dep
  refine (PolyCheap.pbExp d (h.ad hb) hc h.tensor h.big).congr (.of_forall fun j => ?_)
  rw [← e j]; rfl

theorem vtrunc {X : ∀ j, NHam D (cols (C j).l (n j))}
    (hc : PolyCheap o (Rows C n) X) (hn : Count o C n) :
    PolyCheap o C (fun j => PolyHam.vtrunc (a j).M.tensor (a j).trunc (n j) (X j)) := by
  obtain ⟨d, e⟩ := h.ord
  simp only [e]
  exact PolyCheap.vtrunc d hc h.tensor hn.free hn.short h.big

theorem exp (hc : PolyCheap o C H) {p} (hp : p < 0)
    (hw : ∀ j, (a j).M.Weight p (H j)) :
    FrameCheap o C (fun j => (a j).M.exp (H j)) :=
  h.toOnBudget.exp hc hp hw

end Affordable
end Kit

/-! ## Sheets -/

theorem Kit.Affordable.fuse {a : ∀ j, Kit D (C j).l}
    (h : Kit.Affordable o C a)
    {n : ∀ j, Len (ι j)} (hn : Count o C (fun j => (n j).val))
    {s : ∀ j, Sheet D (C j).l (n j)}
    (pre : PolyCheap o C (fun j => (s j).pre))
    (post : PolyCheap o C (fun j => (s j).post))
    (mid : PolyCheap o (Rows C (fun j => (n j).val)) (fun j => (s j).mid)) :
    PolyCheap o C (fun j => (s j).fuse (a j)) := by
  let p j := (n j).plus
  let B := Rows C p
  have cp : Count o C p :=
    ⟨hn.short.add (.const h.big (fun _ => 2)) h.big,
      hn.runs.mono fun _ e => e.add (.const 2)⟩
  have indices : ∀ᶠ j in o.l,
      Runs .nc (B j) (n j).first ∧ Runs .nc (B j) (n j).last ∧
      Runs .nc (B j) (n j).middle ∧ Ext (rows (C j) (n j).val) (B j) (n j).focus := by
    filter_upwards [hn.runs, address cp.short] with j nj z
    have e : Ext (C j) (B j) Sigma.fst := .widen ..
    have len := nj.lift e
    have x : Runs .nc (B j) (n j).first := z.beq (.const 0)
    have y : Runs .nc (B j) (n j).last := z.beq (len.add (.const 1))
    exact ⟨x, y, (x.bool_or y).bool_not,
      .of_widen e ((z.sub (.const 1)).minNat (len.sub (.const 1)))⟩
  have big := rows_big h.big p
  have e : o.Ext C B (fun _ => Sigma.fst) := .widen ..
  refine h.vtrunc ?_ cp
  refine PolyCheap.add (PolyCheap.add ?_ ?_ big) ?_ big
  · exact cheap_mask (post.reidx big e _) (.of_nc (indices.mono fun _ h => h.1)) big
  · exact cheap_mask (mid.reidx big (.of_ext (indices.mono fun _ h => h.2.2.2)) _)
      (.of_nc (indices.mono fun _ h => h.2.2.1)) big
  · exact cheap_mask (pre.reidx big e _) (.of_nc (indices.mono fun _ h => h.2.1)) big

theorem Kit.Affordable.pad {a : ∀ j, Kit D (C j).l}
    (h : Kit.Affordable o C a)
    {H E : ∀ j, NHam D (C j).l}
    (hc : PolyCheap o C H) (ec : PolyCheap o C E) (b : Cmd D.d) :
    PolyCheap o C (fun j => (a j).pad (fun _ => b) (H j) (E j)) := by
  have hn : Count o C (fun j => (Len.single (ι j)).val) :=
    ⟨.const h.big (fun _ => 1), .of_forall fun _ => .const 1⟩
  exact h.fuse hn ec (h.turn ec (by nc))
    (hc.reidx (rows_big h.big _) (.widen ..) _)

/-! ## Calls -/

variable {K : κ → ℕ}

abbrev Calls (C : ∀ j, Ctx (ι j)) (P : ∀ j, Machine D (K j) (ι j)) :=
  fun j => callCtx (C j) (P j)

variable {P Q : ∀ j, Machine D (K j) (ι j)}

theorem calls_ext : o.Ext C (Calls C P) (fun _ => Prod.fst) :=
  .of_ext (.of_forall fun _ => callCtx_ext ..)

theorem visit_ext {ι δ : Type} {D : Dim} {K : ℕ} {P : Machine D K ι}
    {C : Ctx ι} {B : Ctx δ} {v : View C.l B.l} (x : Visit P v)
    (e : Ext C B v.map) (h : Runs .nc B x.state) :
    Ext (callCtx C P) B x.call :=
  mkCall_ext e h x.valid

/-! ## The layer calculation -/

namespace Layer

section Indices

variable {ι : Type} {K : ℕ} {P Q : Machine D K ι} (C : Ctx ι) (a : Layer C.l P Q)

structure Fast : Prop where
  bridge : Bridge.Easy C a.b
  child : Mealy.Easy C Q

abbrev rowsCtx := rows (callCtx C Q) (a.n (allCalls C.l Q)).val

/-- Context extensions needed for lookups in a traversal. -/
private structure IndicesOK : Prop where
  first : Ext (callCtx C P) (callCtx C Q) (a.first (.all C.l Q)).call
  emit : Runs .nc (callCtx C Q) (Visit.all C.l Q).emit
  across : Runs .nc (a.rowsCtx C) a.across
  side : Runs .nc (a.rowsCtx C) (a.side (.all C.l Q))
  snap : Ext (callCtx C P) (a.rowsCtx C) (a.snap (.all C.l Q)).call
  charge : Ext (callCtx C P) (a.rowsCtx C) (a.charge (.all C.l Q)).call

private theorem n_runs (h : a.Fast C) : Runs .nc (callCtx C Q) (a.n (allCalls C.l Q)).val :=
  (Runs.const 1).maxNat (h.bridge.len.lift (callCtx_ext C Q))

private theorem indices (h : a.Fast C) (hz : Runs .nc (a.rowsCtx C) (fun z => z.2.val)) :
    IndicesOK C a := by
  let v := allCalls C.l Q
  let B := callCtx C Q
  let R := a.rowsCtx C
  have e : Ext C B v.map := callCtx_ext ..
  have f : Ext B R Sigma.fst := .widen ..
  have g : Ext C R (a.wideView v).map := e.trans f
  have ht : Runs .nc R a.time :=
    ((a.n_runs C h).lift f).sub (hz.add (.const 1))
  have state := h.child.runs_state
  have emit := h.child.emit e state
  have payload := ht.pair (state.lift f)
  exact {
    first := visit_ext _ e (h.bridge.snap e ((Runs.const 0).pair state))
    emit := emit
    across := h.bridge.across g ht
    side := ((emit.lift f).pair (h.bridge.flip g ht)).finite (Function.uncurry gate)
    snap := visit_ext _ g (h.bridge.snap g payload)
    charge := visit_ext _ g (h.bridge.charge g payload) }

end Indices

/-- Cheap prediction propagates through a layer. The boundary
weight is used for predicting the frame correction. -/
theorem price (a : ∀ j, Layer (C j).l (P j) (Q j))
    (k : Kit.Affordable o C (fun j => (a j).k))
    (fast : ∀ j, (a j).Fast (C j))
    (short : o.Short C (fun j i => ((a j).b i).len))
    (wt : ∀ j, Light ((a j).k.M.calls (Q j)) ((a j).enter (.all (C j).l (Q j))))
    (hc : PolyCheap o (Calls C P) (fun j => (a j).H))
    {F} (frame : FrameCheap o (Calls C P) F) :
    PolyCheap o (Calls C Q) (fun j => (a j).output) ∧
      FrameCheap o (Calls C Q) (fun j => (a j).frame (F j)) := by
  let v j := allCalls (C j).l (Q j)
  let x j := Visit.all (C j).l (Q j)
  let B := Calls C Q
  have e : o.Ext C B (fun j => (v j).map) := calls_ext
  let n j := (a j).n (v j)
  let R := Rows B (fun j => (n j).val)
  have base := k.pull (C' := B) v e
  have etc : o.Ext B R (fun _ => Sigma.fst) := .widen ..
  have wide := k.pull (C' := R) (fun j => (a j).wideView (v j)) (e.trans etc)
  have ticks : Count o B (fun j => (n j).val) :=
    ⟨.max (.const base.big (fun _ => 1)) (short.lift e),
     .of_forall fun j => (a j).n_runs _ (fast j)⟩
  have idx := (address ticks.short).mono fun j hj => (a j).indices (C j) (fast j) hj
  have snap := hc.reidx wide.big (.of_ext (idx.mono fun _ h => h.snap))
    (fun j => ((a j).snap (x j)).tend)
  have charge := hc.reidx wide.big (.of_ext (idx.mono fun _ h => h.charge))
    (fun j => ((a j).charge (x j)).tend)
  have across := Outer.Free.of_nc (idx.mono fun _ h => h.across)
  have enter := cheap_collect (cheap_mask charge across wide.big) ticks base.big
  have leave := cheap_collect (cheap_mask snap across wide.big) ticks base.big
  constructor
  · have post := base.turn (leave.neg base.big) (.of_nc (idx.mono fun _ h => h.emit))
    have mid := wide.turn snap (.of_nc (idx.mono fun _ h => h.side))
    exact base.fuse ticks enter post mid
  · exact (frame.pull base.big (.of_ext (idx.mono fun _ h => h.first)) _).mul
      (base.exp enter light_neg wt) base.big

end Layer
end

/-! ## Compiling in families

We split after the compiler's output prediction rank but before the
prediction ranks and shortness rank we rely on. Thus at fixed early
knobs, input rates can be arbitrarily small etc., while our obligations
are fixed. Also the number of layers, degree and truncation bounds
depend just on early knobs.
-/

abbrev Batch (D : Dim) := SplitBatch 25000 (Rig D)

namespace Batch

variable {D : Dim} {κ : Type} (b : Batch D κ)

abbrev ι (i : κ) := (b.t i).ι
abbrev C (i : κ) := (b.t i).C
abbrev B (i : κ) := (b.t i).B
abbrev J := layers b.early

theorem big : b.o.Big b.C :=
  .of_forall fun i => (b.t i).accurate.tends

theorem budget : Model.OnBudget b.o b.C (fun i => (b.t i).M) :=
  .of_accurate (.of_forall fun i => (b.t i).accurate) b.early (fun _ => rfl)
    (b.high (by decide))

theorem affordable (j : ℕ) : Kit.Affordable b.o b.C (fun i => (b.t i).kit j) :=
  ⟨b.budget, Outer.cheap_eta b.big b.k,
   ⟨depth b.early j, fun _ => rfl⟩, ⟨order b.early, fun _ => rfl⟩⟩

theorem short {m : ∀ i, b.ι i → ℕ}
    (h : ∀ i, ∀ᶠ z in (b.C i).l, Mask.Short (b.k i) ((b.C i).n z) (m i z)) :
    b.o.Short b.C m := by
  intro r hr
  filter_upwards [(b.low (s := 36000) (by decide)).eventually (gt_mem_nhds hr)]
    with i e
  exact ((short_rate (h i)).eventually_lt_exp (b.t i).accurate.tends e).mono fun _ h => h.le

theorem bottom : PolyCheap b.o (Calls b.C b.B) (fun i => (b.t i).b.H) where
  finite := ⟨b.early.ord 12500, .of_forall fun i => (b.t i).good.deg⟩
  coeff m := by
    have h := b.budget.reindex (calls_ext (P := b.B)) (fun _ => calls_fst)
    exact cheap_of_rank (b.high (s := 26000) (by decide))
      (h.scale.moderate (.of_forall fun i => ((b.t i).good.tick.weight.coeff_est m).gest))
      (.of_forall fun i => (b.t i).good.pred m)

variable {j : ℕ}

abbrev Stages (j : ℕ) := ∀ i, (b.t i).Stage j

def Priced (s : b.Stages j) (d : ∀ i, (s i).Ready) : Prop :=
  PolyCheap b.o (fun i => (s i).ctx) (fun i => (d i).H) ∧
    FrameCheap b.o (fun i => (s i).ctx) (fun i => (d i).F)

/-- Calibration through all stages, with cheap decks. -/
theorem compile (A : BCH.Results) (s : b.Stages j) :
    ∃ d, b.Priced s d := by
  induction j with
  | zero =>
    choose h e using fun i => (s i).seed_surj
    rw [funext e]
    exact ⟨fun i => (b.t i).init (h i),
      b.bottom, .one (b.big.lift (calls_ext (P := b.B)))⟩
  | succ j ih =>
    choose f e using fun i => (s i).full_surj
    rw [funext e]
    obtain ⟨d, h⟩ := ih fun i => (f i).prev
    refine ⟨fun i => (f i).next (d i) A, ?_⟩
    let a i := (f i).layer (d i)
    exact Layer.price (o := b.o) (C := b.C) a (b.affordable j)
      (fun i => ⟨(f i).easy, (f i).node.easy⟩)
      (b.short (fun i => (f i).short))
      (fun i => (a i).weight_border (d i).grade ((a i).charge (.all ..)))
      h.1 h.2

/-! ## Wrapping the letters -/

theorem flank : b.o.Cheap b.C (fun i => mass (b.t i).flank) := by
  refine .natCast (.of_nc (.of_forall fun i => (b.t i).runs_flank)) ?_ b.big
  refine ⟨1, .of_forall fun i => ?_⟩
  have le : (b.k i).pad / 2 < 1 :=
    (half_lt_self ((b.k i).lo_pos _)).trans_le ((b.k i).lo_le_one _)
  filter_upwards [(b.k i).rate_flank.eventually_lt_exp (b.t i).accurate.tends le] with z hz
  exact (Real.norm_natCast _).trans_le hz.le

abbrev tops : b.Stages b.J := fun i => (b.t i).top

end Batch

/-! ## Individual endpoints -/

namespace Rig

variable {D : Dim} {k : Knobs} (r : Rig D k) (d : r.top.Ready)

theorem sample_ext (u : Cmd D.d) :
    Ext r.top.ctx r.C ((r.crown d).sample u (.id _)).call :=
  visit_ext _ (.refl _)
    ((Runs.const 0).pair (r.input.easy.sample (.refl _) (.const u)))

theorem enter_ext :
    Ext r.top.ctx r.C (r.crown d).enterSite.call :=
  visit_ext _ (.refl _)
    ((Runs.const 0).pair (r.input.easy.fwd (.refl _) (.const 0)))

theorem leave_ext :
    Ext r.top.ctx r.C (r.crown d).leaveSite.call :=
  visit_ext _ (.refl _) (.const (0, 0))

variable (u : Bool)

theorem w_run : Runs .nc r.C ((r.cut d).w u) := by
  have h := r.output.easy.journal
  cases u
  · exact h.first
  · exact h.len.sub h.last

theorem w_le : ∀ᶠ z in r.C.l, (r.cut d).w u z ≤ (r.journal z).len := by
  filter_upwards [(r.cut d).ok] with z hz
  cases u
  · exact hz.first_le.trans hz.last_lt.le
  · exact Nat.sub_le ..

theorem scan_ext (z : Runs .nc (rows r.C ((r.cut d).w u)) (fun z => z.2.val)) :
    Ext (callCtx r.C r.B) (rows r.C ((r.cut d).w u)) ((r.cut d).scan u).call := by
  have e : Ext r.C (rows r.C ((r.cut d).w u)) Sigma.fst := .widen ..
  have h := r.output.easy.journal
  have start : Runs .nc r.C ((r.cut d).start u) := by
    cases u
    · exact .const 0
    · exact h.last
  exact visit_ext _ e (h.snap e
    ((start.lift e).add (((r.w_run d u).lift e).sub (z.add (.const 1)))))

end Rig

namespace Batch

variable {D : Dim} {κ : Type} (b : Batch D κ) (d : ∀ i, (b.tops i).Ready)

abbrev crown (i) := (b.t i).crown (d i)
abbrev cut (i) := (b.t i).cut (d i)

theorem letters (h : b.Priced b.tops d) (u : Letter D.d) :
    PolyCheap b.o b.C (fun i => (b.crown d i).letters.H u) := by
  have share (v) : PolyCheap b.o b.C (fun i => (b.crown d i).share v) :=
    h.1.reidx b.big (.of_ext (.of_forall fun i => (b.t i).sample_ext (d i) v)) _
  exact (b.affordable b.J).pad (share (.letter u)) ((share .blank).scale b.flank b.big)
    (.letter u)

theorem w_count (u) : Count b.o b.C (fun i => (b.cut d i).w u) where
  short :=
    (b.short (m := fun i z => ((b.t i).journal z).len)
      (fun i => (b.t i).output.ok.mono fun _ h => h.short)).mono
    (.of_forall fun i => (b.t i).w_le (d i) u)
  runs := .of_forall fun i => (b.t i).w_run (d i) u

theorem log (u) : PolyCheap b.o b.C (fun i => (b.cut d i).log u) := by
  have c := b.w_count d u
  exact (b.affordable b.J).vtrunc
    (b.bottom.reidx (rows_big b.big _)
      (.of_ext ((address c.short).mono fun i => (b.t i).scan_ext (d i) u)) _) c

theorem enter (h : b.Priced b.tops d) :
    FrameCheap b.o b.C (fun i => (b.cut d i).enter) :=
  ((b.affordable b.J).exp ((b.log d true).neg b.big) (by norm_num)
    (fun i => ((b.cut d i).weight_log true).neg)).mul
    (h.2.pull b.big (.of_ext (.of_forall fun i => (b.t i).enter_ext (d i))) _) b.big

theorem leave (h : b.Priced b.tops d) :
    FrameCheap b.o b.C (fun i => (b.cut d i).leave) :=
  ((b.affordable b.J).exp (b.log d false) (by norm_num)
    (fun i => (b.cut d i).weight_log false)).mul
    (h.2.pull b.big (.of_ext (.of_forall fun i => (b.t i).leave_ext (d i))) _) b.big

theorem solved (A : BCH.Results) : ∀ᶠ i in b.o.l, (b.t i).Solved := by
  obtain ⟨d, h⟩ := b.compile A b.tops
  let r := b.early.lo 24500
  let p := b.early.hi 24500
  have hr : 0 < r := b.early.lo_pos _
  filter_upwards [
    eventually_all.mpr (fun u => (b.letters d h u).all_pred b.big hr p),
    GCheap.pred (b.enter d h) r hr p, GCheap.pred (b.leave d h) r hr p]
    with i l g f
  exact (b.t i).solved (d i) A ⟨l, g, f⟩

end Batch

/-! ## Splitting and compiling -/

theorem solves (A : BCH.Results) (D : Dim) :
    ∀ᶠ k in hierarchy, ∀ r : Rig D k, r.Solved :=
  hierarchy_test 25000 fun _ b => Batch.solved b A

theorem works {D : Dim} {k : Knobs} (f : Fit D k) (compile : ∀ r : Rig D k, r.Solved)
    {ι : Type} {C : Ctx ι} {R : ι → Recurrent (Cmd D.d)} {c : ι → Controller (Cmd D.d)}
    (input : Input C k Cmd.hatch R) (output : Output C k Cmd.blank Cmd.hatch c)
    (tower : HasTower C k symbols R c) : Works D C k R c := by
  intro M accurate b good
  obtain ⟨width, front, ⟨t⟩, fin⟩ := tower
  exact compile ⟨ι, C, f, R, c, input, output, M, accurate, b, good, width, front, t, fin⟩

public theorem contract : BCH.Results → Mask.TowerTheorem → Contract := by
  intro A T D
  filter_upwards [fit D, solves A D, T (symbols (d := D.d)) symbols_ok]
    with k f compile build ι C R input
  obtain ⟨c, output, tower⟩ := build C R input
  exact ⟨c, output, fun _ _ _ e => works f compile (input.lift e) (output.lift e) (tower e)⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.CG
