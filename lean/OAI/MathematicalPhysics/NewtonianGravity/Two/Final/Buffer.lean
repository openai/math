module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.WingsSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisBasic
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Calls
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trip.Cost
import OAI.MathematicalPhysics.NewtonianGravity.NC.Implicit
import OAI.MathematicalPhysics.NewtonianGravity.NC.At
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import OAI.MathematicalPhysics.NewtonianGravity.Two.Calculus

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Wing

open Filter Metric Set NC
open scoped Topology

variable {d : ℕ}

variable {P : Plant d} {C k N : ℕ}

/-! ### Concatenation and reversal (compare the tour estimates) -/

variable {T U : ℕ → Trip d} {b : Bool} {s t : ℕ → Set (Loc d)}

public lemma Reliable.mono (h : Reliable P C T b s) {D : ℕ} (hle : C ≤ D) :
    Reliable P D T b s :=
  ⟨h.safe.mono hle, h.fast⟩

private lemma Reliable.subset (h : Reliable P C T b s) (ht : ∀ i, t i ⊆ s i) :
    Reliable P C T b t :=
  ⟨h.safe.comp (f := id) (tendsto_wide.mpr
      ⟨tendsto_top, wide_mem.mono fun _ hx => ht _ hx⟩),
    fun hk hi => (h.fast hk hi).mono fun i _ hx => ⟨ht i hx.1, hx.2⟩⟩

private lemma Reliable.concat (hT : Reliable P C T b s) (hU : Reliable P C U b t)
    (hm : ∀ i, (T i).finish b = (U i).start b)
    (maps : ∀ i, MapsTo ((T i).map b).eval (s i) (t i)) :
    Reliable P (300*C) (fun i => (T i).concat b (U i)) b s := by
  constructor
  · have hu : Tendsto (fun z => (z.1, ((T z.1).map b).eval z.2))
        (OAI.MathematicalPhysics.NewtonianGravity.wide ⊤ s)
          (OAI.MathematicalPhysics.NewtonianGravity.wide ⊤ t) :=
      tendsto_wide.mpr ⟨tendsto_top, wide_mem.mono fun _ hx => maps _ hx⟩
    have hc := hT.safe.concat (hU.safe.comp hu) (.of_forall fun _ => hm _)
    refine hc.congr .rfl .rfl (.of_forall fun z => ?_)
    dsimp only
    rw [Trip.map_concat (hm _), Arr.eval_mul]
  · intro _ hk hi
    exact (hT.fast hk hi).concat (hU.fast hk hi) hm fun i _ hx => ⟨maps i hx.1, hx.2⟩

@[expose] public def reversed (T : ℕ → Trip d) (b : Bool) (s : ℕ → Set (Loc d)) (i : ℕ) :=
  ((T i).map (!b)).eval ⁻¹' s i

public lemma Reliable.reverse (h : Reliable P C T b s) :
    Reliable P C T (!b) (reversed T b s) := by
  have eq i x : ((T i).map b).eval (((T i).map (!b)).eval x) = x := by
    rw [Trip.map_not, Arr.eval_eval_inv]
  constructor
  · have hr : Tendsto (fun z => (z.1, ((T z.1).map (!b)).eval z.2))
        (OAI.MathematicalPhysics.NewtonianGravity.wide ⊤ (reversed T b s))
          (OAI.MathematicalPhysics.NewtonianGravity.wide ⊤ s) :=
      tendsto_wide.mpr ⟨tendsto_top, wide_mem (s := reversed T b s)⟩
    exact (h.safe.comp hr).reverse.congr .rfl (.of_forall fun _ => eq _ _) .rfl
  intro K hk hi α D i x di pi hx he
  have g := (h.fast hk hi) (x := fun a => ((T (i a)).map (!b)).eval (x a)) di pi
    (hx.elim (fun hs => .inr (hs.congr (.of_forall fun _ => (eq _ _).symm))) .inl) he
  exact g.flip.congr .rfl (.of_forall fun _ => eq _ _)

/-! ### NC evaluation of fixed trip ingredients, including backwards -/

section

variable {A : Arr d} {x : Loc d} {p q : Prim d}

public lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Arr.NCAt.eval_nc (h : A.NCAt x) :
    NCAt A.eval x :=
  NCAt.id.fst.pair (NCAt.fst h)

public lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Arr.NCAt.inv (h : A.NCAt x)
    (hr : A.Reg p q x) :
    A⁻¹.NCAt (A.eval x) := by
  have h' : A.NCAt (A⁻¹.eval (A.eval x)) := by rw [Arr.eval_inv_eval]; exact h
  have hi : NCAt A⁻¹.eval (A.eval x) := by
    refine NCAt.of_inverse (f := A.eval) h'.eval_nc hr.inv.analytic_eval.continuousAt
      (.of_forall fun _ => Arr.eval_eval_inv _ _) ?_
    rw [Arr.eval_inv_eval]
    exact hr.invertible_eval
  exact hi.snd.pair ((NCAt.snd h').comp hi).neg

variable {K : Set (Loc d)} {α : Type} {D : Ctx α} {z : α → Loc d}

private lemma run_both (hc : IsCompact K) (hn : ∀ x ∈ K, A.NCAt x)
    (hr : ∀ x ∈ K, A.Reg p q x)
    (hm : ∀ᶠ i in D.l, z i ∈ K) (h : RunsR .nc D z ∨ RunsR .nc D (A.eval ∘ z)) :
    RunsR .nc D z ∧ RunsR .nc D (A.eval ∘ z) ∧ RunsR .nc D (A.K ∘ z) := by
  have ht : Tendsto z D.l (𝓝ˢ K) :=
    fun _ hs => hm.mono fun _ hx => subset_of_mem_nhdsSet hs hx
  have hz : RunsR .nc D z := by
    rcases h with h|h
    · exact h
    have cc : ContinuousOn A.eval K :=
      fun x hx => (hr x hx).analytic_eval.continuousAt.continuousWithinAt
    have tt : Tendsto (A.eval ∘ z) D.l (𝓝ˢ (A.eval '' K)) :=
      fun _ hs => hm.mono fun _ hx => subset_of_mem_nhdsSet hs ⟨_, hx, rfl⟩
    have hi : ∀ y ∈ A.eval '' K, NCAt A⁻¹.eval y := by
      rintro _ ⟨x, hx, rfl⟩
      exact ((hn x hx).inv (hr x hx)).eval_nc
    exact (NCAt.runsR_compact (hc.image_of_continuousOn cc) hi h tt).congr
      (.of_forall fun _ => Arr.eval_inv_eval _ _)
  have hda := NCAt.runsR_compact hc hn hz ht
  exact ⟨hz, hz.fst.pair hda.fst, hda.snd⟩

private lemma anchored (hz : RunsR .nc D z) (cut : EpochCut) :
    Trip.Anchored D (fun _ => Anchor.base d cut) z :=
  ⟨hz, hz, RunsR.zero⟩

end

/-! ### Fixed trips -/

variable {a : Atom d}

public lemma single_map (a : Atom d) (b : Bool) : (single a).map b = along b a := by
  have eq : (single a).go = a.map := by
    rw [Trip.go_eq, Trip.body_single (a := a) rfl]
    change 1⁻¹ * (a.map * 1) = _
    rw [mul_one, inv_one, one_mul]
  cases b
  · exact eq
  · exact congrArg Inv.inv eq

private lemma fixed {T : Trip d} {s : Set (Loc d)}
    (hs : IsCompact s) (hl : ∀ a ∈ T.word, a.Legit)
    (hh : ∀ x ∈ s, T.Hit b x ((T.map b).eval x)) :
    Safe P C ⊤ (fun _ => T) b (fun _ => s) :=
  Trip.Safe.compact hs hh hl (.of_forall fun _ => ⟨P.τ_pos _, P.τ_le_one _⟩) wide_mem

private lemma atom_forward (ha : a.Legit) :
    Reliable P C (fun _ => single a) false (fun _ => a.core) := by
  have e : (single a).map false = a.map := single_map a false
  constructor
  · apply fixed ha.valid.1
    · intro _ hx
      cases List.mem_singleton.mp hx
      exact ha
    · intro x hx
      rw [e]
      exact Trip.Forward.single rfl ha.valid (Anchor.reg_base ..) (Anchor.reg_base ..)
        rfl rfl hx rfl
  intro _ _ _ α D _ x _ _ h hm
  simp only [e] at h
  obtain ⟨rx, ry, rk⟩ := run_both ha.valid.1 ha.nc ha.valid.2 (hm.mono fun _ hx => hx.1) h
  refine Trip.RunsDir.single (A := a) (.of_forall fun _ => rfl) ?_ (anchored rx _) (anchored ry _) ?_
  · exact .of_forall fun _ => by rw [e]; rfl
  · simp only [e]
    exact rk

private lemma atom (ha : a.Legit) :
    Reliable P C (fun _ => single a) b (fun _ => entry b a ⁻¹' a.core) := by
  cases b
  · exact atom_forward ha
  refine (atom_forward ha).reverse.subset ?_
  intro i x hx
  change ((single a).map true).eval x ∈ a.core
  rw [single_map]
  exact hx

@[expose] public def inside (P : Plant d) := closedBall (0 : PC d) (2*P.R)

variable (hv : P.Valid k N C) (hf : P.Fast)

include hv in
public lemma disk : inside P ⊆ interior P.disk := by
  have hR : 0 < P.R := hv.req.pos
  have hr : 2*P.R < P.room := lt_of_lt_of_le (by linarith only [hR]) hv.spacing.room
  exact (closedBall_subset_ball hr).trans (interior_maximal ball_subset_closedBall isOpen_ball)

include hv in
public lemma root_reg (b : Bool) {x : Loc d} (hx : x ∈ P.patch ×ˢ inside P) :
    (P.seat b 0).Reg x :=
  (hv.charts.good _ _ _ ⟨hx.1, interior_subset (disk hv hx.2)⟩).1

include hv hf in
public lemma root_nc (b : Bool) {x : Loc d} (hx : x ∈ interior P.patch ×ˢ inside P) :
    (P.seat b 0).push.NCAt x := by
  have hr : (P.seat b 0).push.Reg _ _ x := root_reg hv b ⟨interior_subset hx.1, hx.2⟩
  have hs : P.patch ×ˢ P.disk ∈ 𝓝 x := prod_mem_nhds (mem_interior_iff_mem_nhds.mp hx.1)
    (mem_interior_iff_mem_nhds.mp (disk hv hx.2))
  refine NCAt.of_runsR (hr.analytic_f.prod hr.analytic_K) ?_
  intro α D y ry ty
  have h0 : Runs .nc D (fun _ => (0 : ℕ)) := by nc
  have p0 : D.Poly (fun _ => (0 : ℕ)) := by nc
  exact (hf.chart _ h0 p0 ry (ty hs)).pair (hf.chart_K _ h0 p0 ry (ty hs))

private def shift (P : Plant d) (b : Bool) : Trip d :=
  .oriented b (P.seat b 0) (.base d P.cut) []

private lemma shift_map : (shift P b).map b = (P.seat b 0).push := by
  cases b <;>
    simp [shift, Trip.map, Trip.oriented, Trip.go, Anchor.base]

include hv hf in
private lemma shift_ok (b : Bool) (j : ℕ) :
    Reliable P j (fun _ => shift P b) b (fun _ => P.patch ×ˢ inside P) := by
  have hc : IsCompact (inside P) := isCompact_closedBall ..
  have hw : (shift P b).word = [] := Trip.word_oriented ..
  have hs : (shift P b).start b = P.seat b 0 := Trip.start_oriented ..
  have ht : (shift P b).finish b = .base d P.cut := Trip.finish_oriented ..
  constructor
  · apply fixed (hv.compact.prod hc)
    · rw [hw]; simp
    · intro x hx
      rw [shift_map]
      apply Trip.Hit.change hw
      · rw [hs]; exact root_reg hv b hx
      · rw [ht]; exact Anchor.reg_base ..
      · rw [hs, ht]; rfl
      · rw [hs, ht]; rfl
  intro K hk hi α D i x _ _ h hm
  have hm' : ∀ᶠ a in D.l, x a ∈ K ×ˢ inside P := hm.mono fun _ hx => ⟨hx.2, hx.1.2⟩
  simp only [shift_map] at h
  obtain ⟨rx, ry, rk⟩ := run_both (hk.prod hc)
    (fun _ hx => root_nc hv hf b ⟨hi hx.1, hx.2⟩)
    (fun _ hx => root_reg hv b ⟨interior_subset (hi hx.1), hx.2⟩)
    hm' h
  apply Trip.RunsDir.empty (.of_forall fun _ => hw)
    (y := (P.seat b 0).push.eval ∘ x)
  · exact .of_forall fun _ => by rw [shift_map]; rfl
  · simp only [hs]; exact ⟨rx, ry, rk⟩
  · simp only [ht]; exact anchored ry _

/-! ### The wing itself -/

variable {l : Option (SyncBranch d)} {i : ℕ} {x z : Loc d}

/-- Box conditions in unscaled coordinates. -/
@[expose] public def band (P : Plant d) (l : Option (SyncBranch d)) (i : ℕ)
    (z : Loc d) : Prop :=
  z.1 ∈ P.patch ∧ z.2 ∈ P.box ∧ ∀ t ∈ l, P.narrow i z.2 ∈ P.band t i

public lemma seat_mem (hz : band P l i z) : seat P l i z ∈ domain P l i := by
  refine ⟨hz.1, ?_⟩
  cases l with
  | none => exact P.narrow_box hz.2.1 i
  | some t => exact ⟨_, hz.2.2 t rfl, rfl⟩

private lemma expand_mem {u : PC d} (hu : u ∈ P.thin i) : P.expand i u ∈ P.box := by
  rw [Stage.box, mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  refine ⟨hu.1, ?_⟩
  rw [Stage.expand_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (P.τ_pos i).le)]
  exact (inv_mul_le_iff₀ (P.τ_pos i)).mpr hu.2

private lemma seat_surj (hx : x ∈ domain P l i) :
    ∃ z, band P l i z ∧ seat P l i z = x := by
  obtain ⟨hp, hx⟩ := hx
  cases l with
  | none =>
    exact ⟨(x.1, P.expand i x.2), ⟨hp, expand_mem hx, fun _ ht => by cases ht⟩,
      Prod.ext rfl (P.narrow_expand i _)⟩
  | some t =>
    obtain ⟨u, hu, he⟩ := hx
    refine ⟨(x.1, P.expand i u), ⟨hp, expand_mem hu.1, ?_⟩, Prod.ext rfl
      ((congrArg t.word.act (P.narrow_expand i _)).trans he)⟩
    intro t' ht
    cases Option.some.inj ht
    exact (P.narrow_expand i u).symm ▸ hu

/-- Column part of wing. -/
@[expose] public def column (P : Plant d) (b : Bool) (l : Option (SyncBranch d)) (i : ℕ) :=
  l.elim (P.col b i) (fun t => P.reach b t i)

/-- Unlifted root seat coordinates. -/
@[expose] public def co (P : Plant d) (b mask : Bool) :=
  (bif mask then P.coLeg else P.co) b

include hv in
public lemma extension (b mask : Bool) : P.Extension k N b (co P b mask) := by
  cases mask
  · exact hv.co b
  · exact hv.coLeg b

private lemma units_box (hx : x.2 ∈ P.box) : (units P i x).2 ∈ P.box := by
  rw [Stage.box, mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hx ⊢
  refine ⟨?_, hx.2⟩
  rw [units, norm_smul, Real.norm_of_nonneg (pow_nonneg (P.τ_pos i).le _)]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (P.τ_pos i).le (P.τ_le_one i))).trans hx.1

include hv in
public lemma inside_of_close {f : Loc d → PC d} (h : P.Close f) (hx : x ∈ P.patch ×ˢ P.box) :
    f x ∈ inside P := by
  rw [inside, mem_closedBall_zero_iff, two_mul]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add
    ((h _ hx.1 x.2).norm_le.trans (le_min_iff.mp hv.error).2)
    (mem_closedBall_zero_iff.mp hx.2))

private lemma units_eq : units P i z = (z.1, P.units i (P.narrow i z.2)) :=
  Prod.ext rfl (Prod.ext rfl (inv_smul_smul₀ (P.τ_pos i).ne' _).symm)

include hv in
public lemma eval_column (hl : l ∈ choices P b) (hz : band P l i z) :
    ((column P b l i).map b).eval (seat P l i z) =
      (z.1, co P b l.isSome i (units P i z)) := by
  rw [units_eq]
  let x : Loc d := (z.1, P.narrow i z.2)
  cases l with
  | none =>
    exact Prod.ext rfl (hv.agree b i x
      ⟨hz.1, P.narrow_box hz.2.1 _⟩).self_of_nhds.symm
  | some t =>
    exact Prod.ext rfl (hv.agreeLeg b i t (hl t rfl) x
      ⟨hz.1, hz.2.2 t rfl⟩).self_of_nhds.symm

include hv in
private lemma column_maps (hl : l ∈ choices P b) :
    MapsTo ((column P b l i).map b).eval (domain P l i) (P.patch ×ˢ inside P) := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := seat_surj hx
  rw [eval_column hv hl hz]
  refine ⟨hz.1, ?_⟩
  change co P b l.isSome i (units P i z) ∈ inside P
  exact inside_of_close hv ((extension hv b l.isSome).close i)
    ⟨hz.1, units_box hz.2.1⟩

private lemma seam : (column P b l i).finish b = (shift P b).start b := by
  rw [shift, Trip.start_oriented]
  cases l with
  | none => exact P.col_finish b i
  | some t => exact P.reach_finish b t i

private lemma trip_eq :
    trip P b l i = (column P b l i).concat b (shift P b) := by
  have hs : outer P b l i = (column P b l i).start b := by
    cases l with
    | none => exact (P.col_start b i).symm
    | some t => exact (P.reach_start b t i).symm
  change Trip.oriented b _ _ (column P b l i).word = _
  rw [hs]
  cases b
  · simp [Trip.oriented, Trip.start, Trip.concat, Trip.append, shift]
  · rfl

include hv in
public lemma go_seat (hl : l ∈ choices P b) (hz : band P l i z) :
    go P b l i (seat P l i z) = here P b l i z := by
  rw [go, trip_eq, Trip.map_concat seam, Arr.eval_mul, eval_column hv hl hz, shift_map]
  rfl

include hv hf in
private lemma trip_ok (hl : l ∈ choices P b) :
    Reliable P (300*C) (trip P b l) b (domain P l) := by
  have step : Reliable P C (column P b l) b (domain P l) := by
    cases l with
    | none =>
      exact ⟨(hv.col b).safe, fun _ _ => (hf.col b).mono fun _ _ hx => hx.1⟩
    | some t =>
      exact ⟨(hv.reach b t (hl t rfl)).safe,
        fun _ _ => (hf.reach b t (hl t rfl)).mono fun _ _ hx => hx.1⟩
  have eq : trip P b l = fun i => (column P b l i).concat b (shift P b) :=
    funext fun _ => trip_eq
  rw [eq]
  exact step.concat (shift_ok hv hf b C) (fun _ => seam) (fun _ => column_maps hv hl)

/-! ### Continuations and joins -/

public lemma trip_start : (trip P b l i).start b = outer P b l i := Trip.start_oriented ..

public lemma trip_finish : (trip P b l i).finish b = .base d P.cut := Trip.finish_oriented ..

public lemma further_start : (further P b l a i).start b = outer P b l i := by
  rw [further, Trip.start_concat, trip_start]

public lemma further_finish :
    (further P b l a i).finish b = .base d (bif b then a.src else a.dst) := by
  rw [further, Trip.finish_concat]
  cases b <;> rfl

variable (cut : (bif b then a.dst else a.src) = P.cut)

include cut in
private lemma further_seam : (trip P b l i).finish b = (single a).start b := by
  rw [trip_finish, ← cut]
  cases b <;> rfl

include cut in
public lemma further_eval :
    ((further P b l a i).map b).eval x = (along b a).eval (go P b l i x) := by
  rw [further, Trip.map_concat (further_seam cut), single_map, Arr.eval_mul]
  rfl

variable {L : Bool → Option (SyncBranch d)}

private lemma join_seam (dst : a.dst = P.cut) :
    (further P false (L false) a i).finish false = (trip P true (L true) i).start false := by
  rw [further_finish, Bool.cond_false, dst]
  rfl

public lemma join_start :
    (join P L a i).start b = outer P b (L b) i := by
  cases b <;> rfl

private lemma join_eval (dst : a.dst = P.cut) :
    go P true (L true) i ((join P L a i).go.eval x) =
      ((further P false (L false) a i).map false).eval x := by
  have hs : (further P false (L false) a i).dst = (trip P true (L true) i).src :=
    join_seam dst
  rw [go, join, Trip.go_append hs, Arr.eval_mul, Trip.map_true, Arr.eval_inv_eval]
  rfl

public lemma eval_join_eq (src : a.src = P.cut) (dst : a.dst = P.cut)
    (e : a.map.eval (go P false (L false) i x) = go P true (L true) i z) :
    (join P L a i).go.eval x = z := by
  have e' : go P true (L true) i ((join P L a i).go.eval x) = go P true (L true) i z := by
    rw [join_eval dst, further_eval (b := false) src]
    exact e
  have h := congrArg ((trip P true (L true) i).go.eval ·) e'
  simpa only [go, Trip.map_true, Arr.eval_eval_inv] using h

include hv hf

private lemma further_ok (hl : l ∈ choices P b) (ha : a.Legit)
    (hc : (bif b then a.dst else a.src) = P.cut) :
    Reliable P (300*(300*C)) (further P b l a) b (active P b l a) :=
  ((trip_ok hv hf hl).subset (fun _ _ hx => hx.1)).concat (atom ha)
    (fun _ => further_seam hc) (fun _ _ hx => hx.2)

/-- Cost after the fixed number of joins. -/
@[expose] public def cost (C : ℕ) := 300*(300*(300*C))

/-- Global estimates. -/
public theorem global_estimates (D : ℕ) (h : cost C ≤ D) : Global P D := by
  have amp (j : ℕ) : j ≤ 300*j := by omega
  refine ⟨fun _ _ hl _ ha hc => (further_ok hv hf hl ha hc).mono ((amp _).trans h), ?_⟩
  intro L hl a ha src dst
  have h₁ := further_ok hv hf (hl false) ha src
  have h₂ := ((trip_ok hv hf (hl true)).reverse).mono (amp _)
  refine Reliable.mono ?_ h
  refine (h₁.subset (fun _ _ hx => hx.1)).concat h₂ (fun _ => join_seam dst) ?_
  intro i x hx
  change ((trip P true (L true) i).go.eval
    (((further P false (L false) a i).map false).eval x)) ∈ domain P (L true) i
  rw [← join_eval (L := L) dst, go, Trip.map_true, Arr.eval_eval_inv]
  exact hx.2

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Wing

end

/-!
## From global estimates to power buffers

This also gives claims in reverse. It suffices for a buffered domain to be
cut out by conditions on input and output with margin; for
instance each end might be in the image of a fixed patch of a column.
As the global estimates apply, perturbing the input within a power width
moves the output little too.

Also establishes prediction with clock and longitude by finite
differences, since prediction of scalar lift and endpoint works on
a power width.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Wing

open Filter Metric Set NC
open scoped Topology
open Asymptotics

variable {d : ℕ}
variable {P : Plant d} {C k N : ℕ}
variable {T : ℕ → Trip d} {b : Bool} {D : ℕ}

/-! ### Trip readout -/

section

variable {α : Type} {Z : Ctx α} {i : α → ℕ}

public lemma tau_guarded (P : Stage d) (hi : Z.Poly i) (k : ℕ) :
    Guarded Z (fun a => P.τ (i a) ^ k) := by
  simp only [Stage.τ, inv_pow, pow_right_comm P.M _ k]
  exact ((Moderate.const (P.M ^ k)).pow hi (.of_forall fun _ => pow_nonneg P.M_pos.le _)).guarded_inv
    (.of_forall fun _ => pow_pos (pow_pos P.M_pos _) _)

public lemma epoch_weight {m : NC.Mode} :
    RunsR m Z (fun _ => (epochPrim d).wt) := by
  refine RunsR.pi (x := fun _ => (epochPrim d).wt) fun j => ?_
  change RunsR m Z (fun _ => if j.val = 0 then (2 : ℝ) else 0)
  split_ifs
  · rw [← Rat.cast_ofNat]
    exact RunsR.real_ratCast _
  · exact RunsR.zero

public lemma runs_read {x : α → Loc d} {r M : α → ℝ} {s : ℕ → Set (Loc d)}
    (hi : Runs .nc Z i) (pi : Z.Poly i) (hx : RunsR .nc Z x)
    (hf : Trip.FastOn T b s)
    (hw : RunsR .nc Z (fun a => ((T (i a)).finish b).prim.wt))
    (hs : RunsR .nc Z (fun a => ((T (i a)).finish b).prim.scale (x a).1))
    (hr : Guarded Z r) (hM : Moderate Z M)
    (h : ∀ᶠ a in Z.l, ball (x a) (r a) ⊆ s (i a) ∧
      ABound (r a) ((T (i a)).map b).f (x a) (M a) ∧
      ABound (r a) ((T (i a)).map b).K (x a) (M a)) :
    RunsR .nc Z (fun a => read T b (i a) (x a)) := by
  have data := hf hi pi (.inl hx) ((hr.pos.and h).mono fun _ ha =>
    ha.2.1 (mem_ball_self ha.1))
  have yaw : RunsR .nc Z (fun a => ((T (i a)).map b).yaw ((T (i a)).finish b).prim (x a)) := by
    apply Arr.runs_yaw hx hw hs hr hM h
    · intro β D p e y hy hm
      exact (hf (hi.lift e) (e.poly pi) (.inl hy) hm).right.snd
    · intro β D p e y hy hm
      exact (hf (hi.lift e) (e.poly pi) (.inl hy) hm).K
  exact data.right.pair ((data.K.add (hx.fst.fst.real_mul yaw)).pair yaw)

end

section

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {s : ℕ → Set X} {f : ℕ → X → Y}

@[expose] public def Bound (P : Plant d) (C : ℕ) (s : ℕ → Set X) (f : ℕ → X → Y) :=
  AEst (OAI.MathematicalPhysics.NewtonianGravity.wide atTop s) Prod.snd (fun z => P.τ z.1 ^ C)
    (fun z => f z.1) (fun z => (P.τ z.1 ^ C)⁻¹)

public lemma cost_le (P : Plant d) (i : ℕ) (h : C ≤ D) :
    P.τ i ^ D ≤ P.τ i ^ C :=
  pow_le_pow_of_le_one (P.τ_pos _).le (P.τ_le_one i) h

public lemma bounded {f : ℕ × X → X → Y}
    (h : AEst (OAI.MathematicalPhysics.NewtonianGravity.wide atTop s) Prod.snd (fun z => P.τ z.1 ^ k)
      f (fun z => (P.τ z.1 ^ C)⁻¹))
    (hw : k ≤ D) (hg : C ≤ D) :
    AEst (OAI.MathematicalPhysics.NewtonianGravity.wide atTop s) Prod.snd (fun z => P.τ z.1 ^ D)
      f (fun z => (P.τ z.1 ^ D)⁻¹) := by
  refine AEst.shrink (h.mono ?_) (.of_forall fun _ => pow_pos (P.τ_pos _) _) ?_
  · apply isBigO_of_le
    intro z
    have hc := P.τ_pos z.1
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hc.le C)),
      Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hc.le D))]
    exact (inv_le_inv₀ (pow_pos hc _) (pow_pos hc _)).mpr (cost_le P _ hg)
  · apply isBigO_of_le
    intro z
    rw [Real.norm_of_nonneg (pow_nonneg (P.τ_pos _).le _),
      Real.norm_of_nonneg (pow_nonneg (P.τ_pos _).le _)]
    exact cost_le P _ hw

public lemma Bound.exact (h : Bound P C s f) (hτ : Tendsto P.τ atTop (𝓝 0)) (hle : C < D) :
    ∀ᶠ i in atTop, ∀ x ∈ s i, ABound (P.τ i ^ D) (f i) x ((P.τ i ^ D)⁻¹) := by
  obtain ⟨d, hd, M, hM, hb⟩ := AEst.bound h
  filter_upwards [eventually_wide.mp hb, hτ.eventually (ge_mem_nhds hd),
    hτ.eventually (ge_mem_nhds (inv_pos.mpr hM))] with i hi htd htm
  have step : P.τ i ^ D ≤ P.τ i * P.τ i ^ C :=
    (cost_le P _ (show C+1 ≤ D from hle)).trans_eq (pow_succ' _ _)
  have pc := pow_pos (P.τ_pos i) C
  intro x hx
  refine ((hi x hx).shrink (step.trans (mul_le_mul_of_nonneg_right htd pc.le))).mono ?_
  rw [abs_of_pos (inv_pos.mpr pc), ← inv_inv M, ← mul_inv]
  exact (inv_le_inv₀ (mul_pos (inv_pos.mpr hM) pc) (pow_pos (P.τ_pos i) D)).mpr
    (step.trans (mul_le_mul_of_nonneg_right htm pc.le))

end

variable {s t : ℕ → Set (Loc d)}

public lemma read_est (h : Safe P C atTop T b s) (hle : 10*C ≤ D) :
    Bound P D s (read T b) := by
  have hc : C ≤ D := by omega
  exact AEst.prodMk (bounded h.map_eval hc hc)
    (AEst.prodMk (bounded h.map_clock hc hle) (bounded h.map_yaw hc hle))

/-! ### Restriction -/

private lemma wide_tendsto {X : Type} {s t : ℕ → Set X}
    (ht : ∀ᶠ i in atTop, t i ⊆ s i) :
    Tendsto id (OAI.MathematicalPhysics.NewtonianGravity.wide atTop t)
      (OAI.MathematicalPhysics.NewtonianGravity.wide atTop s) :=
  tendsto_wide.mpr ⟨wide_fst, eventually_wide.mpr ht⟩

public lemma Service.restrict (h : Service P C T b s)
    (ht : ∀ᶠ i in atTop, t i ⊆ s i) (hle : C ≤ D) :
    Service P D T b t := by
  refine ⟨(h.safe.comp (wide_tendsto ht)).mono hle, ?_, ?_⟩
  · obtain ⟨n, hf⟩ := h.fast
    obtain ⟨m, hm⟩ := eventually_atTop.1 ht
    exact ⟨max n m, hf.mono fun i _ hx =>
      ⟨(max_le_iff.mp hx.1).1, hm i (max_le_iff.mp hx.1).2 hx.2⟩⟩
  · filter_upwards [h.params, ht] with i hi hi'
    exact fun x hx => hi x (hi' hx)

section

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Coord Y]
  {s t : ℕ → Set X} {f : ℕ → X → Y}

public lemma Fast.restrict (h : Fast s f) (ht : ∀ᶠ i in atTop, t i ⊆ s i) :
    Fast t f := by
  obtain ⟨n, hf⟩ := h
  obtain ⟨m, hm⟩ := eventually_atTop.1 ht
  refine ⟨max n m, ?_⟩
  intro α Z i x hi pi hx ht
  exact hf hi pi hx (ht.mono fun a ha =>
    ⟨(max_le_iff.mp ha.1).1, hm (i a) (max_le_iff.mp ha.1).2 ha.2⟩)

public lemma Power.restrict (h : Power P C s f)
    (ht : ∀ᶠ i in atTop, t i ⊆ s i) (hle : C ≤ D) :
    Power P D t f :=
  ⟨bounded (h.est.reindex (wide_tendsto ht)) hle hle, h.fast.restrict ht⟩

end

public lemma Travel.restrict (h : Travel P C T b s)
    (ht : ∀ᶠ i in atTop, t i ⊆ s i) (hle : C ≤ D) :
    Travel P D T b t := by
  have ht' : ∀ᶠ i in atTop, thick P D t i ⊆ thick P C s i :=
    ht.mono fun i hi => (thickening_mono (cost_le P i hle) _).trans
      (thickening_subset_of_subset _ hi)
  exact ⟨h.service.restrict ht' hle, h.read.restrict ht' hle⟩

/-! ### Margins -/

/-- A margin in the matched pairs. Both arguments of the pair are
in actual trip-end coordinates, not unscaled or root units. -/
@[expose] public def Margin (P : Plant d) (T : ℕ → Trip d) (b : Bool)
    (s t : ℕ → Set (Loc d)) : Prop :=
  ∃ K, IsCompact K ∧ K ⊆ interior P.patch ∧
    ∀ᶠ i in atTop, ∀ x ∈ t i, ∀ y,
      dist y x < P.τ i ^ 2 →
      dist (((T i).map b).eval y) (((T i).map b).eval x) < P.τ i ^ 2 →
      y ∈ s i ∧ y.1 ∈ K

public lemma Margin.reverse (h : Margin P T b s t)
    {r : ℕ → Set (Loc d)} (hr : ∀ᶠ i in atTop, r i ⊆ reversed T b t i) :
    Margin P T (!b) (reversed T b s) r := by
  obtain ⟨K, hK, hk, h⟩ := h
  refine ⟨K, hK, hk, ?_⟩
  filter_upwards [h, hr] with i hi hri
  intro x hx y hy hy'
  have eq z : ((T i).map b).eval (((T i).map (!b)).eval z) = z := by
    rw [Trip.map_not, Arr.eval_eval_inv]
  exact hi _ (hri hx) _ hy' (by rwa [eq, eq])

/-- A perturbation estimate with a power to spare. -/
public lemma perturb {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {τ : ℝ} {x y : X}
    (h0 : 0 < τ) (hs : τ < 1/4) (h : ABound (τ ^ C) f x (τ ^ C)⁻¹)
    (hle : C + C + k + 1 ≤ D) (hy : dist y x < 2 * τ ^ D) :
    dist y x < τ ^ k ∧ dist (f y) (f x) < τ ^ k := by
  have h1 : τ ≤ 1 := hs.le.trans (by norm_num)
  have h4 : 4 * τ ^ D < τ ^ (C+C+k) := by
    calc
      _ ≤ 4 * τ ^ (C+C+k+1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0.le h1 hle) (by norm_num)
      _ < τ ^ (C+C+k) := by
        rw [pow_succ', ← mul_assoc]
        exact mul_lt_of_lt_one_left (pow_pos h0 _) (by linarith only [hs])
  have h2 : 2 * τ ^ D ≤ τ ^ (C+C+k) :=
    (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg h0.le D)).trans h4.le
  refine ⟨(hy.trans_le h2).trans_le (pow_le_pow_of_le_one h0.le h1 (by omega)), ?_⟩
  rw [dist_eq_norm]
  have hv := (h.variation (h2.trans (pow_le_pow_of_le_one h0.le h1 (by omega)))).bound y hy
  apply hv.trans_lt
  rw [mul_comm 2 (_⁻¹), mul_assoc, ← div_eq_inv_mul, div_lt_iff₀ (pow_pos h0 _),
    div_lt_iff₀ (pow_pos h0 _)]
  simpa [pow_add, mul_assoc, mul_left_comm, mul_comm, show (4:ℝ) = 2*2 by norm_num] using h4

private lemma Safe.restrict {l : Filter ℕ} (h : Safe P C l T b s)
    (hl : atTop ≤ l) (ht : ∀ᶠ i in atTop, t i ⊆ s i) :
    Safe P C atTop T b t :=
  h.comp (f := id) (tendsto_wide.mpr
    ⟨wide_fst.mono_right hl, eventually_wide.mpr ht⟩)

private lemma margin_buffers (hτ : Tendsto P.τ atTop (𝓝 0))
    (h : Safe P C atTop T b s) (ht : Margin P T b s t) (hle : 10*C+6 ≤ D) :
    ∃ K, IsCompact K ∧ K ⊆ interior P.patch ∧
      ∀ᶠ i in atTop, ∀ x ∈ thick P D t i,
        ball x (P.τ i ^ D) ⊆ {y ∈ s i | y.1 ∈ K} := by
  obtain ⟨K, hK, hk, hm⟩ := ht
  refine ⟨K, hK, hk, ?_⟩
  have hh : Bound P C s (fun i => ((T i).map b).eval) := h.map_eval
  filter_upwards [hm, hh.exact hτ (Nat.lt_succ_self C),
    hτ.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with i hmi he hs
  intro x hx y hy
  obtain ⟨w, hw, hx⟩ := mem_thickening_iff.mp hx
  have pos := pow_pos (P.τ_pos i) 2
  have in_s : w ∈ s i :=
    (hmi w hw w (by rwa [dist_self]) (by rwa [dist_self])).1
  have hdist : dist y w < 2 * P.τ i ^ D :=
    (dist_triangle y x w).trans_lt (by rw [two_mul]; exact add_lt_add hy hx)
  obtain ⟨hn, hd⟩ := perturb (k := 2) (P.τ_pos i) hs (he _ in_s) (by omega) hdist
  exact hmi w hw y hn hd

/-- The two kinds of gauges used at trip ends. -/
@[expose] public def Gauge (P : Plant d) (g : ℕ → Prim d) : Prop :=
  g = P.gauge ∨ g = fun _ => epochPrim d

public lemma Gauge.predict (hf : P.Fast) {g : ℕ → Prim d} (h : Gauge P g)
    {α : Type} {Z : Ctx α} {i : α → ℕ} {p : α → Param}
    (hi : Runs .nc Z i) (pi : Z.Poly i) (hp : RunsR .nc Z p)
    (hm : ∀ᶠ a in Z.l, p a ∈ P.patch) :
    RunsR .nc Z (fun a => (g (i a)).wt) ∧ RunsR .nc Z (fun a => (g (i a)).scale (p a)) := by
  rcases h with rfl|rfl
  · exact ⟨RunsR.zero, hf.S hi pi hp hm⟩
  refine ⟨epoch_weight, ?_⟩
  change RunsR .nc Z (fun _ => (1 : ℝ))
  rw [← Rat.cast_one]
  exact RunsR.real_ratCast _

/-- From global estimates on matches, to travel estimates and prediction
on buffers. -/
public lemma Reliable.travel (hτ : Tendsto P.τ atTop (𝓝 0)) (hf : P.Fast)
    (h : Reliable P C T b s) (hg : Gauge P (fun i => ((T i).finish b).prim))
    (ht : Margin P T b s t) (hle : 10*C+6 ≤ D) :
    Travel P D T b t := by
  have hsafe := Safe.restrict h.safe le_top (.of_forall fun _ => Subset.rfl)
  obtain ⟨K, hK, hk, hb⟩ := margin_buffers hτ hsafe ht hle
  let u := thick P D t
  let sk := fun i => {x ∈ s i | x.1 ∈ K}
  have pred : Trip.FastOn T b sk := h.fast hK hk
  have rpos i := pow_pos (P.τ_pos i) D
  have sub : ∀ᶠ i in atTop, u i ⊆ sk i :=
    hb.mono fun i hi x hx => hi x hx (mem_ball_self (rpos i))
  have params : ∀ᶠ i in atTop, ∀ x ∈ u i, x.1 ∈ P.patch :=
    sub.mono fun _ hi _ hx => interior_subset (hk (hi hx).2)
  have hu : Safe P C atTop T b u :=
    Safe.restrict h.safe le_top (sub.mono fun _ hi _ hx => (hi hx).1)
  refine ⟨⟨hu.mono (by omega), ?_, params⟩, read_est hu (by omega), ?_⟩
  · obtain ⟨m, hm⟩ := eventually_atTop.1 sub
    exact ⟨m, pred.mono fun i _ hx => hm i hx.1 hx.2⟩
  have h1 : Bound P C u (fun i => ((T i).map b).eval) := hu.map_eval
  have h2 : Bound P C u (fun i => ((T i).map b).K) := hu.map_K
  have lt : C < D := by omega
  obtain ⟨m, hm⟩ := eventually_atTop.1 (params.and (hb.and
    ((h1.exact hτ lt).and (h2.exact hτ lt))))
  refine ⟨m, ?_⟩
  intro α Z i x hi pi hx hd
  obtain ⟨hw, hs⟩ := hg.predict hf hi pi hx.fst
    (hd.mono fun _ ha => (hm _ ha.1).1 _ ha.2)
  have guard := tau_guarded P.toStage pi D
  apply runs_read hi pi hx pred hw hs guard guard.moderate_inv
  filter_upwards [hd] with a ha
  obtain ⟨balls, he, hk'⟩ := (hm (i a) ha.1).2
  exact ⟨balls _ ha.2, (he _ ha.2).snd, hk' _ ha.2⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Wing

end

/-!
## Seat patches

Near an interior seat (fixed size in unscaled coordinates) we can
fit full balls, because the loss to narrow scaling is only τ while
the leg word (if present) is fixed.

We deduce travel on patches assuming validity and convergence. Precise
estimates on the continued coordinates are handled separately.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Wing

open Filter Metric Set NC
open scoped Topology

variable {d : ℕ}
variable {P : Plant d} {C k N : ℕ}
variable {b : Bool} {l : Option (SyncBranch d)} {a : Atom d} {q : Loc d}

/-! ### Fixed-size neighborhoods -/

open scoped ContDiff

private def word (l : Option (SyncBranch d)) (x : PC d) : PC d :=
  l.elim x (fun t => t.word.act x)

private def undo (l : Option (SyncBranch d)) (x : PC d) : PC d :=
  l.elim x (fun t => t.word.rev.act x)

private lemma left (x : PC d) : undo l (word l x) = x := by
  cases l
  · rfl
  · exact Word.rev_act_act ..

private lemma right (x : PC d) : word l (undo l x) = x := by
  cases l
  · rfl
  · exact Word.act_rev_act ..

private lemma word_cd : ContDiff ℝ ω (word l) := by
  cases l
  · exact contDiff_id
  · exact Word.contDiff_act _

private lemma undo_cd : ContDiff ℝ 1 (undo l) := by
  cases l
  · exact contDiff_id
  · exact (Word.contDiff_act _).of_le le_top

private lemma tendsto_narrow (hτ : Tendsto P.τ atTop (𝓝 0)) (q : Loc d) :
    Tendsto (fun z : ℕ × Loc d => P.narrow z.1 z.2.2)
      (atTop ×ˢ 𝓝 q) (𝓝 (q.2.1, 0)) := by
  have t : Tendsto (Prod.snd (α := ℕ)) (atTop ×ˢ 𝓝 q) (𝓝 q) := tendsto_snd
  have h := (hτ.comp tendsto_fst).smul t.snd_nhds.snd_nhds
  rw [zero_smul] at h
  exact t.snd_nhds.fst_nhds.prodMk_nhds h

private lemma seat_snd (i : ℕ) (x : Loc d) :
    (seat P l i x).2 = word l (P.narrow i x.2) := rfl

/-- Near the seat, power buffers (in actual depth coordinates) are
contained in the image of any larger fixed seat patch. -/
public lemma seat_buffer (hτ : Tendsto P.τ atTop (𝓝 0)) (l : Option (SyncBranch d))
    {r : ℝ} (hr : 0 < r) (q : Loc d) :
    ∀ᶠ z : ℕ × Loc d in atTop ×ˢ 𝓝 q,
      ball (seat P l z.1 z.2) (P.τ z.1 ^ 2) ⊆ seat P l z.1 '' closedBall q r := by
  let x₀ := word l (q.2.1, 0)
  obtain ⟨K, s, hs, hk⟩ := ((undo_cd (l := l)).contDiffAt (x := x₀)).exists_lipschitzOnWith
  obtain ⟨δ, hδ, sub⟩ := Metric.mem_nhds_iff.mp hs
  have ts : Tendsto (fun z : ℕ × Loc d => (seat P l z.1 z.2).2) (atTop ×ˢ 𝓝 q) (𝓝 x₀) :=
    word_cd.continuous.continuousAt.tendsto.comp (tendsto_narrow hτ q)
  have tk := hτ.const_mul (K : ℝ)
  have t2 := hτ.pow 2
  rw [mul_zero] at tk
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at t2
  filter_upwards [ts.eventually (ball_mem_nhds _ (half_pos hδ)),
    tendsto_fst.eventually (t2.eventually (ge_mem_nhds (lt_min (half_pos hδ) (half_pos hr)))),
    tendsto_fst.eventually (tk.eventually (ge_mem_nhds (half_pos hr))),
    tendsto_snd.eventually (closedBall_mem_nhds _ (half_pos hr))] with z hzs h2 hK hz
  intro y hy
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hy
  let w : Loc d := (y.1, P.expand z.1 (undo l y.2))
  refine ⟨w, ?_, Prod.ext rfl ?_⟩
  · suffices h : dist w z.2 ≤ r/2 from
      (dist_triangle _ _ _).trans ((add_le_add h hz).trans_eq (add_halves _))
    rw [Prod.dist_eq]
    refine max_le (hy.1.le.trans (le_min_iff.mp h2).2) ?_
    have ym : y.2 ∈ s := sub <|
      (dist_triangle _ _ _).trans_lt <|
        (add_lt_add (hy.2.trans_le (le_min_iff.mp h2).1) hzs).trans_eq (add_halves _)
    have xm : (seat P l z.1 z.2).2 ∈ s := sub <|
      lt_trans hzs (half_lt_self hδ)
    have hl := (hk.dist_le_mul _ ym _ xm).trans
      (mul_le_mul_of_nonneg_left hy.2.le K.coe_nonneg)
    rw [seat_snd, left] at hl
    rw [← P.expand_narrow z.1 z.2.2]
    change dist (P.expand _ _) _ ≤ _
    rw [dist_eq_norm, ← map_sub]
    refine ((P.expand z.1).le_of_opNorm_le (P.expand_le z.1) _).trans ?_
    rw [← dist_eq_norm, inv_mul_le_iff₀ (P.τ_pos _)]
    rw [sq, ← mul_assoc, mul_comm (_ * _) _] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left hK (P.τ_pos _).le)
  · rw [seat_snd, show w.2 = P.expand z.1 (undo l y.2) from rfl, P.narrow_expand, right]

public lemma closed_patch {X : Type*} [PseudoMetricSpace X] {q : X}
    {p : ℕ → X → Prop} (h : ∀ᶠ z in atTop ×ˢ 𝓝 q, p z.1 z.2) :
    ∃ r > 0, ∀ᶠ i in atTop, ∀ x ∈ closedBall q r, p i x := by
  obtain ⟨a, ha, b, hb, h⟩ := eventually_prod_iff.mp h
  obtain ⟨r, hr, sub⟩ := nhds_basis_closedBall.mem_iff.mp hb
  exact ⟨r, hr, ha.mono (fun _ hi _ hx => h hi (sub hx))⟩

private lemma on_buffer (hτ : Tendsto P.τ atTop (𝓝 0)) {p : ℕ → Loc d → Prop}
    (h : ∀ᶠ z in atTop ×ˢ 𝓝 q, p z.1 (seat P l z.1 z.2)) :
    ∀ᶠ z in atTop ×ˢ 𝓝 q,
      ∀ y ∈ ball (seat P l z.1 z.2) (P.τ z.1 ^ 2), p z.1 y := by
  obtain ⟨r, hr, he⟩ := closed_patch (p := fun i x => p i (seat P l i x)) h
  filter_upwards [seat_buffer hτ l hr q, tendsto_fst.eventually he] with z hz he
  intro y hy
  obtain ⟨w, hw, rfl⟩ := hz hy
  exact he w hw

public lemma Seat.on_band (hq : Seat P b l q) (hτ : Tendsto P.τ atTop (𝓝 0)) :
    ∀ᶠ z in atTop ×ˢ 𝓝 q, band P l z.1 z.2 := by
  have t : Tendsto (Prod.snd (α := ℕ)) (atTop ×ˢ 𝓝 q) (𝓝 q) := tendsto_snd
  have t2 := t.snd_nhds
  have tbox : ‖q.2‖ < P.R := by
    rw [Prod.norm_def]; exact max_lt hq.wide.1 hq.narrow
  have thick : ∀ᶠ z in atTop ×ˢ 𝓝 q, ∀ t ∈ l,
      P.narrow z.1 z.2.2 ∈ thickening (P.buffer/2) t.dom := by
    cases l with
    | none => exact .of_forall fun _ _ ht => by cases ht
    | some t =>
      filter_upwards [(tendsto_narrow hτ q).eventually
        (isOpen_thickening.mem_nhds (hq.wide.2 t rfl))] with z hz
      intro t' ht
      cases Option.some.inj ht
      exact hz
  filter_upwards [t.fst_nhds.eventually (mem_interior_iff_mem_nhds.mp hq.params),
    t2.norm.eventually (ge_mem_nhds tbox), thick] with z hp hr hu
  exact ⟨hp, mem_closedBall_zero_iff.mpr hr, fun t ht =>
    ⟨P.narrow_box (mem_closedBall_zero_iff.mpr hr) _, thickening_subset_cthickening _ _ (hu t ht)⟩⟩

/-! ### Continuing a seat patch -/

private lemma along_ok (ha : a.Legit) {x : Loc d} (hx : entry b a x ∈ a.core) :
    (along b a).Reg (epochPrim d) (epochPrim d) x ∧ (along b a).NCAt x ∧
      ContinuousAt (entry b a) x := by
  have hr := ha.valid.2 _ hx
  have hn := ha.nc _ hx
  cases b
  · exact ⟨hr, hn, continuousAt_id⟩
  · have hi : a.map⁻¹.Reg (epochPrim d) (epochPrim d) x := by
      simpa only [entry, Bool.cond_true, Arr.eval_eval_inv] using hr.inv
    refine ⟨hi, ?_, hi.analytic_eval.continuousAt⟩
    simpa only [entry, along, Bool.cond_true, Arr.eval_eval_inv] using hn.inv hr

public lemma Patch.nc (hq : Patch P b l a q) :
    (along b a).NCAt (Match.root P b (zeroY q)) :=
  (along_ok hq.legit (interior_subset hq.entry)).2.1

/-- Convergence to a center (at simultaneous depth limit and seat approaching center). -/
@[expose] public def Lands (P : Plant d) (b : Bool) (l : Option (SyncBranch d)) (q : Loc d) :=
  Tendsto (fun z => here P b l z.1 z.2) (atTop ×ˢ 𝓝 q) (𝓝 (Match.root P b (zeroY q)))

variable (hv : P.Valid k N C) (hf : P.Fast)

include hv

private lemma patch_buffer (hq : Patch P b l a q) (hl : Lands P b l q) :
    ∃ K, IsCompact K ∧ K ⊆ interior P.patch ∧
      ∀ᶠ z in atTop ×ˢ 𝓝 q, band P l z.1 z.2 ∧
        ∀ y ∈ ball (seat P l z.1 z.2) (P.τ z.1 ^ 2), y ∈ active P b l a z.1 ∧ y.1 ∈ K := by
  obtain ⟨r, hr, sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (isOpen_interior.mem_nhds hq.params)
  have ht := hq.toSeat.on_band hv.tendsto_tau
  refine ⟨_, isCompact_closedBall _ _, sub, ht.and (on_buffer hv.tendsto_tau
    (p := fun i y => y ∈ active P b l a i ∧ y.1 ∈ closedBall q.1 r) ?_)⟩
  have tc := (along_ok hq.legit (interior_subset hq.entry)).2.2
  have te := (tc.tendsto.comp hl).eventually (mem_interior_iff_mem_nhds.mp hq.entry)
  filter_upwards [ht, te,
    tendsto_snd.fst_nhds.eventually (closedBall_mem_nhds _ hr)] with z hz he hp
  refine ⟨⟨seat_mem hz, ?_⟩, hp⟩
  rw [go_seat hv hq.leg hz]
  exact he

/-! ### Travel -/

variable {D : ℕ}

@[expose] public def travelCost (C : ℕ) := 10 * cost C + 6

include hf

private lemma both_travel
    {T : ℕ → Trip d} {s t u : ℕ → Set (Loc d)}
    (h : Reliable P (cost C) T b s)
    (gs : Gauge P (fun i => ((T i).start b).prim))
    (gf : Gauge P (fun i => ((T i).finish b).prim))
    (hm : Margin P T b s t)
    (hu : ∀ᶠ i in atTop, u i ⊆ ((T i).map b).eval '' t i)
    (hle : travelCost C ≤ D) :
    Travel P D T b t ∧ Travel P D T (!b) u := by
  have gs' : Gauge P (fun i => ((T i).finish (!b)).prim) := by
    simpa only [Trip.finish_not]
  refine ⟨h.travel hv.tendsto_tau hf gf hm hle,
    h.reverse.travel hv.tendsto_tau hf gs' (hm.reverse ?_) hle⟩
  filter_upwards [hu] with i hi
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hi hy
  change ((T i).map (!b)).eval _ ∈ t i
  rw [Trip.map_not, Arr.eval_inv_eval]
  exact hx

public lemma continues (hq : Patch P b l a q) (hl : Lands P b l q)
    (hc : Compared P k N q (last P b a) (extended P b l a))
    (hle : travelCost C ≤ D) :
    Continuation P k N D b l a q := by
  obtain ⟨K, hK, hk, h⟩ := patch_buffer hv hq hl
  obtain ⟨r, hr, hp⟩ := closed_patch (p := fun i z =>
    band P l i z ∧ ∀ y ∈ ball (seat P l i z) (P.τ i ^ 2),
      y ∈ active P b l a i ∧ y.1 ∈ K) h
  have he : ∀ᶠ i in atTop, ∀ z ∈ closedBall q r,
      seat P l i z ∈ active P b l a i ∧
      ((further P b l a i).map b).eval (seat P l i z) =
        extended P b l a i (units P i z) := by
    filter_upwards [hp] with i hi
    intro z hz
    obtain ⟨hb, hy⟩ := hi z hz
    refine ⟨(hy _ (mem_ball_self (pow_pos (P.τ_pos i) _))).1, ?_⟩
    rw [further_eval hq.cut, go_seat hv hq.leg hb]
    rfl
  refine ⟨hc, r, hr, ?_⟩
  rw [← and_assoc]
  refine ⟨?_, he⟩
  apply both_travel hv hf
    ((global_estimates hv hf _ le_rfl).outward _ _ hq.leg _ hq.legit hq.cut)
    _ _ _ _ hle
  · exact .inl (funext fun _ => by rw [further_start]; rfl)
  · exact .inr (funext fun _ => by rw [further_finish]; rfl)
  · refine ⟨K, hK, hk, ?_⟩
    filter_upwards [hp] with i hi
    rintro _ ⟨z, hz, rfl⟩ y hy -
    exact (hi z hz).2 y hy
  · filter_upwards [he] with i hi
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, (hi z hz).2⟩

variable {L : Bool → Option (SyncBranch d)} {Q : Bool → Loc d}

private abbrev start (P : Plant d) (L : Bool → Option (SyncBranch d)) (b : Bool)
    (i : ℕ) (z : Bool → Loc d) := seat P (L b) i (z b)

omit hf in
private lemma match_margin (he : Exchange P L a Q)
    (hl : Lands P false (L false) (Q false)) :
    ∃ K, IsCompact K ∧ K ⊆ interior P.patch ∧
    ∃ r > 0, ∀ᶠ i in atTop, ∀ z ∈ closedBall Q r, meets P L a i z →
      let x := start P L false i z
      let y := start P L true i z
      let f := (join P L a i).go.eval
      f x = y ∧
      ∀ w, dist w x < P.τ i ^ 2 → dist (f w) y < P.τ i ^ 2 →
        w ∈ both P L a i ∧ w.1 ∈ K := by
  obtain ⟨K, hK, hk, hs⟩ := patch_buffer hv he.send hl
  have hr := he.recv.on_band hv.tendsto_tau
  have hr' := on_buffer hv.tendsto_tau (l := L true)
    (p := fun i y => y ∈ domain P (L true) i) (hr.mono fun _ hx => seat_mem hx)
  have t b : Tendsto (fun z : ℕ × (Bool → Loc d) => (z.1, z.2 b)) (atTop ×ˢ 𝓝 Q)
      (atTop ×ˢ 𝓝 (Q b)) :=
    tendsto_fst.prodMk ((continuous_apply b).continuousAt.tendsto.comp tendsto_snd)
  refine ⟨K, hK, hk, ?_⟩
  apply closed_patch
  filter_upwards [(t false).eventually hs, (t true).eventually hr, (t true).eventually hr']
    with z hz hzr hzr'
  intro fit
  constructor
  · apply eval_join_eq he.send.cut he.dst
    unfold start
    rw [go_seat hv he.send.leg hz.1, go_seat hv he.recv.leg hzr]
    exact fit
  · intro w hw hw'
    exact ⟨⟨(hz.2 w hw).1, hzr' _ hw'⟩, (hz.2 w hw).2⟩

public lemma compact_return (he : Exchange P L a Q)
    (hl : Lands P false (L false) (Q false))
    (hle : travelCost C ≤ D) :
    CompactReturn P D L a Q := by
  obtain ⟨K, hK, hk, r, hr, h⟩ := match_margin hv he hl
  refine ⟨r, hr, ?_, ?_⟩
  · have gs b : Gauge P (fun i => ((join P L a i).start b).prim) :=
      .inl (funext fun i => by rw [join_start]; rfl)
    have rel : Reliable P (cost C) (join P L a) false (both P L a) := by
      refine (global_estimates hv hf _ le_rfl).joint L ?_ a he.send.legit he.send.cut he.dst
      rintro (_|_)
      · exact he.send.leg
      · exact he.recv.leg
    let s b i := start P L b i '' {z ∈ closedBall Q r | meets P L a i z}
    have hm : Margin P (join P L a) false (both P L a) (s false) := by
      refine ⟨K, hK, hk, ?_⟩
      filter_upwards [h] with i hi
      rintro _ ⟨z, hz, rfl⟩ w hw hw'
      obtain ⟨eq, hb⟩ := hi z hz.1 hz.2
      exact hb w hw (by rw [← eq]; exact hw')
    have hu : ∀ᶠ i in atTop, s true i ⊆ (join P L a i).go.eval '' s false i := by
      filter_upwards [h] with i hi
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, ⟨z, hz, rfl⟩, (hi z hz.1 hz.2).1⟩
    obtain ⟨t, u⟩ := both_travel hv hf rel (gs false) (gs true) hm hu hle
    rintro (_|_)
    · exact t
    · exact u
  · filter_upwards [h] with i hi
    intro z hz hm
    obtain ⟨eq, hb⟩ := hi z hz hm
    have hd := pow_pos (P.τ_pos i) 2
    have mx := hb (start P L false i z) (by rwa [dist_self]) (by rwa [eq, dist_self])
    exact ⟨mx.1, eq⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Wing

end
