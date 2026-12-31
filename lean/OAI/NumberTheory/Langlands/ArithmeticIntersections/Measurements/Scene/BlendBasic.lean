module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Blend
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Translate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Record
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic

/-! Building blocks for convex blends and translations. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open Tensor (Format)
variable {C : Ac.{0}} [Tensor C] {N : Type} {good : C → Prop}
variable (p : Scene C (RayStar N) good)
variable {ι I L : Type} [Finite ι] [Finite I] [Finite L]
variable (w : Weight ι)

section

variable {S : Type} {A B : Ports C}

theorem blend_token (A B : Ports C) (F : Format S I)
    (a : S → Apt N) (f : L → I → Mor A.obj B.obj)
    {u : ι → A.pos → ℝ} {v : ι → B.pos → ℝ}
    {x : ι → S → Plane} {s : ι → I → ℝ} {u' v' x' s'}
    (hu : u' = w.bary u) (hv : v' = w.bary v)
    (hx : x' = w.bary x) (hs : s' = w.bary s)
    (h : ∀ i, Legal good (A.retime (u i)) (B.retime (v i)) F (s i) f)
    (k : Legal good (A.retime u') (B.retime v') F s' f) :
    p.Blend w (p.token (A.retime u') (B.retime v') (F.map (fun j => (a j).site (x' j))) s' f)
      (fun i => p.token (A.retime (u i)) (B.retime (v i))
        (F.map (fun j => (a j).site (x i j))) (s i) f) := by
  refine p.blend_moving w ⟨A, B, S, I, F, a, f⟩ (fun i => (u i, v i, x i, s i))
    (b := (u', v', x', s')) h ?_ k
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp [hu, hv, hx, hs, Weight.bary_fst, Weight.bary_snd]

theorem blend_arrow (A B : Ports C) (f : L → Mor A.obj B.obj)
    {u : ι → A.pos → ℝ} {v : ι → B.pos → ℝ} {u' v'}
    (hu : u' = w.bary u) (hv : v' = w.bary v)
    (h : ∀ i, Runnable good (A.retime (u i)) (B.retime (v i)) f)
    (k : Runnable good (A.retime u') (B.retime v') f) :
    p.Blend w (p.arrow (A.retime u') (B.retime v') f)
      (fun i => p.arrow (A.retime (u i)) (B.retime (v i)) f) := by
  have hm (r : Empty × ℝ → Book N) : (Format.triv (α := Unit)).map r = .triv := by ext; simp
  simpa only [hm, arrow] using
    p.blend_token w A B .triv (fun i : Empty × ℝ => i.1.elim) (fun l (_ : Unit) => f l)
      hu hv (w.bary_const 0).symm (w.bary_const 0).symm (fun i => (h i).legal) k.legal

theorem vert_arrow (t : ℝ) {g} (h : Runnable good A B g) :
    p.vert t (p.arrow A B (L := L) g) =
      p.arrow (A.mapTime (· + t)) (B.mapTime (· + t)) g := by
  unfold arrow
  rw [p.vert_token h.legal]
  congr 1; ext; simp

theorem blend_tag (F : Format S I) (a : S → Apt N) (r : L → I)
    {x : ι → S → Plane} {s : ι → I → ℝ} {x' s'}
    (hx : x' = w.bary x) (hs : s' = w.bary s) (h : ∀ i, F.LocalSum (s i)) :
    p.Blend w (p.tag (F.map (fun j => (a j).site (x' j))) s' r)
      (fun i => p.tag (F.map (fun j => (a j).site (x i j))) (s i) r) := by
  have k : F.LocalSum s' := by
    let _ := Fintype.ofFinite ι
    rw [hs, Weight.bary, finsum_eq_sum_of_fintype]
    generalize (Finset.univ : Finset ι) = u
    classical
    induction u using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact .const _
    | @insert i u hi ih => rw [Finset.sum_insert hi]; exact ((h i).mul _).add ih
  let e := (Ports.one (X := C)).time
  exact p.blend_token w .one .one F a (fun l => spot (r l) (aid _))
    (w.bary_const e).symm (w.bary_const e).symm hx hs
    (fun i => ⟨fun j => j.elim, fun j => j.elim, h i, fun _ _ => .forward fun j => j.elim⟩)
    ⟨fun j => j.elim, fun j => j.elim, k, fun _ _ => .forward fun j => j.elim⟩

theorem vert_tag (t : ℝ) {F : Format (Book N) I} {s} (hs : F.LocalSum s) (r : L → I) :
    p.vert t (p.tag F s r) = p.tag (F.map (higher t)) s r :=
  p.vert_token ((Runnable.scalar ..).spot hs r) t

private theorem single {S T I : Type} (x : S) (f : S → T) :
    (Format.single (α := I) x).map f = .single (f x) := by ext; simp; grind

theorem blend_score (a : Apt N) (r : L → I) {x : ι → Plane} {s : ι → I → ℝ} {x' s'}
    (hx : x' = w.bary x) (hs : s' = w.bary s) :
    p.Blend w (p.score (a.site x') r s') (fun i => p.score (a.site (x i)) r (s i)) := by
  have h : (fun _ : Unit => x') = w.bary (fun i _ => x i) :=
    funext fun _ => by rw [Weight.bary_apply, hx]
  simpa only [single, score] using p.blend_tag w (.single ()) (fun _ => a) r h hs
    (fun _ => .single ..)

theorem vert_score (t : ℝ) (x) (r : L → I) (s) :
    p.vert t (p.score x r s) = p.score (higher t x) r s := by
  rw [score, p.vert_tag t (.single ..), single, score]

theorem blend_record (a : Apt N) (r : L → I) {x : ι → Plane} {x'} (hx : x' = w.bary x) :
    p.Blend w (p.record (a.site x') r).val (fun i => (p.record (a.site (x i)) r).val) :=
  p.blend_score w a r hx (w.bary_const 0).symm

theorem vert_record (t : ℝ) (x) (r : L → I) :
    p.vertState t (p.record x r) = p.record (higher t x) r :=
  State.ext (p.vert_score ..)

end

private def up (P : Moving C N L) (t : ℝ) (x : P.Positions) : P.Positions :=
  (((P.A.retime x.tin).mapTime (· + t)).time, ((P.B.retime x.tout).mapTime (· + t)).time,
    (fun i => x.coord i + t • Complex.I), x.score)

omit [Finite L] in
private theorem valid_up (P : Moving C N L) (t : ℝ) (x : P.Positions)
    (h : P.Valid good x) : P.Valid good (up P t x) :=
  ⟨h.source, h.target, h.scores, fun _ _ => (h.runs ..).mapTime (r := (· + t))
    (fun _ _ h => add_le_add h le_rfl)⟩

private theorem eval_up (P : Moving C N L) (t : ℝ) (x : P.Positions)
    (h : P.Valid good x) :
    p.vert t (P.eval p x) = P.eval p (up P t x) := by
  rw [Moving.eval, Moving.eval, p.vert_token (P.legal h)]
  have e : (x.format P.F P.a).map (higher t) = (up P t x).format P.F P.a := by
    ext y i j
    rw [Trial.map_vert]
    rcases y with ⟨y, r⟩
    simp [up, Config.format, Config.coord, higher, Apt.site, ← sub_eq_add_neg, eq_sub_iff_add_eq]
  rw [e]
  rfl

omit [Finite L] in
private theorem bary_up (P : Moving C N L) (t : ι → ℝ) (x : ι → P.Positions) :
    up P (w.bary t) (w.bary x) = w.bary (fun i => up P (t i) (x i)) := by
  have him : w.bary t • Complex.I = w.bary (fun i => t i • Complex.I) :=
    w.bary_map t (LinearMap.toSpanSingleton _ _ _)
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals
    funext i
    simp only [up, Weight.bary_fst, Weight.bary_snd, Weight.bary_apply, Ports.vectors_eq,
      Ports.retime, Config.tin, Config.tout, Config.coord, Config.score,
      him, Weight.bary_add]

theorem Blend.vert {p : Scene C (RayStar N) good} {w : Weight ι}
    {z : Probe p.data L} {x : ι → Probe p.data L}
    (h : p.Blend w z x) {t : ι → ℝ} {t' : ℝ} (ht : t' = w.bary t) :
    p.Blend w (p.vert t' z) (fun i => p.vert (t i) (x i)) := by
  subst t'
  refine Blend.induction h ?_ ?_ ?_
  · intro P a h k
    simp_rw [p.eval_up P _ _ k, p.eval_up P _ _ (h _)]
    exact p.blend_moving w P _ (fun i => valid_up P _ _ (h i)) (bary_up w P t a)
      (valid_up P _ _ k)
  · exact fun hz hx ih => ih.mono (p.vert_mono _ hz) (fun i => p.vert_mono _ (hx i))
  · intro _ _ _ ih; rw [p.vert_iSup]; exact Blend.iSup_left ih

theorem blend_const [Nontrivial N] (z : Probe p.data L) :
    p.Blend w z (fun _ => z) := by
  induction z using p.induction with
  | trial x =>
    have h (j : Book N) : ∃ a : Apt N, ∃ v, a.site v = j := by
      obtain ⟨a, ha, _⟩ := Book.exists_apt j j
      exact ⟨a, ha⟩
    choose a v ha using h
    have e : x.F.map (fun j => (a j).site (v j)) = x.F := by ext; simp [ha]
    have r := p.blend_token w x.A x.B x.F a x.f
      (w.bary_const x.A.time).symm (w.bary_const x.B.time).symm
      (w.bary_const v).symm (w.bary_const x.s).symm (fun _ => x.legal) x.legal
    rw [e] at r
    rw [p.ofTrial_eq]
    exact r
  | iSup f ih => exact Blend.iSup ih

theorem blend_scalar {x : ι → ℝ} {z : ℝ} (hz : z = w.bary x) :
    p.Blend w (Probe.scalar z : Probe p.data L) (fun i => Probe.scalar (x i)) := by
  have e (r : ℝ) (a : Empty → Book N) :
      (p.tag ((Format.triv (α := Unit)).map a) (fun _ => r) (fun _ : L => ())) =
        Probe.scalar r :=
    p.tag_const (.const r) ()
  have k : (fun _ : Unit => z) = w.bary (fun i _ => x i) := by
    funext; rw [Weight.bary_apply]; exact hz
  simpa only [e] using p.blend_tag w .triv (fun i : Empty => i.elim) (fun _ : L => ())
    (w.bary_const 0).symm k (fun _ => .const _)

theorem blend_one : p.Blend w (1 : Probe p.data L) (fun _ => 1) := by
  simpa using p.blend_scalar (L := L) w (w.bary_const 0).symm

namespace Blend

variable {p w}
variable {z : Probe p.data L} {x : ι → Probe p.data L}

theorem shift (h : p.Blend w z x) {r : ι → ℝ} {s : ℝ} (hs : s = w.bary r) :
    p.Blend w (z.shift s) (fun i => (x i).shift (r i)) := by
  simp_rw [Probe.shift_eq]
  exact h.mul (p.blend_scalar w hs)

/-- Blend via approximations, errors allowed on both sides. -/
theorem approximate (h : ∀ ε : ℝ, 0 < ε → ∃ z' x', p.Blend w z' x' ∧
    z ≤ z'.shift ε ∧ ∀ i, x' i ≤ (x i).shift ε) :
    p.Blend w z x := by
  refine of_shift fun ε he => ?_
  obtain ⟨a, b, k, l, r⟩ := h (ε / 2) (half_pos he)
  refine (k.shift (w.bary_const (-(ε / 2))).symm).mono ?_ ?_
  · calc
      _ ≤ (a.shift (ε / 2 : ℝ)).shift (-ε : ℝ) := Probe.shift_mono l le_rfl
      _ = _ := by rw [Probe.shift_shift, ← EReal.coe_add, show ε / 2 + -ε = -(ε / 2) by ring]
  · intro i
    calc
      _ ≤ ((x i).shift (ε / 2 : ℝ)).shift (-(ε / 2) : ℝ) := Probe.shift_mono (r i) le_rfl
      _ = _ := by rw [Probe.shift_shift, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero,
                      Probe.shift_zero]

variable {J : Type*}
variable {a b : State p.data L} {c d : ι → State p.data L}

theorem prod {s : Finset J} {f : J → Probe p.data L} {g : J → ι → Probe p.data L}
    (h : ∀ j ∈ s, p.Blend w (f j) (g j)) :
    p.Blend w (∏ j ∈ s, f j) (fun i => ∏ j ∈ s, g j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using p.blend_one (L := L) w
  | @insert j s hj ih =>
    simp_rw [Finset.prod_insert hj]
    exact (h _ (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem supState (h : p.Blend w a.val (fun i => (c i).val))
    (k : p.Blend w b.val (fun i => (d i).val)) :
    p.Blend w (a ⊔ b).val (fun i => (c i ⊔ d i).val) :=
  h.mul k

theorem finsetState {s : Finset J} {f : J → State p.data L} {g : J → ι → State p.data L}
    (h : ∀ j ∈ s, p.Blend w (f j).val (fun i => (g j i).val)) :
    p.Blend w (s.sup f).val (fun i => (s.sup (fun j => g j i)).val) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using p.blend_one (L := L) w
  | @insert j s hj ih =>
    simp_rw [Finset.sup_insert]
    exact (h _ (by simp)).supState (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem iSupState {f : J → State p.data L} {g : J → ι → State p.data L}
    (h : ∀ j, p.Blend w (f j).val (fun i => (g j i).val)) :
    p.Blend w (⨆ j, f j).val (fun i => (⨆ j, g j i).val) := by
  simp_rw [State.val_iSup]
  exact Blend.iSup (fun _ => finsetState (fun j _ => h j))

theorem iSupState_left {f : J → State p.data L}
    (h : ∀ j, p.Blend w (f j).val (fun i => (c i).val)) :
    p.Blend w (⨆ j, f j).val (fun i => (c i).val) :=
  (iSupState h).mono le_rfl (fun _ => State.val_mono (iSup_le fun _ => le_rfl))

/-- Convex interpolation between probes dominated by a common bound proves
domination. -/
theorem le [Nontrivial N] (h : p.Blend w z x) (hp : p.BookLaw good) {y}
    (hy : ∀ i, x i ≤ y) : z ≤ y := by
  refine Probe.le_iff_price.mpr fun a => ?_
  have k := ((h.mono le_rfl hy).mul (p.blend_const w a)).price hp
  rwa [Weight.ebary_const] at k

end Blend

theorem record_interpolate [Nontrivial N] (hp : p.BookLaw good)
    (a : Apt N) (r : L → I) {x : ι → Plane} {x'} (hx : x' = w.bary x) :
    p.record (a.site x') r ≤ ⨆ i, p.record (a.site (x i)) r :=
  State.val_le.mp ((p.blend_record w a r hx).le hp fun i =>
    State.val_mono (le_iSup (fun i => p.record (a.site (x i)) r) i))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene
