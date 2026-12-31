module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.SceneTariff

/-!
# Label expansions and diagonal bills

To expand a bill one only needs to decompose the matrix entries into sums, with
one new label per term.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene

open Analysis.Langlands

open scoped Ac
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Patchwork

variable {D : Ac.{0}} [Tensor D] {good : D → Prop} {N : Type}
variable (p : Scene D (RayStar N) good) (w : Finset (Book N))

variable {w}
variable {I : Type} [Finite I]

omit [Finite I] in
theorem runs_leaf {U V : D} (hU : good U) (hV : good V) {s t : ℝ} (h : s ≤ t)
    (f : I → Mor U V) :
    Runnable good (.leaf U s 0) (.leaf V t 0) f :=
  ⟨fun _ => hU, fun _ => hV, fun _ => .forward fun _ _ => h⟩

variable (H : ℝ)

/-- Expanded bill on labels mapping to pairs of old labels. -/
def invoice (X Y : Panel (p.canvas w)) (l : I → X.space.abc)
    (r : I → Y.space.abc) (f : I → Mor X.space.port Y.space.port) : Probe p.data I :=
  p.arrow (.leaf X.space.port 0 0) (.leaf Y.space.port H 0) f *
    (p.window X).pull l * (p.vert H (p.window' Y)).pull r

theorem push_invoice (hH : 0 ≤ H) {X Y : Panel (p.canvas w)}
    (hx : good X.space.port) (hy : good Y.space.port)
    {l : I → X.space.abc} {r : I → Y.space.abc}
    {f : I → Mor X.space.port Y.space.port} {m : Mat X.space Y.space}
    (h : ∀ x y, gather (fun i => (l i, r i)) f (x,y) = m x y) :
    (p.invoice H X Y l r f).push (fun i => (l i, r i)) = p.bill H ⟨X, Y, m⟩ := by
  let e := fun i => (l i, r i)
  change Probe.push e _ = _
  rw [invoice, show l = Prod.fst ∘ e from rfl, show r = Prod.snd ∘ e from rfl,
    Probe.pull_comp, Probe.pull_comp, Probe.projection, Probe.projection,
    p.push_arrow (runs_leaf hx hy hH f),
    show gather e f = fun z => m z.1 z.2 from funext fun _ => h ..]
  rfl

theorem pull_bill (hH : 0 ≤ H) (x : Block (p.canvas w))
    (hx : good x.lower.space.port) (hy : good x.upper.space.port)
    (e : I → x.lower.space.abc × x.upper.space.abc) :
    (p.bill H x).pull e =
      p.invoice H x.lower x.upper (Prod.fst ∘ e) (Prod.snd ∘ e)
        (fun i => x.matrix (e i).1 (e i).2) := by
  rw [bill, Probe.pull_mul, Probe.pull_mul, p.pull_arrow (runs_leaf hx hy hH _),
    ← Probe.pull_comp, ← Probe.pull_comp]
  rfl

abbrev through (H : ℝ) {U V : D} (a : Mor U V) : EReal :=
  wExtend (p.cost (.leaf U 0 0) (.leaf V H 0) a)

theorem arrow_through (hH : 0 ≤ H) {U V : D} (hx : good U) (hy : good V) (a : Mor U V) :
    p.arrow (.leaf U 0 0) (.leaf V H 0) (fun _ : I => a) =
      Probe.scalar (p.through H a) := by
  have h := runs_leaf hx hy hH (fun _ : Unit => a)
  have k := Probe.pull_const (p.arrow (.leaf U 0 0) (.leaf V H 0) (fun _ => a)) (M := I) ()
  rw [p.pull_arrow h, p.point_arrow h] at k
  exact k

theorem bill_jump (hH : 0 ≤ H) {X Y : Panel (p.canvas w)}
    (hx : good X.space.port) (hy : good Y.space.port)
    (e : X.space.abc → Y.space.abc) (a : Mor X.space.port Y.space.port) :
    p.bill H ⟨X,Y,.jump e a⟩ =
      (Probe.scalar (p.through H a) *
        (p.window X * (p.vert H (p.window' Y)).pull e)).push (fun i => (i, e i)) := by
  calc
    _ = (p.invoice H X Y id e (fun _ => a)).push (fun i => (i, e i)) := by
      symm
      refine p.push_invoice H hH hx hy ?_
      intro x y
      rw [Mat.jump]
      split
      · rename_i h
        exact gather_single x (Prod.ext rfl h) (fun _ hk ne => (ne (congrArg Prod.fst hk)).elim)
      · rename_i h
        apply gather_zero
        rintro i hi
        obtain ⟨hi1,hi2⟩ := Prod.mk.inj hi
        exact (h ((congrArg e hi1.symm).trans hi2)).elim
    _ = _ := by rw [invoice, Probe.pull_id, p.arrow_through H hH hx hy, mul_assoc]

theorem price_jump (hH : 0 ≤ H) {X Y : Panel (p.canvas w)}
    (hx : good X.space.port) (hy : good Y.space.port)
    (e : X.space.abc → Y.space.abc) (a : Mor X.space.port Y.space.port) :
    (p.tariff w).p H ⟨X,Y,.jump e a⟩ =
      p.through H a + (p.window X * (p.vert H (p.window' Y)).pull e).price := by
  change (p.bill H _).price = _
  rw [bill_jump _ _ hH hx hy, Probe.price_push, Probe.price_scalar_mul]

/-- Constant lower correction and center record explicitly factored out. -/
theorem window_const (A : Space D) (s : State p.data A.abc) (c : ℝ) :
    p.window (.of (p.canvas w) A (fun _ => c) s) =
      (s.val * (p.record (0,0) id).val).shift c := by
  rw [window, Panel.state_of, ← Probe.mul_shift, val_record, ← score_shift]
  refine congrArg (s.val * ·) ?_
  congr
  funext i
  exact (zero_add _).symm

/-- Constant upper correction (negated score). -/
theorem window'_const (A : Space D) (s : State p.data A.abc) (c : ℝ) :
    p.window' (.of (p.canvas w) A (fun _ => -c) s) =
      (s.val * (p.record (0,0) id).val).shift c := by
  rw [window', Panel.state_of, ← Probe.mul_shift, val_record, ← score_shift]
  refine congrArg (s.val * ·) ?_
  congr
  funext i
  exact (neg_neg c).trans (zero_add _).symm

theorem price_tagged_jump (hH : 0 ≤ H) {X Y : Panel (p.canvas w)}
    (hx : good X.space.port) (hy : good Y.space.port)
    {c d : ℝ} {s : Probe p.data X.space.abc} {t : Probe p.data Y.space.abc}
    (hs : p.window X = s.shift c) (ht : p.window' Y = t.shift d)
    (e : X.space.abc → Y.space.abc) (a : Mor X.space.port Y.space.port) :
    (p.tariff w).p H ⟨X,Y,.jump e a⟩ =
      p.through H a + (s * (p.vert H t).pull e).price + ↑(c+d) := by
  rw [price_jump _ _ hH hx hy, hs, ht, vert_shift, Probe.pull_shift,
    Probe.mul_shift, Probe.shift_mul, Probe.shift_shift, Probe.price_shift, EReal.coe_add, add_assoc]

/-- A patch for a state and constant price correction. -/
@[instance_reducible] def singlePatch (w : Finset (Book N)) (A : Space D)
    (s : State p.data A.abc) (c : ℝ) : Patch (p.canvas w) A :=
  .paired _ _ s (fun _ => c)

theorem window_single {A : Space D} {s : State p.data A.abc}
    (hs : p.record (0,0) id ≤ s) (c) :
    p.window (p.singlePatch w A s c).lower = s.val.shift c ∧
      p.window' (p.singlePatch w A s c).upper = s.val.shift c := by
  change p.window (.of _ _ (fun _ => c) _) = _ ∧ p.window' (.of _ _ (fun _ => -c) _) = _
  rw [window_const, window'_const, ← State.val_sup, sup_eq_left.mpr hs]
  exact ⟨rfl, rfl⟩

theorem price_single (hH : 0 ≤ H) {A B : Space D} (ha : good A.port) (hb : good B.port)
    {s : State p.data A.abc} {t : State p.data B.abc}
    (hs : p.record (0,0) id ≤ s) (ht : p.record (0,0) id ≤ t)
    (c d : ℝ) (e : A.abc → B.abc) (a : Mor A.port B.port) :
    (p.tariff w).p H ((p.singlePatch w A s c).connect (.jump e a) (p.singlePatch w B t d)) =
      p.through H a + (s.val * (p.vert H t.val).pull e).price + ↑(c+d) := by
  unfold Patch.connect
  change (p.tariff w).p H ⟨(p.singlePatch w A s c).lower, (p.singlePatch w B t d).upper,
    Mat.id A ≫ₛ Mat.jump e a ≫ₛ Mat.id B⟩ = _
  erw [Mat.id_seq, Mat.seq_id]
  exact p.price_tagged_jump H hH ha hb (p.window_single hs c).1 (p.window_single ht d).2 ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene
