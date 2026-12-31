module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trace
public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisBasic
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bits
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg
import OAI.MathematicalPhysics.NewtonianGravity.NC.DerivativeAnalytic
import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisCore

/-!
# Composing trip algorithms; evaluating rotation

## Composition

Recall `Trip.RunsAt C T x y` includes uniform prefix queries in arbitrary extensions of
the context. Here we provide:

* Congruence, change of context (`lift`), splitting on a computed Boolean (`cases`).
* Orientation (`RunsDir`) operations; extracting both endpoint answers.
* Empty and singleton trips.
* Composition (`RunsAt.append`, `RunsDir.concat`, `FastOn.concat`).

No analytic assumptions in this part.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trip

open Filter NC
variable {α β : Type} {C : Ctx α} {D : Ctx β} {p : β → α}

public section

variable {d : ℕ}
variable {T S : α → Trip d} {x y z : α → Loc d} {i : α → ℕ} {rev : Bool}

/-! ### Congruence, reindexing, splitting -/

theorem Query.congr (h : Query C T x i)
    (ht : T =ᶠ[C.l] S) (hx : x =ᶠ[C.l] y) : Query C S y i where
  letter A := (h.letter A).congr (ht.mono fun a h => by rw [h])
  eval := h.eval.congr ((ht.and hx).mono fun a h => by
    beta_reduce
    rw [h.1, h.2])
  K := h.K.congr ((ht.and hx).mono fun a h => by
    beta_reduce
    rw [h.1, h.2])

theorem Query.lift (h : Query C T x i) (e : Ext C D p) :
    Query D (fun b => T (p b)) (fun b => x (p b)) (fun b => i (p b)) :=
  ⟨fun A => (h.letter A).lift e, RunsR.lift h.eval e, RunsR.lift h.K e⟩

theorem Query.cases {P : α → Prop} (hp : Runs .nc C P)
    (ht : Query (C.on {a | P a}) T x i) (hf : Query (C.on {a | ¬ P a}) T x i) :
    Query C T x i :=
  ⟨fun A => hp.cases (ht.letter A) (hf.letter A),
    RunsR.cases hp ht.eval hf.eval, RunsR.cases hp ht.K hf.K⟩

namespace RunsAt

theorem query (h : RunsAt C T x y) (hi : Runs .nc C i) : Query C T x i :=
  h.each (.refl C) hi

theorem congr (h : RunsAt C T x y) {x' y' : α → Loc d}
    (ht : T =ᶠ[C.l] S) (hx : x =ᶠ[C.l] x') (hy : y =ᶠ[C.l] y') : RunsAt C S x' y' where
  eq_go := by
    filter_upwards [ht, hx, hy, h.eq_go] with a ht hx hy h
    rw [← ht, ← hx, ← hy]
    exact h
  left := h.left.congr hx
  right := h.right.congr hy
  K := h.K.congr ((ht.and hx).mono fun a h => by beta_reduce; rw [h.1, h.2])
  length := h.length.congr (ht.mono fun a h => by rw [h])
  each := fun _ _ _ _ e hi =>
    (h.each e hi).congr (e.tendsto.eventually ht) (e.tendsto.eventually hx)

theorem lift (h : RunsAt C T x y) (e : Ext C D p) :
    RunsAt D (fun b => T (p b)) (fun b => x (p b)) (fun b => y (p b)) :=
  ⟨e.tendsto.eventually h.eq_go, RunsR.lift h.left e, RunsR.lift h.right e, RunsR.lift h.K e,
    h.length.lift e, fun _ _ _ _ e' hi => h.each (e.trans e') hi⟩

theorem on (h : RunsAt C T x y) (s : Set α) : RunsAt (C.on s) T x y :=
  h.lift (.on C s)

theorem cases {P : α → Prop} (hp : Runs .nc C P)
    (ht : RunsAt (C.on {a | P a}) T x y) (hf : RunsAt (C.on {a | ¬ P a}) T x y) :
    RunsAt C T x y where
  eq_go := ((C.eventually_on.mp ht.eq_go).and (C.eventually_on.mp hf.eq_go)).mono
    fun a h => by_cases (p := P a) h.1 h.2
  left := RunsR.cases hp ht.left hf.left
  right := RunsR.cases hp ht.right hf.right
  K := RunsR.cases hp ht.K hf.K
  length := hp.cases ht.length hf.length
  each := by
    intro β D p i e hi
    refine Query.cases (hp.lift e) ?_ ?_
    · exact ht.each ((e.trans (.on D _)).of_on D.mem_on) (hi.on _)
    · exact hf.each ((e.trans (.on D _)).of_on D.mem_on) (hi.on _)

end RunsAt

namespace RunsDir

theorem congr (h : RunsDir C T rev x) (ht : T =ᶠ[C.l] S) (hx : x =ᶠ[C.l] y) :
    RunsDir C S rev y := by
  have he : ∀ᶠ a in C.l, ((T a).map rev).eval (x a) = ((S a).map rev).eval (y a) :=
    (ht.and hx).mono fun a h => by rw [h.1, h.2]
  cases rev
  · exact RunsAt.congr h ht hx he
  · exact RunsAt.congr h ht he hx

theorem lift (h : RunsDir C T rev x) (e : Ext C D p) :
    RunsDir D (fun b => T (p b)) rev (fun b => x (p b)) := by
  cases rev <;> exact RunsAt.lift h e

theorem on (h : RunsDir C T rev x) (s : Set α) : RunsDir (C.on s) T rev x :=
  h.lift (.on C s)

theorem cases {P : α → Prop} (hp : Runs .nc C P)
    (ht : RunsDir (C.on {a | P a}) T rev x) (hf : RunsDir (C.on {a | ¬ P a}) T rev x) :
    RunsDir C T rev x := by
  cases rev <;> exact RunsAt.cases hp ht hf

/-! ### Orientation -/

theorem left (h : RunsDir C T rev x) : RunsR .nc C x := by
  cases rev
  · exact RunsAt.left h
  · exact RunsAt.right h

theorem right (h : RunsDir C T rev x) :
    RunsR .nc C (fun a => ((T a).map rev).eval (x a)) := by
  cases rev
  · exact RunsAt.right h
  · exact RunsAt.left h

theorem K (h : RunsDir C T rev x) :
    RunsR .nc C (fun a => ((T a).map rev).K (x a)) := by
  cases rev
  · exact RunsAt.K h
  · exact RunsR.neg (RunsAt.K h)

theorem length (h : RunsDir C T rev x) : Runs .nc C (fun a => (T a).word.length) := by
  cases rev <;> exact RunsAt.length h

theorem flip (h : RunsDir C T rev x) :
    RunsDir C T (!rev) (fun a => ((T a).map rev).eval (x a)) := by
  cases rev
  · exact RunsAt.congr h .rfl
      (.of_forall fun a => (Arr.eval_inv_eval (T a).go (x a)).symm) .rfl
  · exact RunsAt.congr h .rfl .rfl
      (.of_forall fun a => (Arr.eval_eval_inv (T a).go (x a)).symm)

end RunsDir

theorem RunsAt.toDir (h : RunsAt C T x y) : RunsDir C T false x :=
  h.congr .rfl .rfl (EventuallyEq.symm h.eq_go)

theorem RunsAt.toDir_rev (h : RunsAt C T x y) : RunsDir C T true y :=
  h.toDir.flip.congr .rfl h.eq_go

/-! ### Anchor data, empty and singleton trips -/

/-- Numerical data at an anchor (location before pushing, location and scalar after). -/
structure Anchored (C : Ctx α) (A : α → Anchor d) (x : α → Loc d) : Prop where
  runs : RunsR .nc C x
  eval : RunsR .nc C (fun a => (A a).push.eval (x a))
  K : RunsR .nc C (fun a => (A a).push.K (x a))

theorem Anchored.lift {A : α → Anchor d} (h : Anchored C A x) (e : Ext C D p) :
    Anchored D (fun b => A (p b)) (fun b => x (p b)) :=
  ⟨RunsR.lift h.runs e, RunsR.lift h.eval e, RunsR.lift h.K e⟩

namespace RunsAt

theorem src (h : RunsAt C T x y) : Anchored C (fun a => (T a).src) x := by
  have hq := h.query (.const 0)
  exact ⟨h.left, by simpa only [pref_zero] using hq.eval, by simpa only [pref_zero] using hq.K⟩

theorem dst (h : RunsAt C T x y) : Anchored C (fun a => (T a).dst) y := by
  have hq := h.query h.length
  refine ⟨h.right, hq.eval.congr ?_, (RunsR.sub hq.K h.K).congr ?_⟩
  · exact h.eq_go.mono fun a he => by beta_reduce; rw [pref_length, Arr.eval_mul, he]
  · exact h.eq_go.mono fun a he => by
      beta_reduce
      rw [pref_length, Arr.K_mul, he, add_sub_cancel_left]

/-- Given the scalar at the physical end, it suffices to answer prefix queries.
The total scalar follows automatically. -/
theorem of_dstK
    (he : ∀ᶠ a in C.l, (T a).go.eval (x a) = y a)
    (hx : RunsR .nc C x) (hy : RunsR .nc C y)
    (hk : RunsR .nc C (fun a => (T a).dst.push.K (y a)))
    (hl : Runs .nc C (fun a => (T a).word.length))
    (hq : ∀ ⦃β : Type⦄ ⦃D : Ctx β⦄ ⦃p : β → α⦄ ⦃i : β → ℕ⦄, Ext C D p → Runs .nc D i →
      Query D (fun b => T (p b)) (fun b => x (p b)) i) : RunsAt C T x y := by
  refine ⟨he, hx, hy, ?_, hl, hq⟩
  exact (RunsR.sub (hq (.refl C) hl).K hk).congr (he.mono fun a he => by
    beta_reduce
    rw [pref_length, Arr.K_mul, he, add_sub_cancel_right])

-- Prefix queries at first/last stop.
private theorem query_first (hx : Anchored C (fun a => (T a).src) x)
    (hi : ∀ᶠ a in C.l, (T a).pref (i a) = (T a).src.push)
    {u : Option (Atom d)} (hu : ∀ᶠ a in C.l, (T a).word[i a]? = u) : Query C T x i where
  letter A := (Runs.const (u = some A)).congr
    (hu.mono fun a h => by rw [h])
  eval := hx.eval.congr (hi.mono fun a h => by beta_reduce; rw [h])
  K := hx.K.congr (hi.mono fun a h => by beta_reduce; rw [h])

theorem query_last (he : ∀ᶠ a in C.l, (T a).go.eval (x a) = y a)
    (hy : Anchored C (fun a => (T a).dst) y)
    (hk : RunsR .nc C (fun a => (T a).go.K (x a)))
    (hi : ∀ᶠ a in C.l, (T a).word.length ≤ i a) : Query C T x i where
  letter A := Runs.of_eventually_not (hi.mono fun _ h => by
    rw [List.getElem?_eq_none h]
    intro e; cases e)
  eval := hy.eval.congr ((hi.and he).mono fun a h => by
    beta_reduce
    rw [pref_of_ge h.1, pref_length, Arr.eval_mul, h.2])
  K := (RunsR.add hk hy.K).congr ((hi.and he).mono fun a h => by
    beta_reduce
    rw [pref_of_ge h.1, pref_length, Arr.K_mul, h.2])

private theorem len_fixed {l : List (Atom d)} (hl : ∀ᶠ a in C.l, (T a).word = l) :
    Runs .nc C (fun a => (T a).word.length) :=
  (Runs.const l.length).congr (hl.mono fun _ h => congrArg List.length h.symm)

/-- Change of anchors (empty word). -/
theorem empty
    (hw : ∀ᶠ a in C.l, (T a).word = [])
    (he : ∀ᶠ a in C.l, (T a).go.eval (x a) = y a)
    (hx : Anchored C (fun a => (T a).src) x)
    (hy : Anchored C (fun a => (T a).dst) y) : RunsAt C T x y := by
  apply of_dstK he hx.runs hy.runs hy.K (len_fixed hw)
  intro β D p i e _
  apply query_first (u := none) (hx.lift e)
  · exact (e.tendsto.eventually hw).mono fun b h => by
      rw [pref, h, List.take_nil, List.reverse_nil, List.map_nil, List.prod_nil, one_mul]
  · exact (e.tendsto.eventually hw).mono fun b h => by
      rw [h, List.getElem?_nil]

theorem nil {A : α → Anchor d} (hx : Anchored C A x) :
    RunsAt C (fun a => Trip.nil (A a)) x x :=
  empty (.of_forall fun _ => rfl) (.of_forall fun a => by
    change ((A a).push⁻¹ * ((1 : Arr d) * (A a).push)).eval (x a) = x a
    rw [one_mul, inv_mul_cancel, Arr.eval_one]) hx hx

theorem single {A : Atom d}
    (hw : ∀ᶠ a in C.l, (T a).word = [A])
    (he : ∀ᶠ a in C.l, (T a).go.eval (x a) = y a)
    (hx : Anchored C (fun a => (T a).src) x)
    (hy : Anchored C (fun a => (T a).dst) y)
    (hk : RunsR .nc C (fun a => (T a).go.K (x a))) : RunsAt C T x y := by
  refine ⟨he, hx.runs, hy.runs, hk, len_fixed hw, ?_⟩
  intro β D p i e hi
  apply Query.cases (hi.eq (.const 0))
  · have f := e.trans (.on D {b | i b = 0})
    apply query_first (u := some A) (hx.lift f)
    · exact D.mem_on.mono fun b (hb : i b = 0) => by rw [hb, pref_zero]
    · exact D.eventually_on.mpr ((e.tendsto.eventually hw).mono fun b h (hb : i b = 0) => by
        rw [hb, h]
        rfl)
  · have f := e.trans (.on D {b | i b ≠ 0})
    apply query_last (f.tendsto.eventually he) (hy.lift f) (RunsR.lift hk f)
    exact D.eventually_on.mpr ((e.tendsto.eventually hw).mono fun b h hb => by
      rw [h]; exact Nat.pos_of_ne_zero hb)

end RunsAt

namespace RunsDir

theorem start (h : RunsDir C T rev x) : Anchored C (fun a => (T a).start rev) x := by
  cases rev
  · exact RunsAt.src h
  · exact RunsAt.dst h

theorem finish (h : RunsDir C T rev x) :
    Anchored C (fun a => (T a).finish rev) (fun a => ((T a).map rev).eval (x a)) := by
  cases rev
  · exact RunsAt.dst h
  · exact RunsAt.src h

theorem empty
    (hw : ∀ᶠ a in C.l, (T a).word = [])
    (he : ∀ᶠ a in C.l, ((T a).map rev).eval (x a) = y a)
    (hx : Anchored C (fun a => (T a).start rev) x)
    (hy : Anchored C (fun a => (T a).finish rev) y) : RunsDir C T rev x := by
  cases rev
  · exact (RunsAt.empty hw he hx hy).toDir
  · exact (RunsAt.empty hw (he.mono fun a h => by
      rw [← h]
      exact Arr.eval_eval_inv _ _) hy hx).toDir_rev

theorem nil {A : α → Anchor d} (hx : Anchored C A x) :
    RunsDir C (fun a => Trip.nil (A a)) rev x := by
  cases rev
  · exact (RunsAt.nil hx).toDir
  · exact (RunsAt.nil hx).toDir_rev

theorem single {A : Atom d}
    (hw : ∀ᶠ a in C.l, (T a).word = [A])
    (he : ∀ᶠ a in C.l, ((T a).map rev).eval (x a) = y a)
    (hx : Anchored C (fun a => (T a).start rev) x)
    (hy : Anchored C (fun a => (T a).finish rev) y)
    (hk : RunsR .nc C (fun a => ((T a).map rev).K (x a))) :
    RunsDir C T rev x := by
  cases rev
  · exact (RunsAt.single hw he hx hy hk).toDir
  · exact (RunsAt.single hw (he.mono fun a h => by
      rw [← h]
      exact Arr.eval_eval_inv _ _) hy hx
      ((RunsR.neg hk).congr (he.mono fun a h => by
        beta_reduce
        rw [← h, map, Arr.K_inv, neg_neg]))).toDir_rev

end RunsDir

/-! ### Composition -/

private theorem pref_right {t s : Trip d} (he : t.dst = s.src)
    {j} (h : t.word.length ≤ j) :
    (t.append s).pref j = s.pref (j - t.word.length) * t.go := by
  simpa only [Nat.add_sub_cancel' h] using pref_append_right he (j - t.word.length)

theorem Query.appendLeft (S : α → Trip d) (h : Query C T x i)
    (hi : ∀ᶠ a in C.l, i a < (T a).word.length) :
    Query C (fun a => (T a).append (S a)) x i where
  letter A := (h.letter A).congr (hi.mono fun a ha => by
    change _ = (((T a).word ++ (S a).word)[i a]? = some A)
    rw [List.getElem?_append_left ha])
  eval := h.eval.congr (hi.mono fun a ha => by beta_reduce; rw [pref_append_left ha.le])
  K := h.K.congr (hi.mono fun a ha => by beta_reduce; rw [pref_append_left ha.le])

theorem Query.appendRight
    (h : Query C S y (fun a => i a - (T a).word.length))
    (hm : ∀ᶠ a in C.l, (T a).dst = (S a).src)
    (he : ∀ᶠ a in C.l, (T a).go.eval (x a) = y a)
    (hk : RunsR .nc C (fun a => (T a).go.K (x a)))
    (hi : ∀ᶠ a in C.l, (T a).word.length ≤ i a) :
    Query C (fun a => (T a).append (S a)) x i where
  letter A := (h.letter A).congr (hi.mono fun a ha => by
    change _ = (((T a).word ++ (S a).word)[i a]? = some A)
    rw [List.getElem?_append_right ha])
  eval := h.eval.congr ((hm.and (he.and hi)).mono fun a ha => by
    beta_reduce; rw [pref_right ha.1 ha.2.2, Arr.eval_mul, ha.2.1])
  K := (RunsR.add hk h.K).congr ((hm.and (he.and hi)).mono fun a ha => by
    beta_reduce; rw [pref_right ha.1 ha.2.2, Arr.K_mul, ha.2.1])

theorem RunsAt.append (ht : RunsAt C T x y) (hs : RunsAt C S y z)
    (hm : ∀ᶠ a in C.l, (T a).dst = (S a).src) :
    RunsAt C (fun a => (T a).append (S a)) x z := by
  apply of_dstK (T := fun a => (T a).append (S a)) _ ht.left hs.right hs.dst.K
  · exact (Runs.add ht.length hs.length).congr
      (.of_forall fun _ => List.length_append.symm)
  · intro β D p j e hj
    have hl := ht.length.lift e
    apply Query.cases (Runs.lt hj hl)
    · exact (ht.each (e.trans (.on D _)) (hj.on _)).appendLeft _ D.mem_on
    · have f := e.trans (.on D {b | ¬ j b < (T (p b)).word.length})
      exact (hs.each f ((Runs.sub hj hl).on _)).appendRight
        (f.tendsto.eventually hm) (f.tendsto.eventually ht.eq_go) (RunsR.lift ht.K f)
        (D.mem_on.mono fun _ hb => le_of_not_gt hb)
  · filter_upwards [hm, ht.eq_go, hs.eq_go] with a m e g
    rw [go_append m, Arr.eval_mul, e, g]

theorem RunsDir.concat (ht : RunsDir C T rev x)
    (hs : RunsDir C S rev (fun a => ((T a).map rev).eval (x a)))
    (hm : ∀ᶠ a in C.l, (T a).finish rev = (S a).start rev) :
    RunsDir C (fun a => (T a).concat rev (S a)) rev x := by
  cases rev
  · exact (RunsAt.append ht hs hm).toDir
  · exact (RunsAt.append hs ht (hm.mono fun _ h => h.symm)).toDir_rev

namespace FastOn

variable {A B : ℕ → Trip d} {s t : ℕ → Set (Loc d)}

theorem mono (h : FastOn A rev s) (ht : ∀ n, t n ⊆ s n) : FastOn A rev t := by
  intro α C i x hi pi hx he
  exact h hi pi hx (he.mono fun _ ha => ht _ ha)

theorem concat (ha : FastOn A rev s) (hb : FastOn B rev t)
    (hm : ∀ n, (A n).finish rev = (B n).start rev)
    (hf : ∀ n, Set.MapsTo ((A n).map rev).eval (s n) (t n)) :
    FastOn (fun n => (A n).concat rev (B n)) rev s := by
  intro α C i x hi pi hx he
  have ht := he.mono fun a ha => hf (i a) ha
  rcases hx with hx | hx
  · have ra := ha hi pi (.inl hx) he
    exact ra.concat (hb hi pi (.inl ra.right) ht) (.of_forall fun _ => hm _)
  · have rb := hb hi pi (.inr (hx.congr (.of_forall fun a => by
      beta_reduce; rw [map_concat (hm _), Arr.eval_mul]))) ht
    exact (ha hi pi (.inr rb.left) he).concat rb (.of_forall fun _ => hm _)

end FastOn

end

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trip

/-!
## Evaluating rotation from reduced data

A corollary of finite differences for the retrieved longitude. Useful at the
stops of a trip.
-/

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final
open NC Filter Metric

variable {α : Type*} {C : Ctx α} {m : NC.Mode} {d : ℕ}

theorem Arr.runs_yaw {A : α → Arr d} {p : α → Prim d}
    {x : α → Loc d} {r M : α → ℝ} {s : α → Set (Loc d)}
    (hx : RunsR m C x)
    (hw : RunsR m C (fun a => (p a).wt))
    (hs : RunsR m C (fun a => (p a).scale (x a).1))
    (hr : Guarded C r) (hM : Moderate C M)
    (h : ∀ᶠ a in C.l, ball (x a) (r a) ⊆ s a ∧
      ABound (r a) (A a).f (x a) (M a) ∧ ABound (r a) (A a).K (x a) (M a))
    (hf : RunsROn m C (fun a => (A a).f) s)
    (hK : RunsROn m C (fun a => (A a).K) s) :
    RunsR m C (fun a => (A a).yaw (p a) (x a)) := by
  have hx' := hf (.refl C) hx ((hr.pos.and h).mono fun _ ha =>
    ha.2.1 (mem_ball_self ha.1))
  have hd := hx.fderiv_analytic hf hr hM (h.mono fun _ ha => ⟨ha.1, ha.2.1⟩)
  have hd' := hx.fderiv_analytic hK hr hM (h.mono fun _ ha => ⟨ha.1, ha.2.2⟩)
  simp only [yaw, Prim.beta, smul_apply, Arr.fst_eval, Arr.snd_eval,
    Prim.bil_apply, ej]
  nc

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final
