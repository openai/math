module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct.Env.Free
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Induction

/-!
# Mounting bundles on slot lists

Sending circuits and their **unscored** price is independent of the
presentation, via row-coordinate switches.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct

open OC Filter

open scoped Ac Classical
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed (Ports)
variable {s : Scale}
variable {A B A' B' C : Bundle s}

structure Mount (A : Bundle s) where
  X : Slots s
  i : Route (ofSlots X) A
  j : Route A (ofSlots X)
  slot : j.slot = i.slot.symm
  left (n x) : i.row n (j.row n x) = x
  right (n y) : j.row n (i.row n y) = y

namespace Mount

def row (a : Mount A) (n) : (ofSlots a.X).Row n ≃ A.Row n :=
  ⟨_,_,a.right n,a.left n⟩

abbrev self (X : Slots s) : Mount (ofSlots X) :=
  ⟨X,.refl _,.refl _,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

abbrev pair (a : Mount A) (b : Mount B) : Mount (A ⊗ᵦ B) where
  X := a.X ⋈ b.X
  i := a.i.pair b.i
  j := a.j.pair b.j
  slot := show Equiv.sumCongr a.j.slot b.j.slot = _ from
    (congrArg₂ Equiv.sumCongr a.slot b.slot)
  left _ _ := Prod.ext (a.left ..) (b.left ..)
  right _ _ := Prod.ext (a.right ..) (b.right ..)

abbrev retime (a : Mount A) (t c) (u : (ofSlots a.X).Slot → ℝ)
    (h : ∀ i, u (a.i.slot i) = t i) : Mount (A.place t c) where
  X := ⟨a.X.wire, u⟩
  i := { a.i with time := h }
  j := { a.j with
    time := by
      intro i; change t (a.j.slot i) = u i; rw [a.slot, ← h, Equiv.apply_symm_apply] }
  slot := a.slot
  left := a.left
  right := a.right

abbrev rescore (a : Mount A) (c) : Mount (A.rescore c) :=
  a.retime _ c _ a.i.time

abbrev leaf (X : Space s) (t c) : Mount (.leaf X t c) :=
  (self (.leaf X t)).rescore (fun _ => c)

instance (A : Bundle s) : Nonempty (Mount A) := by
  induction A using Bundle.fold with
  | one => exact ⟨self .one⟩
  | leaf => exact ⟨leaf ..⟩
  | pair _ _ a b => exact ⟨a.some.pair b.some⟩
  | iso _ _ e hb =>
    let b := hb.some
    exact ⟨{
      X := b.X
      i := b.i.trans e.symm.route
      j := e.route.trans b.j
      slot := congrArg (·.trans e.slot) b.slot
      left n x := (congrArg (e.row n).symm (b.left ..)).trans ((e.row n).symm_apply_apply x)
      right n x := (congrArg (b.j.row n) ((e.row n).apply_symm_apply _)).trans (b.right n x)
    }⟩

def any (A : Bundle s) := Classical.ofNonempty (α := Mount A)

end Mount

namespace Env

variable {F : Type} [CommRing F] {R : Ac.{0}} [Tensor R] {g : R → Prop}
variable {N L : Type} {T U : Tag N}
variable (e : Env s F N R g)
variable {X Y Z W : Slots s}

lemma send_add {f h} (hf : Allowed e.p (ofSlots X) (ofSlots Y) f)
    (hh : Allowed e.p (ofSlots X) (ofSlots Y) h) :
    e.send X Y (f + h) = e.send X Y f + e.send X Y h :=
  e.compat.incarnation.add (e.matrix hf) (e.matrix hh)


abbrev mp (a : Mount A) := e.port a.X

abbrev link (a : Mount A) (b : Mount B) (f : Block F A B) :=
  e.send a.X b.X (fun n y x => f n (b.i.row n y) (a.i.row n x))

abbrev Live (a : Mount A) (b : Mount B) (f) :=
  Directed.Runs (e.mp a) (e.mp b) (e.link a b f)

section
variable (a : Mount A) (b : Mount B)
variable {f h : Block F A B}

lemma link_add (hf : Allowed e.p A B f) (hh : Allowed e.p A B h) :
    e.link a b (f + h) = e.link a b f + e.link a b h :=
  e.send_add (hf.pull ..) (hh.pull ..)

lemma link_zero (t : A.grade = B.grade) : e.link a b 0 = 0 := by
  have h : Allowed e.p A B 0 := .zero t
  simpa using (e.link_add a b h h).symm

lemma link_congr (hf : Allowed e.p A B f)
    (w : ∀ᶠ n in s.U, ∀ y x, f n y x = h n y x) : e.link a b f = e.link a b h :=
  e.compat.incarnation.congr (e.matrix (hf.pull ..)) (w.mono fun _ hn =>
    funext (fun _ => funext fun _ => hn ..))

lemma link_tensor (c : Mount A') (d : Mount B') {h}
    (hf : Allowed e.p A B f) (hh : Allowed e.p A' B' h) :
    e.link (a.pair c) (b.pair d) (fun n y x => f n y.1 x.1 * h n y.2 x.2) =
    e.link a b f ⊗ₐ e.link c d h :=
  e.send_tensor (hf.pull ..) (hh.pull ..)


lemma link_seq (c : Mount C) {h} (hf : Allowed e.p A B f) (hh : Allowed e.p B C h) :
    e.link a c (fun n z x => ∑ᶠ y, h n z y * f n y x) =
    e.link a b f ≫ₐ e.link b c h := by
  refine Eq.trans (congrArg (e.send _ _) ?_)
    (e.send_seq (hf.pull a.i b.i) (hh.pull b.i c.i))
  funext n z x
  exact (finsum_comp_equiv (b.row n)).symm

variable (a' : Mount A') (b' : Mount B')

lemma pre (i : Route A' A) (hf : Allowed e.p A B f) :
    e.link a' b (fun n y x => f n y (i.row n x)) =
    e.send _ _ (fwd F ((a'.i.trans i).trans a.j).row) ≫ₐ e.link a b f := by
  let t := (a'.i.trans i).trans a.j
  refine Eq.trans (congrArg (e.send _ _) ?_)
    (e.send_seq (e.free_fwd t).allow (hf.pull a.i b.i))
  funext n y x
  rw [finsum_eq_single _ (t.row n x)]
  · have eq : a.i.row n (t.row n x) = i.row n (a'.i.row n x) := a.left ..
    simp only [fwd, ite_true, eq, mul_one]
  · exact fun z h => mul_eq_zero_of_right _ (ite_eq_right (Ne.symm h))


lemma post (j : Route B' B) (hf : Allowed e.p A B f) :
    e.link a b' (fun n y x => f n (j.row n y) x) =
    e.link a b f ≫ₐ e.send _ _ (bwd F ((b'.i.trans j).trans b.j).row) := by
  let t := (b'.i.trans j).trans b.j
  refine Eq.trans (congrArg (e.send _ _) ?_)
    (e.send_seq (hf.pull a.i b.i) (e.free_bwd t).allow)
  funext n y x
  rw [finsum_eq_single _ (t.row n y)]
  · have eq : b.i.row n (t.row n y) = j.row n (b'.i.row n y) := b.left ..
    rw [bwd, fwd, ite_eq_left rfl, eq, one_mul]
  · exact fun z h => mul_eq_zero_of_left (ite_eq_right (Ne.symm h)) _

lemma live_pull (i : Route A' A) (j : Route B' B) (hf : Allowed e.p A B f)
    (h : e.Live a b f) :
    e.Live a' b' (fun n y x => f n (j.row n y) (i.row n x)) := by
  have h' : Allowed e.p A B' (fun n y x => f n (j.row n y) x) := hf.pull (.refl _) j
  rw [Live, e.pre a b' a' i h', e.post a b b' j hf]
  exact (e.free_fwd _).run.seq (h.seq (e.free_bwd _).run)

end


theorem live (a : Mount A) (b : Mount B) {f}
    (h : Runs e.p A B f) : e.Live a b f := by
  induction h with
  | forward _ t =>
    exact .forward fun i j => (a.j.time i).symm.trans_le
      ((t ..).trans_eq (b.j.time j))
  | zero h =>
    change e.Live _ _ 0
    rw [Live, e.link_zero a b h]
    exact .zero ..
  | add h k ih jh =>
    convert (ih a b).add (jh a b) using 1
    exact e.link_add a b h.allowed k.allowed
  | @tensor A B C D _ _ h k ih jh =>
    let u := Mount.any A; let v := Mount.any B
    let t := Mount.any C; let w := Mount.any D
    refine e.live_pull (u.pair t) (v.pair w) a b (.refl _) (.refl _)
      (h.allowed.tensor k.allowed) ?_
    rw [Live, e.link_tensor u v t w h.allowed k.allowed]
    exact (ih u v).tensor (jh t w)
  | seq h k ih jh =>
    rw [Live, e.link_seq a (.any _) b h.allowed k.allowed]
    exact (ih ..).seq (jh ..)
  | pull h i j ih => exact e.live_pull (.any _) (.any _) a b i j h.allowed (ih ..)
  | congr h w ih =>
    rw [Live, ← e.link_congr a b h.allowed w]
    exact ih ..


abbrev token [Finite L] (a : Mount A) (b : Mount B) (T : Tag N) (f : Entries F L A B T) :=
  e.q.token (e.mp a) (e.mp b) T.fmt T.score (fun l t => e.link a b (f l t))

def bare [Finite L] (A B : Bundle s) (T : Tag N) (f : Entries F L A B T) :=
  e.token (.any _) (.any _) T f

variable (a : Mount A) (b : Mount B) {f : Entries F L A B T}

theorem legal (h : Valid e.p A B T f) :
    Legal g (e.mp a) (e.mp b) T.fmt T.score (fun l t => e.link a b (f l t)) :=
  ⟨e.good _, e.good _, T.ok, fun l t => e.live a b (h.runs l t)⟩

variable [Finite L]

theorem token_pre (a' : Mount A') (i : Route A' A) (h : Valid e.p A B T f) :
    e.token a' b T (fun l t n y x => f l t n y (i.row n x)) ≤ e.token a b T f := by
  have w := e.free_fwd ((a'.i.trans i).trans a.j)
  unfold token
  rw [funext fun l => funext fun t => e.pre a b a' i (h.runs l t).allowed]
  exact (e.q.arrow_token_seq w.runnable (e.legal a b h)).trans
    ((mul_le_mul' w.price le_rfl).trans_eq (one_mul _))


theorem token_post (b' : Mount B') (j : Route B' B) (h : Valid e.p A B T f) :
    e.token a b' T (fun l t n y x => f l t n (j.row n y) x) ≤ e.token a b T f := by
  have w := e.free_bwd ((b'.i.trans j).trans b.j)
  unfold token
  rw [funext fun l => funext fun t => e.post a b b' j (h.runs l t).allowed]
  exact (e.q.token_arrow_seq (e.legal a b h) w.runnable).trans
    ((mul_le_mul' le_rfl w.price).trans_eq (mul_one _))

theorem token_pull (a' : Mount A') (b' : Mount B') (i : Route A' A) (j : Route B' B)
    (h : Valid e.p A B T f) :
    e.token a' b' T (fun l t n y x => f l t n (j.row n y) (i.row n x)) ≤ e.token a b T f :=
  le_trans (e.token_pre a b' a' i (f := fun l t n y x => f l t n (j.row n y) x)
      ⟨h.grade.trans j.grades.symm, fun l t => (h.runs l t).pull (.refl _) j⟩)
    (e.token_post a b b' j h)

theorem mounted (h : Valid e.p A B T f) : e.bare A B T f = e.token a b T f :=
  le_antisymm (e.token_pull a b _ _ (.refl _) (.refl _) h)
    (e.token_pull _ _ a b (.refl _) (.refl _) h)

theorem route (h : Valid e.p A B T f) (i : Route A' A) (j : Route B' B) :
    e.bare A' B' T (fun l t n y x => f l t n (j.row n y) (i.row n x)) ≤ e.bare A B T f :=
  e.token_pull _ _ _ _ i j h

end Env
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct
