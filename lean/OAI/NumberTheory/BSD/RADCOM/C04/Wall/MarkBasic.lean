module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic

/-!
# Marker basics
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Sheet.Arr Sheet.Ob

variable {J : Type} {C : Sheet}
  {W W' W'' : WallRep C J} {D D' : WallDom}
  {A B : HMat ℕ} {p q : Wall J} {f g : HMat ℕ → C.Arr}
  {T : Tower} {P P' : HMat ℕ → Prop} {m m' m'' : MarkMap T C}

  {H K : HMat ℕ} {s t : T.A}

namespace WallDom

theorem MarkClosed.nsmul (h : D.MarkClosed P) (hH : P H) (n : ℕ) : P (n • H) := by
  induction n with
  | zero => simpa using h.zero
  | succ n ih => rw [succ_nsmul]; exact h.add ih hH

theorem axes_markClosed {s t : Finset ℕ} {rw rw' : Bool}
    (h : (axes t rw').Subdom (axes s rw)) :
    (axes s rw).MarkClosed (axes t rw').Valid :=
  ⟨valid_zero .., fun a => a.add, fun a b => a.add (h.valid b)⟩

theorem markClosed_rat {s t : Finset ℕ} (rw : Bool) (h : t ⊆ s) :
    (axes s rw).MarkClosed (rat t).Valid :=
  axes_markClosed ((rat_sub ..).trans (axes_mono _ h))

end WallDom
namespace WallRep.MarkLaws

variable (h : W.MarkLaws D P m)
include h

theorem zero (hA : D.Valid A) (hH : P H) :
    m H A 0 = (W.X A).zero (W.X (A + H)) := by
  have hz := (T.H H).zero_mem
  have := h.on hA hH hz
  refine Arr.ext (by wt) (by wt) fun x => ?_
  have := Arr.congr_apply (h.add hA hH hz hz) x
  rwₒ [add_zero, add_apply] at this
  rw [zero_apply]
  exact (add_eq_left.mp this.symm)

theorem neg (hA : D.Valid A) (hH : P H) (hs : s ∈ T.H H) :
    m H A (-s) = -m H A s := by
  have hn := (T.H H).neg_mem hs
  have a := h.on hA hH hs
  have b := h.on hA hH hn
  refine Arr.ext (by wt) (by wt) fun x => ?_
  have := Arr.congr_apply (h.add hA hH hn hs) x
  rwₒ [add_apply, neg_add_cancel, h.zero hA hH, zero_apply] at this
  rw [neg_apply]
  exact eq_neg_of_add_eq_zero_left this.symm

theorem sub (hA : D.Valid A) (hH : P H) (hs : s ∈ T.H H) (ht : t ∈ T.H H) :
    m H A (s - t) = m H A s - m H A t := by
  rw [sub_eq_add_neg, h.add hA hH hs ((T.H H).neg_mem ht), h.neg hA hH ht]; rfl

theorem swap (hA : D.Valid A) (hH : P H) (hK : P K)
    (hs : s ∈ T.H H) (ht : t ∈ T.H K) :
    m K (A + H) t ⊚ m H A s = m H (A + K) s ⊚ m K A t := by
  rw [← h.mul hA hH hK hs ht, ← h.mul hA hK hH ht hs, add_comm H, mul_comm t]

variable [T.BasicLaws] [C.Linear KB]

theorem smul (hl : W.MarkLinear D m) (h0 : P 0)
    (hA : D.Valid A) (hH : P H) (hs : s ∈ T.H H) (a : KB) :
    m H A (a • s) = a • m H A s := by
  have := h.mul hA h0 hH (T.scalar_mem a) hs
  rw [hl hA, add_zero, zero_add, Arr.comp_sca a (h.on hA hH hs).src] at this
  rw [Algebra.smul_def, mul_comm _ s, this]

end WallRep.MarkLaws
namespace MarkMap

theorem Intertwine.id (t : W.MarkTyped D P m) :
    m.Intertwine D P m (fun A => (W.X A).id) := by
  intro A H s hA hH hs
  have := t.on hA hH hs
  rwₒ [id_comp, comp_id]

theorem Intertwine.trans (h : m.Intertwine D P m' f) (k : m'.Intertwine D P m'' g) :
    m.Intertwine D P m'' (fun A => g A ⊚ f A) := by
  intro A H s hA hH hs
  rw [comp_assoc, h hA hH hs, ← comp_assoc, k hA hH hs, comp_assoc]

theorem Intertwine.symm (h : m.Intertwine D P m' f) (pc : D.MarkClosed P)
    (iso : W.Iso D W' f) (t : W.MarkTyped D P m) (t' : W'.MarkTyped D P m') :
    m'.Intertwine D P m (fun A => (f A).inv) := by
  intro A H s hA hH hs
  have d := t.on hA hH hs
  have d' := t'.on hA hH hs
  have a := iso.on hA
  have b := iso.on (pc.valid hA hH)
  exact WallRep.inv_square (iso.iso hA) (iso.iso (pc.valid hA hH)) (h hA hH hs) (by wt) (by wt)

theorem Intertwine.congr (h : m.Intertwine D P m' f) (pc : D.MarkClosed P)
    (e : ∀ ⦃A⦄, D.Valid A → f A = g A) :
    m.Intertwine D P m' g := by
  intro A H s hA hH hs
  rw [← e (pc.valid hA hH), h hA hH hs, e hA]

theorem Agree.refl (m : MarkMap T C) (D : WallDom) (P : HMat ℕ → Prop) :
    m.Agree D P m :=
  fun _ _ _ _ _ _ => rfl

theorem Agree.symm (h : m.Agree D P m') : m'.Agree D P m :=
  fun _ _ _ a b c => (h a b c).symm

theorem Agree.trans (h : m.Agree D P m') (g : m'.Agree D P m'') : m.Agree D P m'' :=
  fun _ _ _ a b c => (h a b c).trans (g a b c)

theorem Agree.intertwine (h : m.Agree D P m') (t : W.MarkTyped D P m) :
    m.Intertwine D P m' (fun A => (W.X A).id) := by
  intro A H s hA hH hs
  rw [← h hA hH hs]
  exact Intertwine.id t hA hH hs

theorem Agree.typed (h : m.Agree D P m') (pc : D.MarkClosed P)
    (a : W.Agree D W') (t : W.MarkTyped D P m) :
    W'.MarkTyped D P m' where
  on hA hH hs := by
    rw [← h hA hH hs, ← a.X hA, ← a.X (pc.valid hA hH)]
    exact t.on hA hH hs

end MarkMap
end OAI.NumberTheory.BSD.RADCOM
