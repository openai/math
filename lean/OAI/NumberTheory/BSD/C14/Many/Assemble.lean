module

public import OAI.NumberTheory.BSD.C14.Many.Spec
public import OAI.NumberTheory.BSD.C13.Change.Tab
public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.C14.Compare.Spec
import OAI.NumberTheory.BSD.C14.Many.Motion
import OAI.NumberTheory.BSD.C14.Many.Service
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.C14.Register.Coherence
import OAI.NumberTheory.BSD.C14.Register.Laws
import OAI.NumberTheory.BSD.C14.Tape.Carry

/-!
# Proof of the simultaneous comparison interface

## Stringing the comparison

Any reel plays in the larger loom obtained simply by adjoining
the desktop sites with their given frame. At mass this loom slot
is integrally identified with the market, as the slot tensor
reassociation.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C14.Many
open ShaFiniteness Stage Obj HeckeWeil.AR Loom Frames

variable {A : AC} [A.Tensor] {w : Word A} {F : Frames w}
  {pr : Set Nat.Primes} {V : PlaceEnv A pr} {p q : pr} {u : Param}
  {a : Stand F.B u} {c : Counter a} {N : ℕ+} {k : Curtain V p q c N}
  {r : Round a} {o : Offer r}

namespace Reel

variable [A.Ambient] (d : Reel k o)

noncomputable def larger : Portal F d.line o.b.box where
  S := d.S ∪ r.sites
  ok := k.ok.tensor (c.tableFrame r).neutral (c.tableFrame r).pos
  frame := d.lineFrame

lemma larger_move (t) : d.larger.move t =
    (d.move t).tens (c.tableFrame r).toGeneric d.fresh := by
  unfold Portal.move
  rw [Generic.tens_pre_left]
  apply congrArg d.larger.frame.pre
  apply Iso.ext
  intro x
  exact congrArg (fun f => (f : _ ⟶ₒ _) x) (k.ok.walk_tensor (c.table r) o.b.box 0 t)

omit [A.Ambient] in
lemma assoc_send {X Y Z : A.G.Obj} {R S T : Sites A}
    (f : F.Generic X R) (g : F.Generic Y S) (i : F.Generic Z T)
    (d d' e e' x) :
    (f.tens (g.tens i d') e').send ((assoc X Y Z).hom.dcomap x) =
      ((f.tens g d).tens i e).send x := by
  rw [Generic.tens_assoc, Generic.cast_send, Generic.pre_send]

variable [SlotAPI]

lemma plays : d.Plays d.larger where
  slot h := by
    rw [← d.larger.part h, ← d.part h, part_tensor]
    exact d.frame.tens_send_left (c.tableFrame r).toGeneric d.fresh _
  vertical h := by
    obtain ⟨U, h, rfl⟩ := h
    exact ⟨_, h.tensor k.ok ⊤, d.frame.tens_send_left (c.tableFrame r).toGeneric d.fresh _⟩
  desktop {x} h := by
    let f := (c.tableFrame r).toGeneric
    exact ⟨_, (k.ok.fixed_top _).tensor k.ok (f.back x),
      (d.frame.tens_send_right f d.fresh _).trans (f.send_back h)⟩
  price := by
    refine ⟨AC.Bundle.assoc (k.loom.slot o.b.box o.b.box.m) c.H r.book, fun x => ?_⟩
    rw [larger_move, AC.Bundle.assoc_fiber]
    exact assoc_send d.massFrame c.frame.toGeneric r.bookFrame.toGeneric
      d.freshZ r.clean d.freshBook d.fresh x

lemma strung : d.Strung := ⟨d.larger.ok, d.plays.splits, d.plays.paid⟩

end Reel

theorem Curtain.responds [A.Ambient] [SlotAPI] [CompareThm]
    (k : Curtain V p q c N) (r : Round a) {purse : Purse F.B}
    (st : c.Staged (V.place p)) (paid : F.Lifted (V.place p) u.T purse)
    (small : logp p ≤ 2 * u.P) :
    Responds r purse N :=
  k.served r (fun d => d.strung) st paid small

theorem Counter.simultaneous [A.Ambient] [SlotAPI] [CompareThm]
    {purse : Purse F.B} (h : ∀ N, ∃ q, Nonempty (Curtain V p q c N))
    (st : c.Staged (V.place p)) (paid : F.Lifted (V.place p) u.T purse)
    (small : logp p ≤ 2 * u.P) :
    Signed.Simultaneous a.s a.Z purse a.blocks (scale u) :=
  Many.simultaneous fun r N =>
    let ⟨_, ⟨k⟩⟩ := h N
    k.responds r st paid small

end OAI.NumberTheory.BSD.C14.Many

/-! ## Assembling the many-word comparison -/

namespace OAI.NumberTheory.BSD.C14.Many
open ShaFiniteness HeckeWeil.AR Filter
open scoped HeckeWeil.AR.DualLen

public theorem assemble [SlotAPI] [Loom.CompareThm] [C13.TabAPI] : Theorem where
  simultaneous {X S} M C hC supply p hp := by
    filter_upwards [Param.tendsto_X.eventually (eventually_ge_atTop C),
      Param.tendsto_P.eventually (eventually_ge_atTop (logp p / 2))] with u small fee
    intro w F r Z f b purse s cheap many apart tab good spec paid
    let V := S.goodEnv X.E
    let p' : goodPrimes X.E := ⟨p, hp⟩
    have width : (0:ℚ) < u.wid := Nat.cast_pos.mpr u.wid_pos
    let a : Stand F.B u := ⟨s, Z, f.sendBlocks b, f.sendBlocks_here b, apart⟩
    let c : Counter a := {
      H := r.Z M
      frame := f
      tab := M.tab r.dir r.z r.b u.wid
      block_le := fun k => le_iInf (fun i => f.send_mono (tab k i))
      probe := cheap
      raw := literal S u
      pkt := raw S X.E u
      span := span many
      rank := M.rank_turn_raw r.dir r.z r.b width
      transfer := fun K k y v => M.stat_tab r.dir r.z r.b width y (label u) K k v
    }
    have staged : c.Staged (V.place p') := by
      have blocks k : c.block k = b.block k := f.back_send _
      refine ⟨fun k => (blocks k).symm ▸ good k, fun t ht => ?_⟩
      simp_rw [blocks, Finset.sup_univ_eq_iSup]
      exact spec t ht
    refine ⟨scale u, (scale_pos u).le, scale_le u,
      Counter.simultaneous ?_ staged paid ((div_le_iff₀' (by norm_num)).mp fee)⟩
    intro N
    obtain ⟨q, hq⟩ := V.exists_ne p'
    obtain ⟨P,hP⟩ := supply r.dir u.d r.b (N : ℕ) (tol N) u.d_pos (by positivity) (tol_pos N)
    exact ⟨q, ⟨{
      P := P
      rel := S.relabel X.E
      C := C
      small := ⟨hC.le, small⟩
      ne := hq.symm
      motion := motion S X.E u
      valid := hP.toValid
      rules := hP.rules r.z width
      cheap := hP.bargain r.z width
    }⟩⟩

end OAI.NumberTheory.BSD.C14.Many
