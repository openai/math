module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params.Setup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Covers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Signed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cir.Size
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth.Grow

/-! The side program as a programmable controller (score). -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params

open scoped Classical
open Fintype (card)
open Filter

variable {p : Params}

theorem eventually_headroom : EventuallySized Headroom := by
  intro k a s c hk ha ha' hc
  abegin n =>
    intro p hs
    have out : Box (1024 * (2 * p.h + 1)) p.OutExp := Box.intIcc (by grow)
    have raw : Box (card p.AssignBit) p.Assign := by
      simpa using Box.bool.fun_type p.AssignBit
    have header : Box p.pubSize p.Header := (raw.prod out).mono (by
      apply Nat.le_of_mul_le_mul_right (c := p.Q) _ (by grow)
      rw [add_mul, hs.assign]
      grow [pubSize, pubRows])
    have small : p.pubSize ≤ p.B := by grow [pubSize, pubRows]
    have hinstr : Thin p.B p.Instr := by
      have := ((Box.bool.fun_type p.InstrRows).fun_type p.Lanes).thin
      rw [card_lanes,mul_one,mul_comm, hs.instr] at this
      exact this
    exact ⟨header, small, (header.thin.prod hinstr).mono (by omega)⟩

theorem Front.intVal (f : p.Front) (t : p.Tape) (q : p.Call) : IntVal (f.score t q) := by
  obtain ⟨z,h⟩ := Cir.integral f.sim (fun l ↦ (t l,f.pack q.1 l,q.2 l))
  exact ⟨z,h.symm⟩

theorem Front.bound (f : p.Front) (t : p.Tape) (q : p.Call) :
    PowBd ((p.D*p.h : ℕ) : ℤ) (f.score t q) := by
  have h := f.sim.abs_le (fun l ↦ (t l,f.pack q.1 l,q.2 l))
  rw [card_lanes] at h
  rw [PowBd,zpow_natCast]
  exact h.trans (pow_le_pow_right₀ (by decide) f.size)

private theorem pack_header (r : p.Headroom) :
    ∃ u : p.Header → p.Public, Wired u ∧ Function.Injective u := by
  obtain ⟨v,w,j⟩ := r.header.thin.encode_inj
  let e : p.Lanes × Fin p.pubRows ≃ Fin p.pubSize :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod,p.card_lanes,Fintype.card_fin,
      pubSize,mul_comm])
  refine ⟨fun h l i ↦ v h (e (l,i)), Wired.pi (fun _ ↦ Wired.pi (fun _ ↦ w.app _)),
    fun _ _ he ↦ j ?_⟩
  funext k
  obtain ⟨⟨l,i⟩,rfl⟩ := e.surjective k
  exact congrFun (congrFun he l) i

theorem getFront (hs : p.SocketSizes) (r : p.Headroom) (h : p.HasSide) :
    Nonempty p.Front := by
  let Pins := Fin p.pubRows ⊕ p.InstrRows
  have size : card Pins * p.H ≤ 4*p.B := by
    rw [Fintype.card_sum,Fintype.card_fin,add_mul,hs.instr]
    have k : p.pubRows * p.H ≤ p.B := r.public_le
    omega
  obtain ⟨f,c,hc,hf,univ⟩ := h Pins size
  obtain ⟨u,w,j⟩ := pack_header r
  refine ⟨u,w,c,(fun t y i ↦ f t (fun l ↦ Sum.elim (y l) (i l))),hc,?_,?_⟩
  · refine hf.pull (u := fun a ↦ (a.1,Sum.elim a.2.1 a.2.2))
      (v := fun a ↦ (a.1,(fun i ↦ a.2 (.inl i)),fun i ↦ a.2 (.inr i))) ?_ ?_ (fun _ ↦ rfl)
    · refine Wired.id.fst.pair (Wired.pi ?_)
      rintro (i|i)
      · exact Wired.id.snd.fst.app i
      · exact Wired.id.snd.snd.app i
    · exact Wired.id.fst.pair ((Wired.pi fun _ ↦ Wired.id.snd.app _).pair
        (Wired.pi fun _ ↦ Wired.id.snd.app _))
  · intro g hg
    let z (q : p.Call) (l : p.Lanes) := Sum.elim (u q.1 l) (q.2 l)
    have wz : Wired z := by
      refine Wired.pi fun l ↦ Wired.pi ?_
      rintro (i|i)
      · exact ((w.comp Wired.id.fst).app l).app i
      · exact (Wired.id.snd.app l).app i
    have jz : Function.Injective z := by
      intro a b he
      refine Prod.ext (j ?_) ?_
      · funext l i; exact congrFun (congrFun he l) (.inl i)
      · funext l i; exact congrFun (congrFun he l) (.inr i)
    obtain ⟨t,ht⟩ := univ _ (hg.map wz)
    refine ⟨t, fun q ↦ ?_⟩
    change f t (z q) = _
    simp [ht,jz.eq_iff]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params
