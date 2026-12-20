module

public import OAI.NumberTheory.EllipticRank.IPC.Flash

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

lemma Cut.Feasible.pass {T : D.Stage} {C : D.Cut} (h : C.Feasible T) (g : T.Safe)
    {F : Type} {x : E.Ω → F} (l : T.τ.Live T.foot x)
    (r : (C.post T).τ.Live (C.post T).foot x) :
    (C.post T).τ.H (C.post T).foot x ≤ T.τ.H T.foot x := by
  rw [H,H,Stage.foot_stamp,Stage.foot_stamp]
  refine h.through g (g.good.tap l 1) ((h.safe g).good.tap r 1)
    (((tray_mono h.take _).trans Test.snd_le).trans Test.fst_le) ?_
  rw [h.foot,add_right_comm T.foot]
  exact add_le_add (add_le_add (T.base_le _) le_rfl) le_rfl

namespace Press
variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)} {img : Bool} {n : ℕ}

lemma Fit.pub {A : D.Press a false n} {T : D.Stage} (h : A.Fit T) (i) :
    (A.post T).τ.Live 0 (right (A.src i)) := by
  rw [A.step]
  have k : A.freeze i ≤ A.cut.freeze := by
    change _ ≤ ∑ i, A.freeze i
    apply Test.le_sum (Finset.mem_univ i)
  exact h.ready.publish k zero_lt_one

lemma public_add {F : Type} [AddCommGroup F] {x y : E.Ω → F}
    {τ : E.Trace} {G : Exact E.Ω}
    (g : τ.Good G) (l : τ.Live G x) (p : τ.Live 0 y) :
    τ.H G (x+y) ≤ τ.H G x := by
  have b := (g.H_bid l).free (Live.at_depth p 1) (by simp)
  refine (b.down ?_).boundH g (Live.map₂ l (p.up Test.nonneg) (· + ·))
  exact Test.both (by skim) (Test.tap_add (by skim) (by skim))

open Stage

structure Together (A : D.Press a img n) (V T : D.Stage) (y : D.Draw a.slots) : Prop where
  fit : A.Fit T
  post : V.Model (A.post T)
  rem : y.box ⊆ A.cut.keep T

namespace Together

variable {V T : D.Stage} {y : D.Draw a.slots}
section
variable {A : D.Press a img n} (h : A.Together V T y)
include h

lemma pre : y.box ⊆ T.box := h.rem.trans (A.cut.sub T)
lemma sub : y.box ⊆ (A.post T).box := h.rem.trans (A.cut.save T)
lemma dis (i) : Disjoint (A.x.nth i).box y.box :=
  (A.cut.take_dis T).symm.mono (A.x.nth_sub _) h.rem
lemma apart (i) : Disjoint (A.solo i).box y.box :=
  h.fit.feasible.give_dis.symm.mono (A.solo_sub _) h.rem

lemma two : ∃ i j : Fin n, i ≠ j := by
  have := h.fit.hn
  exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩

end

lemma kernel {A : D.Press a false n} (h : A.Together V T y) :
    V.wallet.q.minusK a A.one ≤ wr a + A.stamp.err + P.s.G * P.s.fee (K.prod I).vol := by
  obtain ⟨i,j,n⟩ := h.two
  rw [h.post.minusK a A.one y (A.solo i) h.sub
    ((A.solo_sub i).trans (A.cut.mint T)) (h.apart i).symm]
  erw [A.solo_beam i]
  have e (x : E.Ω → (K.prod I).Label) : x - zip (α := K) (A.out i) (0 : E.Ω → I.Label) =
      (x - A.src i) + zip (0 : E.Ω → K.Label) (right (A.src i)) := by
    ext <;> simp [out,part,zip,left,right]
  rw [e]
  have s := h.fit.pub i
  have l : (A.post T).τ.Live (A.post T).foot (y.beam a - A.src i) :=
    Live.map₂ (y.live_beam a h.sub) (live_zip (α := K) (A.live_out T i) (s.up Test.nonneg)) (· - ·)
  refine (public_add (y := zip (0 : E.Ω → K.Label) (right (A.src i))) h.fit.safe.good l
    (live_zip (.le tap_zero) s)).trans
    ((h.fit.feasible.pass (x := y.beam a - A.src i) h.fit.g.toSafe
      (Live.map₂ (y.live_beam a h.pre) (live_src h.fit i) (· - ·)) l).trans ?_)
  refine (h.fit.g.bundle_diag a h.fit.nh h.fit.R h.fit.size y (A.x.nth i) (A.x.nth j) h.pre (h.fit.ith i)
    (h.fit.ith j) (h.dis j).symm (A.x.nth_dis n)).trans ?_
  pay [A.fines,A.loss_nn,we_nn a,(K.prod I).vol_nonneg]

variable {A : D.Press a true n}

lemma image (h : A.Together V T y) :
    V.wallet.q.minusI A.one a ≤ A.stamp.rate + A.stamp.err + P.s.G * P.s.fee (K.prod I).vol := by
  obtain ⟨i,j,n⟩ := h.two
  rw [h.post.minusI A.one a (A.solo i) y
    ((A.solo_sub i).trans (A.cut.mint T)) h.sub (h.apart i)]
  erw [A.solo_beam i]
  refine (h.fit.feasible.pass h.fit.g.toSafe
    (Live.map₂ (live_right (live_src h.fit i)) (live_right (y.live_beam a h.pre)) (· - ·))
    (Live.map₂ (g := right (y.beam a)) (f := right (A.src i)) (A.live_out T i)
      (live_right (y.live_beam a h.sub)) (· - ·))).trans ?_
  refine (h.fit.g.shadow a h.fit.nh h.fit.R h.fit.size _ y _
    (h.fit.ith i) h.pre (h.fit.ith j) (A.x.nth_dis n) (h.dis j).symm (h.dis i)).trans ?_
  erw [h.fit.proj i]
  rw [show A.stamp.rate = A.b from rfl]
  pay [A.fines,A.loss_nn,we_nn a,(K.prod I).vol_nonneg]

lemma wire (h : A.Together V T y) :
    V.wallet.wire a A.one ≤ A.stamp.rate + A.stamp.err + P.s.G * P.s.fee (K.prod I).vol := by
  obtain ⟨i,_⟩ := h.two
  rw [h.post.wire_two a A.one y (A.solo i) h.sub
    ((A.solo_sub i).trans (A.cut.mint T)) (h.apart i).symm (A.post T).fuel_fresh]
  erw [A.solo_beam i]
  exact (h.fit.cable i y h.pre (h.dis i) (live_right (y.live_beam a h.sub))
    (A.post T).fuel_fresh).trans
    (le_add_of_nonneg_right (by pay [(K.prod I).vol_nonneg]))

end Together
end Press
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
