module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Pass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.WinMove
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mat.MatCoord
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Win
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimTilt

/-!
# Proof of the arithmetic loom construction
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
open Arith Filter
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {π : Passage U R S}
  {P : ∀ i, PrimePlaces (R i)} {Q : PrimePlaces S}

variable {g : Gates π P Q}
open Packet

private theorem arrays_induction (P : Mat → Prop) (empty : P .o) (one : P .u)
    (add : ∀ a b, P a → P b → P (.s a b))
    (iso : ∀ a b, P a → IsoA a b → P b)
    (k : Mat) : P k := by
  have step (n : ℕ) : ∃ a : Mat, P a ∧ Fintype.card (Idx a) = n := by
    induction n with
    | zero => exact ⟨.o, empty, Fintype.card_empty⟩
    | succ n ih =>
      obtain ⟨a,ha,e⟩ := ih
      refine ⟨.s a .u, add a .u ha one, ?_⟩
      change Fintype.card (Idx a ⊕ Unit) = n+1
      simp [e]
  obtain ⟨a,ha,e⟩ := step (Fintype.card (Idx k))
  exact iso a k ha (Mat.iso (Fintype.equivOfCardEq e))

private theorem vary (q : Pass g) : q.loom.Vary := by
  intro _ _ x _ e
  change Bridge π _ _ at x
  refine ⟨x.via e, ?_⟩
  change x.mor (x.via e) (fun _ => aid _) = _
  simpa [Bridge.mor_aid] using Bridge.via_mor x x (.refl _) e (fun _ => aid _)

private theorem good (q : Pass g) (he : q.warp.Exact) (hs : q.warp.Slide) :
    q.warp.Good where
  toExact := he
  toSlide := hs
  congr := Bridge.Cut.congr
  tight {_ _} x {r} hr := Bridge.exists_Cut_of_tight x (by
    intro ε hε
    obtain ⟨c,h⟩ := hr (ε/2) (half_pos hε)
    refine ⟨c, Eventually.mono h ?_⟩
    rintro i ⟨y,h₁,h₂⟩
    exact ⟨y,h₂,lt_of_eq_of_lt (rdist_eq (r i) y).symm (h₁.trans_lt (half_lt_self hε))⟩)
  cut_le {A A' x r r' f d} h ht he := by
    change Tendsto f U.f (𝓝 (d * 1)) at ht
    rw [mul_one] at ht
    by_contra! hl
    obtain ⟨b,h₁,h₂⟩ := EReal.exists_between_coe_real hl
    have he' : ∀ᶠ i in U.f, b ≤ (A i).d (r i) :=
      (he.and (ht.eventually (lt_mem_nhds (EReal.coe_lt_coe_iff.mp h₂)))).mono
        fun _ ⟨u,v⟩ => (EReal.coe_lt_coe v).le.trans u

    exact h₁.not_ge (Bridge.Cut.le_d h he')
  sp {A A' x} p {_ _} _ {_ _} h := g.sp p x h ..

private theorem sound (q : Pass g) (he : q.warp.Exact) (hs : q.warp.Slide)
    (hc : ∀ {A : Bundles R}, UI U A → ∀ k, UI U (columns A k)) :
    q.Sound where
  good := good q he hs
  spins := ⟨he.toRules, vary _, by simp_rw [q.can]; exact hc⟩
  short := Bridge.mor_short
  ui_neutral := UI.of_neutral
  tilt x _ := Bridge.tendsto_tiltSup_nil x tendsto_const_nhds

variable [GoodModelAPI]

private def pass (g : Gates π P Q) : Pass g where
  loc p _ _ x y := (g.br p).mor x y

private theorem warp_exact (g : Gates π P Q) : (pass g).warp.Exact where
  add := Bridge.mor_add
  deg {A A'} x := by
    change Tendsto _ U.f (𝓝 (A'.deg * 1))
    rw [mul_one]; exact Bridge.tendsto_deg x
  neutral x h := Bridge.neutral x (Eventually.of_forall h)
  aid := Bridge.mor_aid
  seq x y z f h := (Bridge.mor_seq x y z f h).symm
  reduce p _ _ x y f _ := ((g.br p).mor_reduce x y f).symm
  zero p _ _ x y _ := (g.br p).mor_zero x y
  loc_seq p _ _ x y z f h _ := ((g.br p).mor_seq x y z f h).symm
  bot x := Bridge.Cut_bot x
  top x := Bridge.Cut_top x
  sup := Bridge.Cut.sup
  inf := Bridge.Cut.inf
  push {_ _ _ _ x} y f := (Bridge.GenMor_mor x y f).push
  pull {_ _ _ _} x {y} f := (Bridge.GenMor_mor x y f).pull
  rank := Bridge.Cut.tendsto_rk
  win_bot p _ _ _ x := (g.br p).win_bot x
  win_top p _ _ _ x := (g.br p).win_top x
  win_sup p _ _ _ x := (g.br p).win_sup x
  win_inf p _ _ _ x := (g.br p).win_inf x
  win_push p _ _ _ x y := (g.br p).win_push x y
  win_pull p _ _ _ x y := (g.br p).win_pull x y
  win_deg p _ _ _ x r := by
    change Tendsto _ U.f (𝓝 (S.deg _ * 1))
    rw [mul_one]
    exact (g.br p).tendsto_deg_win x r

private theorem build (g : Gates π P Q) (hs : (pass g).warp.Slide) :
    ∃ q : Pass g, q.Sound := by
  refine ⟨_, sound _ (warp_exact g) hs ?_⟩
  intro A h
  have := π.coherent_src
  refine arrays_induction _ ?_ h ?_ ?_
  · exact π.closed.zero.of_iso (Eventually.of_forall fun i =>
      ⟨(A i).objArrays.zeroIso.symm⟩)
  · intro a b ha hb
    exact (π.closed.bip ha hb).of_iso (Eventually.of_forall fun i =>
      ⟨((A i).objArrays.bipIso a b).symm⟩)
  · intro a b ha e
    exact UI.of_iso ha (Eventually.of_forall fun i => ⟨(A i).objArrays.iso e⟩)

private theorem slide (g : Gates π P Q) : (pass g).warp.Slide where
  win_pre p _ _ _ x r _ _ := (g.br p).win_pull_slide x _ _ _ _ r
  win_suf p _ _ _ x r _ _ := (g.br p).win_push_slide x _ _ _ _ r

public theorem PassAPI.proved : PassAPI where
  build g := Blend.build g (slide g)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
