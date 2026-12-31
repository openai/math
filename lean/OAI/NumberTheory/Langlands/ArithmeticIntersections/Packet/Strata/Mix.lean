module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Layer
public import OAI.NumberTheory.Langlands.CutsPi
public import OAI.NumberTheory.Langlands.RawPP.Length.LengthAlg
public import OAI.NumberTheory.Langlands.PPLengthBasic
import OAI.NumberTheory.Langlands.CutsGap
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite mixtures of layered windows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Strata.Mix
open scoped Ac NNReal

variable {I : Type} [Fintype I] (r : ℝ) (S : I → RankPP Mat)

def len : (PP.pi fun i => (S i).toPP).Length :=
  r • ∑ i, (S i).len.comp (RawPP.proj (fun i => (S i).toRawPP) i)

theorem len_eq {a} (p : (PP.pi fun i => (S i).toPP).pred a) :
    len r S p = r * ∑ i, (S i).len (p i) := by
  rw [len, RawPP.Length.smul_val, RawPP.Length.sum_val]; rfl

theorem strict (hr : 0 < r) : (len r S).Strict := by
  intro a p q h
  rw [len_eq, len_eq]
  refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun i _ => (S i).mono (h.le i)) ?_) hr
  obtain ⟨i, hi⟩ : ∃ i, ¬ q i ≤ p i := not_forall.mp h.not_ge
  exact ⟨i, Finset.mem_univ i, (S i).strict (lt_of_le_not_ge (h.le i) hi)⟩

@[instance_reducible]
def dst (hr : 0 < r) : RankPP Mat where
  toPP := PP.pi fun i => (S i).toPP
  len := len r S
  strict := strict r S hr

variable (hr : 0 < r)

theorem dst_len {a} (p : (dst r S hr).pred a) :
    (dst r S hr).len p = r * ∑ i, (S i).len (p i) :=
  len_eq r S p

theorem dst_gap {a} (p q : (dst r S hr).pred a) :
    (dst r S hr).len.gap p q = r * ∑ i, (S i).len.gap (p i) (q i) := by
  unfold RawPP.Length.gap
  rw [dst_len, dst_len, Finset.sum_sub_distrib, mul_sub]; rfl

variable {V : RankPP Mat}

@[instance_reducible]
def window (hr : 0 < r) (W : I → V.Window) : V.Window where
  dst := dst r (fun i => (W i).dst) hr
  sp p i := (W i).sp p
  sp_bot := funext fun i => (W i).sp_bot
  sp_top := funext fun i => (W i).sp_top
  inc := by intro _ _ f p q h i; exact (W i).inc f h
  scale := r * (∑ i, (W i).scale)
  nonneg := mul_nonneg hr.le (Finset.sum_nonneg fun i _ => (W i).nonneg)
  len p := by rw [dst_len]; simp [Obs.len, mul_assoc, Finset.sum_mul]

theorem window_gap (W : I → V.Window) {a} (p q : (window r hr W).dst.pred a) :
    (window r hr W).dst.len.gap p q =
      r * ∑ i, (W i).dst.len.gap (p i) (q i) :=
  dst_gap r (fun i => (W i).dst) hr p q

theorem bonus (W : I → V.Window) {a} (p q : V.pred a) :
    (window r hr W).bonus p q = r * ∑ i, (W i).bonus p q := by
  unfold RankPP.Window.bonus
  rw [window, dst_len, dst_len, Finset.sum_sub_distrib, mul_sub]; rfl

/-- Finite product of layers with weight r on each factor. -/
@[instance_reducible]
def layer (hr : 0 < r) (L : I → Layer V) : Layer V where
  atDepth d := window r hr (fun i => L i d)
  lift t h _ p i := (L i).lift t h (p i)
  lift_gap t h _ p q := by rw [window_gap, window_gap]; simp only [Layer.lift_gap]
  lift_mid t h _ p := by
    choose q hq using fun i => (L i).lift_mid t h (p i)
    exact ⟨q, funext hq⟩
  lift_sp t h _ p := funext fun i => (L i).lift_sp t h p
  lift_map t h _ _ f p := funext fun i => (L i).lift_map t h f (p i)
  lift_id h _ p := funext fun i => (L i).lift_id h (p i)
  lift_seq s t h k l _ p := funext fun i => (L i).lift_seq s t h k l (p i)
  lift_ends h k a := by
    have e := fun i => (L i).lift_ends h k a
    exact ⟨funext fun i => (e i).1, funext fun i => (e i).2.1, funext fun i => (e i).2.2⟩

end Strata.Mix
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
