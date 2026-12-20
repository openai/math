module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Rounds
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-!
# Subruns

Moments and price need only the short batches: one or two trials.
An arbitrary finite run reduces to these by tensor compatibility.

-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet MeasureTheory

variable {T : Tower} {W : Coh} [W.Here] {P : GoodSet} [W.RRegular P]

variable {D S : Finset Draw} {t : Draw}

theorem Compatible.insert_disj (h : Compatible (Insert.insert t D)) (ht : t ∉ D) :
    ∀ u ∈ D, Disjoint t.supp u.supp :=
  fun _ hu => h (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hu)
    (ne_of_mem_of_not_mem hu ht).symm

namespace Engine

variable {o : Engine T W P} {L : Arena T W P} {ready : VMark T .E W P → Prop}

theorem Extern.union (x : o.Extern) (h : Compatible (S ∪ D)) (hs : Disjoint S D) :
    o.ext (S ∪ D) = o.ext S * o.ext D := by
  induction S using Finset.induction with
  | empty => rw [Finset.empty_union, x.empty, one_mul]
  | @insert t S ht ih =>
    rw [Finset.insert_union] at h ⊢
    obtain ⟨htd,hs⟩ := Finset.disjoint_insert_left.mp hs
    have h' := h.subset (Finset.subset_insert ..)
    have dis := h.insert_disj (by simp [ht,htd])
    rw [x.insert h' dis, ih h' hs,
      x.insert (h'.subset Finset.subset_union_left)
        (fun u hu => dis _ (Finset.mem_union_left D hu)), mul_assoc]

namespace Extern

variable (x : o.Extern) (h : Compatible D) (hs : S ⊆ D)
include x h hs

theorem sub_ext : o.ext D = o.ext S * o.ext (D \ S) :=
  (congrArg o.ext (Finset.union_sdiff_of_subset hs).symm).trans
    (x.union (by rwa [Finset.union_sdiff_of_subset hs]) Finset.disjoint_sdiff)

theorem sub_host (L) : o.host L D = o.host L S * o.ext (D \ S) := by
  rw [host, x.sub_ext h hs, ← mul_assoc, host]

theorem sub_mult (L) : o.mult L D = o.mult L S * W.r (o.ext (D \ S)) := by
  rw [mult, x.sub_ext h hs, W.r_mul, ← mul_assoc, mult]

theorem sub_clock (L b) : o.clock L D b = o.clock L S b * (o.gext (D \ S)).full := by
  rwₒ [clock, gext, x.sub_ext h hs, W.η.ob_mul, Ob.full_mul, ← mul_assoc]
  rfl

theorem sub_wins (L) (ht : t ∈ S) (e l i s) :
    o.wins L D t e l i s = o.wins L S t e l i s * (o.gext (D \ S)).full := by
  have eq : D.erase t \ S.erase t = D \ S := by
    ext u
    by_cases hu : u = t <;> simp [hu, ht]
  rwₒ [wins, gext, x.sub_ext (h.subset (Finset.erase_subset ..)) (Finset.erase_subset_erase _ hs),
    eq, W.η.ob_mul, Ob.full_mul, ← mul_assoc]
  rfl

theorem sub_mass {X} (hx : X ≤ (o.ghost L S).full) :
    o.mass L D (X * (o.gext (D \ S)).full) = o.mass L S X := by
  rwₒ [mass, ghost, x.sub_host h hs, W.η.ob_mul, Ob.rk_mul, x.sub_mult h hs,
    Cut.len_mul hx le_rfl, Ob.len_full]
  unfold gext
  rw [← sub_mul, W.rk_eta (o.ext (D \ S)),
    mul_div_mul_right _ _ (x.pos (h.subset Finset.sdiff_subset)).ne']
  rfl

theorem sub_price {M K} (ht : t ∈ S) (k : o.Price L S M K t) :
    o.Price L D M K t := by
  intro sized
  obtain ⟨e,he,cheap⟩ := k sized
  refine ⟨e,he,fun i s => ?_⟩
  obtain ⟨hr,hle⟩ := cheap i s
  have nc := h.subset (Finset.sdiff_subset (t := S))
  have nn := x.neutral nc
  dsimp only
  rw [x.sub_wins h hs L ht, x.sub_host h hs, gext, x.sub_mult h hs,
    W.d_mul hr.bundle, hr.deg_mul_full nn.bundle,
    nn.eq, mul_zero, mul_zero, zero_add, zero_add,
    ← sub_mul, mul_right_comm (o.mult _ _)]
  exact ⟨hr.mul nn.bundle.reg_full, mul_le_mul_of_nonneg_right hle (x.pos nc).le⟩

theorem sub_rate (q : o.Panel L S) {a : Ask} (ha : a.t ∈ S) (A) :
    o.rate L D A a = o.rate L S A a := by
  funext i s
  rw [rate, hit, x.sub_clock h hs, x.sub_wins h hs L ha, ← Cut.sup_mul_cut]
  exact x.sub_mass h hs (sup_le (q.clock_bound _) (q.wins_le ha ..))

theorem sub_rate2 (q : o.Panel L S) {a b : Ask} (ha : a.t ∈ S) (hb : b.t ∈ S) (A) :
    o.rate2 L D A a b = o.rate2 L S A a b := by
  funext i s r
  rw [rate2, hit, hit, x.sub_clock h hs, x.sub_wins h hs L ha,
    x.sub_wins h hs L hb, ← Cut.sup_mul_cut, ← Cut.sup_mul_cut]
  exact x.sub_mass h hs (sup_le (sup_le (q.clock_bound _) (q.wins_le ha ..)) (q.wins_le hb ..))

end Extern

/-- Short moment and price verification suffice at all lengths. -/
theorem Short.rounds (h : o.Short ready) (x : o.Extern)
    (time : ∀ ⦃L D⦄, Active L D ready → o.Timed L D)
    (panel : ∀ ⦃L D⦄, Active L D ready → o.Panel L D) :
    o.Rounds ready where
  timed := @time
  panel := @panel
  price M hm ℓ hp hu := by
    obtain ⟨K,hk⟩ := h.price M hm ℓ hp hu
    exact ⟨K, fun _ _ a he hb hw t ht =>
      x.sub_price a.plays.compatible (Finset.singleton_subset_iff.mpr ht)
        (Finset.mem_singleton_self _) (hk t (a.one ht) he hb hw)⟩
  moments {L D} a := by
    constructor
    · intro b hb A hA i
      rw [x.sub_rate a.plays.compatible (Finset.singleton_subset_iff.mpr hb.mem)
        (panel (a.one hb.mem)) (Finset.mem_singleton_self _)]
      exact h.one (a.one hb.mem) hb.legal hA i
    · intro b c hb hc ne A hA
      have hs : {b.t,c.t} ⊆ D := by simp [Finset.insert_subset_iff, hb.mem,hc.mem]
      have sub := a.subset hs (Finset.insert_nonempty ..)
      rw [x.sub_rate2 a.plays.compatible hs (panel sub) (a := b) (b := c) (by simp) (by simp)]
      exact h.two sub ne hb.legal hc.legal hA

end Engine
end OAI.NumberTheory.BSD.RADCOM.Trials
