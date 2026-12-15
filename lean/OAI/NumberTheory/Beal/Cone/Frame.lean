module
public import OAI.NumberTheory.Beal.Cone.Ordinary
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X : Type} {b c : Body L X}
variable {t u : Fam L.K X}

/-- Feed through a tensor `A`: if a family available from body `c` gets converted
to body `b` upon contraction with `A`, the price of using `b` instead of `c` is
at most the price of `A`. -/
theorem frame_contract [Fintype u.idx]
    (ht : b.Gen t) (hu : c.out.Sim L.int u) (A : u.idx × t.idx → L.K)
    (e : ∀ x j, t.coeff x j = ∑ i, u.coeff x i * A (i,j))
    {d : ℝ} (hd : L.price.val (u.lay.prod t.lay) A ≤ ↑d) :
    b.FrameLE c d := by
  intro Y _ _ f s hs
  rw [← WithBot.coe_le_coe, WithBot.coe_add,
    ← val_ord (s.out_gen.add (ht.comap f)) (hs.add_right _),
    ← val_ord (s.out_gen.add (c.out_gen.comap f)) (hs.add_right _)]
  refine le_trans ?_ (add_le_add (val_le_of_sim ((Fam.sim_refl s.out).tmul (hu.comap f))) hd)
  rw [← L.price.val_tmul]
  refine L.price.val_le_of_pull_contract u.lay
    (fun p => ((p.1.1,p.2),(p.2,p.1.2))) (fun _ => 1) ?_ (Layout.pure_const ..)
    (fun _ => (map_one _).le) ?_
  · exact fun _ _ _ h => ⟨⟨h.1.1,h.2⟩,h.2,h.1.2⟩
  · intro p
    let := Fintype.ofFinite Y
    simp only [mul_one,tmul_apply,Fam.total_apply, Fam.tmul,Fam.comap, e,
      Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]

/-- A separating body is powerful enough to produce anything for finite cost. -/
theorem exists_frame [Finite X] (hc : c.Sep) (b : Body L X) :
    ∃ d, b.FrameLE c d := by
  obtain ⟨V,hV,hs⟩ := sep_sim_view c.out_gen hc
  let := Fintype.ofFinite V.Space
  refine ⟨_,frame_contract b.out_gen hs ((Fam.view L.K V).tmul b.out).total ?_
    (L.price.val_le_real ..)⟩
  intro x j
  rw [← Fam.total_view_tmul_encode b.out hV x j]
  simp [Fam.view,Fam.basis]

theorem frame_shift {d : ℝ} (h : b.FrameLE c d) (a : Plane) :
    (b.shift a).FrameLE (c.shift a) d := by
  intro Y _ _ f s hs
  have k := h f _ (hs.shift (-a))
  rw [← ord_shift (_ + b.comap f) a, ← ord_shift (_ + c.comap f) a] at k
  simpa using k

theorem frame_sum {I : Type*} (s : Finset I) {b c : I → Body L X} {d : I → ℝ}
    (h : ∀ i ∈ s, (b i).FrameLE (c i) (d i)) :
    (∑ i ∈ s, b i).FrameLE (∑ i ∈ s, c i) (∑ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty => simp [FrameLE]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

end OAI.NumberTheory.Beal.Cone.Proof
