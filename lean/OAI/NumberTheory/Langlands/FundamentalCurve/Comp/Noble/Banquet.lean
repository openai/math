module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Noble
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
import OAI.MeasureTheory.Langlands.FiniteHaarProbability

/-! Clearance on the emitter side. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Noble

open MeasureTheory.Langlands
open ArithmeticIntersections Arith Reversal
open scoped Ac

variable {E B : Base} {L : ℝ}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G] [Fintype G]
variable {y : Duo E B L} [Full E.R] [Full B.R] (n : Noble y G)

theorem mass_sup {ι : Type} (f : ι → Profile G) (s : Finset ι)
    (h : (s : Set ι).PairwiseDisjoint f) :
    (s.sup f).mass = ∑ i ∈ s, (f i).mass := by
  refine disjoint_sup_sum_induction (p := fun a b => a.mass = b) h Profile.mass_zero
    (fun a b _ _ d x z => ?_) (fun _ _ => rfl)
  have eqn := Profile.mass_sup_add_mass_inf a b
  rw [show a ⊓ b = 0 from d.eq_bot, Profile.mass_zero,x,z,add_zero] at eqn
  exact eqn

theorem clearance [HaveCanSpec] {v : G → ℝ} {N} (hv : 0 ≤ v) (e : ∑ i, v i = Nat.card G * N) :
    ∃ H, n.cloth.Clean v N H := by
  have p : 0 ≤ N := nonneg_of_mul_nonneg_right (e ▸ Finset.sum_nonneg (fun i _ => hv i))
    (Nat.cast_pos.mpr Nat.card_pos)
  obtain ⟨K,k⟩ := n.palace.ward hv e
  choose H h using fun w => y.r.cut_surjective (P := (y.e.T w).gen) (K w)
  refine ⟨H,?_,?_,?_,?_,?_,?_⟩
  · intro w a
    rw [y.reverse_rk (y.e.T w), h]
    exact k.rank a
  · intro w a
    have c := k.clear a
    rw [← h] at c
    change (y.r.bundle (y.e.T w)).d _ = 0 at c
    rw [d_cut, ((y.valid 1).neutral (p.trans a)).deg] at c
    simpa [Bundle.Clear] using c
  · intro q m u w a b
    apply y.r.cut_injective
    rw [cut_push, h,h]
    have t := k.rad (p := q) trivial (n.splits m).1 a b
    rw [show y.t.radTG q u w = _ from ETape.rev_radTG ..] at t
    exact t
  · intro w a e m
    simp only [Mor.sends_iff_push] at m ⊢
    rw [← y.r.cut_le_cut,cut_push,h,←Mor.push_le_iff,← map_map]
    apply k.invariant a
    intro I s
    dsimp only
    erw [← n.kernel I w (p.trans a), y.r.map_map _ _ e, Mor.push_le_iff, ←cut_push,cut_le_cut]
    exact m I _ (fun i => (n.external I w s i).stable)
  · intro w s d a
    let f (I : Box L) : Profile G := I.bar (measurableSet_singleton 1)
    have mass : (s.sup f).mass = ∑ I ∈ s, n.cloth.mass I := by
      rw [mass_sup]
      · apply Finset.sum_congr rfl
        intro I _
        rw [show (f I).mass = _ from I.mass_bar _, haarProb_real_singleton, ←div_eq_mul_inv]
        rfl
      · exact fun I i J j b => (Box.disjoint_profile I J (d i j b)).mono
          (Box.bar_le_profile _) (Box.bar_le_profile _)
    rw [← mass] at a ⊢
    have pos := (add_nonneg p (s.sup f).mass_nonneg).trans a
    rw [y.reverse_rk (y.e.T w), cut_sup,h]
    have join : y.r.cut (s.sup (fun I => n.cloth.output I w)) = n.l.kernel w (s.sup f) := by
      clear a d mass
      have kl := n.phase.label.kernel_laws n.phase.tape pos
      classical
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sup_empty,Finset.sup_empty,cut_bot]
        exact kl.zero.symm
      | insert I s _ ih =>
        rw [Finset.sup_insert,Finset.sup_insert,cut_sup,ih, kl.sup,n.out I w pos]
    rw [join]
    exact k.transverse _ a
  · intro w I i z a b d l
    apply le_trans ((n.ray.v i).canSpec.push_sp_le _ _ _ _ _ (show _ ≤ n.cloth.output I w from le_rfl))
    apply n.sync.2 _ _ _ _ d
    intro e m
    rw [h,n.out I w (p.trans z)]
    apply k.deposit _ _ z (sub_nonneg.mpr d)
    rw [m, ← n.sync.1]
    exact l

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Noble
