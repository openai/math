module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Echo
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Offer.Gather

/-!
# Pair widths and vertical calibration
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

open Player Classical

namespace Desk

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]
variable (w : World I C H) [TableLaw w] {L : Label I}

lemma echo_pair {r} (h : Full w.t L r) (x y) :
    (agent w x (⊥ : Info L) * agent w y ⊥).Lists (↑(width w {x,y} * r)) := by
  refine lists_echo _ (echo_price w _ h) (D := (leaf x ⊥).pair (leaf y ⊥)) h.small.modest ?_
  intro z i l k
  rw [hear_pair]
  change (((leaf x _).hear _ i).r l k ∧ ((leaf y _).hear _ i).r l k) ↔ _
  rw [hear_leaf_iff, hear_leaf_iff, Finset.mem_insert, Finset.mem_singleton, or_imp]
  simp only [eq_comm (b := z)]
  rfl

lemma width_le_dist (x y) : width w {x,y} ≤ w.g.dist x y := by
  have h := full_binary w.t
  have a := (Sim.comm ..).attain ((echo_pair w h x y _).mpr le_rfl)
  have v := ((Sim.absorb_agent y le_rfl).bid (a.direct.move y ((⊥ : Info _).small h.small)))
  have u := agent_cap _ _ _ v.attain
  exact le_of_mul_le_mul_right ((sub_nonpos.mp u).trans (mul_comm ..).le) log2_pos

lemma width_singleton (x) : width w {x} = 0 := by
  apply le_antisymm _ (width_nonneg ..)
  simpa [Gap.dist,w.g.self] using width_le_dist w x x

private abbrev project {X : Type} (m : Box.Model X) (x : X) :
    Matrix Box.one.Ix m.box.Ix ℚ :=
  .of fun _ j => if x = m.index j then 1 else 0

private abbrev beam {X : Type} (m : Box.Model X) (x : X) : Mor (m.box.obj C) (m.box.obj C) :=
  m.box.mat C m.box ((project m x).transpose * project m x)

private lemma beams {X : Type} [Finite X] (m : Box.Model X) :
    ∑ᶠ x, beam (C := C) m x = aid _ := by
  let := Fintype.ofFinite X
  rw [finsum_eq_sum_of_fintype]
  change ∑ x, m.box.matHom C m.box _ = _
  rw [← map_sum]
  refine (congrArg (m.box.matHom C m.box) ?_).trans (m.box.mat_id C)
  ext i j
  simp [Matrix.mul_apply,Matrix.one_apply,Matrix.sum_apply,project]
  simp only [eq_comm]

private lemma vertical_day {r} (h : Full w.t L r) (x : H) {a b} (le : a ≤ b) :
    (agent w (x,a) (⊥ : Info L) * agent w (x,b) ⊥).Attain ((b-a)*r) := by
  let m (i) := Box.model (L i)
  let U : Block I := ⟨fun i => (m i).box,fun i => r*w.t.N i⟩
  have u : U.Valid w.t := by
    refine ⟨(size_exp ..).congr (.of_forall fun i => ?_),r,.of_forall fun i => ?_⟩
    · exact (h.2 i).symm.trans (congrArg Nat.cast (Nat.card_congr (m i).index).symm)
    · exact mul_le_mul_of_nonneg_left (le_self_pow₀ (w.t.N_ge i) (by decide)) h.1
  let g : Stack .one L :=
    ⟨U,.one,U,-r,r,fun i _ => project (m i),fun i _ l => (project (m i) l).transpose⟩
  have rate : Rate w.t (U.energy-0) r := by rw [sub_zero]; exact rate_linear w.t r
  have ok : g.Valid w.t ⊥ ⊥ :=
    ⟨⟨u,Block.valid_one _,rate.symm⟩,⟨Block.valid_one _,u,rate⟩,
      fun _ _ _ _ => congrArg _,fun _ _ _ _ => congrArg _⟩
  let p := g.offer C x a b
  have e : p.total = fun _ => aid _ := by
    funext i
    change (∑ᶠ l : Unit × L i, beam (C := C) (m i) l.2) = _
    rw [finsum_prod,finsum_eq_single _ ()]
    · exact beams (m i)
    · exact fun _ ne => False.elim (ne rfl)
  apply (split_stack h.small.modest x le _ _).attain
  intro ε z he hz
  apply Click.hit
  refine ⟨_,(small_one w.t).slack he,p,⟨g,ok,rfl⟩,rfl,?_⟩
  have bill : p.bill = (b-a)*r := by change a*(-r)+b*r = _; ring
  have v : w.Valid p.src := u
  rw [e,bill,w.law.id v]
  exact mul_pos v.mass_pos ((neg_pos.mpr (sub_neg.mpr hz)).trans_le (le_max_left ..))

lemma width_vert (x : H) (a b : ℝ) : width w {(x,a),(x,b)} = |a-b| := by
  apply le_antisymm
  · simpa [Gap.dist,w.g.self,sqrt_sq_eq_abs] using width_le_dist w (x,a) (x,b)
  have f := full_binary w.t
  refine le_of_mul_le_mul_right (WithBot.coe_le_coe.mp ((echo_pair w f _ _ _).mp ?_)) log2_pos
  rcases le_total a b with le|le
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr le)]
    exact vertical_day w f x le
  · rw [abs_of_nonneg (sub_nonneg.mpr le)]
    exact (Sim.comm ..).attain (vertical_day w f x le)

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
