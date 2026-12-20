module
public import OAI.NumberTheory.EllipticRank.Apex.Weave.Miss

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise

variable {S : Scene} {F : Frame S} {U V W G H : Set F.M}

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
variable (p : Action S K A)
variable (u : IsCell U) (v : IsCell V) (w : IsCell W)
variable {a : ℝ} (ha : 0 < a) (high : W ⊆ F.above a)
variable (ux : U ⊆ F.above (-(a/4))) (vy : V ⊆ F.above (-(a/4)))

include u v w ha high ux vy
local notation "e" => p.e F

lemma local_left (g : IsCell G) (hit : ∀ r ∈ U, ∀ s ∈ V, r+s ∈ W → r ∈ G)
    (x y : A) :
    e W (e U x * e V y) = e W (e (G ∩ U) x * e V y) := by
  induction g with
  | univ => rw [univ_inter]
  | empty =>
    rw [empty_inter,p.empty,zero_mul,map_zero]
    refine mul_miss_above p u v w (disjoint_left.mpr ?_) ha high ux vy
      (p.idempotent F u x) (p.idempotent F v y)
    rintro _ ⟨r,hr,s,hs,rfl⟩ hrs
    exact hit r hr s hs hrs
  | @cut G g z b hz ok ih =>
    have k : IsCut (G ∩ U) z b := ⟨g.inter u,hz,fun h => ok h.1⟩
    rw [ih (fun r hr s hs h => (hit r hr s hs h).1),←p.cut F k,add_mul,map_add,
      inter_right_comm G (half z b) U,add_eq_left]
    refine mul_miss_above p k.flip.left v w (disjoint_left.mpr ?_) ha high
      (fun _ h => ux h.1.2) vy (p.idempotent F k.flip.left x) (p.idempotent F v y)
    rintro _ ⟨r,⟨⟨_,hr⟩,opp⟩,s,hs,rfl⟩ hrs
    rw [mem_half,inner_neg_left,neg_lt_neg_iff] at opp
    exact lt_asymm opp (hit r hr s hs hrs).2

/-- In a projected product, discard input frequencies that can't contribute. -/
lemma local_pair (g : IsCell G) (h : IsCell H)
    (hit : ∀ r ∈ U, ∀ s ∈ V, r+s ∈ W → r ∈ G ∧ s ∈ H)
    (x y : A) :
    e W (e U x * e V y) = e W (e (G ∩ U) x * e (H ∩ V) y) := by
  rw [local_left p u v w ha high ux vy g (fun r hr s hs k => (hit r hr s hs k).1),
    mul_comm,local_left p v (g.inter u) w ha high vy (inter_subset_right.trans ux) h
      (fun s hs r hr k => (hit r hr.2 s hs (add_comm s r ▸ k)).2),mul_comm]

end OAI.NumberTheory.EllipticRank.Apex
