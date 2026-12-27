module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Stage.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TapeGrid


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology
namespace BSD.P2.Edges.Opp
open SharedCat

variable {O : H.Arith} {U : Glass O}

section
variable {x e f : Cut U}

private lemma peel (h : Ratl x) (he : Free e) (hf : Free f) :
    cost (e ⊓ x) + cost (f ⊓ (x ⊔ e)) ≤ cost ((e ⊔ f) ⊓ x) := by
  have t := (he.sup hf).rat.inf h
  have u := cost_submod t he.rat
  rw [he.cost_zero,add_zero,inf_comm _ e,← inf_assoc,inf_sup_self,
    inf_sup_assoc_of_le _ le_sup_left] at u
  refine (add_le_add le_rfl ?_).trans ((add_comm ..).le.trans u)
  have v := hf.inf_cost ((he.sup hf).rat.inf (h.sup he.rat))
  rwa [← inf_assoc, inf_of_le_left (le_sup_right (a := e))] at v

private lemma balance (x e f : Cut U) :
    dirDist e x + dirDist f (x ⊔ e) = dirDist (e ⊔ f) x := by
  simp only [dirDist_eq_size_sup_sub]
  rw [sup_comm x e,sup_comm e f,sup_assoc]
  ring

variable {ι : Type*}

private lemma finite_free (s : Finset ι) {d : ι → Cut U} (h : ∀ i, Free (d i)) :
    Free (s.sup d) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact free_bot
  | insert i s _ ih => rw [Finset.sup_insert]; exact (h i).sup ih

-- Fix order for all τ.
variable [LinearOrder ι]

def filtered (s : Finset ι) (d : ι → Cut U) (x : Cut U) (i : ι) :=
  d i ⊓ (x ⊔ (s.filter (· < i)).sup d)

lemma filtered_band (s : Finset ι) (d : ι → Cut U) (x : Cut U) (i : ι) :
    (d i ⊓ x) ≤ filtered s d x i ∧ filtered s d x i ≤ d i :=
  ⟨inf_le_inf le_rfl le_sup_left,inf_le_left⟩

lemma filtered_rat (s : Finset ι) {d : ι → Cut U} (hd : ∀ i, Free (d i)) (h : Ratl x) (i : ι) :
    Ratl (filtered s d x i) :=
  (hd i).rat.inf (h.sup (finite_free _ hd).rat)

lemma filtered_total (s : Finset ι) {d : ι → Cut U} (hd : ∀ i, Free (d i)) (h : Ratl x) :
    ∑ i ∈ s, dirDist (d i) (filtered s d x i) = dirDist (s.sup d) x ∧
    ∑ i ∈ s, cost (filtered s d x i) ≤ cost (s.sup d ⊓ x) := by
  induction s using Finset.induction_on_min generalizing x with
  | empty => simp
  | insert i s hi ih =>
    have hni : i ∉ s := fun a => (hi i a).false
    have z : s.filter (· < i) = ∅ := Finset.filter_false_of_mem (fun j hj => (hi j hj).not_gt)
    have head : filtered (insert i s) d x i = d i ⊓ x := by simp [filtered,Finset.filter_insert,z]
    have tail j (hj : j ∈ s) : filtered (insert i s) d x j = filtered s d (x ⊔ d i) j := by
      simp [filtered,Finset.filter_insert,hi _ hj,sup_assoc]
    obtain ⟨g,k⟩ := ih (h.sup (hd i).rat)
    rw [Finset.sup_insert,Finset.sum_insert hni,Finset.sum_insert hni,head]
    constructor
    · rw [Finset.sum_congr rfl (fun j hj => congrArg (dirDist _) (tail j hj)), g,← balance]
      simp [dirDist]
    · rw [Finset.sum_congr rfl (fun j hj => congrArg cost (tail j hj))]
      exact (add_le_add le_rfl k).trans (peel h (hd i) (finite_free _ hd))

end

end BSD.P2.Edges.Opp

namespace BSD.P2

namespace Film

variable {F : Level} {m : Mesh}

def Step.tile (A : Step F m) (i) := (m.stripe i).packet (A.h i)

theorem Step.phase_tile (A : Step F m) (i) : (A.tile i).Phase F :=
  let c := (m.stripe i).cell
  have hc : c.profile.Phase F :=
    ⟨c.profile_nonneg,c.compact_profile,c.atLevel_profile,c.bv_profile⟩
  hc.smul (A.nn i)

theorem Step.prof_phase (A : Step F m) : A.prof.Phase F :=
  Profile.Phase.sum fun _ _ => A.phase_tile _

end Film
open Film SharedCat

namespace Edges.Opp.Stage

variable {O : H.Arith} {S : Stage O}
variable {k l : Profile} {m : Mesh}

namespace Patch

variable (P : S.Patch)

def rank (l : Profile) := dirDist (S.tri P.a P.b l) (P.joint P.a P.b)

def linear (l : Profile) := P.x*l.mu + P.y*l.nu

variable (A : Step S.F m)

def row (τ : ℝ) (i) := S.tri P.a P.b (τ • A.tile i)

local instance {F : Level} : LinearOrder (Index F) := IsWellOrder.linearOrder WellOrderingRel

/-- Filtered grades. -/
def grade (τ : ℝ) := filtered A.supp (P.row A τ) (P.joint P.a P.b)

def deficit (τ : ℝ) (i) := dirDist (P.grade A τ i) (P.J (τ • A.tile i))

lemma in_grade (τ : ℝ) (i) : P.J (τ • A.tile i) ≤ P.grade A τ i :=
  (filtered_band ..).1

lemma deficit_eq (τ : ℝ) (i) :
    P.deficit A τ i = P.rank (τ • A.tile i) - dirDist (P.row A τ i) (P.grade A τ i) := by
  rw [deficit,dirDist_of_ge (P.in_grade ..),grade,dirDist_of_ge (filtered_band ..).2,
    rank,dirDist,← J,row]
  ring

private theorem linear_sum :
    P.linear A.prof = ∑ i ∈ A.supp, P.linear (A.tile i) := by
  simp only [linear,Step.tile,Step.prof,Profile.mu_sum,Profile.nu_sum,
    Finset.mul_sum,Finset.sum_add_distrib]

variable [S.Laws]

theorem rank_eq (hl : l.Phase S.F) : P.rank l = P.linear l + S.ξ P.x P.y l := by
  rw [rank,dirDist_cod,joint,cod_plus,S.cod_slot _ P.hf.nonneg,S.cod_slot _ P.hg.nonneg,
    S.delete _ _ hl P.hf.basic P.hg.basic,
    show P.a-P.f.mu=P.x from add_sub_cancel_right ..,
    show P.b-P.g.mu=P.y from add_sub_cancel_right ..,
    posPart_of_nonneg P.hx.le,posPart_of_nonneg P.hy.le,ξ,linear]
  ring

private theorem tri_prof {τ : ℝ} (hτ : 0 ≤ τ) (a b : ℝ) :
    S.tri a b (τ • A.prof) = A.supp.sup (fun i => S.tri a b (τ • A.tile i)) := by
  let f := fun p => S.tri a b (τ • p)
  rcases A.supp.eq_empty_or_nonempty with he|hne
  · simp [he,A.prof_eq_zero he]
  refine le_antisymm ?_ (Finset.sup_le fun i _ =>
    S.tri_mono _ _ ((A.phase_tile i).smul hτ).nonneg
      (smul_le_smul_of_nonneg_left (A.packet_le i) hτ))
  let z := A.supp.sup (fun i => f (A.tile i))
  suffices 0 ≤ A.prof ∧ f A.prof ≤ z from this.2
  rw [A.prof_eq_sup hne le_rfl]
  refine Finset.sup'_induction (p := fun p => 0 ≤ p ∧ f p ≤ z) _ _ ?_
    (fun i hi => ⟨(A.phase_tile i).nonneg,Finset.le_sup (f := fun j => f (A.tile j)) hi⟩)
  rintro p ⟨hp,hp'⟩ q ⟨hq,hq'⟩
  refine ⟨hp.trans le_sup_left,?_⟩
  have eq : τ • (p ⊔ q) = τ • p ⊔ τ • q := by
    ext
    exact mul_max_of_nonneg _ _ hτ
  dsimp only [f]
  rw [eq,S.tri_sup _ _ (smul_nonneg hτ hp) (smul_nonneg hτ hq)]
  exact sup_le hp' hq'

variable [S.Local] {τ : ℝ}

omit [S.Local] in
private lemma row_free (hτ : 0 ≤ τ) (i) : Free (P.row A τ i) :=
  S.free_tri _ _ (smul_nonneg hτ (A.phase_tile i).nonneg)

lemma grade_rat (hτ : 0 ≤ τ) (i) : Ratl (P.grade A τ i) :=
  filtered_rat A.supp (P.row_free A hτ) (P.rat_joint ..) i

lemma grade_ranks (hτ : 0 ≤ τ) :
    ∑ i ∈ A.supp, dirDist (P.row A τ i) (P.grade A τ i) = P.rank (τ • A.prof) := by
  rw [rank,tri_prof A hτ]
  exact (filtered_total _ (P.row_free A hτ) (P.rat_joint ..)).1

lemma graded_cost (hτ : 0 ≤ τ) (h : A.prof ≤ k) :
    ∑ i ∈ A.supp, cost (P.grade A τ i) ≤ cost (P.J (τ • k)) := by
  apply (filtered_total _ (P.row_free A hτ) (P.rat_joint ..)).2.trans
  have hp := smul_nonneg hτ A.prof_nonneg
  have le := smul_le_smul_of_nonneg_left h hτ
  have f := (S.free_tri P.a P.b hp).inf_cost (P.rat_J (hp.trans le))
  rw [J,← inf_assoc,inf_of_le_left (S.tri_mono _ _ hp le),tri_prof A hτ] at f
  exact f

private lemma shrinks (c : ℝ) :
    Tendsto (fun τ => τ * c) (𝓝[>] 0) (𝓝 0) := by
  nth_rw 3 [← zero_mul c]
  exact (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const c

/-- Rank estimate, exhibiting quadratic bounds for the error term. -/
theorem rank_bounds (hk : k.Phase S.F) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      τ * P.linear k - τ^2 * (k.mu*k.nu) ≤ P.rank (τ • k) ∧
      P.rank (τ • k) ≤ τ * P.linear k + τ^2 * (S.E k - k.mu*k.nu) := by
  filter_upwards [self_mem_nhdsWithin,(shrinks k.nu).eventually (ge_mem_nhds P.hx),
    (shrinks k.mu).eventually (ge_mem_nhds P.hy)] with τ (hτ : 0 < τ) hu hv
  rw [← Profile.nu_smul] at hu
  rw [← Profile.mu_smul] at hv
  have lo := S.ξ_lower (hk.smul hτ.le) hu hv
  have hi := S.ξ_upper (hk.smul hτ.le) hu hv
  rw [S.E_scale hk hτ.le] at hi
  rw [P.rank_eq (hk.smul hτ.le),linear,linear]
  rw [Profile.mu_smul,Profile.nu_smul] at lo hi ⊢
  exact ⟨by linear_combination lo,by linear_combination hi⟩

theorem total_deficit :
    ∃ C, ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∑ i ∈ A.supp, P.deficit A τ i ≤ τ^2 * C := by
  let c i := S.E (A.tile i) - (A.tile i).mu * (A.tile i).nu
  refine ⟨(∑ i ∈ A.supp, c i) + A.prof.mu * A.prof.nu,?_⟩
  have u : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ i ∈ A.supp,
      P.rank (τ • A.tile i) ≤ τ * P.linear (A.tile i) + τ^2 * c i :=
    A.supp.eventually_all.mpr fun i _ => (P.rank_bounds (A.phase_tile i)).mono fun _ h => h.2
  filter_upwards [P.rank_bounds A.prof_phase,u,self_mem_nhdsWithin] with τ l u (hτ : 0 < τ)
  simp only [P.deficit_eq, Finset.sum_sub_distrib,P.grade_ranks A hτ.le]
  apply (sub_le_sub (Finset.sum_le_sum u) l.1).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← linear_sum]
  exact le_of_eq (by ring)

theorem deficit_lim {i} (hi : i ∈ A.supp) :
    Tendsto (fun τ => P.deficit A τ i / τ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,h⟩ := P.total_deficit A
  refine squeeze_zero' (Eventually.mono self_mem_nhdsWithin fun τ (hτ : 0 < τ) =>
    div_nonneg (dirDist_nonneg ..) hτ.le) ?_ (shrinks C)
  filter_upwards [h,self_mem_nhdsWithin] with τ h hτ
  rw [div_le_iff₀' hτ,← mul_assoc,← sq]
  exact (Finset.single_le_sum (fun _ _ => dirDist_nonneg ..) (f := P.deficit A τ) hi).trans h

end Patch
end Edges.Opp.Stage
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
