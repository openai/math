module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Scattering
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Slice

/-!
# Clearing the marked log denominator proves uniqueness of residue candidates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : QP R}


namespace Boundary

variable {D B : Boundary X} {J K : Finset D.I}
variable {v : View R} {x : v.site X} {α β : X.Raw}

namespace Plaque

variable (p : D.Plaque)

/-- Product of equations. -/
def gates (J : Finset D.I) : X.space.All → ℂ := ∏ i ∈ J, p.eqn i

/-- Ordered product of differentials of equations. -/
def rim [LinearOrder D.I] (J : Finset D.I) : X.Raw :=
  pword (fun i => X.df (p.eqn i)) J

lemma gates_zero {i : D.I} (hi : i ∈ J) {z : X.space.All} (he : p.eqn i z = 0) :
    p.gates J z = 0 := by
  rw [gates, Finset.prod_apply]; exact Finset.prod_eq_zero hi he

variable (hx : v.atPt x ∈ p.c.region)
include hx

lemma reg_gates (J : Finset D.I) : v.Reg (p.gates J) x :=
  .of_algAt (Sch.AlgAt.prod J fun i _ => (p.clears hx i).algAt)

variable [LinearOrder D.I]

lemma valid_rim (J : Finset D.I) : B.Valid v (p.rim J) x :=
  .word J fun i _ => .df (p.clears hx i).reg

lemma gates_log (J : Finset D.I) :
    X.Match (D.punct v x) (p.gates J • p.log J) (p.rim J) := by
  induction J using Finset.induction_on_min with
  | empty =>
    rw [gates, Finset.prod_empty, one_smul, log_empty, rim, pword_empty]
    exact .rfl
  | insert i J hi ih =>
    rw [log_insert _ hi,gates,
      Finset.prod_insert (fun k => lt_irrefl _ (hi i k)), mul_smul,
      ← mul_smul_comm, ← smul_mul_assoc, rim, pword_insert _ hi]
    exact ((p.clears hx i).smul_dLog).mul ih

lemma clear_scatter {J : Finset D.I}
    (h : p.Scatter B v x {K | K ⊆ J} α) :
    ∃ δ, B.Valid v δ x ∧ X.Match (D.punct v x) (p.gates J • α) δ := by
  induction h with
  | zero => rw [smul_zero]; exact ⟨_, .zero,.rfl⟩
  | add _ _ ih ik =>
    rw [smul_add]
    obtain ⟨_,h,e⟩ := ih
    obtain ⟨_,k,f⟩ := ik
    exact ⟨_,h.add k,e.add f⟩
  | congr _ e ih =>
    obtain ⟨_,h,f⟩ := ih
    exact ⟨_,h,(e.smul .rfl).trans f⟩
  | @term K a le h =>
    have k : p.gates J = p.gates (J \ K) * p.gates K :=
      (Finset.prod_sdiff (f := p.eqn) le).symm
    rw [k, mul_smul, ← smul_mul_assoc]
    exact ⟨_, ((p.valid_rim hx K).mul h).smul (p.reg_gates hx (J \ K)),
      ((p.gates_log hx K).mul .rfl).smul .rfl⟩

lemma clear_miss [GoodBase R] (pick : D.Picks (J : Set D.I)ᶜ B)
    (h : D.Miss J v x α) :
    ∃ δ, B.Valid v δ x ∧ X.Match (D.punct v x) (p.gates J • α) δ ∧
      ∀ z, (∀ i ∈ J, p.eqn i z = 0) → δ z = 0 := by
  induction h with
  | zero =>
    rw [smul_zero]; exact ⟨0, .zero,.rfl, fun _ _ => rfl⟩
  | add _ _ ih ik =>
    rw [smul_add]
    obtain ⟨_,h,e,y⟩ := ih
    obtain ⟨_,k,f,z⟩ := ik
    exact ⟨_,h.add k,e.add f, fun a t => by rw [Pi.add_apply,y a t,z a t,add_zero]⟩
  | congr _ e ih =>
    obtain ⟨_,h,f,z⟩ := ih
    exact ⟨_,h,(e.smul .rfl).trans f,z⟩
  | @absent a i hi h =>
    obtain ⟨δ,k,e⟩ := p.clear_scatter hx
      (p.scatter hx (.minusOne D i) pick (J.erase i) (fun j kj =>
        by by_cases u : j ∈ J
           · exact Or.inl (Finset.mem_erase.mpr ⟨kj,u⟩)
           · exact Or.inr u) h)
    have g : p.gates J = p.eqn i * p.gates (J.erase i) :=
      (Finset.mul_prod_erase _ _ hi).symm
    rw [g,mul_smul]
    exact ⟨_,k.smul (p.clears hx i).reg,e.smul .rfl,
      fun z hz => by rw [Pi.smul_apply', hz i hi, zero_smul]⟩

end Plaque

end Boundary

namespace Blade

variable {E F : Type} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
variable {ι : Type} [LinearOrder ι] (l : ι → Cov E)

private lemma cut_word (x : E) (s : Finset ι) (h : ∀ i ∈ s, l i x = 0) :
    cut x (pword (fun i => of (l i)) s) = 0 := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [pword_insert _ hi, cut_of_mul, ih h.2, h.1]
    simp

lemma pull_zero_of_word_mul (f : F →ₗ[ℝ] E) (s : Finset ι)
    (hf : ∀ i ∈ s, pull f (of (l i)) = 0)
    (dual : ∀ i ∈ s, ∃ x : E, l i x = 1 ∧ ∀ j ∈ s, i ≠ j → l j x = 0)
    {a : Blade E} (ha : pword (fun i => of (l i)) s * a = 0) :
    pull f a = 0 := by
  induction s using Finset.induction_on_min generalizing a with
  | empty =>
    rw [pword_empty,one_mul] at ha
    rw [ha,map_zero]
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hf
    obtain ⟨x,hx,e⟩ := dual i (Finset.mem_insert_self _ _)
    have k := congrArg (cut x) ha
    have n := cut_word l x s (fun j hj => e _ (Finset.mem_insert_of_mem hj) (hi j hj).ne)
    rw [pword_insert _ hi, mul_assoc, cut_of_mul, cut_mul, n, hx,
      one_smul,zero_mul,zero_add,map_zero,
      ← mul_assoc (of _), ← mul_of,mul_assoc,← mul_sub] at k
    have d : ∀ j ∈ s, ∃ y : E, l j y = 1 ∧ ∀ b ∈ s, j ≠ b → l b y = 0 := by
      intro j hj
      obtain ⟨y,u,v⟩ := dual j (Finset.mem_insert_of_mem hj)
      exact ⟨y,u,fun b hb => v b (Finset.mem_insert_of_mem hb)⟩
    have h := ih hf.2 d k
    rwa [map_sub,map_mul,hf.1,zero_mul,sub_zero] at h

end Blade

namespace Boundary.Face

variable {D B : Boundary X} {E : Boundary Y} {u : Y ⟶ X} {J : Finset D.I}
variable [LinearOrder D.I] (k : D.Face J B u E)
variable {v : View R} {y : v.site Y} {α β : X.Raw}
include k

lemma raw_zero_of_rim (p : D.Plaque) {z : Y.space.All}
    (hx : u.hom.allApp z ∈ p.c.region)
    (h : (p.rim J * α) (u.hom.allApp z) = 0) :
    u.raw α z = 0 := by
  have := k.closed
  let l := fun i => (p.c.dcoord hx (p.param i)).restrictScalars ℝ
  rw [QP.Hom.raw_apply]
  apply Blade.pull_zero_of_word_mul l _ J
  · intro i hi
    rw [Blade.pull_of]
    refine (congrArg _ ?_).trans (map_zero _)
    apply LinearMap.ext
    intro t
    exact ((p.cutEquations (fun i : J => i.val) k.cutBy).tangent_range
      (x := z.pt) hx _).mp (Set.mem_range_self t) ⟨i,hi⟩
  · have hj : J ⊆ p.active := k.subset p (v := .alg) (y := z) hx
    intro i hi
    obtain ⟨t,e⟩ := (p.coord.equiv hx).surjective
      (Pi.single (p.slot ⟨i,hj hi⟩) 1)
    refine ⟨t,?_,fun m hm ne => ?_⟩
    · change p.c.dcoord hx (p.param i) t = _
      rw [p.param_of_mem (hj hi), ← p.coord.equiv_apply, e, Pi.single_eq_same]
    · change p.c.dcoord hx (p.param m) t = _
      rw [p.param_of_mem (hj hm), ← p.coord.equiv_apply, e,
        Pi.single_eq_of_ne (p.slot.injective.ne (fun f => ne (congrArg Subtype.val f.symm)))]
  · simp only [Pi.mul_apply, Plaque.rim, QP.pword_apply, Plaque.eqn] at h
    rwa [pword_congr (fun i _ => X.df_value p.c (p.param i) hx)] at h

variable [GoodBase R]

lemma unique_zero (h : D.Candidate J B v (v.map u y) 0 β) :
    Y.Match (E.punct v y) (u.raw β) 0 := by
  obtain ⟨p,hp⟩ := D.exists_plaque (v.atPt (v.map u y))
  have m := (h.miss p hp.mem).neg
  rw [zero_sub,neg_neg] at m
  obtain ⟨δ,hd,e,d⟩ := p.clear_miss hp.mem k.picks m
  rw [← smul_mul_assoc] at e
  have r : X.Match (B.punct v (v.map u y)) (p.rim J * β) δ :=
    ((p.valid_rim hp.mem J).mul h.valid).match_of_match hd
      (((p.gates_log hp.mem J).symm.mul .rfl).trans e)
  have t := (k.traces.maps.reaches (v.atPt y)).tendsto
  filter_upwards [t.eventually r,
    t.eventually ((p.c.region_mem hp.mem).filter_mono (B.punct_le v _))]
    with z hz hx
  exact k.raw_zero_of_rim p hx (hz.trans (d _ (fun i hi =>
    (p.zero_eqn hx i).mp (k.cutBy.zero z.pt ⟨i,hi⟩))))

lemma unique {γ : X.Raw} (h : D.Candidate J B v (v.map u y) α β)
    (g : D.Candidate J B v (v.map u y) α γ) :
    Y.Match (E.punct v y) (u.raw β) (u.raw γ) := by
  have q := h.sub g
  rw [sub_self] at q
  have m := k.unique_zero q
  rwa [map_sub, QP.Match.sub_zero] at m

end Boundary.Face
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
