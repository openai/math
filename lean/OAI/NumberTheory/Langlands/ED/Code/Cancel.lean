module

public import OAI.NumberTheory.Langlands.ED.Code.Reconnect
public import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Cancellation in full pencils

Square steps give Joint mono/epi in a realization. Hence so do theta
families.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

open scoped Ac

lemma iso_reflect {C : Ac} {T : Target C} (r : T.Realization)
    {X Y : C} {f : Mor X Y} (h : (r.j.map f).IsIso) : f.IsIso := by
  obtain ⟨g,hg,hg'⟩ := h
  obtain ⟨g,rfl⟩ := (r.bijective _ _).2 g
  refine ⟨g,(r.bijective _ _).1 ?_,(r.bijective _ _).1 ?_⟩ <;> simp_all

variable {n : Type} [Fintype n]
variable [Division] [Division.Laws] [TorsionData] [TorsionLaws] [Phases] [PhaseLaws]
    [InfiniteLaws]

lemma square_peel (p : n → P) {motive : ((n → P) → K0) → Prop}
    (theta : ∀ c : K0, ∀ t, motive (c • thetaAlong p t))
    (add : ∀ a b, motive a → motive b → motive (a+b))
    {f} (hf : f ∈ gamma (Width.sq p)) :
    motive f := by
  by_cases hp : p = 0
  · subst p
    rw [Width.sq_zero] at hf
    obtain ⟨c,rfl⟩ := gamma_constants hf
    let t : P := 1/2
    have ht : thetaFn t ≠ 0 := fun h => not_period_half ((TorsionLaws.zero_iff t).mp h)
    convert theta (c / thetaFn t) t using 1
    funext x
    simp [thetaAlong,thetaBar,ht]
  have li : LinearIndependent P (fun _ : Unit => p) := by
    rw [Fintype.linearIndependent_iff]
    intro g h i
    simpa [hp] using h
  refine gamma_peel li 0 () ?_ add (by simpa using hf)
  intro t g hg
  rw [boxWidth_zero] at hg
  obtain ⟨c,rfl⟩ := gamma_constants hg
  convert theta c t using 1
  funext x
  exact mul_comm ..

universe u
variable [PencilExtension.{u}] {C : Ac.{u}} {T : Target C}
  (r : T.Realization) (hT : T.Effective) {A : Diagram n C} (h : IsPencil T Set.univ A)

include hT h

section

omit [Division.Laws] [TorsionData] [TorsionLaws] [Phases] [PhaseLaws] [InfiniteLaws]

lemma row_cancel {W V : Width n} (p : n → P) {q : ℚ} (hq : 0 ≤ q)
    (hw : V-W = q • Width.sq p)
    {X : r.cat} {f g : Mor X (r.j (A W))}
    (he : ∀ a : Division.Arrow W V,
      f ≫ₐ r.j.map (A.map a) = g ≫ₐ r.j.map (A.map a)) :
    f = g := by
  have : V = W + q • Width.sq p := by rw [← hw, add_sub_cancel]
  subst V
  obtain ⟨a,b,c,d,k⟩ := PencilExtension.square.{u} W p q hq
  have s := (r.short_iff ..).mp (k hT h (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _))
  apply s.monic.cancel.mp
  apply (r.j.bipIso _ _).hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, r.j.bipIso_lift, bip.seq_lift, bip.seq_lift, he, he]

lemma row_cancel' {W V : Width n} (p : n → P) {q : ℚ} (hq : 0 ≤ q)
    (hw : V-W = q • Width.sq p)
    {X : r.cat} {f g : Mor (r.j (A V)) X}
    (he : ∀ a : Division.Arrow W V, r.j.map (A.map a) ≫ₐ f = r.j.map (A.map a) ≫ₐ g) :
    f = g := by
  obtain ⟨U,rfl⟩ : ∃ U, U + q • Width.sq p = W := ⟨_, sub_add_cancel ..⟩
  have hv : V = U + q • Width.sq p + q • Width.sq p := by
    rw [← sub_eq_iff_eq_add', hw]
  subst V
  obtain ⟨a,b,c,d,k⟩ := PencilExtension.square.{u} U p q hq
  have s := (r.short_iff ..).mp (k hT h (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _))
  apply s.epic.cancel.mp
  apply (r.j.bipIso _ _).inv_isIso.cancel_left.mp
  rw [← Mor.seq_assoc, ← Mor.seq_assoc, r.j.bipIso_desc, bip.desc_seq, bip.desc_seq, he, he]

end

variable {W V : Width n} {p : n → P}

lemma theta_cancel (hw : V-W = Width.sq p) {X : r.cat} {f g : Mor X (r.j (A W))}
    (he : ∀ t, f ≫ₐ r.j.map (A.act W V (thetaAlong p t)) =
      g ≫ₐ r.j.map (A.act W V (thetaAlong p t))) : f = g := by
  apply row_cancel r hT h p zero_le_one (V := V) (by simpa)
  intro a
  rw [← A.act_arEval]
  let P₀ s := f ≫ₐ r.j.map (A.act W V s) = g ≫ₐ r.j.map (A.act W V s)
  change P₀ _
  refine square_peel p ?_ ?_ (by rw [← hw]; exact arEval_mem _) (motive := P₀)
  all_goals unfold P₀
  · intro c t
    rw [h.act_smul_right, r.j.map_seq, ← Mor.seq_assoc, he, Mor.seq_assoc]
  · intro _ _ ha hb
    rw [h.act_add, r.j.map_add, Mor.seq_add, ha, hb, Mor.seq_add]

lemma theta_cancel' (hw : V-W = Width.sq p) {X : r.cat} {f g : Mor (r.j (A V)) X}
    (he : ∀ t, r.j.map (A.act W V (thetaAlong p t)) ≫ₐ f =
      r.j.map (A.act W V (thetaAlong p t)) ≫ₐ g) : f = g := by
  apply row_cancel' r hT h p zero_le_one (W := W) (by simpa)
  intro a
  rw [← A.act_arEval]
  let P₀ s := r.j.map (A.act W V s) ≫ₐ f = r.j.map (A.act W V s) ≫ₐ g
  change P₀ _
  refine square_peel p ?_ ?_ (by rw [← hw]; exact arEval_mem _) (motive := P₀)
  all_goals unfold P₀
  · intro c t
    rw [h.act_smul_left, r.j.map_seq, Mor.seq_assoc, he, Mor.seq_assoc]
  · intro _ _ ha hb
    rw [h.act_add, r.j.map_add, Mor.add_seq, ha, hb, Mor.add_seq]

lemma theta_cancel_target (hw : V-W = Width.sq p) {X : C} {f g : Mor X (A W)}
    (he : ∀ t, f ≫ₐ A.act W V (thetaAlong p t) = g ≫ₐ A.act W V (thetaAlong p t)) :
    f = g := by
  obtain ⟨r⟩ := hT.realization
  exact (r.bijective _ _).1 (theta_cancel r hT h hw fun _ => by
    rw [← r.j.map_seq, ← r.j.map_seq, he])

lemma theta_factors_iso (hw : V-W = Width.sq p) (m : Mor (A W) (A V))
    (h₁ : ∀ t, ∃ g, A.act W V (thetaAlong p t) = m ≫ₐ g)
    (h₂ : ∀ t, ∃ g, A.act W V (thetaAlong p t) = g ≫ₐ m) :
    m.IsIso := by
  obtain ⟨r⟩ := hT.realization
  apply iso_reflect r
  rw [Mor.isIso_iff]
  constructor
  · refine Mor.monic_of_cancel (fun _ _ eq => theta_cancel r hT h hw fun t => ?_)
    obtain ⟨_,e⟩ := h₁ t
    rw [e, r.j.map_seq, ← Mor.seq_assoc, eq, Mor.seq_assoc]
  · refine Mor.epic_of_cancel (fun _ _ eq => theta_cancel' r hT h hw fun t => ?_)
    obtain ⟨_,e⟩ := h₂ t
    rw [e, r.j.map_seq, Mor.seq_assoc, eq, Mor.seq_assoc]

end OAI.NumberTheory.Langlands.ED.Code
