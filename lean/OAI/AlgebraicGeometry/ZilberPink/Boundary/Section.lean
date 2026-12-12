module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Motions

/-!
# Projection and zero section

At the level of domains, the Levi retraction factors through the projection to
the small (adjoint) domain. This gives a distinguished section.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)
open Filter Topology Analytic
open scoped PointedDomain
variable [Needs] [DomainLaws]

lemma proj_exists : ∃ f : S.jac.Hom S.pure, f.φ = S.p ∧ f.onDom S.jac.pt = S.pure.pt :=
  DomainLaws.hom_mk (m := S.jac) S.p _ _ (fun s => by rw [S.base]; exact S.p_L _) S.prime.inj

def projHom := S.proj_exists.choose
def r := S.projHom.onDom
lemma proj_map : S.projHom.φ = S.p := S.proj_exists.choose_spec.1

lemma r_base : S.r S.jac.pt = S.pure.pt := S.proj_exists.choose_spec.2
lemma p_h (x s) : S.p (S.jac.h x s) = S.pure.h (S.r x) s := by
  rw [← S.proj_map]
  exact (S.projHom.compat ..).symm

lemma r_act {g} (hg : g ∈ S.jac.moves) (x) :
    S.r (S.jac.act g x) = S.pure.act (S.p g) (S.r x) := by
  rw [← S.proj_map]
  exact (DomainLaws.hom_act S.projHom hg).2 x

lemma p_moves {g} (hg : g ∈ S.jac.moves) : S.p g ∈ S.pure.moves := by
  rw [← S.proj_map]
  exact (DomainLaws.hom_act S.projHom hg).1

lemma proj_surj : Function.Surjective S.projHom.φ := by rw [S.proj_map]; exact S.p_surj
lemma r_surj : Function.Surjective S.r := DomainLaws.hom_surj S.projHom S.proj_surj
lemma r_hol (x) : HolAt S.r x := DomainLaws.hom_hol ..

omit [DomainLaws] in
lemma jac_ext {x y} (h : ∀ s, S.jac.h x s = S.jac.h y s) : x = y :=
  Subtype.ext (S.jac_inj (Hodge.ext (MonoidHom.ext h)))

omit [DomainLaws] in
lemma pure_ext {x y} (h : ∀ s, S.pure.h x s = S.pure.h y s) : x = y :=
  Subtype.ext (S.prime.inj (Hodge.ext (MonoidHom.ext h)))

lemma from_base (x : S.jac.dom) :
    ∃ g ∈ S.jac.moves, S.jac.act g S.jac.pt = x := by
  obtain ⟨g,-,hx⟩ := DomainLaws.transitive _ S.jac.pt x
  exact ⟨_,g.property,hx⟩

lemma mj_h (x s) : S.mj (S.jac.h x s) = s.1 * s.2 := by
  obtain ⟨g,hg,rfl⟩ := S.from_base x
  rw [PointedDomain.h_act hg,map_mul,map_mul,map_inv,mul_comm (S.mj g),mul_inv_cancel_right]
  exact (S.mj_L _).trans (S.m_hG s)

omit [Needs] [DomainLaws] in
lemma square_surj (t : ℂˣ) : ∃ a : ℂˣ, a^2 = t := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (t:ℂ) (by decide : 0 < 2)
  refine ⟨Units.mk0 z ?_, Units.ext hz⟩
  rintro rfl
  simp at hz
  exact t.ne_zero hz.symm

lemma P_of_r {x y} (h : S.r x = S.r y) (s) :
    S.P (S.jac.h x s) = S.P (S.jac.h y s) := by
  obtain ⟨t,rfl⟩ : ∃ t, t^2 = s := by
    obtain ⟨a,ha⟩ := square_surj s.1
    obtain ⟨b,hb⟩ := square_surj s.2
    exact ⟨(a,b),Prod.ext ha hb⟩
  obtain ⟨z,hz⟩ := S.q_eq (show S.p (S.jac.h x t) = S.p (S.jac.h y t) by rw [S.p_h,S.p_h,h])
  have hm := congrArg S.m hz
  rw [map_mul,S.m_scal,S.m_P,S.m_P,S.mj_h,S.mj_h] at hm
  rw [map_pow,map_pow,map_pow,map_pow,hz,(S.commute_scal ..).mul_pow, ← map_pow,
    show z^2 = 1 from mul_right_cancel (hm.symm.trans (one_mul _).symm), map_one,one_mul]

lemma lev_exists : ∃ f : S.jac.Hom S.jac, f.φ = S.lev ∧ f.onDom S.jac.pt = S.jac.pt :=
  DomainLaws.hom_mk (m := S.jac) (n := S.jac) S.lev _ _ (fun _ => S.lev_L _) S.jac_inj

def levHom := S.lev_exists.choose
lemma lev_map : S.levHom.φ = S.lev := S.lev_exists.choose_spec.1

lemma lev_d (x s) : S.jac.h (S.levHom.onDom x) s = S.lev (S.jac.h x s) := by
  rw [← S.lev_map]
  exact S.levHom.compat ..

lemma lev_moves {g} (hg : g ∈ S.jac.moves) : S.lev g ∈ S.jac.moves := by
  rw [← S.lev_map]
  exact (DomainLaws.hom_act S.levHom hg).1

/-- Section of the projection, displaying the Levi. -/
def zero (y : S.pure.dom) := S.levHom.onDom (S.r_surj y).choose

lemma zero_r (x) : S.zero (S.r x) = S.levHom.onDom x := by
  refine S.jac_ext (fun s => ?_)
  rw [zero,S.lev_d,S.lev_d,S.lev_eq,S.lev_eq,S.P_of_r (S.r_surj (S.r x)).choose_spec]

lemma zero_base : S.zero S.pure.pt = S.jac.pt := by
  rw [← S.r_base,S.zero_r]
  exact S.lev_exists.choose_spec.2

lemma lev_h (x s) : S.lev (S.jac.h x s) = S.jac.h (S.zero (S.r x)) s := by
  rw [S.zero_r,S.lev_d]

lemma r_zero (y) : S.r (S.zero y) = y := by
  obtain ⟨x,rfl⟩ := S.r_surj y
  exact S.pure_ext fun s => by rw [← S.p_h, ← S.lev_h,S.p_lev,S.p_h]

lemma lev_h_zero (y s) : S.lev (S.jac.h (S.zero y) s) = S.jac.h (S.zero y) s := by
  rw [S.lev_h,S.r_zero]

lemma zero_hol (y) : HolAt S.zero y := by
  obtain ⟨x,rfl⟩ := S.r_surj y
  obtain ⟨a,-,ha,he⟩ := DomainLaws.hom_section S.projHom S.proj_surj x
  apply ((DomainLaws.hom_hol S.levHom _).comp ha).congr
  filter_upwards [he] with y hy
  rw [Function.comp_apply, ← S.zero_r, show S.r (a y) = y from hy]

lemma zero_act {g} (hg : g ∈ S.jac.moves) (y) :
    S.zero (S.pure.act (S.p g) y) = S.jac.act (S.lev g) (S.zero y) := by
  obtain ⟨x,rfl⟩ := S.r_surj y
  rw [← S.r_act hg,S.zero_r,S.zero_r, ← S.lev_map]
  exact (DomainLaws.hom_act S.levHom hg).2 x

lemma zero_lift (y) :
    ∃ g ∈ connectedComponent (1 : S.jac.moves), S.pure.act (S.p g.val) S.pure.pt = y := by
  obtain ⟨x,rfl⟩ := S.r_surj y
  obtain ⟨g,hg,rfl⟩ := DomainLaws.transitive _ S.jac.pt x
  exact ⟨g,hg,by rw [← S.r_base, ← S.r_act g.property]; rfl⟩

lemma zero_diag (y t) : S.jac.h (S.zero y) (t,t) = S.w t := by
  obtain ⟨g,-,rfl⟩ := S.zero_lift y
  rw [S.zero_act g.property,S.zero_base, PointedDomain.h_act (S.lev_moves g.property),S.jac_base,
    S.jacH_diag,S.lev_eq, ← (S.commute_w ..).eq,mul_inv_cancel_right]

omit [Needs] [DomainLaws] in
lemma gal_mul (G : QGrp) (σ a b) : G.gal σ (a*b) = G.gal σ a * G.gal σ b :=
  Subtype.ext (twist_mul ..)

omit [Needs] [DomainLaws] in
lemma gal_inv (G : QGrp) (σ a) : G.gal σ a⁻¹ = (G.gal σ a)⁻¹ :=
  Subtype.ext (twist_inv ..)

lemma zero_real (y) : (S.jac.h (S.zero y)).Real := by
  obtain ⟨g,-,rfl⟩ := S.zero_lift y
  have h := (pts_real_iff _).mp (S.separate_real (S.jac.moves_le g.property)).1
  intro s
  rw [S.zero_act g.property,S.zero_base, PointedDomain.h_act (S.lev_moves g.property),
    PointedDomain.h_act (S.lev_moves g.property),S.jac_base, gal_mul,gal_mul,gal_inv]
  erw [h,S.jacH_real]

lemma w_zero {t : ℂˣ} (ht : 0 < (t:ℂ)) (y) :
    S.jac.act (S.w t) (S.zero y) = S.zero y := by
  simpa only [S.p_w, S.lev_w, PointedDomain.act_one] using (S.zero_act (S.w_moves ht) y).symm

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
