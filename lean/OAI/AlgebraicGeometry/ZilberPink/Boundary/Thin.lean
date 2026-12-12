module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Region
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Field
import OAI.AlgebraicGeometry.ZilberPink.Boundary.Dependence
import OAI.AlgebraicGeometry.ZilberPink.AG.QPt
import OAI.NumberTheory.Transcendence.Groups.Group.Image

/-!
# Thin pairs and relations

Thin pairs on domains:
* small to big along arcs (proved via block group)
* small to Jacobi along rational translates of zero section
* Jacobi to itself along the central line

Thus we have countably many algebraic relations covering the corresponding
pairs in quotients, with fiber dimension bounds respectively:
* one
* zero
* one (zero in case of rational translation)

Deduce the desired transcendence bound for arcs.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)
open scoped QGrp

lemma thin_zero {D A B : QGrp} (f : D.Hom A) (g : D.Hom B)
    (ker : ∀ a, f a = 1 → ∀ d, Commute a d)
    {h : Hodge A} {h' : Hodge B} (lift : ∀ s, ∃ d, f d = h s ∧ g d = h' s) :
    Thin h h' 0 := by
  let F := f.hom.prod g.hom
  refine ⟨F.range,(f.regular.prodMk g.regular).zClosed_monoidHom_range,
    ?_,fun s => ?_,fun b hb => ?_⟩
  · rintro σ a b ⟨d,hd⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hd
    exact ⟨D.gal σ d, Prod.ext (f.gal ..) (g.gal ..)⟩
  · obtain ⟨d,he,he'⟩ := lift s
    exact ⟨_,Prod.ext he he'⟩
  · obtain ⟨⟨a,ha⟩,hn,hc⟩ := hb
    obtain ⟨he,rfl⟩ := Prod.mk.inj ha
    obtain ⟨d,-,hd⟩ := lift (two,1)
    change h' (two,1) * g a * (h' (two,1))⁻¹ = g a ^ 2 at hc
    rw [← hd, ((ker _ he d).symm.map g.hom).eq,mul_inv_cancel_right,sq] at hc
    exact (hn (mul_left_cancel (hc.symm.trans (mul_one _).symm))).elim

def inner {G : QGrp} {a : G} (ha : a ∈ G.pts ℚ) : G.Hom G where
  hom := (MulAut.conj a).toMonoidHom
  regular := (regular_const.mul regular_id).mul regular_const
  gal σ g := by
    change _ = G.gal σ (a*g*a⁻¹)
    rw [gal_mul,gal_mul,gal_inv, QGrp.mem_pts_iff.mp ha σ (.rat _)]
    rfl

lemma thin_act {m : PointedDomain} {a} (ha : a ∈ m.moves) (hr : a ∈ m.P.pts ℚ) (x) :
    Thin (m.h x) (m.h (m.act a x)) 0 :=
  thin_zero m.P.id (inner hr)
    (by rintro b (rfl : b = 1); simp)
    (fun s => ⟨_,rfl,(PointedDomain.h_act ha x s).symm⟩)

/-- Pairs identical modulo the central line. -/
def linePairs : Subgroup (S.J × S.J) where
  carrier := {p | ∃ z, p.2 = S.u z * p.1}
  one_mem' := ⟨0,by rw [S.u_zero,one_mul]; rfl⟩
  mul_mem' := by
    rintro ⟨a,b⟩ ⟨a',b'⟩ ⟨z,(rfl : b = S.u z * a)⟩ ⟨t,(rfl : b' = S.u t * a')⟩
    refine ⟨z + S.mj a * t, ?_⟩
    simp only [Prod.fst_mul,Prod.snd_mul,S.u_add, ← S.conj_u]
    group
  inv_mem' := by
    rintro ⟨a,b⟩ ⟨z,(rfl : b = S.u z * a)⟩
    have e : (S.u z)⁻¹ = S.u (-z) := inv_eq_of_mul_eq_one_right (by rw [← S.u_add,
      add_neg_cancel,S.u_zero])
    refine ⟨S.mj a⁻¹ * (-z), ?_⟩
    simp only [Prod.fst_inv,Prod.snd_inv, ← S.conj_u, ← e]
    group

lemma line_iff (a b) : (a,b) ∈ S.linePairs ↔ ∃ z, b = S.u z * a := Iff.rfl

lemma line_closed : ZClosed (S.linePairs : Set (S.J × S.J)) := by
  have e : (S.linePairs : Set (S.J × S.J)) =
      (fun p => (p.2 * p.1⁻¹).val) ⁻¹' (S.U : Set (GL (Three n) ℂ)) := by
    refine Set.ext (fun ⟨a,b⟩ => ?_)
    rw [SetLike.mem_coe,S.line_iff, mem_preimage,SetLike.mem_coe,S.mem_U]
    exact exists_congr fun _ => (eq_mul_inv_iff_mul_eq.trans eq_comm).symm
  rw [e]
  exact S.U_closed.preimage (regular_snd.mul regular_fst.inv).subtype_val

lemma line_gal (σ a b) (h : (a,b) ∈ S.linePairs) :
    (S.J.gal σ a,S.J.gal σ b) ∈ S.linePairs := by
  rw [S.line_iff] at h ⊢
  obtain ⟨z,rfl⟩ := h
  exact ⟨σ z,by rw [gal_mul,S.u_gal]⟩

lemma line_nontriv {b} (h : (1,b) ∈ S.linePairs) (hn : b ≠ 1) : ∃ z ≠ 0, b = S.u z := by
  obtain ⟨z,e⟩ := (S.line_iff ..).mp h
  rw [mul_one] at e
  exact ⟨z, by rintro rfl; rw [e,S.u_zero] at hn; contradiction,e⟩

variable [Needs] [DomainLaws]

lemma thin_u (z x) : Thin (S.jac.h x) (S.jac.h (S.jac.act (S.u z) x)) 1 := by
  refine ⟨S.linePairs,S.line_closed,S.line_gal,fun s => ?_,fun b hb => ⟨rfl,fun b' hb' => ?_⟩⟩
  · rw [PointedDomain.h_act (S.u_moves _)]
    have hu : (1,S.u z) ∈ S.linePairs := (S.line_iff ..).mpr ⟨_,(mul_one _).symm⟩
    have hx : (S.jac.h x s,S.jac.h x s) ∈ S.linePairs :=
      (S.line_iff ..).mpr ⟨0,by rw [S.u_zero,one_mul]⟩
    simpa using mul_mem (mul_mem hu hx) (inv_mem hu)
  · obtain ⟨p,hp,rfl⟩ := S.line_nontriv hb.1 hb.2.1
    obtain ⟨q,hq,rfl⟩ := S.line_nontriv hb'.1 hb'.2.1
    exact ⟨Units.mk0 (q/p) (div_ne_zero hq hp),
      by rw [S.conj_u,S.mj_h]; simp [hp]⟩

lemma thin_step (k z x) :
    Thin (S.jac.h x) (S.jac.h (S.jac.act (S.step k z) x)) 1 := S.thin_u _ _

lemma thin_step_rat (k) (z : ℚ) (x) :
    Thin (S.jac.h x) (S.jac.h (S.jac.act (S.step k z) x)) 0 := by
  apply thin_act (S.step_moves ..)
  exact (QGrp.mem_pts_iff (G := S.J)).mpr fun σ _ => by rw [← S.step_gal,map_ratCast]

lemma thin_section {a} (ha : a ∈ S.jac.moves) (hr : a ∈ S.J.pts ℚ) (y) :
    Thin (S.pure.h y) (S.jac.h (S.jac.act a (S.zero y))) 0 := by
  refine thin_zero S.q ((inner hr).comp S.L) ?_ (fun s => ?_)
  · intro b hb g
    obtain ⟨t,rfl⟩ := (S.q_one _).mp hb
    exact S.commute_scal ..
  refine ⟨S.P (S.jac.h (S.zero y) s), ?_, ?_⟩
  · rw [← S.p_eq,S.p_h,S.r_zero]
  · rw [PointedDomain.h_act ha]
    change (show S.J from a) * S.lev _ * (show S.J from a)⁻¹ = _
    rw [S.lev_h_zero]

open AG

omit [DomainLaws] in
lemma dep {s : System} {A B : PointedDomain} {K : A.Level} {L : B.Level} (hk : A.IntegralNeat K) (hl : B.IntegralNeat L)
    [QForm (A.Base s K)] [QForm (B.Base s L)]
    (ha : ∀ x : A.Base s K, A.CM x → QPt x)
    (hb : ∀ x : B.Base s L, B.CM x → QPt x)
    {x y d} (h : Thin (A.h x) (B.h y) d) :
    FldDep (A.proj s K x) (B.proj s L y) d := by
  obtain ⟨_, -, rel, cover⟩ := Needs.relations s hk hl d
  obtain ⟨Z,hZ,m⟩ := cover x y h
  obtain ⟨-,k,e⟩ := rel Z hZ
  have c : Defined Z := by
    rw [e]
    exact (defined_of_qpt fun _ p => qpt_prod_iff.mpr ⟨ha _ p.2.1,hb _ p.2.2⟩).zcl
  exact c.fldDep m (k _)

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
