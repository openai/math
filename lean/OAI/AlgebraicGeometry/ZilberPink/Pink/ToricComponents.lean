module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.EllipticNeighborhood
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PositiveGroup
public import OAI.AlgebraicGeometry.ZilberPink.Pink.LieSubquotientLog
public import OAI.AlgebraicGeometry.ZilberPink.Pink.Levi
import OAI.NumberTheory.Transcendence.Shared.Grid.Matrix

/-!
# Toward a toric point in every component; mixed.
Conjugate h into a rational Levi; uniqueness modulo U by the
negative types. `ex_nil` one-line computation adapted from
IteratedPeriods.MonodromyLogarithm and MumfordTate.Spec.VMonodromy.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : QGrp} {U : G.QSub}

namespace QGrp

lemma ex_nil (X : G.lie) (n : IsNilpotent X.val) :
    (G.ex X).val = nilExp X.val :=
  Units.ext ((G.mat_ex X).trans ((Grid.exp_of_pow_zero ℚ
    (isNilpotent_iff_pow_card.mp n)).trans (nilExp_val_sum n).symm))

lemma QSub.Drop.ex_log (d : U.Drop) (x) : G.ex (d.log x) = U.inc x :=
  Subtype.ext ((ex_nil _ (isNilpotent_nilLog (d.unip' x))).trans (nilExp_nilLog (d.unip' x)))

lemma QSub.Drop.warm_real_mod (d : U.Drop) {g : G} (hg : g ∈ G.unipRad.inside)
    {H : QGrp} {q : G.Hom H} (hq : q.QuotientBy U.sub) (h : q g ∈ H.pts ℝ) :
    g ∈ warm U.plus := by
  obtain ⟨x,rfl⟩ := (G.unipRad.mem_iff _).mp hg
  rw [← G.rind_drop.ex_log]
  apply d.steam.heated.ex
  rw [U.mem_steamL, ← hq.d_eq_zero,map_sub,sub_eq_zero]
  change _ = q.d (G.lieGal cc _)
  rw [← G.rind_drop.log_gal]
  apply Subtype.ext
  rw [G.rind_drop.d_log,G.rind_drop.d_log,G.unipRad.inc.gal,q.gal,H.real_iff.mp h]

end QGrp

namespace Hodge.WeightReality

open QGrp
variable {h : Hodge G} (v : h.WeightReality U)
include v

lemma rind_rustle : G.unipRad.skin ≤ h.rustle := by
  rw [← v.middle]
  exact fun _ hx => h.adj.internal.proj_eq_zero_of_mem_part hx (by decide)

lemma rind_eq {x y : G} (hx : x ∈ G.unipRad.inside) (hy : y ∈ G.unipRad.inside)
    (e : x * h score * x⁻¹ = y * h score * y⁻¹) : x = y := by
  obtain ⟨a,ea⟩ := (G.unipRad.mem_iff _).mp (mul_mem (inv_mem hx) hy)
  have k : h score * G.unipRad.inc a * (h score)⁻¹ = G.unipRad.inc a := by
    rw [ea]
    calc
      _ = x⁻¹ * (x * h score * x⁻¹) * y * (h score)⁻¹ := by group
      _ = _ := by rw [e]; group
  have z : G.rind_drop.log a = 0 :=
    Submodule.disjoint_def.mp h.rustle_disjoint _
      (v.rind_rustle (G.rind_drop.log_mem a)) ((h.axis_zero v.shape.types _).mp
        (sub_eq_zero.mpr (G.rind_drop.log_conj _ k)))
  rw [← G.rind_drop.ex_log,z,G.ex_zero] at ea
  exact inv_mul_eq_one.mp ea.symm

lemma rind_warm {g : G} (hg : g ∈ G.unipRad.inside)
    (he : g * h score * g⁻¹ ∈ U.plus) : g ∈ warm U.plus := by
  obtain ⟨H,q,hq⟩ := v.drop.normal.quotient
  apply v.drop.warm_real_mod hg hq
  have ht := H.real_iff.mp (Hom.real_of_plus hq.ker.ge (v.mem_plus score score_real))
  have ht' := H.real_iff.mp (Hom.real_of_plus hq.ker.ge he)
  simp only [map_mul, map_inv, gal_mul, gal_inv, ht] at ht'
  rw [H.real_iff]
  have hw : q g ∈ H.unipRad.inside := by
    rw [← q.push_rind hq.1,q.inside_push]
    exact ⟨_,hg,rfl⟩
  exact (v.push (k := h.map q) q (fun _ => rfl) hq.1).rind_eq
    ((H.unipRad.gal_mem _ _).mpr hw) hw ht'

lemma vernal :
    ∃ (T : G.QSub), T.group.Tor ∧
      ∃ g ∈ warm U.plus, ∀ t, g * h t * g⁻¹ ∈ T.inside := by
  obtain ⟨L,l⟩ := G.levi
  obtain ⟨p,b,q⟩ := QSub.Levi.projection l
  have s := (v.push (k := h.map p) p (fun _ => rfl) q.1).silver l.reductive
  obtain ⟨x,hx,ex⟩ := G.theory.conj_into_levi l
    h.regular_rep.zClosed_monoidHom_range (by rintro _ ⟨t,rfl⟩; exact (h t).property)
    ((diagonalizable_units.prod diagonalizable_units).range_GL _ h.regular_rep).reductive
  let g : G := ⟨x,G.unipRad.le hx⟩
  have e (t) : g * h t * g⁻¹ = L.inc (p (h t)) := by
    obtain ⟨u,hu⟩ := (L.mem_iff (g * h t * g⁻¹)).mp (ex _ ⟨t,rfl⟩)
    have ep := congrArg p.hom hu
    rw [b, map_mul,map_mul,map_inv,(q.2 g).mpr hx,one_mul,inv_one,mul_one] at ep
    rw [← ep,hu]
  have hg : g ∈ warm U.plus := by
    apply v.rind_warm hx
    rw [e]
    apply U.real_le_plus
    exact L.inc.mem_pts (Hom.real_of_plus (v.drop.le.trans q.ker.ge)
      (v.mem_plus score score_real))
  obtain ⟨T,a,-,y,hy,m⟩ := s.may
  have hy' : L.inc y ∈ warm U.plus :=
    warm_map L.inc.hom L.inc.continuous
      (T := U.plus) (fun _ h => U.real_le_plus (L.inc.mem_pts h)) hy
  refine ⟨L.inc.push T, (L.inc.comp T.inc).tor_im a, L.inc y * g, mul_mem hy' hg, fun t => ?_⟩
  rw [L.inc.inside_push]
  refine ⟨_,m t,?_⟩
  change L.inc (y * p (h t) * y⁻¹) = _
  rw [map_mul,map_mul,map_inv,← e]
  group
