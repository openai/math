module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.LieSubquotientRep
import OAI.NumberTheory.Transcendence.Groups.Structure.Levi

/-!
# Logarithm on a radical plate
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Multiplicative

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp
variable {G H : QGrp} {T S : G.QSub}

attribute [local instance] LieTheory.assemblyStep

namespace QSub.Drop
variable (d : T.Drop)

lemma unip' (x : T.group) (d : T.Drop) : IsUnip (T.inc x).val := d.unip x.property

/-- Log in Lie G. -/
def log (x : T.group) : G.lie :=
  ⟨nilLog (T.inc x).val, G.closed.nilLog_mem (T.inc x).property (d.unip' x)⟩

lemma log_mem (x) : d.log x ∈ T.skin :=
  T.closed.nilLog_mem x.property (d.unip' x)

lemma log_gal (σ) (x) :
    d.log (T.group.gal σ x) = G.lieGal σ (d.log x) :=
  Subtype.ext (twist_nilLog ..).symm

lemma log_regular : VRegular d.log :=
  VRegular.of_map G.inLie Subtype.val_injective
    (T.inc.regular_rep.toNilLog.vMatrix)

lemma d_log (f : G.Hom H) (x) :
    (f.d (d.log x)).val = nilLog (f (T.inc x)).val :=
  G.closed.lieMap_nilLog _ f.regular _ (d.unip' x)

lemma log_conj (g : G) {x y} (e : g * T.inc x * g⁻¹ = T.inc y) :
    d.log y = G.ad g (d.log x) := by
  apply Subtype.ext
  rw [G.ad_val]
  change nilLog (T.inc y).val = _
  rw [← e]; exact nilLog_conj ..

lemma log_skin (x) : d.log x ∈ S.skin ↔ T.inc x ∈ S.inside :=
  S.group.api.nilLog_mem_iff (d.unip' x)

lemma log_surj {X} (hX : X ∈ T.skin) : ∃ x, d.log x = X := by
  obtain ⟨x,hx⟩ := (T.closed.lieMore.logEquiv d.unip).surjective ⟨X.val,hX⟩
  have ez := congrArg Subtype.val hx; exact ⟨x,Subtype.ext ez⟩

end QSub.Drop

namespace LieSubquotient

structure RadicalTrivial (p : LieSubquotient T S) : Prop where
  drop : T.Drop
  kernel : G.unipRad ≤ p.rep.kernel

namespace RadicalTrivial
variable {p : LieSubquotient T S} (l : p.RadicalTrivial)

include l in
lemma comm {q : G.Hom H} (hq : q.QuotientBy S.sub) (x y : T.group) :
    Commute (q (T.inc x)) (q (T.inc y)) := by
  let d := l.drop
  let z := x*y*x⁻¹
  have ez : T.inc x * T.inc y * (T.inc x)⁻¹ = T.inc z := by simp [z]
  have h : d.log z - d.log y ∈ S.skin := by
    have hx := (p.rep.mem_kernel _).mp (l.kernel (d.le (T.inc_mem x)))
    rw [← p.ker (sub_mem (d.log_mem _) (d.log_mem _)),map_sub,sub_eq_zero,d.log_conj _ ez]
    exact (p.rep_eq_one _).mp hx _ (d.log_mem _)
  rw [← hq.d_eq_zero,map_sub,sub_eq_zero] at h
  have u (w) : IsUnip (q (T.inc w)).val :=
    G.closed.map_isUnip _ q.regular_rep (d.unip' w)
  have e : q (T.inc z) = q (T.inc y) := by
    apply Subtype.ext
    rw [← nilExp_nilLog (u z),← nilExp_nilLog (u y),← d.d_log,← d.d_log,h]
  rw [← ez,map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul] at e
  exact e

lemma π_log_mul (x y) :
    p.π (l.drop.log (x*y)) = p.π (l.drop.log x) + p.π (l.drop.log y) := by
  obtain ⟨R,q,hq⟩ := p.lower.quotient
  have u (w) : IsUnip (q (T.inc w)).val :=
    G.closed.map_isUnip _ q.regular_rep (l.drop.unip' w)
  rw [← map_add,← sub_eq_zero,← map_sub]
  apply p.π_zero
  rw [← hq.d_eq_zero,map_sub,map_add,sub_eq_zero]
  apply Subtype.ext
  change _ = (_:R.lie).val + (_:R.lie).val
  rw [l.drop.d_log,l.drop.d_log,l.drop.d_log,map_mul,map_mul]
  exact nilLog_mul (u _) (u _) ((l.comm hq x y).map R.std)

/-- The resulting logarithm onto the vector group. -/
def onto : T.group →* Multiplicative p.V :=
  MonoidHom.mk' (fun x => ofAdd (p.π (l.drop.log x))) (by
    intros; rw [l.π_log_mul,ofAdd_add])

lemma regular : Regular l.onto :=
  regular_ofAdd.comp (vRegular_pi_complex.mp (l.drop.log_regular.map p.π))

lemma kernel_onto (x) : l.onto x = 1 ↔ T.inc x ∈ S.inside :=
  (p.ker (l.drop.log_mem x)).trans (l.drop.log_skin x)

lemma gal (σ x) : l.onto (T.group.gal σ x) = twist σ (l.onto x) := by
  change ofAdd (p.π (l.drop.log _)) = _
  rw [l.drop.log_gal,p.π_gal]; rfl

lemma surj : Function.Surjective l.onto := by
  intro v
  obtain ⟨x,hx⟩ := l.drop.log_surj (p.mem v.toAdd)
  exact ⟨x, by change ofAdd (p.π (l.drop.log x)) = v; rw [hx,p.π_lift]; rfl⟩
