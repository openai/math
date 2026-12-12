module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.Polar
public import OAI.AlgebraicGeometry.ZilberPink.Pink.ComponentAction
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PureSeed
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PureDomainLaws

/-!
# Basic pure geometry and polarization
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set PositiveForms

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexOrder
open OAI.NumberTheory.Transcendence.MumfordTate

lemma Hodge.Align.push {G : QGrp} {h h' : Hodge G} {g : G} (a : Align g h h') :
    h'.F = Spec.push (G.mat g) h.F := by
  funext p
  ext w
  obtain ⟨v,rfl⟩ := (mulVec_surjective_iff_isUnit.mpr g.val.isUnit) w
  exact ⟨fun hv => ⟨_, (a p v).mpr hv,rfl⟩, by
    rintro ⟨z,hz,he⟩; rw [← he]; exact (a p z).mp hz⟩

namespace PointedDomain
variable {m : PointedDomain}

lemma flag_push (g : m.moves) (x : m.dom) :
    m.flag (g • x) = Spec.push (m.movesMat g) (m.flag x) :=
  (Hodge.align_of_conj (h_act g.property x)).push

/-- Invariant rational symmetric form positive after Weil operator. -/
structure Lens (m : PointedDomain) where
  B : m.P.Mat
  rat : IsRationalPoint ℚ B
  symm : Bᵀ = B
  isUnit : IsUnit B
  paired (g : m.P) : Paired B (m.P.mat g)
  pos (x : m.dom) : (B * (m.h x).J).PosDef

namespace Prime
variable (p : m.Prime)
include p

lemma flag_inj : Function.Injective m.flag :=
  fun _ _ e => Subtype.ext (p.inj (m.D.h_inj _ _ e))

lemma seed (x) : (m.h x).PureSeed := Hodge.of_prime _ p x

lemma crest : m.P.AdjointReductive := (p.seed m.pt).crest

lemma nonempty : Nonempty m.P.n := by
  obtain ⟨x,y,h⟩ := p.nontriv.exists_pair_ne
  by_contra! e
  exact h (Subtype.ext (Units.ext (Matrix.ext (fun i => isEmptyElim i))))

lemma real : m.D.plus = m.P.pts ℝ := by
  refine le_antisymm (sup_le le_rfl ?_) le_sup_left
  have h := m.D.drop.le
  rw [m.P.red_iff.mp p.red] at h
  intro g hg
  rw [(QGrp.QSub.mem_bot g).mp (h hg)]
  exact one_mem _

lemma moves_real : m.moves ≤ m.P.pts ℝ := m.moves_le.trans p.real.le

lemma herm (g : m.moves) : (m.P.mat g.val)ᴴ = (m.P.mat g.val)ᵀ :=
  herm_real (congrArg m.P.mat (m.P.real_iff.mp (p.moves_real g.property)))

lemma J_sq (x) : m.h x iDel * m.h x iDel = 1 := by
  rw [← map_mul,iDel_sq,(p.seed x).weight]

lemma lens : Nonempty m.Lens := by
  have a : (m.h m.pt).Alto 0 := fun z => by
    rw [(p.seed m.pt).weight,QGrp.mat_one,neg_zero,zpow_zero,one_smul]
  have mix := m.P.id.coreMixed_of_trivial fun z => by
    have t := m.P.core.inc_mem z
    rwa [m.P.core_inside,p.centerless,Subgroup.mem_bot] at t
  obtain ⟨B,b,h⟩ := ((p.seed m.pt).silver.chrome (p.seed m.pt).frost).polar
    _ (fun _ => rfl) a mix
  rw [p.crest.charter_top] at h
  have paired (g) : Paired B (m.P.mat g) := h g g.property
  refine ⟨⟨B,b.felt.rat,by simpa [sign] using b.felt.parity,b.felt.unit,paired,fun x => ?_⟩⟩
  obtain ⟨g,-,hx⟩ := transitive x m.pt
  have e : (m.h m.pt).J * m.P.mat g.val = m.P.mat g.val * (m.h x).J := by
    rw [← hx]
    change m.P.mat (m.h (m.act g.val x) iDel) * _ = _
    rw [h_act g.property, ← m.P.mat_mul,inv_mul_cancel_right]
    rfl
  have t := b.felt.pos.conjTranspose_mul_mul_same
    (B := m.P.mat g.val) (mulVec_injective_iff_isUnit.mpr g.val.val.isUnit)
  rw [p.herm g, mul_assoc,mul_assoc,e, ← mul_assoc B, ← mul_assoc, ← mul_assoc,paired g.val] at t
  exact t
