module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.TransporterBounds
public import OAI.AlgebraicGeometry.ZilberPink.Pink.ArithmeticStabilizer
public import OAI.AlgebraicGeometry.ZilberPink.Pink.CommutatorIndex
public import OAI.AlgebraicGeometry.ZilberPink.Pink.CharacterBounds

/-!
# Arithmetic transporter modulo Q-subgroup
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

lemma vle_cover_finite {G X : Type} {Y : Type*} [Group G] {H L : Subgroup G}
    (v : VLe H L) {a : X → G} (h : ∀ x, a x ∈ H) {p : X → Y}
    (e : ∀ g ∈ H, (range fun x : {x | g⁻¹ * a x ∈ L} => p x.val).Finite) :
    (range p).Finite := by
  have := v.finite
  apply (finite_iUnion fun q : H ⧸ L.subgroupOf H => e q.out.val q.out.property).subset
  rintro _ ⟨x,rfl⟩
  let q : H ⧸ L.subgroupOf H := (⟨_,h x⟩ : H)
  have : q.out.val⁻¹ * a x ∈ L :=
    show q.out⁻¹ * ⟨_,h x⟩ ∈ L.subgroupOf H from QuotientGroup.eq.mp q.out_eq
  exact mem_iUnion.mpr ⟨q,⟨x,this⟩,rfl⟩

namespace PointedDomain
variable (m : PointedDomain)

/-- Suppose `γᵢ` transports between compact sets up to a right correction
in derived S. Then it lies in finitely many cosets modulo S times center.
Stated for any test constant on such cosets. -/
theorem arithTransport (K : m.Level) (S : m.P.QSub)
    {X : Type} (a : X → m.P) (ha : ∀ x, a x ∈ m.Gamma K)
    {C D : Set m.dom} (c : IsCompact C) (d : IsCompact D)
    (t : ∀ x, ∃ b ∈ ⁅S.inside,S.inside⁆, b ∈ m.moves ∧
      ∃ u ∈ C, m.act (a x * b) u ∈ D)
    {Y : Type*} (p : X → Y)
    (e : ∀ x y, (∃ s ∈ S.inside, s⁻¹ * ((a x)⁻¹ * a y) ∈ Subgroup.center m.P) → p x = p y) :
    (range p).Finite := by
  obtain ⟨P⟩ := m.P.exists_full
  refine vle_cover_finite ((m.arithmetic K).commensurable.vle.trans
    (m.P.vle_charter.inf P.rep.vle_integral)) ha fun g hg => ?_
  have gm := inv_mem (m.Gamma_moves K hg)
  obtain ⟨_,k,r⟩ := m.transporter P c (d.image (m.cont_act g⁻¹))
  refine (P.rep.push S).finite_mod (fun x => P.rep (g⁻¹ * a x.val)) (fun x => x.property.2) k ?_ _ ?_
  · intro x
    obtain ⟨b,hs,hm,u,hu,hd⟩ := t x.val
    rw [Hom.inside_push,← Subgroup.map_commutator]
    have am := m.Gamma_moves K (ha x.val)
    have bc : b ∈ m.P.charter.inside :=
      m.P.der_le_charter m.D.conn (by
        rw [inside_der,commutator_def]
        exact Subgroup.commutator_mono le_top le_top hs)
    refine ⟨_, ⟨b,hs,rfl⟩, ?_⟩
    rw [← map_mul]
    refine r _ (mul_mem (mul_mem gm am) hm) (mul_mem x.property.1 bc) _ hu ?_
    rw [mul_assoc, act_mul gm (mul_mem am hm)]
    exact ⟨_,hd,rfl⟩
  · intro x y h
    rw [← map_inv,← map_mul,_root_.mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left,
      Hom.mem_push] at h
    obtain ⟨s,hs,he⟩ := h
    exact e _ _ ⟨_,hs,(P.full_center m.D.conn _).mp (by rw [map_mul,map_inv,he,inv_mul_cancel])⟩
