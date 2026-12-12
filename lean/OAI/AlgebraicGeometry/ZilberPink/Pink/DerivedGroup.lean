module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.CharacterKernel
import OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura.Adjoint

/-!
# Derived subgroup and isogeny decomposition
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp

variable (G : QGrp) {H : QGrp} (hc : G.Conn)

/-- Derived subgroup of connected group. -/
abbrev der (hc : G.Conn) : G.QSub where
  sub := ⁅G.sub,G.sub⁆
  closed := G.closed.commutator hc _
  rational := G.rational.commutator G.rational
  le := G.sub.commutator_le_self

lemma conn_der : (G.der hc).Conn := ZConnected.commutator hc _

lemma normal_der : (G.der hc).Normal := Subgroup.normalizer_commutator_ge_left _ _

lemma inside_der : (G.der hc).inside = commutator G := by
  apply Subgroup.ext
  intro x
  change x.val ∈ ⁅G.sub,G.sub⁆ ↔ _
  rw [← G.sub.map_subtype_commutator]
  exact ⟨by rintro ⟨y,h,e⟩; rwa [← show y = x from Subtype.ext e], fun h => ⟨x,h,rfl⟩⟩

open scoped commutatorElement in
lemma der_le_charter : G.der hc ≤ G.charter := by
  refine le_charter (G.conn_der hc) fun χ => ?_
  rw [G.inside_der hc]
  change commutator G ≤ χ.hom.ker
  rw [commutator_def,Subgroup.commutator_le]
  intro x _ y _
  rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
  exact (torus_gm.comm ..).eq

lemma commute_core {g} (hg : g ∈ G.core.inside) (x : G) : Commute g x := by
  rw [G.core_inside,Subgroup.mem_center_iff] at hg
  exact (hg x).symm

def coreDer : (G.core.group.pair (G.der hc).group).Hom G :=
  G.core.inc.merge (G.der hc).inc fun z _ => G.commute_core (G.core.inc_mem z) _

lemma coreDer_apply (p) :
    G.coreDer hc p = G.core.inc (fst p) * (G.der hc).inc (snd p) := rfl

section Red
variable (hr : G.Red)
include hr

lemma surj_coreDer : Function.Surjective (G.coreDer hc) := by
  refine Hom.surj_merge _ _ _ fun x => ?_
  obtain ⟨z,hz,y,hy,e⟩ := center_commutator hc hr x
  rw [← G.core_inside,G.core.mem_iff] at hz
  rw [← G.inside_der hc,(G.der hc).mem_iff] at hy
  obtain ⟨u,rfl⟩ := hz
  obtain ⟨v,rfl⟩ := hy
  exact ⟨u,v,e⟩

lemma finite_core_inter_der :
    ((G.core.inside : Set G) ∩ (G.der hc).inside).Finite := by
  have h := (OAI.NumberTheory.Transcendence.MixedTate.Jets.QRed.finite_center_der ⟨G.closed,G.rational,hc,hr⟩).preimage
    (Subtype.val_injective (p := (· ∈ G.sub))).injOn
  exact h

lemma finite_coreDer : Finite (G.coreDer hc).hom.ker := by
  refine Hom.finite_merge _ _ _ G.core.injective (G.der hc).injective ?_
  rw [G.core.range,(G.der hc).range]
  exact G.finite_core_inter_der hc hr

lemma charter_decomp (x) :
    x ∈ G.charter.inside ↔ ∃ z ∈ G.core.group.charter.inside, ∃ y,
      G.core.inc z * (G.der hc).inc y = x := by
  constructor
  · intro hx
    rw [← (G.coreDer hc).push_charter (G.surj_coreDer hc hr) (G.finite_coreDer hc hr),
      charter_pair,Hom.mem_push] at hx
    obtain ⟨p,hp,rfl⟩ := hx
    exact ⟨fst p,((QSub.mem_cross ..).mp hp).1,snd p,rfl⟩
  · rintro ⟨z,hz,y,rfl⟩
    exact mul_mem (G.core.inc.charter_mem hz) (G.der_le_charter hc ((G.der hc).inc_mem _))

variable {G} {a : G.Hom H}

lemma Hom.Adjoint.surj_der (ha : a.Adjoint) :
    Function.Surjective (a.comp (G.der hc).inc) := by
  intro b
  obtain ⟨x,rfl⟩ := ha.1 b
  obtain ⟨p,rfl⟩ := G.surj_coreDer hc hr x
  rw [G.coreDer_apply,map_mul,((a.adjoint_iff.mp ha).2 _).mpr (G.core.inc_mem _),one_mul]
  exact ⟨snd p,rfl⟩

lemma Hom.Adjoint.finite_der (ha : a.Adjoint) :
    Finite (a.comp (G.der hc).inc).hom.ker := by
  change ((a.comp (G.der hc).inc).hom.ker : Set (G.der hc).group).Finite
  exact ((G.finite_core_inter_der hc hr).preimage (G.der hc).injective.injOn).subset
    fun x hx => ⟨((a.adjoint_iff.mp ha).2 _).mp hx,(G.der hc).inc_mem x⟩

end Red

lemma AdjointReductive.der_top {G : QGrp} (cg : G.AdjointReductive) : G.der cg.conn = ⊤ := by
  refine top_unique fun x _ => ?_
  rw [G.inside_der]
  obtain ⟨z,hz,y,hy,rfl⟩ := center_commutator cg.conn cg.red x
  rw [cg.centerless,Subgroup.mem_bot] at hz
  rwa [hz,one_mul]

lemma AdjointReductive.charter_top {G : QGrp} (cg : G.AdjointReductive) : G.charter = ⊤ :=
  top_unique <| cg.der_top ▸ G.der_le_charter cg.conn
