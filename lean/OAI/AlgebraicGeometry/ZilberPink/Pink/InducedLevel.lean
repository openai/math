module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.AdelicMaps
import OAI.NumberTheory.Transcendence.Groups.NeatLevels
import Mathlib.Algebra.Pointwise.Stabilizer

/-!
# Small and induced levels.

Use `OAI.NumberTheory.Transcendence.Groups.Arith` levels. Thickening lemma via stabilizer
(cf. `OAI.NumberTheory.Transcendence.Modularity.Aut.Sm.Basic`).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp

variable {G H : QGrp}

lemma Level.co (K : G.Level) : K.val.IsCO := ⟨K.property.1,K.property.2⟩

lemma Level.nhds (K : G.Level) : (K.val : Set G.af) ∈ 𝓝 1 := K.co.nhds

def Level.inf (K L : G.Level) : G.Level :=
  ⟨K.val ⊓ L.val, (K.co.inf L.co).1, (K.co.inf L.co).2⟩

/-- Intersect with preimage. -/
def Level.cut (K : G.Level) (f : G.Hom H) (L : H.Level) : G.Level :=
  ⟨K.val ⊓ L.val.comap f.afHom,
    let h := K.co.of_le (L := K.val ⊓ L.val.comap f.afHom)
      (K.co.2.inter (L.co.2.preimage f.continuous_af)) inf_le_left
    ⟨h.1,h.2⟩⟩

lemma exists_small_neat {U : Set G.af} (hU : U ∈ 𝓝 1) :
    ∃ K : G.Level, DefinedOver.LevelNeat K.val ∧ (K.val : Set G.af) ⊆ U := by
  obtain ⟨K,hK,hN,h⟩ := G.rational.exists_stronglyNeatLevel_subset ⟨2,Nat.prime_two⟩ hU
  exact ⟨⟨K,hK⟩, hN.levelNeat,h⟩

lemma exists_small {U : Set G.af} (hU : U ∈ 𝓝 1) :
    ∃ K : G.Level, (K.val : Set G.af) ⊆ U := by
  obtain ⟨K,-,h⟩ := exists_small_neat hU
  exact ⟨K,h⟩

instance (G : QGrp) : Nonempty G.Level :=
  ⟨(exists_small univ_mem).choose⟩

open scoped Pointwise
open MulAction

/-- Thicken a compact subgroup. -/
lemma thicken (C : Subgroup G.af) (hc : IsCompact (C : Set G.af)) {U : Set G.af}
    (ho : IsOpen U) (hu : (C : Set G.af) ⊆ U) :
    ∃ K : G.Level, C ≤ K.val ∧ (K.val : Set G.af) ⊆ U := by
  -- Small level times C sits in U.
  have he : ∀ᶠ g in 𝓝 1, ∀ c ∈ C, c * g ∈ U := by
    apply hc.eventually_forall_of_forall_eventually
    intro c h
    exact (continuous_snd.mul continuous_fst).continuousAt.eventually
      (ho.mem_nhds (by simpa using hu h))
  obtain ⟨L,hL⟩ := exists_small he
  let T := (C : Set G.af) * (L.val : Set G.af)
  have tc : IsCompact T := hc.mul L.property.1
  have top : IsOpen T := L.property.2.mul_left
  have tu : T ⊆ U := by
    rintro _ ⟨c,hc,g,hg,rfl⟩
    exact hL hg c hc

  let K := stabilizer G.af T
  have kt : (K : Set G.af) ⊆ T := by
    have ht : (1 : G.af) ∈ T := ⟨1,one_mem _,1,one_mem _,one_mul 1⟩
    intro g hg
    simpa only [smul_eq_mul, mul_one] using (mem_stabilizer_set.mp hg 1).mpr ht
  have hk {g} (h : ∀ t ∈ T, g * t ∈ T) (i : ∀ t ∈ T, g⁻¹ * t ∈ T) : g ∈ K :=
    mem_stabilizer_set.mpr fun t => ⟨fun e => by simpa using i (g*t) e, h t⟩
  have ko : IsOpen (K : Set G.af) := by
    have ht : ∀ᶠ g in 𝓝 1, ∀ t ∈ T, g * t ∈ T := by
      apply tc.eventually_forall_of_forall_eventually
      intro t h
      exact (continuous_fst.mul continuous_snd).continuousAt.eventually (top.mem_nhds (by simpa))
    have hi : Tendsto Inv.inv (𝓝 (1 : G.af)) (𝓝 1) := by
      simpa using continuous_inv.tendsto (1 : G.af)
    exact K.isOpen_of_mem_nhds ((ht.and (hi.eventually ht)).mono fun _ h => hk h.1 h.2)
  have kc := tc.of_isClosed_subset (K.isClosed_of_isOpen ko) kt
  have h {g} (hg : g ∈ C) : ∀ t ∈ T, g * t ∈ T := by
    rintro _ ⟨c,hc,l,hl,rfl⟩
    exact ⟨_,C.mul_mem hg hc,_,hl,mul_assoc ..⟩
  exact ⟨⟨K,kc,ko⟩,fun g hg => hk (h hg) (h (C.inv_mem hg)),kt.trans tu⟩

/-- Realize a level as preimage, under a closed embedding. -/
lemma Hom.exists_cut (f : G.Hom H) (hf : Function.Injective f)
    (K : G.Level) (L : H.Level) (h : ∀ k ∈ K.val, f.af k ∈ L.val) :
    ∃ T : H.Level, T.val ≤ L.val ∧ ∀ g, g ∈ K.val ↔ f.af g ∈ T.val := by
  obtain ⟨u,ho,hu⟩ := (f.isEmbedding_af hf).isInducing.isOpen_iff.mp K.property.2
  obtain ⟨T,hT,t⟩ := thicken (K.val.map f.afHom)
    (K.property.1.image f.continuous_af) (L.property.2.inter ho)
    (by
      rintro _ ⟨k,hk,rfl⟩
      exact ⟨h _ hk, hu.ge hk⟩)
  exact ⟨T, fun _ hg => (t hg).1, fun g =>
    ⟨fun hg => hT ⟨g,hg,rfl⟩, fun hg => hu.le (t hg).2⟩⟩
