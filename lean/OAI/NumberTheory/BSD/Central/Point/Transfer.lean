module
public import OAI.NumberTheory.BSD.Central.Point.RegularOps
import OAI.NumberTheory.BSD.Central.Point.ChartRigid

/-!
# Transfer of simultaneous specialization to good points
-/

public section

namespace OAI.NumberTheory.BSD.AC.Point.Good

open ShaFiniteness Stage Obj Function

variable {A : AC} [A.Tensor] {ι : Type*} {v : ι → A.Place} {P : A.Point}
    (hp : P.Good v)

include hp

theorem spec_sup (B : A.Bundle) (U V : B.Cut)
    (h : ∀ i t, 0 < t →
      (v i).spec t B (U ⊔ V) = (v i).spec t B U ⊔ (v i).spec t B V) :
    P.spec B (U ⊔ V) = P.spec B U ⊔ P.spec B V :=
  (hp B U V (fun i t ht => (h i t ht).symm)).spec_sup

theorem spec_inf (B : A.Bundle) (U V : B.Cut)
    (h : ∀ i t, 0 < t →
      (v i).spec t B (U ⊓ V) = (v i).spec t B U ⊓ (v i).spec t B V) :
    P.spec B (U ⊓ V) = P.spec B U ⊓ P.spec B V :=
  (hp B U V (fun i t ht => (((v i).chart t).rigid_iff_inf B U V).mpr (h i t ht))).spec_inf

variable {B D : A.Bundle}

section Sync
variable {f : B.fiber ⟶ₒ D.fiber} {g : P.obj B ⟶ₒ P.obj D} (hs : P.Sync B D f g)
include hs

theorem spec_map_sup_sync (U : B.Cut) (V : D.Cut)
    (h : ∀ i t, 0 < t → ∃ g, (v i).Sync t B D f g ∧
      (v i).spec t D (f.map U ⊔ V) = g.map ((v i).spec t B U) ⊔ (v i).spec t D V) :
    P.spec D (f.map U ⊔ V) = g.map (P.spec B U) ⊔ P.spec D V := by
  apply (hs.rigid_iff_spec_map_sup U V).mp
  apply hp
  intro i t ht
  obtain ⟨c, hc, h'⟩ := h i t ht
  exact (hc.rigid_iff_spec_map_sup U V).mpr h'

theorem spec_inf_comap_sync (U : B.Cut) (V : D.Cut)
    (h : ∀ i t, 0 < t → ∃ g, (v i).Sync t B D f g ∧
      (v i).spec t B (U ⊓ f.comap V) = (v i).spec t B U ⊓ g.comap ((v i).spec t D V)) :
    P.spec B (U ⊓ f.comap V) = P.spec B U ⊓ g.comap (P.spec D V) := by
  apply (hs.rigid_iff_spec_inf_comap U V).mp
  apply hp
  intro i t ht
  obtain ⟨c, hc, h'⟩ := h i t ht
  exact (hc.rigid_iff_spec_inf_comap U V).mpr h'

theorem spec_map_sync (U : B.Cut)
    (h : ∀ i t, 0 < t → ∃ g, (v i).Sync t B D f g ∧
      (v i).spec t D (f.map U) = g.map ((v i).spec t B U)) :
    P.spec D (f.map U) = g.map (P.spec B U) := by
  have e := hp.spec_map_sup_sync hs U ⊥ (by
    intro i t ht
    obtain ⟨c, hc, h'⟩ := h i t ht
    refine ⟨c, hc, ?_⟩
    have z : (v i).spec t D ⊥ = ⊥ := ((v i).chart t).spec_bot D
    simpa only [sup_bot_eq, z] using h')
  simpa only [sup_bot_eq, P.spec_bot] using e

theorem spec_comap_sync (V : D.Cut)
    (h : ∀ i t, 0 < t → ∃ g, (v i).Sync t B D f g ∧
      (v i).spec t B (f.comap V) = g.comap ((v i).spec t D V)) :
    P.spec B (f.comap V) = g.comap (P.spec D V) := by
  have e := hp.spec_inf_comap_sync hs ⊤ V (by
    intro i t ht
    obtain ⟨c, hc, h'⟩ := h i t ht
    refine ⟨c, hc, ?_⟩
    have z : (v i).spec t B ⊤ = ⊤ := ((v i).chart t).spec_top B
    simpa only [top_inf_eq, z] using h')
  simpa only [top_inf_eq, P.spec_top] using e

theorem spec_range_sync
    (h : ∀ i t, 0 < t → ∃ g, (v i).Sync t B D f g ∧
      (v i).spec t D f.range = g.range) :
    P.spec D f.range = g.range := by
  have e := hp.spec_map_sync hs ⊤ (by
    intro i t ht
    obtain ⟨c, hc, h'⟩ := h i t ht
    refine ⟨c, hc, ?_⟩
    have z : (v i).spec t B ⊤ = ⊤ := ((v i).chart t).spec_top B
    simpa only [Hom.map_top, z] using h')
  simpa only [Hom.map_top, P.spec_top] using e

theorem spec_ker_sync
    (h : ∀ i t, 0 < t → ∃ g, (v i).Sync t B D f g ∧
      (v i).spec t B f.ker = g.ker) :
    P.spec B f.ker = g.ker := by
  have e := hp.spec_comap_sync hs ⊥ (by
    intro i t ht
    obtain ⟨c, hc, h'⟩ := h i t ht
    refine ⟨c, hc, ?_⟩
    have z : (v i).spec t D ⊥ = ⊥ := ((v i).chart t).spec_bot D
    simpa only [Hom.comap_bot, z] using h')
  simpa only [Hom.comap_bot, P.spec_bot] using e

theorem injective_sync (hf : Injective f)
    (h : ∀ i t, 0 < t → ∃ c, (v i).Sync t B D f c ∧ Injective c) :
    Injective g := by
  have z := Hom.ker_eq_bot.mpr hf
  have e := hp.spec_ker_sync hs (by
    intro i t ht
    obtain ⟨c, hc, h'⟩ := h i t ht
    refine ⟨c, hc, ?_⟩
    rw [z, Hom.ker_eq_bot.mpr h']
    exact ((v i).chart t).spec_bot B)
  rw [← Hom.ker_eq_bot, ← e, z, P.spec_bot]

theorem surjective_sync (hf : Surjective f)
    (h : ∀ i t, 0 < t → ∃ c, (v i).Sync t B D f c ∧ Surjective c) :
    Surjective g := by
  have z := Hom.range_eq_top.mpr hf
  have e := hp.spec_range_sync hs (by
    intro i t ht
    obtain ⟨c, hc, h'⟩ := h i t ht
    refine ⟨c, hc, ?_⟩
    rw [z, Hom.range_eq_top.mpr h']
    exact ((v i).chart t).spec_top D)
  rw [← Hom.range_eq_top, ← e, z, P.spec_top]

end Sync

variable (f : B ⟶ᵦ D)

theorem spec_map_sup (U : B.Cut) (V : D.Cut)
    (h : ∀ i t, 0 < t →
      (v i).spec t D (f.fiber.map U ⊔ V) =
        (((v i).red t).map f.obj).map ((v i).spec t B U) ⊔ (v i).spec t D V) :
    P.spec D (f.fiber.map U ⊔ V) = (P.map f).map (P.spec B U) ⊔ P.spec D V :=
  hp.spec_map_sup_sync (P.sync_map f) U V (fun i t ht => ⟨_, (v i).sync_map t f, h i t ht⟩)

theorem spec_inf_comap (U : B.Cut) (V : D.Cut)
    (h : ∀ i t, 0 < t →
      (v i).spec t B (U ⊓ f.fiber.comap V) =
        (v i).spec t B U ⊓ (((v i).red t).map f.obj).comap ((v i).spec t D V)) :
    P.spec B (U ⊓ f.fiber.comap V) = P.spec B U ⊓ (P.map f).comap (P.spec D V) :=
  hp.spec_inf_comap_sync (P.sync_map f) U V (fun i t ht => ⟨_, (v i).sync_map t f, h i t ht⟩)

theorem spec_map (U : B.Cut)
    (h : ∀ i t, 0 < t →
      (v i).spec t D (f.fiber.map U) = (((v i).red t).map f.obj).map ((v i).spec t B U)) :
    P.spec D (f.fiber.map U) = (P.map f).map (P.spec B U) :=
  hp.spec_map_sync (P.sync_map f) U (fun i t ht => ⟨_, (v i).sync_map t f, h i t ht⟩)

theorem spec_comap (V : D.Cut)
    (h : ∀ i t, 0 < t →
      (v i).spec t B (f.fiber.comap V) = (((v i).red t).map f.obj).comap ((v i).spec t D V)) :
    P.spec B (f.fiber.comap V) = (P.map f).comap (P.spec D V) :=
  hp.spec_comap_sync (P.sync_map f) V (fun i t ht => ⟨_, (v i).sync_map t f, h i t ht⟩)

theorem spec_range
    (h : ∀ i t, 0 < t →
      (v i).spec t D f.fiber.range = (((v i).red t).map f.obj).range) :
    P.spec D f.fiber.range = (P.map f).range :=
  hp.spec_range_sync (P.sync_map f) (fun i t ht => ⟨_, (v i).sync_map t f, h i t ht⟩)

theorem spec_ker
    (h : ∀ i t, 0 < t →
      (v i).spec t B f.fiber.ker = (((v i).red t).map f.obj).ker) :
    P.spec B f.fiber.ker = (P.map f).ker :=
  hp.spec_ker_sync (P.sync_map f) (fun i t ht => ⟨_, (v i).sync_map t f, h i t ht⟩)

theorem injective (hf : Injective f.fiber)
    (h : ∀ i t, 0 < t → Injective (((v i).red t).map f.obj)) :
    Injective (P.map f) :=
  hp.injective_sync (P.sync_map f) hf (fun i t ht => ⟨_, (v i).sync_map t f, h i t ht⟩)

end OAI.NumberTheory.BSD.AC.Point.Good
