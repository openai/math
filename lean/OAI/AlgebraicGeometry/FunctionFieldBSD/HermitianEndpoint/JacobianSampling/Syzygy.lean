module

import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pi
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.JacobianSampling.Eval

/-!
# Syzygy sequence and functoriality
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} {k : Type} [Field k] (π : X ⟶ Sp k)

def syzygy (M : X.Mod) : X.Mod := (M.evaluation π).ker.mod

def syzygySubtype (M : X.Mod) :
    (M.syzygy π).Hom ((M.fwd π).pb π) := (M.evaluation π).ker.subtype

theorem syzygy_shortExact {M : X.Mod} (hs : ∀ x, Surjective (M.evaluation π x)) :
    ShortExact (M.syzygySubtype π) (M.evaluation π) where
  inj _ := Subtype.val_injective
  exact _ := LinearMap.exact_subtype_ker_map _
  surj := hs

variable {M N P : X.Mod} {i : M.Hom N} {p : N.Hom P}

def Hom.syzygy (u : M.Hom N) : (M.syzygy π).Hom (N.syzygy π) :=
  ((u.fwd π).pb π).restrict (by
    intro x s (hs : M.evaluation π x s = 0)
    exact show N.evaluation π x _ = 0 by rw [evaluation_comm, hs, map_zero])

private theorem syzygy_exact_local (h : ShortExact i p) (ha : M.Acyclic)
    (x : X) (hs : Surjective (M.evaluation π x)) :
    Injective (i.syzygy π x) ∧
    Exact (i.syzygy π x) (p.syzygy π x) ∧ Surjective (p.syzygy π x) := by
  have f := (h.fwd_stalk π ha).pb_flat π
  refine ⟨?_, ?_, ?_⟩
  · intro s t e
    exact Subtype.ext (f.inj x (congrArg Subtype.val e))
  · rintro ⟨s, (hs : N.evaluation π x s = 0)⟩
    constructor
    · intro e
      obtain ⟨t, rfl⟩ := (f.exact x s).mp (congrArg Subtype.val e)
      rw [evaluation_comm, map_eq_zero_iff _ (h.inj x)] at hs
      exact ⟨⟨t, hs⟩, rfl⟩
    · rintro ⟨t, e⟩
      rw [← e]
      exact Subtype.ext ((f.exact x).apply_apply_eq_zero t.val)
  · rintro ⟨s, (e : P.evaluation π x s = 0)⟩
    obtain ⟨t, rfl⟩ := f.surj x s
    rw [evaluation_comm] at e
    obtain ⟨u, hu⟩ := (h.exact x _).mp e
    obtain ⟨v, rfl⟩ := hs u
    refine ⟨⟨t - (i.fwd π).pb π x v, ?_⟩, ?_⟩
    · change N.evaluation π x _ = 0
      rw [map_sub, evaluation_comm, hu, sub_self]
    · apply Subtype.ext
      change (p.fwd π).pb π x (_ - _) = _
      rw [map_sub, (f.exact x).apply_apply_eq_zero, sub_zero]

theorem ShortExact.syzygy (h : ShortExact i p) (ha : M.Acyclic)
    (hs : ∀ x, Surjective (M.evaluation π x)) :
    ShortExact (i.syzygy π) (p.syzygy π) where
  inj x := (syzygy_exact_local π h ha x (hs x)).1
  exact x := (syzygy_exact_local π h ha x (hs x)).2.1
  surj x := (syzygy_exact_local π h ha x (hs x)).2.2

theorem ShortExact.syzygy_bijective (h : ShortExact i p) (ha : M.Acyclic)
    (x : X) (hb : Bijective (M.evaluation π x)) :
    Bijective (p.syzygy π x) := by
  obtain ⟨_, e, s⟩ := syzygy_exact_local π h ha x hb.surjective
  refine ⟨(injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_, s⟩
  obtain ⟨w, rfl⟩ := (e _).mp hz
  have : w = 0 := Subtype.ext ((map_eq_zero_iff _ hb.injective).mp w.2)
  rw [this, map_zero]

lemma FP.eval_one [IsProper π] (h : M.FP) (h1 : M.h π 0 = 1) :
    Nonempty (X.𝒪.self.Equiv ((M.fwd π).pb π)) := by
  obtain ⟨e⟩ := h.nonempty_pbFwdEquiv π h1
  let g := Equiv.ofBijective (proj (fun _ : Fin 1 ↦ X.𝒪.self) default)
    (fun x ↦ (_root_.Equiv.piUnique (fun _ : Fin 1 ↦ X.𝒪.self x)).bijective)
  exact ⟨(e.trans ((freePi ..).trans g)).symm⟩

private lemma self_eq_zero (i j : X.𝒪.self.Hom M) (x : X) (hi : Surjective (i x))
    (v : X.𝒪 x) (hv : i x v = 0) : j x v = 0 := by
  obtain ⟨(w : X.𝒪 x), hw⟩ := hi (j x (1 : X.𝒪 x))
  calc
    _ = v • j x (1 : X.𝒪 x) := by rw [← map_smul]; exact congrArg _ (mul_one v).symm
    _ = w • i x v := by rw [← hw, ← map_smul, ← map_smul]; exact congrArg _ (mul_comm v w)
    _ = 0 := by rw [hv, smul_zero]

theorem syzygy_of_one [IsProper π] {u : N.Hom X.𝒪.self} {v : X.𝒪.self.Hom M}
    (h : ShortExact u v) (hp : M.FP) (h1 : M.h π 0 = 1) :
    Nonempty (N.Equiv (M.syzygy π)) := by
  obtain ⟨e⟩ := hp.eval_one π h1
  let g := (M.evaluation π).comp e.toHom
  have hg := X.𝒪.generated_self.of_surjective v h.surj
  have hs x : Surjective (g x) := (hg.surjective_evaluation π x).comp (e x).surjective
  let t : N.Hom (M.syzygy π) :=
    (e.toHom.comp u).codRestrict _ fun x s ↦
      self_eq_zero v g x (h.surj x) _ ((h.exact x).apply_apply_eq_zero s)
  refine ⟨Equiv.ofBijective t fun x ↦ ⟨?_, ?_⟩⟩
  · intro a b hab
    exact h.inj x ((e x).injective (congrArg Subtype.val hab))
  · rintro ⟨s, hs'⟩
    obtain ⟨s, rfl⟩ := (e x).surjective s
    obtain ⟨w, rfl⟩ := (h.exact x s).mp (self_eq_zero g v x (hs x) s hs')
    exact ⟨w, rfl⟩

end OAI.NumberTheory.Transcendence.ModSh
