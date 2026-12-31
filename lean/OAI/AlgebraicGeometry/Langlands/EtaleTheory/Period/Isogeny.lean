module

public import Mathlib.Algebra.Module.Basic

/-! Additive isomorphisms after inverting a natural number. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open Function

variable {M N A B T : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup A]
  [AddCommGroup B] [AddCommGroup T]

structure Isogeny (p : ℕ) (f : M →+ N) : Prop where
  inj (x : M) : f x = 0 → ∃ k : ℕ, p^k • x = 0
  surj (y : N) : ∃ (k : ℕ) (x : M), f x = p^k • y

def Divided (p : ℕ) (T : Type*) [AddCommGroup T] : Prop :=
  ∀ k : ℕ, Bijective (fun x : T => p^k • x)

namespace Isogeny

variable {p : ℕ} {f : M →+ N} (h : Isogeny p f)

lemma transfer {g : A →+ B} (h : Isogeny p f) (u : M →+ A) (v : N →+ B)
    (hu : Bijective u) (hv : Bijective v)
    (e : ∀ x, g (u x) = v (f x)) : Isogeny p g := by
  constructor
  · intro a ha
    obtain ⟨x,rfl⟩ := hu.2 a
    obtain ⟨k,hk⟩ := h.inj x (hv.1 (by rw [← e, ha, map_zero]))
    exact ⟨k,by rw [← map_nsmul, hk, map_zero]⟩
  · intro b
    obtain ⟨y,rfl⟩ := hv.2 b
    obtain ⟨k,x,hx⟩ := h.surj y
    exact ⟨k,u x,by rw [e,hx,map_nsmul]⟩

lemma reflected {g : A →+ B} (h : Isogeny p g) (u : M →+ A) (v : N →+ B)
    (hu : Bijective u) (hv : Bijective v)
    (e : ∀ x, g (u x) = v (f x)) : Isogeny p f := by
  constructor
  · intro x hx
    obtain ⟨k,hk⟩ := h.inj (u x) (by rw [e,hx,map_zero])
    exact ⟨k, hu.1 (by rw [map_nsmul, hk, map_zero])⟩
  · intro y
    obtain ⟨k,a,ha⟩ := h.surj (v y)
    obtain ⟨x,rfl⟩ := hu.2 a
    exact ⟨k,x,hv.1 (by rw [← e, ha, map_nsmul])⟩

include h
variable (d : Divided p T)
include d

lemma ext (a b : N →+ T) (e : ∀ x, a (f x) = b (f x)) (y) :
    a y = b y := by
  obtain ⟨k,x,hx⟩ := h.surj y
  apply (d k).1
  dsimp
  rw [← map_nsmul, ← map_nsmul, ← hx, e]

variable (g : M →+ T)

lemma effective (y) :
    ∃ t : T, ∀ (k : ℕ) (x), f x = p^k • y → g x = p^k • t := by
  obtain ⟨l,z,hz⟩ := h.surj y
  obtain ⟨t,ht⟩ := (d l).2 (g z)
  refine ⟨t,fun k x hx => (d l).1 ?_⟩
  obtain ⟨n,hn⟩ := h.inj (p^l • x - p^k • z) (by
    rw [map_sub, map_nsmul, map_nsmul, hx,hz,smul_comm,sub_self])
  rw [smul_sub, sub_eq_zero] at hn
  change p^l • g x = p^l • p^k • t
  rw [smul_comm _ _ t, show p^l • t = g z from ht]
  apply (d n).1
  simpa only [map_nsmul] using congrArg g hn

def extend : N →+ T := AddMonoidHom.mk'
  (fun y => (h.effective d g y).choose) (by
    intro x y
    obtain ⟨k,u,hu⟩ := h.surj x
    obtain ⟨l,v,hv⟩ := h.surj y
    have a : f (p^l • u) = p^(k+l) • x := by rw [map_nsmul,hu,pow_add,mul_comm,mul_smul]
    have b : f (p^k • v) = p^(k+l) • y := by rw [map_nsmul,hv,pow_add,mul_smul]
    apply (d (k+l)).1
    dsimp
    rw [smul_add, ← (h.effective d g x).choose_spec _ _ a,
      ← (h.effective d g y).choose_spec _ _ b, ← map_add]
    exact ((h.effective d g (x+y)).choose_spec _ _ (by rw [map_add,a,b,smul_add])).symm)

lemma extend_map (x) : h.extend d g (f x) = g x := by
  simpa [extend] using ((h.effective d g (f x)).choose_spec 0 x (by simp)).symm

end Isogeny
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
