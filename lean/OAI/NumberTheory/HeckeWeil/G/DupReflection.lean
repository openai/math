module
public import OAI.NumberTheory.HeckeWeil.G.DupWeb

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-!
# Mapping property of the spectator extension

An embedding into any idempotent web admits an extension (`lift`).
Also idempotence pulls back via a recoding (by swap characterization
of mobility), so we can use this with embeddings over recodings.
-/

namespace Dup
open OAI.NumberTheory.HeckeWeil.AR Web Filter
open scoped Topology

variable {F : Frame} {A T : F} {W : Web F}

variable {W' : Web F} (e : Emb W W')

namespace Aux

def extend (a : web W A) : W' A :=
  haveI : Nonempty (W' A) := ⟨0⟩
  Classical.epsilon fun b =>
    ∀ T (x : W (A ▣ T)), Rep x a → e x = b ⊗ᵍ 0

variable [Idempotent W']

lemma extend_spec (a : web W A) :
    ∀ T (x : W (A ▣ T)), Rep x a → e x = extend e a ⊗ᵍ 0 := by
  obtain ⟨S, x, hx⟩ := one a
  obtain ⟨b, hb⟩ := Idempotent.pure _ ((mobile_emb e x).mpr hx.mobile)
  unfold extend
  apply Classical.epsilon_spec (p := fun b => ∀ T (x : W (A ▣ T)), Rep x a → e x = b ⊗ᵍ 0)
  refine ⟨b, fun T y hy => ?_⟩
  let p := Pad.left S T
  let q := Pad.right S T
  apply (q.after A).inj
  change q.run (e y) = q.run _
  rw [pad_emb, irreducible_rep (hy.pad q) (hx.pad p), ← pad_emb, hb]
  simp

end Aux
open Aux

variable [Idempotent W']

lemma Rep.extend {a : web W A} {x : W (A ▣ T)} (hx : Rep x a) :
    e x = extend e a ⊗ᵍ 0 := extend_spec e a T x hx

def lift : Emb (web W) W' where
  map := extend e
  zero A := by
    apply (isometry_ten_r (0 : W' A)).injective; beta_reduce
    rw [← rep_zero.extend e, e.zero, ten_zero]
  dist a b := by
    obtain ⟨T, x, y, hx, hy⟩ := two a b
    rw [← W'.dist_ten_r _ _ (0 : W' T), ← hx.extend, ← hy.extend, e.dist, hx.dist hy]
  ten a b := by
    obtain ⟨S, x, hx⟩ := one a
    obtain ⟨T, y, hy⟩ := one b
    apply (isometry_ten_r (0 : W' (S ▣ T))).injective; beta_reduce
    rw [← (hx.ten hy).extend, weave, e.act, e.ten, hx.extend, hy.extend, act_shuffle, ten_zero]
  act g a := by
    obtain ⟨T, x, hx⟩ := one a
    apply (isometry_ten_r (0 : W' T)).injective; beta_reduce
    rw [← (hx.act g).extend, e.act, hx.extend, act_par, act_zero]

lemma Rep.lift {a : web W A} {x : W (A ▣ T)} (hx : Rep x a) :
    e x = (lift e) a ⊗ᵍ 0 := hx.extend e

lemma lift_inject (x : W A) : (lift e) ((inject W) x) = e x := by
  apply (isometry_ten_r (0 : W' A)).injective; beta_reduce
  rw [← (rep_inject x A).lift, e.ten]
  simp [o]

variable {G : Frame} (Y : Web G) (r : Recode F G)

lemma mobile_pull (x : Y.pull r (A ▣ T)) (h : Mobile x) :
    Mobile ((r.zip A T)⁻¹ᵍ ▷ᵍ (show Y _ from x)) := by
  rw [mobile_iff, Pad.run_left, Pad.run_right] at *
  let y : Y _ := x
  change
    r.map (F.assoc A T T) ▷ᵍ r.zip _ T ▷ᵍ (y ⊗ᵍ 0) =
    r.map (F.id _ ⊠ᵍ F.swap _ _) ▷ᵍ r.map (F.assoc ..) ▷ᵍ r.zip _ T ▷ᵍ (y ⊗ᵍ 0)
    at h
  apply (Y.act_isometry (G.id _ ⊠ᵍ r.zip T T ≫ᵍ r.zip A _)).injective
  refine Eq.trans ?_ (h.trans ?_) <;> route_via <;> rfl

instance [Idempotent Y] : Idempotent (Y.pull r) where
  pure x h := by
    obtain ⟨y, d⟩ := Idempotent.pure _ (mobile_pull Y r x h)
    exact ⟨y, (inv_act_eq_iff ..).mp d⟩

end OAI.NumberTheory.HeckeWeil.G.Dup
