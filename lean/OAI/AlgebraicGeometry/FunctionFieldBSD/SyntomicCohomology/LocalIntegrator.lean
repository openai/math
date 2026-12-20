module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Restricted
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Fro
import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Integrator

/-! # Integrating on points of local rings -/

public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.AGp

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Syn

lemma local_integrate {S : Scheme.{0}} {G : AGp S} {R : Type}
    [CommRing R] [IsLocalRing R] {s : S.pt R}
    (p : ℕ) [Fact p.Prime] (hp : (p : R) = 0) (v : G.Tan s) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A)
      (i : R →+* A) (D : Derivation ℤ A A),
      Function.Injective i ∧ (∀ a, D (i a) = 0) ∧
      ∀ t (e : s.map i = t), ∃ (h : D.Fixed t) (x : G.pt t),
      (∀ {t'} (f : t.map (fro p (fro_char i hp)) = t'), G.map _ f x = 0) ∧
      G.dlogD _ _ h x = G.tanMap i e v ∧
      G.dlogD _ _ (h.frobIter p (fro_char i hp)) x = G.tanMap i e (G.rpower p hp s v) := by
  have h0 := Derivation.fixed_zero s
  obtain ⟨A, _, i, r, D, c, x, ri, pow, hx⟩ := integrate_nil p hp h0 v
  have : IsLocalHom r := ⟨fun a ha =>
    (isUnit_pow_iff (Fact.out (p := p.Prime)).ne_zero).mp (by
      rw [pow a]; exact (ha.map i).pow _)⟩
  have := r.domain_isLocalRing
  have ha := fro_char i hp
  have h := h0.map i c
  have e : (s.map i).map r = s := by rw [s.map_map, ri, s.map_id]
  let y := x - G.map i rfl (G.map r e x)
  have hy : G.dlogD _ _ h y = G.tanMap i rfl v := by
    rw [map_sub, hx, dlogD_map i rfl h0 h c, dlogD_zero, map_zero, sub_zero]
  refine ⟨A, _, this, i, D, Function.LeftInverse.injective (DFunLike.congr_fun ri),
    fun a => (c a).trans (i.map_zero), ?_⟩
  rintro t rfl
  refine ⟨h, y, ?_, hy, ?_⟩
  · intro t et
    rw [map_sub, map_map, map_map, sub_eq_zero]
    apply DFunLike.congr_fun
    exact G.map_congr (RingHom.ext fun a => by simpa [fro_apply] using pow a)
  · rw [← pAction_dlogD ha h y, hy, pAction_map hp h0 ha h i rfl c]
    rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
