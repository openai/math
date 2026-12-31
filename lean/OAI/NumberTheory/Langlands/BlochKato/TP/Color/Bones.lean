module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Color.Bounded
public import OAI.NumberTheory.Langlands.BlochKato.TP.J.Coeff

/-!
# Pulse residues
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Color

open Label

variable {R : Type} [CommRing R] {Q A : Subring R} {M p m : ℕ}

variable {x : Color Q (J M)}

private lemma act (n : ℕ) (x : Color Q (J M)) :
    map Q (nsmulAddMonoidHom n) x = n • x := by
  obtain ⟨t, rfl⟩ := of_surjective Q x
  rw [map_of, ← map_nsmul]
  exact congrArg _ (LocallyConstant.ext fun _ => rfl)

lemma j_div [NeZero M] (h : M = p * m) (hx : x ∈ part Q A (J M)) (hz : m • x = 0) :
    ∃ y ∈ part Q A (J M), p • y = x := by
  have he (a : J M) (ha : nsmulAddMonoidHom m a = 0) :
      a ∈ Set.range (nsmulAddMonoidHom p) := by
    obtain ⟨z, rfl⟩ := J.pair_surjective M a
    change m • J.pair M z = _ at ha
    rw [← map_nsmul, J.pair_eq_zero_iff] at ha
    obtain ⟨b, hb⟩ := ha
    have hn : m ≠ 0 := right_ne_zero_of_mul (h ▸ NeZero.ne M)
    rw [h, mul_comm, mul_smul] at hb
    have he : z = p • b := by
      rw [nsmul_eq_mul, nsmul_eq_mul] at hb
      exact mul_left_cancel₀ (by exact_mod_cast hn) hb
    rw [he, map_nsmul]
    exact ⟨_, rfl⟩
  obtain ⟨y, hy, he⟩ := lift_part _ _ he hx (by rw [act, hz])
  rw [act] at he
  exact ⟨y, hy, he⟩

def Bone (A : Subring R) (r : ℝ) (x : Color Q (J M)) : Prop :=
  ∃ (t : Label R ℤ), Meas A t ∧ (∀ i, |(t i : ℝ)| ≤ r) ∧
    ∃ β : J M, of Q (t.map (· • β)) = x

lemma bones (h : M = p * m) (hp : 0 < p) (hx : x ∈ part Q A (J M)) :
    ∃ u v, Bone A p u ∧ Bone A p v ∧ m • x = m • (u + v) := by
  have hh (f : ZMod M →+ J M) (z : Label R (ZMod M)) (hz : Meas A z) :
      ∃ y, Bone A p y ∧ m • of Q (z.map f) = m • y := by
    obtain ⟨b, -, t, ht, hr, e⟩ := Bounded.cover
      (show of Q z ∈ part Q A (ZMod M) from mem_part.mpr ⟨_, hz, rfl⟩) hp
    refine ⟨map Q f (intOf Q M t), ⟨t, ht, hr, f 1, ?_⟩, ?_⟩
    · rw [intOf_apply, map_of]
      refine congrArg _ (LocallyConstant.ext fun i => ?_)
      change t i • f 1 = f ↑(t i)
      rw [← map_zsmul, zsmul_eq_mul, mul_one]
    · rw [e, ← map_nsmul (map Q f), smul_sub, ← mul_smul, show m*p=M by rw [h,mul_comm], zm_killed, sub_zero,
        map_nsmul, map_of]
  obtain ⟨z, hz, rfl⟩ := mem_part.mp hx
  obtain ⟨u, hu, eu⟩ := hh (AddMonoidHom.inl ..) _ (hz.map Prod.fst)
  obtain ⟨v, hv, ev⟩ := hh (AddMonoidHom.inr ..) _ (hz.map Prod.snd)
  refine ⟨_, _, hu, hv, ?_⟩
  rw [smul_add, ← eu, ← ev, ← smul_add, ← map_add]
  refine congrArg (m • ·) (congrArg _ (LocallyConstant.ext fun i => ?_))
  change z i = ((z i).1, 0) + (0, (z i).2)
  ext <;> simp

end OAI.NumberTheory.Langlands.BlochKato.TP.Color
