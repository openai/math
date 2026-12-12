module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.StepComparison

/-!
# Heat spikes
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid ValuedLattice Band

variable [M : World] [Arith M] [BandRules M]
variable {I : Type} [DecidableEq I] [Fintype I] [FrameIx I]
variable {k : ★ℝ} {b : ValuedLattice (sLog k)} {J K L : Band} {r : ★ℕ}

def LargeTemperature (k : ★ℝ) (B : Matrix I I (★ℤ_[2])) :=
  ∃ (C : Matrix I I (★ℤ_[2])) (d : ★ℤ),
    d ≠ 0 ∧ Subpower k |(d : ★ℝ)| ∧ B * C = (d • (1 : Matrix I I (★ℤ))).map oil

lemma boil (hk : Huge k) {R : b.Obj (J.line I)} {B}
    (h : LargeTemperature k B) (a : ∀ i : I, Arr (J.pMap (B * pin _ i)) ⊤ R) : R = ⊤ := by
  obtain ⟨C,d,ne,sub,e⟩ := h
  apply eq_of_size_le le_top
  rw [← size_push_iso (zMap_mass_scalar I hk J d ne sub)]
  apply size_mono
  rw [← pMap_int, ←e,pMap_mul,push_le]
  refine Arr.comp ?_ arr_top
  rw [← rack_top,rack_arr]
  intro i; rw [send_pMap,←pMap_mul]; exact a i

abbrev ice (r : ★ℕ) :=
  asMat ℤ_[2] Unit Unit ✧((2 ^ r : ℤ_[2]) • 1)

def TemperatureBound (r : ★ℕ) (B : Matrix I Unit (★ℤ_[2])) :=
  ∃ V W, B = V * ice r ∧ W * V = (1 : Matrix Unit Unit _)

omit [DecidableEq I] in
lemma crack [JetComparison M] (s : J.Split K L)
    (len : K.len = r) (len' : L.len = r)
    (wide : K.left (sLog k) < K.right (sLog k))
    {R : b.Obj (J.line I)} {T : b.Obj (J.line Unit)}
    (cold : restrict K R = ⊥) (hot : restrict L T = ⊤)
    {B} (h : TemperatureBound r B) (a : Arr (J.pMap B) T R) : False := by
  obtain ⟨V,W,rfl,inverse⟩ := h
  have hit : ValuedLattice.push (fall (ixOf Unit) J K) T = ⊤ := by
    rw [restrict_hi s.right s.2.2] at hot
    have eq := len'.trans len.symm
    rw [← fall_comp _ (show L.len ≤ J.len from s.len ▸ le_add_of_nonneg_left zero_le) eq.ge,
      push_comp,hot,push_top (fall_bij _ eq).2]
  rw [pMap_mul,ice, ←JetComparison.two (show J.len = r + K.len by rw [s.len,len,len']),
    ←Grid.Hom.comp_assoc, ← (twines_pMap V).1, ←push_arr, hit, ←arr_pull,←restrict_lo s.1,cold] at a
  have bound := size_mono a.push_le
  dsimp only at bound
  rw [size_push_inj, size_top, mass_line,size_bot] at bound
  · exact not_lt.mpr bound (mul_pos (by simp) (sub_pos.mpr wide))
  · exact Grid.Hom.inj_of_leftInverse (show (K.pMap W).comp (K.pMap V) = .id _ by
      rw [←pMap_mul,inverse,pMap_one])

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
