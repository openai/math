module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.ChorusSum
public import OAI.NumberTheory.BSD.RADCOM.C03.NeutralScale

/-!
# Symmetrizing a system for a finite subgroup

Normalize by tensoring with a neutral factor; then sum renumbered
copies. On this sum we have the regular permutation action on the
summand indices.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Seed
open Sheet Arr

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

private theorem preRen_mul (q : PacketRF W P E) (σ τ : FPerm) :
    (q.preRen σ).preRen τ = q.preRen (σ * τ : FPerm) := by
  refine PacketRF.ext ?_ ?_ ?_
  · funext A
    exact congrArg q.X (HMat.ren_ren ..)
  · funext p A
    exact congrArg₂ q.d (Wall.ren_ren ..) (HMat.ren_ren ..)
  · funext A B w v
    exact congrArg₂ (fun X y => q.cut X B w y) (HMat.ren_ren ..) (QMat.renR_renR ..)

variable {q r : PacketRF W P E} {c K : ℝ}
  {H : Subgroup FPerm} {j : FPerm → HMat ℕ → (W.R P).Arr}

private theorem regular_rep
    (h : SumOf (fun σ : FPerm => q.preRen σ) H r j)
    (hr : Chorus r c K) :
    ∃ d : State W P E, d.Symmetric c H ∧ ∀ s, (d.window s).Full s c K := by
  have step (σ : FPerm) : ∃ g, σ ∈ H →
      Arrow r (r.preRen σ) g ∧ ∀ i ∈ H, ∀ A, g A ⊚ j i A = j (i * σ⁻¹) (A.ren σ) := by
    by_cases m : σ ∈ H
    · have p (i) (mi : i ∈ H) : Arrow (q.preRen i) (r.preRen σ)
          (fun A => j (i * σ⁻¹) (A.ren σ)) := by
        have a := (h.inc _ (H.mul_mem mi (H.inv_mem m))).preRen σ.inj
        rw [preRen_mul, inv_mul_cancel_right] at a
        exact a
      obtain ⟨g, hg⟩ := h.desc p
      exact ⟨g, fun _ => hg⟩
    · exact ⟨j σ, fun hm => (m hm).elim⟩
  choose g hg using step
  refine ⟨install r g, ⟨hr.windows g, ?_, ?_, ?_⟩, hr.full⟩
  · intro σ m
    exact ⟨fun _ => (hg σ m).1.on _, (hg σ m).1.wall,
      fun _ _ _ _ _ _ => (hg σ m).1.cut ..⟩
  · intro A _
    change g 1 A = (r.X A).id
    apply h.ext ((hg 1 H.one_mem).1.on A).src rfl
    intro i m
    rw [id_comp ((h.inc i m).on A).tgt, (hg 1 H.one_mem).2 i m,
      FPerm.coe_one, HMat.ren_id, inv_one, mul_one]
  · intro A _ σ τ m n
    have mn := H.mul_mem m n
    change g σ (A.ren τ) ⊚ g τ A = g (σ * τ) A
    apply h.ext (A := A) ?_ ((hg _ mn).1.on A).src
    · intro i hi
      rw [comp_assoc, (hg τ n).2 i hi, (hg σ m).2 _ (H.mul_mem hi (H.inv_mem n)),
        (hg _ mn).2 i hi, mul_inv_rev, mul_assoc, FPerm.coe_mul, HMat.ren_ren]
    · exact ((hg τ n).1.on A).src

theorem symmetrize [PacketRF.Transport] [W.Scaled]
    (h : Chorus q 1 K) (H : Subgroup FPerm) [Finite H] :
    ∃ d : State W P E, d.Symmetric 1 H ∧ ∀ s, (d.window s).Full s 1 K := by
  have fin : (H : Set FPerm).Finite := Set.toFinite _
  have ne : fin.toFinset.Nonempty := ⟨1, fin.mem_toFinset.mpr H.one_mem⟩
  have pos : 0 < (fin.toFinset.card : ℝ) := by exact_mod_cast ne.card_pos
  obtain ⟨Y,hy⟩ := W.N.exists_rk_eq (inv_nonneg.mpr pos.le)
  obtain ⟨r,j,hr,sum⟩ := chorus_sum (fun i : FPerm => (h.right Y).preRen i.inj)
    fin.toFinset ne
  rw [one_mul, hy, mul_inv_cancel₀ pos.ne'] at hr
  rw [Set.Finite.coe_toFinset] at sum
  exact regular_rep sum hr

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Seed
