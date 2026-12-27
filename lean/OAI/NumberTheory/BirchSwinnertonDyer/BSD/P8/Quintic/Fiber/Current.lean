module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Helix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Crit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Conj
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.EllTw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal

/-!
# Specializing critical classes to quintic twists

We use p=11; as the characters take values in ℤ₁₁ we can
specialize very simply and track the result in the reciprocity
formula.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
open Common P6.Patch

variable (E : EC ℚ)

/-- Nonvanishing of the four twisted central values. -/
@[expose] def Twisted : Prop :=
  ∀ j : Five, j ≠ 0 → E.twS ∅ (fun q => psi j q.val) ≠ 0

/-- Existence of critical classes for even characters mod 11. -/
@[expose] def Source : Prop :=
  ∀ (χ : Γ →* ℤ_[coil]), Continuous χ → χ qbarConj = 1 →
    (∃ u : (ZMod 11)ˣ →* ℤ_[coil], ∀ g, χ g = u (cycMod ℚ 11 g)) →
    ∃ (y : E.cofShape → ℤ) (S : Finset Nat.Primes) (b : ℤ_[coil])
      (t : Γ → E.cofShape → ℤ_[coil]), coil ∈ S ∧ b ≠ 0 ∧
      Continuous t ∧ Law (E.gear coil χ) t ∧ E.Crit y coil χ S b t


variable (w : Warp coil)

private noncomputable def send : ℤ_[coil] →+* ℂ :=
  w.base.comp (algebraMap ℤ_[coil] ℚ_[coil])

private theorem send_inj : Function.Injective (send w) :=
  w.base.injective.comp Subtype.val_injective

private theorem full_five (i : Five) : ∃ x, send w x = z i := by
  have h5 : ‖(↑(5:ℕ) : ℚ_[coil])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (by decide)
  have triv (g : GalAbs ℚ_[coil]) : cycMod ℚ_[coil] 5 g = 1 := by
    refine g.local_induction (P := fun s => cycMod ℚ_[coil] 5 s = 1) ?_ ?_ ?_ ?_
    · exact fun τ hτ => cycMod_localInertia h5 hτ
    · apply Units.ext
      rw [cycMod_localFrob h5, show Nat.card (LocalRes ℚ_[coil]) = coil.val
        from (ratPlace coil).card_localRes]
      decide
    · intro τ υ hτ hυ; rw [map_mul,hτ,hυ,mul_one]
    · exact (cycMod ℚ_[coil] 5).ker.isClosed_of_isOpen (cycMod_open_ker _ _)
  let r := w.iso.symm (z i)
  have r5 : r ^ 5 = 1 := by unfold r; rw [← map_pow,z_five,map_one]
  have fix (g : GalAbs ℚ_[coil]) : g r = r := by rw [cycMod_spec g r5,triv]; exact pow_one _
  obtain ⟨x,hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fix
  have h : w.base x = z i := by
    change w.iso _ = _
    rw [hx]
    exact w.iso.apply_symm_apply _
  refine ⟨⟨x,?_⟩,h⟩
  by_contra! hn
  have h1 : x ^ 5 = 1 := w.base.injective (by rw [map_pow,h,z_five,map_one])
  have : 1 < ‖x‖ ^ 5 := one_lt_pow₀ hn (by decide)
  rw [← norm_pow,h1,norm_one] at this
  exact this.false

private theorem lift (j : Five) :
    ∃ u : (ZMod 11)ˣ →* ℤ_[coil], ∀ a, send w (u a) = z (j * ind a) := by
  choose f hf using full_five w
  refine ⟨⟨⟨fun a => f (j * ind a), ?_⟩, ?_⟩, fun a => hf _⟩
  · dsimp
    apply send_inj w
    rw [hf,map_one,show ind 1 = 0 by rfl,mul_zero,z.map_zero_eq_one]
  · intro a b
    apply send_inj w
    dsimp
    rw [map_mul,hf,hf,hf,ind_mul _ _ a.ne_zero b.ne_zero,mul_add,z.map_add_eq_mul]

private theorem twist (hne : Twisted E) (S : Finset Nat.Primes) (hs : coil ∈ S)
    (j : Five) (hj : j ≠ 0) :
    E.twS S (fun q => z (j * turn (ratPlace q).arithFrob)) ≠ 0 := by
  let f (q : Nat.Primes) := psi j q.val
  have hu (q) : ‖f q‖ ≤ 1 := by
    rw [show f q = _ from psi_if ..]
    split
    · simp
    · exact le_of_eq (Complex.norm_eq_one_of_pow_eq_one (z_five _) (by decide))
  have congr (q : Nat.Primes) (hq : q ∉ S) :
      z (j * turn (ratPlace q).arithFrob) = f q := by
    have h : ¬ q.val ∣ 11 := fun h => by
      have : q = coil := Subtype.ext
        ((Nat.prime_dvd_prime_iff_eq q.2 coil.2).mp h)
      exact hq (this.symm ▸ hs)
    unfold turn f
    rw [← psi_eq _ (Units.ne_zero _), cycMod_arithFrob (ratPlace q) h]
    rfl
  rw [E.twS_congr congr, E.twS_mono (Finset.empty_subset _) (fun q _ => hu q)]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun q _ =>
    E.aeval_eulerPoly_ne_zero q (hu q))) (hne j hj)


private theorem continuous (u : (ZMod 11)ˣ →* ℤ_[coil]) :
    Continuous (u.comp (cycMod ℚ 11)) := by
  rw [continuous_iff_continuousAt]
  intro g
  apply continuousAt_const (y := u (cycMod ℚ 11 g)) |>.congr
  have ho := (cycMod_open_ker ℚ 11).preimage (continuous_const.mul continuous_id :
    Continuous (fun h => g⁻¹ * h))
  filter_upwards [ho.mem_nhds (x := g) (show cycMod ℚ 11 (g⁻¹ * g) = 1 by simp)]
    with h (hh : cycMod ℚ 11 (g⁻¹ * h) = 1)
  rw [map_mul,map_inv,inv_mul_eq_one] at hh
  exact congrArg u hh

theorem pulse (src : Source E) (hne : Twisted E) (j : Five) (hj : j ≠ 0) :
    ∃ (χ : Γ →* ℤ_[coil]) (y : E.cofShape → ℤ) (t : Γ → E.cofShape → ℤ_[coil]) (v : ℂ),
      (∀ g, turn g = 0 → χ g = 1) ∧
      Continuous t ∧ Law (E.gear coil χ) t ∧ v ≠ 0 ∧
      E.Pass y w (fun g => z (j * turn g)) (fun g i => w.base (t g i)) v := by
  obtain ⟨u,hu⟩ := lift w j
  let χ := u.comp (cycMod ℚ 11)
  have hp (g : Γ) : send w (χ g) = z (j * turn g) := hu _
  have hχ (g : Γ) (hg : turn g = 0) : χ g = 1 :=
    send_inj w (by rw [hp,hg,mul_zero,z.map_zero_eq_one,map_one])
  obtain ⟨y,S,b,t,hs,hb,ht,law,crit⟩ :=
    src χ (continuous u) (hχ _ (by rw [turn,cycMod_qbarConj]; rfl)) ⟨u,fun _ => rfl⟩
  refine ⟨χ,y,t,send w b * E.twS S (fun q => z (j * turn (ratPlace q).arithFrob)),
    hχ,ht,law,mul_ne_zero ((map_eq_zero_iff _ (send_inj w)).not.mpr hb)
      (twist E hne S hs j hj), ?_⟩
  have finite : (Set.range χ).Finite :=
    (Set.finite_range u).subset (by rintro _ ⟨g,rfl⟩; exact ⟨_,rfl⟩)
  simp_rw [← hp]
  exact crit.pass w (AlgHom.id _ _) continuous_id finite (send w) (fun _ => rfl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
