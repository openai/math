module

public import OAI.NumberTheory.Beal.JetBounds.FullRank

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]

variable {I : Sector} {t : ℝ}

namespace ProbeCalculus.BProbe

variable {X Y : ι → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]

theorem exists_descend (ht : 0 ≤ t) {P : BProbe L I X} (hp : P.Ceil t)
    (f : ∀ i, X i →+ Y i) (hf : ∀ᶠ i in u, Function.Surjective (f i))
    (d : ∀ i, X i →+ X i) (kill : P.pull d = ⊥)
    (hk : ∀ i x, f i x = 0 → ∃ z, d i z = x) :
    ∃ Q : BProbe L I Y, Q.pull f = P ∧ Q.Ceil t := by
  obtain ⟨F, hF, hc, he⟩ := Probe.exists_descend f P.floor hp
    (by intro r _; simpa) (by
      intro W x hx hz
      let g := fun i => Function.invFun (d i)
      have hy : W.Has (P.pull d).raw (fun i w => g i (x i w)) := by
        rw [kill]
        exact tap_map hx g
      exact (has_pull.mp hy).2.congr (Eventually.of_forall fun i => funext fun w =>
        Function.invFun_eq (hk i _ (hz i w))))
  have eq := Probe.cap_pull_of_surjective f F hF hf
  rw [Probe.cap_zero, Probe.cap_zero, he] at eq
  obtain ⟨r, hr⟩ := P.bd
  exact ⟨⟨F, hF, r, eq.symm.trans_le hr⟩, raw_injective he, hc⟩

end ProbeCalculus.BProbe

namespace Jets

/-- Multiplication by a global integer on residue alphabets. -/
def mulBy (a : 𝓞 K) {n : ℕ} (_ : ι) : ModO K n →+ ModO K n :=
  .mulLeft (modO n a)

theorem down_ker {m n : ℕ} (h : m ∣ n) (i : ι) (x : ModO K n) (hx : down h i x = 0) :
    ∃ z, mulBy (m : 𝓞 K) i z = x := by
  obtain ⟨x, rfl⟩ := modO_surjective x
  rw [down_modO, modO_eq_zero] at hx
  obtain ⟨y, rfl⟩ := hx
  exact ⟨modO n y, (map_mul (modO n) _ y).symm⟩

variable [NumberField K]

namespace Frame

variable {b : Budget p} {P : Prism p K} {T : Frame L P b} {A : BProbe L I T.X}

theorem lit_mulBy (A : BProbe L I T.X) (a : 𝓞 K) :
    (A.pull T.lit).pull (mulBy a) = (T.C.star (P.of a) A).pull T.lit :=
  (T.lit_star a A).symm

theorem lower {m : ℕ} [NeZero m] (hd : m ∣ p.val ^ b.n)
    (ha : A.Ceil t) (ht : 0 ≤ t)
    (kill : T.C.star m A = ⊥) :
    ∃ Q : BProbe L I (fun _ => ModO K m), Q.pull (down hd) = A.pull T.lit ∧ Q.Ceil t :=
  exists_descend ht (ha.pull ht _) _ (surj_down hd) (mulBy _)
    (by rw [lit_mulBy, map_natCast, kill, pull_bot])
    (down_ker hd)

end Frame

theorem down_mulBy {m n : ℕ} [NeZero m] [NeZero n] (hd : m ∣ n)
    (Q : BProbe L I (fun _ => ModO K m)) (a : 𝓞 K) :
    (Q.pull (down hd)).pull (mulBy a) = (Q.pull (mulBy a)).pull (down hd) := by
  rw [pull_pull, pull_pull]
  refine pull_congr _ (Eventually.of_forall fun i x => ?_)
  change reduce hd (modO n a * x) = modO m a * reduce hd x
  rw [map_mul, reduce_modO]

end Jets

end OAI.NumberTheory.Beal
