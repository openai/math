module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Vane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CoeffDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PatchEll

/-!
Basic notation for the branch.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

structure Eligible (E : EC ℚ) (p : Primes) (S : Finset Primes) : Prop where
  mem : p ∈ S
  degree : ∀ q ∉ S, E.degree q = 2

lemma exists_eligible (E : EC ℚ) (p : Primes) :
    ∃ S, E.Eligible p S := by
  have hf : {q | E.degree q ≠ 2}.Finite := E.degree_eventually
  refine ⟨insert p hf.toFinset, Finset.mem_insert_self .., ?_⟩
  simp

variable {E : EC ℚ} {p : Primes} {S : Finset Primes}

lemma Eligible.mono (h : E.Eligible p S) {T : Finset Primes} (hs : S ⊆ T) :
    E.Eligible p T where
  mem := hs h.mem
  degree q hq := h.degree q (fun hx => hq (hs hx))

lemma Eligible.ready (h : E.Eligible p S) : Ready S (E.cof.act p) :=
  (E.patch_frame h.mem h.degree 0).ready

lemma Eligible.ready_wind (h : E.Eligible p S) (τ : Branch p) :
    Ready S (E.gear p (wind τ)) :=
  h.ready.lead τ h.mem

lemma Eligible.ready_aux (h : E.Eligible p S) (τ : Branch p) (m : Finset Primes) :
    Ready (S ∪ m) (E.gear p (gust τ m)) :=
  h.ready.crew τ h.mem

lemma Eligible.ready_gust (h : E.Eligible p S) (τ : Branch p) {m : Finset Primes} (hm : m ⊆ S) :
    Ready S (E.gear p (gust τ m)) :=
  (h.ready_aux τ m).mono (Finset.union_subset (by rfl) hm)

variable {R : Type*} [CommRing R] [Algebra ℤ_[p] R] {χ : Γ →* R}
variable {e : ℤ} {y : E.cofShape → ℤ} {τ : Branch p}

lemma Vane.sq (h : E.Vane e y) (R : Type*) [CommRing R] :
    (e : R) * (e : R) = 1 := by rcases h.sign with rfl|rfl <;> simp

lemma Vane.fixed_gear (h : E.Vane e y) (hc : χ qbarConj = e) :
    (E.gear p χ qbarConj).mulVec (fun i => (y i : R)) =
      (fun i => (y i : R)) := by
  erw [gear_conj, hc, Matrix.smul_mulVec, h.cast R, smul_smul, h.sq, one_smul]

lemma Vane.spans_gear (h : E.Vane e y) (hc : χ qbarConj = e)
    (h2 : IsRegular (2 : R)) {x : E.cofShape → R}
    (hx : (E.gear p χ qbarConj).mulVec x = x) :
    ∃ r : R, x = r • (fun i => (y i : R)) := by
  apply h.spans h2
  conv_rhs => rw [← hx, gear_conj, hc, Matrix.smul_mulVec, smul_smul, h.sq, one_smul]

lemma Vane.relative_post [TopologicalSpace R] [IsTopologicalRing R]
    (h : E.Vane e y) (hc : χ qbarConj = e) (hr : Ready S (E.gear p χ)) :
    Relative S (E.gear p χ) (post (E.gear p χ) (fun i => (y i : R))) :=
  hr.post_ring (h.fixed_gear hc)

lemma Vane.mast_coin (h : E.Vane e y) (hc : χ qbarConj = e)
    (h2 : IsRegular (2 : R)) {z w : Γ → E.cofShape → R}
    (hz : z qbarConj = w qbarConj) (hw : Coin (E.gear p χ) z w) :
    ∃ r : R, z = w + r • post (E.gear p χ) (fun i => (y i : R)) := by
  obtain ⟨x, rfl⟩ := hw
  rw [Pi.add_apply, post, add_eq_left, sub_eq_zero, act_eq] at hz
  obtain ⟨r,rfl⟩ := h.spans_gear hc h2 hz
  exact ⟨r, by rw [post_smul_ring]⟩

/-- The infinity column, a coboundary viewed as a relative cocycle. -/
def mast (E : EC ℚ) (y : E.cofShape → ℤ) (τ : Branch p) : Γ → E.cofShape → Λ p :=
  post (E.gear p (wind τ)) (fun i => (y i : Λ p))

lemma map_mast (f : Λ p →+* R) (hf : ∀ x, f (algebraMap ℤ_[p] _ x) = algebraMap _ _ x)
    (hχ : ∀ g, f (wind τ g) = χ g) :
    rinse f (E.mast y τ) = post (E.gear p χ) (fun i => (y i : R)) := by
  rw [mast, rinse_post, pushM_gear_ring (hf := hf),
    show pushC f (wind τ) = χ from MonoidHom.ext hχ]
  congr 1
  exact funext fun _ => map_intCast _ _

lemma Vane.mast (h : E.Vane (Brand.sign τ) y) (hs : E.Eligible p S) :
    Relative S (E.gear p (wind τ)) (E.mast y τ) :=
  h.relative_post (wind_conj τ) (hs.ready_wind τ)

lemma Vane.fixed (p : Primes) (h : E.Vane e y) :
    (e : ℤ_[p]) • act (E.cof.act p qbarConj) (fun i => (y i : ℤ_[p])) =
      (fun i => (y i : ℤ_[p])) := by
  erw [act_eq, E.cof.act_conj, h.cast ℤ_[p], smul_smul, h.sq, one_smul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
