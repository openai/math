module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Ledger
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Note
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Pot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Peer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Current
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Bank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Strong

/-!
# Fixed choices for sample comparisons

At the punctures S we record one modular marking for
each positive weight n ≥ 2 and one arithmetic section and screen
for each p and branch. Compare at S throughout; the section and
screen are naturally at S ∪ {p}. The phantom `B` to keep track
of the basin. `common` supplies all such data required for a
comparison, from one bank (fixed joint level) per curve.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open P4 SampleSeed Filter

structure Desk (E : EC ℚ) (S : Finset Primes) (p : Primes) (τ : Branch p) where
  D : Screen (Λ p) (Γ × E.cofShape)
  y : E.cofShape → ℤ
  b : ℤ_[p]
  z : Γ → E.cofShape → Λ p
  model : Model (insert p S) (E.gear p (wind τ)) D
  kato : E.Kato (insert p S) τ y b z

variable {E : EC ℚ} {S : Finset Primes} {p : Primes} {τ : Branch p}

def Desk.Tight (d : E.Desk S p τ) : Prop :=
  d.b = 1 ∧ ∃ h, E.Ledger (insert p S) τ d.y d.D d.b d.z h

/-- Common exceptional set and choice of a large prime. -/
structure Office (S : Finset Primes) where
  away : Finset Primes
  key : Primes
  large : key ∉ away
  covers : S ⊆ away

variable {A : Prop} {U : Office S}

lemma Office.free (U : Office S) : ∀ᶠ p in Filter.cofinite, p ∉ U.away := by
  rw [eventually_cofinite]
  simp

lemma Office.reserve (S : Finset Primes) {P : Primes → Prop} (h : ∀ᶠ p in cofinite, P p)
    (k : ∀ U : Office S, (∀ p ∉ U.away, P p) → A) : A := by
  have pick (s : Finset Primes) : ∀ᶠ p in cofinite, p ∉ s := by
    rw [eventually_cofinite]
    simp
  obtain ⟨s,hs⟩ := (mem_cofinite.mp (h.and (pick S))).exists_finset_coe
  have out p (hp : p ∉ s) : P p ∧ p ∉ S := by
    change p ∉ (s : Set Primes) at hp
    rwa [hs,Set.notMem_compl_iff] at hp
  obtain ⟨p,hp⟩ := (pick s).exists
  exact k ⟨s,p,hp,fun q hq => Classical.byContradiction fun eq => (out q eq).2 hq⟩ (fun q hq => (out q hq).1)

structure Earn (E : EC ℚ) (B : Basin) (S : Finset Primes) (U : Office S) where
  here : (ell E).Here S
  peer : E.HasPeer
  y : ℤ → E.cofShape → ℤ
  x (n : ℕ) : Symbol (E.cof.shift n)
  desk (p : Primes) (τ : Branch p) : E.Desk S p τ
  vane (ε : ℤ) (he : ε = 1 ∨ ε = -1) : E.Vane ε (y ε)
  note (n : ℕ) (hn : 2 ≤ n) : E.Note (y ((-1)^n)) n S (x n)
  desk_y (p : Primes) (τ : Branch p) : (desk p τ).y = y (sign τ)
  tight : ∀ p ∉ U.away, ∀ τ, (desk p τ).Tight

private lemma Desk.setup (hs : (ell E).Supports S) {y} (hy : E.Vane (sign τ) y) :
    ∃ d : E.Desk S p τ, d.y = y ∧ (E.Current p → d.Tight) := by
  have he : E.Eligible p (insert p S) :=
    ⟨Finset.mem_insert_self .., hs.mono (Finset.subset_insert ..)⟩
  obtain ⟨D,m⟩ := he.model τ
  by_cases hp : E.Current p
  · obtain ⟨z,h,f⟩ := hp _ τ _ D he hy m
    exact ⟨⟨D,y,1,z,m,f.kato⟩,rfl,fun _ => ⟨rfl,h,f⟩⟩
  obtain ⟨b,z,k⟩ := exists_kato he hy
  exact ⟨⟨D,y,b,z,m,k⟩,rfl,fun h => (hp h).elim⟩

/-- Work at S with common choices for all the curves.
In continuation style to actually pass joint-level markings to the
comparison, without requiring it to remember their provenance. -/
theorem Earn.start (B : Basin) (I : Finset (EC ℚ)) (hg : Guarded S)
    (hs : ∀ E ∈ I, (ell E).Supports S)
    {P : Primes → Prop} (hP : ∀ᶠ p in cofinite, P p)
    (k : ∀ U : Office S, (∀ p ∉ U.away, P p) →
      (∀ E ∈ I, E.HasPeer → E.Earn B S U) → A) : A := by
  classical
  have om (E) (i : E ∈ I) : omitAt E.conductor ⊆ S := by
    have := NeZero.mk E.conductor_pos.ne'
    intro q hq
    by_contra h
    exact (E.degree_two q).mp (hs E i q h) (mem_omitAt.mp hq)
  obtain ⟨D,hd,e,hD⟩ := joint_level S I EC.conductor (fun E _ => E.conductor_pos.ne') om
  have : NeZero D := ⟨hd⟩
  choose y x sings using fun E i => exists_bank E D (hD E i)
  choose desk eqn tight using fun E i p τ =>
    Desk.setup (p := p) (τ := τ) (hs E i) ((sings E i).vane _ (sign_cases τ))
  have h : ∀ᶠ p in cofinite, ∀ E : I, E.val.Current p :=
    eventually_all.mpr (fun E => E.val.current_eventually)
  apply Office.reserve S (hP.and h)
  intro U hu
  apply k U (fun p hp => (hu p hp).1)
  intro E i peer
  refine ⟨⟨hg,hs E i⟩,peer,y E i, fun n => if h : 2 ≤ n then x E i n h else 0,
    desk E i,(sings E i).vane,?_,eqn E i,
    fun p hp τ => tight E i p τ ((hu p hp).2 ⟨E,i⟩)⟩
  intro n hn
  rw [dite_eq_left hn]
  exact e ▸ (sings E i).note n hn

theorem Earn.common (B : Basin) (I : Finset (EC ℚ)) (hg : Guarded S)
    (hs : ∀ E ∈ I, (ell E).Supports S)
    (k : ∀ U, (∀ E ∈ I, E.HasPeer → E.Earn B S U) → A) : A :=
  start B I hg hs (Eventually.of_forall fun _ => trivial) (fun U _ => k U)

theorem Earn.one (B : Basin) (hs : (ell E).Here S) (hp : E.HasPeer)
    (k : ∀ U, E.Earn B S U → A) : A :=
  common B {E} hs.1 (by simpa using hs.2)
    (fun _ t => k _ (t E (Finset.mem_singleton_self _) hp))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
