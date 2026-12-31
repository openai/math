module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.Call
public import OAI.NumberTheory.Langlands.Cyc.Point
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.Cyc.Contact

/-! Contact API for dynamic trajectories. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup

def arguments {p : ℕ} [Fact p.Prime] {J : Type} (u : J → Cyc.Pt p) : J → Cyc.K p :=
  fun j => (u j).val

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {J : Type}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Vocalise (s : Cyc.Pt p → Traj p ι) : Prop where
  sane (u) : (s u).Sane
  contact : ∃ C > 0, ∀ u v : Cyc.Pt p, ∀ D, 0 ≤ D →
    Cyc.Contact (C * D) u.val v.val → (s u).See (s v) 1 D

structure Airtight (b : S.Ledger J) (P : l.Stop J) (c : S.Dial) (j : ℝ)
    (song : (J → Cyc.Pt p) → Traj p S.Main) : Prop where
  sane (u) : (song u).Sane
  contact : ∃ C > 0, ∀ u v, ∀ D, 0 ≤ D →
    (∀ i, Cyc.Contact (C * D) (arguments u i) (arguments v i)) →
      (song u).See (song v) 1 D
  call {u} {q : l.Quake} {y : q.Pair} :
    b.Call P (arguments u) q y →
      (song u).Fully (((y.site P.s).traj c none).shift j) 1

variable {b : S.Ledger J} {P : l.Stop J} {c : S.Dial} {j : ℝ}
  {song : (J → Cyc.Pt p) → Traj p S.Main}

lemma Airtight.vocalise [DecidableEq J] (h : Airtight b P c j song)
    (y : J) (u : J → Cyc.Pt p) : Vocalise (song ∘ Function.update u y) := by
  obtain ⟨C,hC,hd⟩ := h.contact
  refine ⟨fun _ => h.sane _, C,hC, fun v w D hD hc => hd _ _ D hD fun i => ?_⟩
  by_cases hi : i = y
  · simpa only [arguments, hi, Function.update_self]
  simp only [arguments, Function.update_of_ne hi]
  exact Cyc.Contact.refl ..

open Filter Topology in
lemma Airtight.bounded [Finite J] (h : Airtight b P c j song) {k u}
    (hb : (song u).Bounded k) (v) : (song v).Bounded k := by
  obtain ⟨C,hC,hd⟩ := h.contact
  have hc : ∀ᶠ D in 𝓝[>] (0 : ℝ),
      ∀ i, Cyc.Contact (C * D) (arguments u i) (arguments v i) := by
    rw [eventually_all]
    intro i
    have hu := (u i).property
    have hv := (v i).property
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (ge_mem_nhds (div_pos (lt_min hu.vpos hv.vpos) hC))] with D hD
    exact (hu.contact hv).mono ((le_div_iff₀' hC).mp hD)
  obtain ⟨D,hD,hc⟩ := (eventually_mem_nhdsWithin.and hc).exists
  exact (hd _ _ D (le_of_lt hD) hc).bounded_one hD (h.sane _).step hb

lemma Airtight.bounded_call [Finite J] (h : Airtight b P c j song) {k u}
    {q : l.Quake} {y : q.Pair} (hc : b.Call P (arguments u) q y)
    (hb : (((y.site P.s).traj c none).shift j).Bounded k) (v) :
    (song v).Bounded k := by
  have h1 := (h.call hc 1).symm
  rw [inv_one] at h1
  exact h.bounded (h1.bounded_one zero_lt_one (h.sane _).step hb) v

end OAI.NumberTheory.Langlands.ArithmeticShtukas
