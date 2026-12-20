module

public import OAI.NumberTheory.BSD.C06.Ice.Board
public import OAI.NumberTheory.BSD.C04.Packet.Relabel
public import OAI.NumberTheory.BSD.AG.Metric.TurnPt
public import OAI.NumberTheory.BSD.AuxCurve
public import OAI.NumberTheory.BSD.Central.Arith.Projects
import OAI.NumberTheory.BSD.C04.Packet.Frob
import OAI.NumberTheory.BSD.AG.Metric.DyadFrob

/-!
# A sector switching the directions

At an inert good prime. We use a spot controlling a finite grid of labels —
not assuming the Frobenius relabeling is uniform across the rational place.
The sector itself is an ordinary place and receives the specialization
by projection.

The exponent used here is −1: dual crossing goes from the low label
to the high label, and the low band is the high band shifted by −log p.
-/

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.C06.Ice
open RankCircuits RankCircuits.EC

public section

/-- A sector together with an ice grid. -/
structure Switch (n : ℕ) (S : ArithSys) (p : Nat.Primes) where
  x : S.A.Place
  branch : (S.place p).Branch x
  projects : (S.place p).Projects x
  u : Dyad
  f : Dyad ≃+ Dyad
  anti (g) : turnDyad (f g) = -f (turnDyad g)
  order : Function.Injective (fun i : Rows n => i.val • u)
  rel_a (i) :
    S.FrobTest auxCurve p (-1) x ((Pattern.mkLow n u turnDyad).a i)
      ((Pattern.mkHigh n u turnDyad f).a i)
  rel_b (i) :
    S.FrobTest auxCurve p (-1) x ((Pattern.mkLow n u turnDyad).b i)
      ((Pattern.mkHigh n u turnDyad f).b i)

namespace Switch

variable {n : ℕ} {S : ArithSys} {p : Nat.Primes} (σ : Switch n S p)

@[expose] def lo : Pattern n Dyad := Pattern.mkLow n σ.u turnDyad

@[expose] def hi : Pattern n Dyad := Pattern.mkHigh n σ.u turnDyad σ.f

lemma good_lo : σ.lo.Good turnDyad :=
  Pattern.goodLow _ _ turnDyad_turnDyad σ.order

lemma good_hi : σ.hi.Good turnDyad :=
  Pattern.goodHigh _ _ turnDyad_turnDyad σ.order σ.f σ.anti

private lemma long (m : ℕ) :
    ∃ u : Dyad, Function.Injective (fun i : Fin m => i.val • u) := by
  obtain ⟨u, hu⟩ : ∃ u : Dyad, ¬ m.factorial • u = 0 := by
    by_contra! h
    let : NeZero m.factorial := ⟨(Nat.factorial_pos m).ne'⟩
    let f : Dyad → RankCircuits.EC.Grid m.factorial := fun x =>
      ⟨x, (Dyad.grid_iff_smul _ _).mpr (h x)⟩
    have : Finite Dyad := Finite.of_injective f fun _ _ eq =>
      Subtype.ext (congrArg (fun y : RankCircuits.EC.Grid m.factorial => y.val) eq)
    exact not_finite Dyad
  have key {i j : Fin m} (hlt : i.val < j.val) : i.val • u ≠ j.val • u := by
    intro h
    apply hu
    obtain ⟨r, hr⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hlt)
      ((Nat.sub_le j.val i.val).trans j.isLt.le)
    rw [hr, mul_comm, mul_smul, sub_nsmul u hlt.le, h, add_neg_cancel, smul_zero]
  refine ⟨u, fun {i j} h => ?_⟩
  rcases lt_trichotomy i.val j.val with hlt|he|hgt
  · exact (key hlt h).elim
  · exact Fin.ext he
  · exact (key hgt h.symm).elim

theorem exists_switch (n : ℕ) (S : ArithSys)
    (good : auxCurve.Good p) (inert : p.val % 4 = 3) :
    Nonempty (Switch n S p) := by
  obtain ⟨u, hu⟩ := long (2*n)
  obtain ⟨k, hk⟩ := Dyad.exists_mem_grid u
  have range (g : Dyad) : g ∈ Set.range (Dyad.ofGrid k) ↔ (2^k : ℕ) • g = 0 := by
    rw [← Dyad.grid_iff_smul]
    exact ⟨by rintro ⟨g, rfl⟩; exact g.property, fun h => ⟨⟨g,h⟩, rfl⟩⟩
  obtain ⟨F, _, _, hF⟩ :=
    exists_frob_grid auxCurve (by positivity) (Dyad.ofGrid_injective k) range
  obtain ⟨v⟩ : Nonempty (Spot F (some p)) := inferInstance
  obtain ⟨e, he⟩ := Spot.exists_inducing_pad v
  obtain ⟨τ, hτ⟩ := hF good v (-1)
  let f := (dyadFrob auxCurve e).symm
  have rel (g : Dyad) (hg : (2^k : ℕ) • g = 0) :
      S.FrobTest auxCurve p (-1) (S.spot v) g (f g) := by
    obtain ⟨x, rfl⟩ := (range g).mpr hg
    have eq := hτ x e he
    rw [zpow_neg, zpow_one] at eq
    change f _ = _ at eq
    exact eq.symm ▸ S.frobTest_spot (hτ x)
  rw [Dyad.grid_iff_smul] at hk
  have mul (i : Fin n) : (2^k : ℕ) • (i.val • u) = 0 := by rw [smul_comm, hk, smul_zero]
  exact ⟨{
    x := S.spot v
    branch := S.branch v
    projects := ⟨(S.branch v).each, S.down_spec v⟩
    u := u
    f := f
    anti g := by
      apply (dyadFrob auxCurve e).injective
      rw [dyadFrob_turnDyad inert, map_neg]
      simp only [f, AddEquiv.apply_symm_apply]
    order := hu
    rel_a i := rel (turnDyad (-(i.val • u))) (by rw [← map_nsmul, smul_neg, mul, neg_zero, map_zero])
    rel_b i := rel _ (mul i)
  }⟩

end Switch
end
end OAI.NumberTheory.BSD.C06.Ice
