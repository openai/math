module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invoice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum.Call.Load.Knit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum.Smoke
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Sound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.Entry


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits Subobject
open BSD.SharedCat

open Filter

namespace BSD.P4.Tilt
open Common Graph Strict Landing Parity Filling Basin Soundings

variable {Y : Primary} {ι : Type} [Fintype ι] {B : Basin}
  {Q : Quorum B Y ι} {p : Nat.Primes}
  {b : (p : Nat.Primes) → Module.Basis ι ℚ_[p] (Y.tangent p)}
  {g : B.Gravel} {s : Soundings} {r : Radius p} {S : Finset Nat.Primes}
  {ice : Iceberg Y p (b p)}

private lemma solve {a b c d x : ℝ} (e : a-d=x) (f : b=x+c) : d = a-b+c := by linarith

lemma High.read (hi : High ice g r s) (flow : Y.obj.Flow)
    (t : Q.Tuned b) {h : Q.Call s S} (k : h.Load) :
    (Y.obj.Frost p ↔ k.Luck) ∧
    ((k.whistle p).Heard ↔
      Y.obj.Frost p ∧ LinearIndependent ℚ_[p] (fun i => (Q.ms i).z p)) ∧
    ((k.whistle p).Heard →
      (k.whistle p).shift =
        -(Y.obj.thawIx S p (fun i => (Q.ms i).z p) (b p) : ℝ) * Real.log p) ∧
    (∀ {κ : Type} [Fintype κ] (ms : κ → Marking Y) (a : κ → ℤ_[p]),
      k.NoteRel p ms (fun i => (a i : ℚ_[p])) ↔
        ∑ i, (a i : ℚ_[p]) • (ms i).z p = 0) := by
  have H := hi.harbor h (d:=fun i => s.depth S i p) (fun _ => rfl)
  obtain ⟨M⟩ := H.sails g
  obtain ⟨K⟩ := k.knits M
  obtain ⟨δ, sprays, promise⟩ := sound B H.sup_guard H.hp H.sup_entry flow ice
  obtain ⟨f, early⟩ := hi.pays flow t M sprays
  have sd := promise (H.drift g).press M.bench.mooring (inBlock _) f
    ⟨K.coverage, (H.drift g).light_all rfl, K.covers, K.low, K.tf, inBlock_iso, early.sharp,
      early.pitch, early.braced, K.promote⟩
  have mark (m : Marking Y) := m.entry H.sup_entry
  obtain ⟨l, r⟩ := sd.square Q.ms (fun i => mark (Q.ms i)) K.b fun i => by
    rw [K.col i]
    exact K.tied _ _
  refine ⟨sd.frost.trans K.luck.symm, K.hears.trans l, fun heard => ?_, ?_⟩
  · obtain ⟨based, e⟩ := r (K.hears.mp heard)
    have q := K.charged based
    rw [← transfer Q, ← e]
    exact solve q (early.charge sd.gradeF)
  · intro κ _ ms a
    exact (K.rel ms a).trans (sd.relates ms (fun i => mark (ms i))
      (fun i => K.α (ms i)) (fun i => K.tied _ _) K.ρ a)

theorem spark (flow : Y.obj.Flow) (t : Q.Tuned b) :
    ∀ᶠ s in atTop, ∀ S (h : Q.Call s S) (k : h.Load), Quorum.Smoke b h k := by
  obtain ⟨r, hi⟩ := high (fun p => Classical.choice (iceberg Y p (b p)))
    (Classical.arbitrary B.Gravel)
  filter_upwards [hi] with s high S h k
  have d (p) := (high p).read flow t k
  exact ⟨fun p => (d p).1, fun p => (d p).2.1, fun p => (d p).2.2.1,
    fun p _ _ ms a => (d p).2.2.2 ms a⟩

end BSD.P4.Tilt

end OAI.NumberTheory.BirchSwinnertonDyer
