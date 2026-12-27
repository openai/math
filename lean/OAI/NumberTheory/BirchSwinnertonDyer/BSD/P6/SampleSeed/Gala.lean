module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Hub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Westerly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum.Performed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.Begins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Frame.Convey
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.HolWick
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.Entry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Entry

/-!
# The positive sample quorum

Fix basin, ample weight (`0 < n`), and **any** tuple of markings.
Use our de Rham frame. The quorum is available for high soundings
and every guarded entry, i.e., when additionally the punctures
support this sample.

For any mark matching a symbol (`Echo`) we read its period. Thus in
the rectangular case:

* Common rational relations on finite values; these also hold at
  infinity.
* Archimedean independence implies rational monicity,
  hence independence of the values at every prime.

And in the square case fullness at one prime propagates to all.
These results don't need ascent of global fullness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed

open _root_.CategoryTheory CategoryTheory Common P4 Graph Filter SampleFrames

variable [HighOn] {Y : SampleSeed} {n : ℕ}

/-- Fullness at some finite prime. -/
def Fills (xs : Y.coeff.ι → Symbol (Y.obj n)) : Prop :=
  ∃ p, Y.ready n p ∧ LinearIndependent ℚ_[p] (fun i => (xs i).z p)

structure Echo (x : Symbol (Y.obj n)) (m : Marking (Y.primary n)) : Prop where
  z (p : Nat.Primes) : m.z p = x.z p
  begins : Hol.Begins m x.arch

structure Gala (Y : SampleSeed) (n : ℕ) where
  pos : 0 < n
  B : Basin
  ms : Y.coeff.ι → Marking (Y.primary n)

namespace Gala
variable (g : Gala Y n)

def proj : g.B.pool.D (Y.primary n) ≅ g.B.pool.J (Y.primary n) :=
  have := proj_iso g.B.pool (Y.primary n) (Y.drWeights n g.pos)
  asIso (g.B.pool.projJ (Y.primary n))

/-- Use precisely the full de Rham panel, projected to J. -/
def q : Quorum g.B (Y.primary n) Y.coeff.ι where
  ms := g.ms
  basis := (panel g.B.pool Y n).frame.convey g.proj
  mild := (panel g.B.pool Y n).mild.convey g.proj

lemma key : g.q.basis.key = (panel g.B.pool Y n).frame.key :=
  Lambda.Frame.key_convey ..

def bases (p : Nat.Primes) : Module.Basis Y.coeff.ι ℚ_[p] ((Y.primary n).tangent p) :=
  (Y.bp n p).map (LinearEquiv.ofBijective _ (Y.mk_bijective n g.pos p))

lemma bases_eq (p : Nat.Primes) (i) :
    g.bases p i = (Y.primary n).tan p (Y.bp n p i) := by
  rw [bases, Module.Basis.map_apply]
  rfl

lemma tuned : g.q.Tuned g.bases := by
  intro p i
  rw [bases_eq, ← Pool.jetD_projJ]
  rfl

structure Clear (s : Soundings) : Prop where
  call (S : Finset Nat.Primes) : Guarded S → Y.Supports S → g.q.Call s S
  smoke {S : Finset Nat.Primes} (h : g.q.Call s S) (k : h.Load) : Quorum.Smoke g.bases h k

lemma clear : ∀ᶠ s in atTop, g.Clear s := by
  filter_upwards [g.q.eventually_call_all, Quorum.smoke (Y.flow n g.pos) g.tuned] with s a b
  refine ⟨fun S hg hs => ?_, fun h k => b _ h k⟩
  have e := (Y.entry_shift_iff n S (Y.primary n) (Iso.refl _)).mpr hs
  exact a S hg e (fun i => (g.q.ms i).entry e)

lemma some_call : ∃ s S, g.Clear s ∧ g.q.Call s S := by
  obtain ⟨s, hs⟩ := g.clear.exists
  obtain ⟨S, a, b⟩ := (eventually_guarded.and Y.eventually_supports).exists
  exact ⟨s, S, hs, hs.call S a b⟩

open P3.Raw in
private theorem real_col (i) :
    g.q.atReal.col i = (Sheet.flame g.B.toContext).hom.real ≫
      g.B.pool.cCol (Y.primary n) ((Y.bc n).col i) ≫ (g.B.pool.projJ _).real :=
  rfl

/-- Readout for **any** marking, not necessarily on our list. -/
theorem read {x : Symbol (Y.obj n)} {m : Marking (Y.primary n)}
    (e : Echo x m) (t : Y.coeff.ι → ℝ) (ht : x.arch = Y.archPaint n t) (j) :
    g.B.pool.wickCol m ≫ g.q.atReal.row j = t j • 𝟙 _ := by
  have p : g.B.pool.wickCol m = ∑ i, t i • g.q.atReal.col i := by
    rw [Pool.wickCol_eq_of_begins _ m e.begins, ht,
      archPaint, LinearMap.coe_mk, AddHom.coe_mk,
      Pool.cCol_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Pool.cCol_smul, Linear.smul_comp, Linear.comp_smul, real_col]
  rw [p, Preadditive.sum_comp, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [Linear.smul_comp, Fixture.col_row_self]
  · intro i _ ne
    rw [Linear.smul_comp, Fixture.col_row_ne _ ne, smul_zero]

variable {g} {s : Soundings} {S : Finset Nat.Primes} {h : g.q.Call s S}

/-- The independence test, and descent of the relation space. -/
theorem Clear.rectangle (hs : g.Clear s) (k : h.Load)
    {κ : Type} [Fintype κ] (xs : κ → Symbol (Y.obj n))
    (ms : κ → Marking (Y.primary n)) (w : κ → ℚ) (hw : ∀ i, w i ≠ 0)
    (hb : ∀ i, (xs i).Backed)
    (he : ∀ i, Echo (w i • xs i) (ms i)) :
    CommonRelations (fun p i => (xs i).z p) (fun i => (xs i).arch) ∧
    (LinearIndependent ℝ (fun i => (xs i).arch) →
      Mono (k.chorus ms).toQ ∧
      ∀ p : Nat.Primes, LinearIndependent ℚ_[p] (fun i => (xs i).z p)) := by
  obtain ⟨M, hM⟩ := Y.renders n xs (fun i => (hb i).arch_real)
  have read (i j) :
      g.B.pool.wickCol (ms i) ≫ g.q.atReal.row j = ((w i : ℝ) * M j i) • 𝟙 _ := by
    apply g.read (he i) ((w i : ℝ) • M.col i)
    rw [Symbol.arch_smul, hM i, map_smul, Rat.cast_smul_eq_qsmul]
  obtain ⟨c, li⟩ := (hs.smoke h k).common ms w (fun p i => (xs i).z p) M hw
    (fun p i => (he i).z p) read
  constructor
  · have f : (fun i => (xs i).arch) = fun i => Y.archPaint n (M.col i) := funext hM
    rw [f]
    exact c.map ((Y.archPaint n).restrictScalars ℚ)
  · intro hi
    exact ⟨k.chorus_mono ms w M hw read (hM.li hi), li (hM.li hi)⟩

/-- Fullness propagation for our tuple, before global ascent. -/
theorem Clear.conducts (hs : g.Clear s) (k : h.Load)
    {xs : Y.coeff.ι → Symbol (Y.obj n)}
    (he : ∀ i, Echo (xs i) (g.ms i))
    (hf : Fills xs)
    (p : Nat.Primes) :
    (k.whistle p).Heard ∧ Y.ready n p ∧ LinearIndependent ℚ_[p] (fun i => (xs i).z p) := by
  have t (l : Nat.Primes) : (k.whistle l).Heard ↔
      Y.ready n l ∧ LinearIndependent ℚ_[l] (fun i => (xs i).z l) := by
    rw [(hs.smoke h k).played,
      show (fun i => (g.q.ms i).z l) = fun i => (xs i).z l from funext (fun i => (he i).z l)]
    rfl
  obtain ⟨l, hl⟩ := hf
  have hp := (k.heard l p).mp ((t l).mpr hl)
  exact ⟨hp, (t p).mp hp⟩

end Gala

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
