module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sharp.Nominal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QOrigin
public import Mathlib.CategoryTheory.Abelian.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Songbird

/-!
# Statement and consequences
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

section


open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Sharp
open SharedCat Canvas Rect Graph P3.Vol

attribute [local instance] Abelian.hasFiniteBiproducts

variable (B : Basin) {p : Site} {M : Type} (w : Swatch p M)
  {ι : Type} [Fintype ι]

theorem packed_rank_of (z : Nat.Primes)
    (f : Fixture ι ((Log.Raw.unit B.R.A).finite z) ((B.pool.J w.Y).finite z)) :
    QForm.rank (packed B w.Y) = (Fintype.card ι : ℝ) := by
  -- as in apiece, present and pitch
  let f' := f.pre ((Log.Raw.baseChange B.R.W.aAQ ⋙ Log.Raw.baseChange (B.R.af z)).mapIso
    (P3.Raw.Sheet.flame B.toContext))
  let X := (Nest.source B ι).toQ
  let e : X.adic z ≅ (packed B w.Y).adic z :=
    ((Nest.eggs B ι).image (Lat.adicFunctor _ z)).mapIso (f'.forward z) (Nest.head _ z _) ≪≫
      (Nest.head _ z _).symm
  calc
    _ = QForm.rank X := by
      rw [← QForm.pdim_adic z, ← QForm.pdim_adic z]
      exact ((X.pban z).pdim_iso e).symm
    _ = QForm.rank (⨁ fun _ : ι => B.R.W.toQ) :=
      QForm.rank.len_iso (((Nest.eggs B ι).image (Lat.toQFunctor _)).mapIso
        (Fixture.standard _ _) (wireIso B w))
    _ = _ := by
      have : QForm.rank B.R.W.toQ = 1 := B.R.W_dim
      rw [QForm.rank.len_biproduct]
      simp [this]

theorem packed_rank (q : Quorum B w.Y ι) :
    QForm.rank (packed B w.Y) = (Fintype.card ι : ℝ) :=
  packed_rank_of B w ⟨2, Nat.prime_two⟩ (q.basis.fin _)

lemma copies_rank (Y : Primary) (k : ℕ) :
    QForm.rank (copies (packed B Y) k) = (k : ℝ) * QForm.rank (packed B Y) := by
  rw [copies, QForm.rank.len_biproduct]
  simp

def size (v : Place ℚ) (Z : B.R.sat.RAb) : ℝ :=
  match v with
  | .infinite _ => dim Z
  | .finite p => pdim p Z

lemma place_rank (v : Place ℚ) (Y : Primary) (k : ℕ) :
    size B v (QForm.realize v (copies (packed B Y) k)) =
      (k : ℝ) * QForm.rank (packed B Y) := by
  rw [← copies_rank]
  cases v with
  | infinite => rfl
  | finite p => exact QForm.pdim_adic p _

/-- Extend realization to towers, after matching universes. -/
abbrev place (v : Place ℚ) :
    Tunnel (QForm B.R.sat) (AsSmall.{1} B.R.sat.RAb) :=
  Tunnel.std (QForm.realizeFunctor _ v ⋙ AsSmall.equiv.functor)

variable [Finite M] {J : Finset ℝ} (ne : J.Nonempty) (h : ↑J ⊆ B.model.axes)
include ne h

theorem place_summands (v : Place ℚ) (k : ℕ) :
    Nonempty (Retract
      (PIP.const.obj (AsSmall.equiv.functor.obj (QForm.realize v (copies (packed B w.Y) k))))
      ((place B v).pip.obj ((star B w J).homology J.card))) := by
  obtain ⟨r⟩ := summands B w ne h k
  exact ⟨((place B v).basePIP.app _).symm.retract.trans (r.map _)⟩

theorem too_large (pos : 0 < QForm.rank (packed B w.Y)) :
    ¬ PIP.const.essImage ((star B w J).homology J.card) := by
  rintro ⟨Z,⟨e⟩⟩
  obtain ⟨k,l⟩ := exists_nat_gt (QForm.rank Z / QForm.rank (packed B w.Y))
  obtain ⟨r⟩ := summands B w ne h k
  obtain ⟨f,hf⟩ := PIP.const.map_surjective (r.i ≫ e.inv)
  have : Mono f := PIP.const.mono_of_mono_map (by rw [hf]; infer_instance)
  have u := QForm.rank.len_le_of_mono f
  rw [copies_rank] at u
  exact ((div_lt_iff₀ pos).mp l).not_ge u

open scoped ZeroObject in
theorem nonzero (pos : 0 < QForm.rank (packed B w.Y)) :
    ¬ IsZero ((star B w J).homology J.card) :=
  fun z => too_large B w ne h pos ⟨0,⟨(PIP.const.map_isZero (isZero_zero _)).iso z⟩⟩

end BSD.P4.Sharp

end

section


open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Sharp
open SharedCat Canvas Rect P3.Vol

attribute [local instance] Abelian.hasFiniteBiproducts

variable (B : Basin) {M : Type} [Fintype M] {p : Site} (w : Swatch p M)

/-- Ordered marks; summing the unit objects in Q. -/
def startIso :
    PIP.const.obj (⨁ fun _ : M => B.R.W.toQ) ≅ (graph B w).pad :=
  PIP.const.mapBiproduct _ ≪≫
    biproduct.mapIso (fun _ => PIP.const.mapIso (wireIso B w).symm)

/-- The two legs of the pullback are given literally by the marks. -/
def leg (i : ℝ) := (startIso B w).hom ≫ tap (graph B w) i

/-- Last cohomology (on nonempty finite J). -/
abbrev tip (J : Finset ℝ) := (star B w J).homology J.card

/-- Summands: copies of the packed Lie object. -/
abbrev payload (k : ℕ) := copies (packed B w.Y) k

/-- Exact range, last cohomology, and recovering the marks. -/
structure Conclusion : Prop where
  exact_range {J : Finset ℝ} : ↑J ⊆ B.model.axes → (n : ℤ) → n ≠ J.card →
    (star B w J).ExactAt n
  pair {i j : ℝ} : i ∈ B.model.axes → j ∈ B.model.axes → i < j →
    IsPullback (leg B w i) (leg B w j)
      ((graph B w).V.map (@FaceBig.fst _ _ i j))
      ((graph B w).V.map FaceBig.snd)
  summands {J : Finset ℝ} : J.Nonempty → ↑J ⊆ B.model.axes → (k : ℕ) →
    Nonempty (Retract (PIP.const.obj (payload B w k)) (tip B w J))
  size (k : ℕ) : QForm.rank (payload B w k) = (k : ℝ) * Fintype.card M
  local_size (k : ℕ) (v : Place ℚ) :
    Sharp.size B v (QForm.realize v (payload B w k)) = (k : ℝ) * Fintype.card M
  large {J : Finset ℝ} : J.Nonempty → ↑J ⊆ B.model.axes → 0 < Fintype.card M →
    ¬ IsZero (tip B w J) ∧ ¬ PIP.const.essImage (tip B w J)

section
variable {C : Type*} [Category* C] [Abelian C] [HasProducts.{0} C] (x : Sketch ℝ M C) (J : Finset ℝ)

/-- The marked complex is zero above degree |J|; recall its positive terms
are products over faces of that size. -/
lemma above (n : ℤ) (h : J.card < n) : IsZero ((x.chain J).X n) := by
  have e : IsZero ((FaceBig.co J x.V).X n) :=
    (IsZero.iff_id_eq_zero _).mpr (FaceBig.ext _ _ fun i hi => by
      have := Finset.card_le_card (Finset.coe_subset.mp i.property.1)
      omega)
  have := (x.marked J).isIso_incl_f n (by omega)
  exact e.of_iso (asIso ((x.marked J).incl.f n)).symm

end

open Graph

lemma conclude (t : TrueMarks B w) (Q : Quorum B w.Y M) :
    Conclusion B w where
  exact_range {J} h n l := by
    rcases lt_or_gt_of_ne l with lt | gt
    · exact t.low h n lt
    exact .of_isZero (above _ _ _ gt)
  pair i j l := by
    apply (t.two i j l).of_iso' (startIso B w) (.refl _) (.refl _) (.refl _) <;> simp [leg]
  summands := Sharp.summands B w
  size k := by rw [payload, copies_rank, packed_rank B w Q]
  local_size k v := by rw [payload, place_rank, packed_rank B w Q]
  large ne h hp := by
    have : 0 < QForm.rank (packed B w.Y) := by rw [packed_rank B w Q]; exact_mod_cast hp
    exact ⟨nonzero B w ne h this, too_large B w ne h this⟩

end BSD.P4.Sharp

end

end OAI.NumberTheory.BirchSwinnertonDyer
