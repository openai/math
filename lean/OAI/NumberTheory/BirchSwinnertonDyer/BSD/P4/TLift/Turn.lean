module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Effective
import OAI.NumberTheory.BirchSwinnertonDyer.Tag

/-!
# Bootstrap from simultaneous congruences

Integral matrix conjugation across primes. Also its row/column extraction
in terms of conjugated standard rows and columns.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TLift

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Filter Topology Common TopologicalSpace

variable (A B : Coeff) (t : Matrix B.ι A.ι ℤ) (p : Nat.Primes)

def turn (g : GalAbs ℚ) : Matrix B.ι A.ι ℤ_[p] :=
  B.act p g * t.castInt _ * A.act p g⁻¹

def spin (n : ℕ) (g : GalAbs ℚ) : Matrix B.ι A.ι (ZMod (p.val ^ n)) :=
  (turn A B t p g).map (PadicInt.toZModPow n)

def Fixed : Prop :=
  ∀ᶠ g in 𝓝 (1 : GalAbs ℚ),
    B.act p g * t.castInt _ = t.castInt _ * A.act p g

lemma turn_mul (g h : GalAbs ℚ) :
    turn A B t p (g*h) = B.act p g * turn A B t p h * A.act p g⁻¹ := by
  simp only [turn, mul_inv_rev, map_mul, Matrix.mul_assoc]

lemma spin_one (n : ℕ) : spin A B t p n 1 = t.castInt _ := by
  ext
  simp [spin, turn]

lemma spin_loc (n : ℕ) : IsLocallyConstant (spin A B t p n) := by
  have hc : Continuous (turn A B t p) :=
    ((B.continuous_act p).matrix_mul continuous_const).matrix_mul
      ((A.continuous_act p).comp continuous_inv)
  exact (IsLocallyConstant.iff_continuous _).mpr <| continuous_matrix fun i j =>
    (PadicInt.continuous_toZModPow n).comp (hc.matrix_elem i j)

lemma turn_cast (g : GalAbs ℚ) (z : Matrix B.ι A.ι ℤ)
    (h : ∀ n, spin A B t p n g = z.castInt _) :
    turn A B t p g = z.castInt _ := by
  ext i j
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  change spin A B t p n g i j = _
  rw [h]
  simp

variable {A B t p}

lemma Fixed.loc (hp : Fixed A B t p) : IsLocallyConstant (turn A B t p) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hg : Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    simpa using! ((continuous_const (y := g⁻¹)).mul continuous_id).tendsto g
  filter_upwards [hg.eventually hp] with h hh
  calc
    _ = turn A B t p (g * (g⁻¹ * h)) := by simp
    _ = _ := by
      rw [turn_mul, turn, hh, Matrix.mul_assoc (t.castInt _), ← map_mul]
      simp [turn]

variable (A B t)

/-- Anchor clopen U; readout clopen V for γ. -/
structure Calm (γ : ArchSector) (U V : Clopens ArchSector) (p : Nat.Primes) (n : ℕ) :
    Prop where
  fixed (x : ArchSector) : x ∈ U → spin A B t p n x.gal⁻¹ = t.castInt _
  constant (x : ArchSector) : x ∈ V → spin A B t p n x.gal = spin A B t p n γ.gal

variable {A B t}

private lemma localize (hp : Fixed A B t p)
    (ℓ : Nat.Primes) (n : ℕ) (γ : ArchSector) :
    ∃ U V : Clopens ArchSector, Set.Nonempty (U : Set ArchSector) ∧ Set.Nonempty (V : Set ArchSector) ∧
      (∀ m, Calm A B t γ U V p m) ∧ Calm A B t γ U V ℓ n := by
  let f (g : GalAbs ℚ) := (turn A B t p g, spin A B t ℓ n g)
  have hf : IsLocallyConstant f := hp.loc.prodMk (spin_loc A B t ℓ n)
  let U : Clopens ArchSector :=
    ⟨{x | f x.gal⁻¹ = f 1},
      (hf.comp_continuous (continuous_subtype_val.inv)).isClopen_fiber _⟩
  let V : Clopens ArchSector :=
    ⟨{x | f x.gal = f γ.gal},
      (hf.comp_continuous continuous_subtype_val).isClopen_fiber _⟩
  refine ⟨U, V, ⟨1, by change f (1 : GalAbs ℚ)⁻¹ = f 1; rw [inv_one]⟩, ⟨γ, rfl⟩, ?_, ?_⟩
  · intro m
    have hh {g h} (he : f g = f h) : spin A B t p m g = spin A B t p m h := by
      have e : turn A B t p g = turn A B t p h := congrArg Prod.fst he
      rw [spin, spin, e]
    exact ⟨fun _ h => (hh h).trans (spin_one ..), fun _ h => hh h⟩
  · exact ⟨fun _ h => (congrArg Prod.snd h).trans (spin_one ..), fun _ h => congrArg Prod.snd h⟩

/-- Any anchor and readout clopens; two sets of tests. -/
def Matched (A B : Coeff) (t : Matrix B.ι A.ι ℤ) (p : Nat.Primes) : Prop :=
  ∀ (γ : ArchSector) (U V : Clopens ArchSector),
    Set.Nonempty (U : Set ArchSector) → Set.Nonempty (V : Set ArchSector) →
    ∀ (ℓ : Nat.Primes) (n : ℕ), ∃ z : Matrix B.ι A.ι ℤ,
      (∀ m, Calm A B t γ U V p m → spin A B t p m γ.gal = z.castInt _) ∧
      (Calm A B t γ U V ℓ n → spin A B t ℓ n γ.gal = z.castInt _)

private lemma sector (hp : Fixed A B t p) (h : Matched A B t p) (γ : ArchSector) :
    ∃ z : Matrix B.ι A.ι ℤ, ∀ ℓ, turn A B t ℓ γ.gal = z.castInt _ := by
  have finiteTest (ℓ : Nat.Primes) (n : ℕ) :
      ∃ z : Matrix B.ι A.ι ℤ, turn A B t p γ.gal = z.castInt _ ∧
        spin A B t ℓ n γ.gal = z.castInt _ := by
    obtain ⟨U,V,hU,hV,cp,cl⟩ := localize hp ℓ n γ
    obtain ⟨z,b,c⟩ := h γ U V hU hV ℓ n
    exact ⟨z,turn_cast A B t p _ z (fun m => b m (cp m)), c cl⟩
  obtain ⟨z,hz,_⟩ := finiteTest p 0
  refine ⟨z, fun ℓ => turn_cast A B t ℓ _ z fun n => ?_⟩
  obtain ⟨w,hw,e⟩ := finiteTest ℓ n
  rwa [Matrix.castInt_injective ℤ_[p] (hz.symm.trans hw)]


private lemma orbit (hp : Fixed A B t p) (h : Matched A B t p) (g : GalAbs ℚ) :
    ∃ z : Matrix B.ι A.ι ℤ, ∀ ℓ, turn A B t ℓ g = z.castInt _ := by
  rcases gaussSub_cases g with hg | hg
  · exact sector hp h ⟨g,hg⟩
  · obtain ⟨z,hz⟩ := sector hp h ⟨_,hg⟩
    refine ⟨B.conj * z * A.conj, fun ℓ => ?_⟩
    rw [Matrix.castInt_mul, Matrix.castInt_mul, ← hz ℓ, ← A.act_conj, ← B.act_conj]
    simpa [ArchSector.gal, ← mul_assoc] using
      turn_mul A B t ℓ qbarConj (qbarConj * g)

/-- From simultaneous matching to the integral packet. -/
theorem bootstrap (hp : Fixed A B t p) (h : Matched A B t p) :
    ∃ f : Coeff.GeoMap A B, f.matrix = t := by
  choose z hz using orbit hp h
  refine ⟨⟨t,z,?_,?_⟩, rfl⟩
  · intro ℓ g
    rw [← hz, turn, Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hp.loc g] with x hx
    exact Matrix.castInt_injective ℤ_[p] ((hz x p).symm.trans (hx.trans (hz g p)))


variable (A B t p)

private lemma sandwich_turn (i : B.ι) (j : A.ι) (g : GalAbs ℚ) (a b : Unit) :
    (turn B .unit (Coord.row ℤ i) p g⁻¹ * t.castInt ℤ_[p] *
      turn .unit A (Coord.col ℤ j) p g⁻¹) a b = turn A B t p g i j := by
  rw [turn, turn, Coord.castInt_row, Coord.castInt_col, Coeff.triv_act, Coeff.triv_act,
    Matrix.one_mul, Matrix.mul_one, inv_inv]
  rw [← Matrix.mul_assoc, Coord.mul_col_apply, Matrix.mul_assoc,
    Matrix.mul_assoc, Coord.row_mul_apply]
  rw [turn, Matrix.mul_assoc]


/-- Read an entry of the conjugated matrix by inserting the conjugated
Betti column and row (inverse conjugation). -/
lemma sandwich (i : B.ι) (j : A.ι) (n : ℕ) (g : GalAbs ℚ)
    (k : ℤ) (h : spin A B t p n g i j = k) :
    spin B .unit (Coord.row ℤ i) p n g⁻¹ * t.castInt (ZMod (p.val ^ n)) *
      spin .unit A (Coord.col ℤ j) p n g⁻¹ = k • 1 := by
  have red : (t.castInt ℤ_[p]).map (PadicInt.toZModPow n) = t.castInt _ := by ext; simp
  rw [spin, spin, ← red, ← Matrix.map_mul, ← Matrix.map_mul]
  ext a b
  rw [Matrix.map_apply, sandwich_turn]
  cases a; cases b
  exact h.trans (by simp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TLift
