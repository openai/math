module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.CordFlare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Coordinates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Vane

/-!
# Reading twins in Betti cycle coordinates

For an extension by a kernel with elliptic-cycle coordinates,
defining the beam as the row against y (the test cycle),
we turn lift formulas into a backed symbol with two readouts.
Uses Coordinates and Chip.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Plate ExtQ Cord _root_.Matrix Matrix P4
open scoped TensorProduct ComplexConjugate

variable {E : EC ℚ} {n : ℕ} {y : E.cofShape → ℤ}

/-- The beam reads $x^t J y$, i.e. $-y^t J x$.
Thus in PD convention on $H^1$ this will pair against $\eta$ on the right. -/
def beam {V : Cord meshQ} (f : V.Coordinates (E.cof.shift n)) (y : E.cofShape → ℤ) :
    V.space →ₗ[ℚ] ℚ where
  toFun x := E.brace (f.coord x) (fun i ↦ (y i : ℚ))
  map_add' x x' := by rw [map_add, EC.brace_add_left]
  map_smul' r x := by rw [map_smul, EC.brace_smul_left]; rfl

variable {V : Cord meshQ}

lemma row_beam (f : V.Coordinates (E.cof.shift n)) (y : E.cofShape → ℤ)
    {K : Type} [Field K] [CharZero K] (x : K ⊗[ℚ] V.space) :
    BC.row (beam f y) x = E.brace (f.send K x) (fun i ↦ (y i : K)) := by
  induction x using induction_emb with
  | add => rw [map_add, map_add, EC.brace_add_left]; congr 1
  | smul => rw [map_smul, map_smul, EC.brace_smul_left, smul_eq_mul]; congr 1
  | emb x =>
    rw [row_emb]
    refine (E.map_brace _ _ (Rat.castHom K)).trans ?_
    congr 1
    · exact funext fun i ↦ (f.send_emb x i).symm
    · funext; simp

private lemma brace_star (hy : E.cof.conj *ᵥ y = ((-1:ℤ)^n) • y)
    (a : E.cofShape → ℂ)
    (ha : (E.cof.shift n).conj.castInt ℂ *ᵥ a = star a) :
    E.brace (fun i ↦ (y i : ℂ)) (star a) = -E.brace (fun i ↦ (y i : ℂ)) a := by
  let Y := fun i ↦ (y i : ℂ)
  let M := E.cof.conj.castInt ℂ
  have he : M *ᵥ Y = (((-1:ℤ)^n : ℤ) : ℂ) • Y := by
    funext i
    simpa [M,Y,mulVec,dotProduct] using
      congrArg (fun b : E.cofShape → ℤ => (b i : ℂ)) hy
  rw [Coeff.shift_conj] at ha
  rw [← ha, ← E.brace_conj, he, EC.brace_smul_left]
  rw [show ((-1:ℤ)^n • E.cof.conj).castInt ℂ =
        (((-1:ℤ)^n : ℤ) : ℂ) • M by ext i j; exact Int.cast_mul ..,
      smul_mulVec, EC.brace_smul_right]

private lemma brace_read (hy : E.cof.conj *ᵥ y = ((-1:ℤ)^n) • y)
    (a b : E.cofShape → ℂ)
    (ha : (E.cof.shift n).conj.castInt ℂ *ᵥ a = star a)
    (hb : ∀ i, ((a i).im : ℂ) = -b i) :
    E.brace (fun i ↦ (y i : ℂ)) a =
      Complex.I * E.brace b (fun i ↦ (y i : ℂ)) := by
  have h : a = star a + (-2*Complex.I) • b := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, Complex.star_def]
    have := Complex.sub_conj (a i)
    push_cast at this
    rw [hb] at this
    linear_combination this
  let Y := fun i ↦ (y i : ℂ)
  have he := congrArg (E.brace Y) h
  rw [EC.brace_add_right, brace_star hy _ ha, EC.brace_smul_right,
      EC.brace_comm E Y b] at he
  linear_combination he / 2

namespace Twin

variable (T : Twin V)

/-- Reading the columns: a Chip on this very extension. -/
structure Link where
  neg : V.Negative
  lift : T.U.space
  above : T.p lift = 1
  real : T.U.real lift = lift
  col : V.Letter
  arch : emb ℂ lift - T.i.baseChange ℂ col.arch ∈ T.U.hodge.F 0
  gal (p : Nat.Primes) (g) :
    T.U.gal p g (emb _ lift) - emb _ lift = T.i.baseChange _ (col.z p g)

theorem link_exists (h : V.Negative) : Nonempty T.Link := by
  have hu := T.honest
  obtain ⟨v,hv,hvr⟩ := T.seq.exists_real_lift hu
  obtain ⟨c,hc,hcz⟩ := T.seq.chip_col hu v hv
  exact ⟨⟨h,v,hv,hvr,c,hc,hcz⟩⟩

namespace Link
variable {T} (L : T.Link) (f : V.Coordinates (E.cof.shift n))

def chip : V.Chip :=
  ⟨T.U,T.i,T.p,T.seq,L.neg,T.honest,L.lift,L.above,L.real,L.col,L.arch,L.gal⟩

abbrev mark : Symbol (E.cof.shift n) := f.mark L.col

theorem backed (hp : PathMark.Pathed T.U T.p) : (L.mark f).Backed :=
  f.backed L.chip hp

theorem arch_glows
    (hy : E.cof.conj *ᵥ y = ((-1:ℤ)^n) • y)
    {w} (hg : T.Glows (beam f y) w) :
    E.brace (fun i ↦ (y i : ℂ)) (L.mark f).arch = Complex.I * w := by
  obtain ⟨v,hv,hv1,b,hi,rfl⟩ := hg
  have h1 : BC.row T.p v = 1 := by simp [BC.row,hv1]
  have hb : imag L.col.arch = -b := L.chip.imag_arch_eq hv h1 hi
  rw [row_beam]
  apply brace_read hy
  · exact f.arch_real L.neg.toHonest _ L.chip.good.real
  · intro j
    rw [mark, Coordinates.mark_arch, ← Coordinates.send_imag, hb, map_neg, Pi.neg_apply]

theorem gal_lift
    {p : Nat.Primes} {z} (hz : T.HasLift p z) :
    Patch.Coin ((E.cof.shift n).actQ p) ((L.mark f).z p) (fun g ↦ f.send _ (z g)) := by
  obtain ⟨u,h1,hz⟩ := hz
  have hu : BC.row T.p u = 1 := by simp [BC.row,h1]
  obtain ⟨d,hd⟩ := L.chip.compare_lift p hu hz
  refine ⟨f.send _ d, funext fun g ↦ sub_eq_iff_eq_add'.mp ?_⟩
  change f.send _ (L.chip.col.z p g) - _ = _
  rw [← map_sub, hd, map_sub, Coordinates.send_gal]
  rfl

end Link
end Twin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
