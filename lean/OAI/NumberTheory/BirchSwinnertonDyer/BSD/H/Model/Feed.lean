module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Tape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.World
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.RoomMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth

/-! Digit naturality for integral matrices on width tapes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter Topology

namespace BSD.H.Model
open P2 P2.Count

variable {σ : Scale}
open Primary NumberField
variable {c d : Coords σ}

/-- Makes spools defeq P2 wires. -/
def width (σ : Scale) (u : ℝ) : Radix σ :=
  .standard σ (u • Pole.H).width

@[simp] lemma width_eq (u : ℝ) : (width σ u).width = u⁺ := by
  change (u • Pole.H).width⁺ = _
  rw [Pole.width_smul,Pole.width_H,mul_one]

/-- Embed integral matrices into the fixed algebraic closure. -/
def asQbar (F : Level) : 𝓞 F →+* Qbar :=
  F.toIntermediateField.val.toRingHom.comp (algebraMap _ F)

def IntegralRep (F : Level) (M : Mat c d) (f : Mat c d (𝓞 F)) : Prop :=
  ∀ᶠ n in σ.f, ∀ i j, asQbar F (f n i j) = M n i j

lemma asQbar_injective (F) : Function.Injective (asQbar F) :=
  fun _ _ e => Subtype.ext (Subtype.ext e)

private lemma exists_int {F : Level} {x : Qbar} (h : x ∈ F.toIntermediateField)
    (hx : IsIntegral ℤ x) : ∃ y, asQbar F y = x :=
  ⟨⟨⟨x,h⟩,IsIntegral.tower_bot (algebraMap F Qbar).injective hx⟩,rfl⟩

lemma integralRep_exists {F : Level} {u} {M : Mat c d} (h : Allowed σ F u M) :
    ∃ f, IntegralRep F M f := by
  classical
  let g (x : Qbar) : 𝓞 F := if h : ∃ y, asQbar F y = x then h.choose else 0
  refine ⟨fun n => (M n).map g,?_⟩
  filter_upwards [h.bound.mem,h.entire] with n h₁ h₂ i j
  have he := exists_int (h₁ (i,j)) (h₂ i j)
  simpa only [Matrix.map_apply,g,_root_.dite_eq_left he] using he.choose_spec

open CountCat

private lemma stride_valid (F : Level) (u : ℝ) : (u • Pole.H).Valid F :=
  ⟨(fun z => by rw [Pole.smul_apply,Pole.isPin_H z,mul_zero]), (Pole.atLevel_H F).smul _⟩

private lemma decode_agrees (F : Level) (k : ℕ) (u : ℝ) (z : Word F k u) :
    Count.decode F k u z = asQbar F (readLetter F (modulus k u) z) := by
  change (F.toIntermediateField.val _) = (F.toIntermediateField.val _)
  congr 1
  unfold readLetter coef
  rw [Module.Basis.equivFun_symm_apply,Module.Basis.equivFun_symm_apply]
  simp only [Count.basis, NumberField.integralBasis_apply, Nat.cast_smul_eq_nsmul,map_sum,map_nsmul]

private lemma lift_agrees (F : Level) (u : ℝ) (n) (z : wire F c u n) (i) :
    roomLift c F (u • Pole.H) n z i =
      asQbar F (unpack F c (width σ u) n z i) := by
  rw [roomLift_uniform _ _ _ (by rw [Pole.width_smul,Pole.width_H,mul_one])]
  exact decode_agrees ..

private lemma feed_cost {F : Level} {u v : ℝ} {M : Mat c d} (h : Allowed σ F (v-u) M)
    {r} (hr : Rep (feed F u v M) r) :
    cost σ (fun n z =>
      (M n).mulVec (roomLift c F (u • Pole.H) n z) - roomLift d F (v • Pole.H) n (r n z)) = 0 := by
  have hb : MatBound σ F (v • Pole.H - u • Pole.H) M :=
    sub_smul v u Pole.H ▸ h.bound
  let I := (wire F c u).index
  have hx := roomDecode_bound (stride_valid F u) (c := c) (I := I) (fun _ => id)
  refine (roomRead_test (stride_valid F v) (hb.run hx) r).mp ?_
  rw [← roomMap_read (stride_valid F u) (stride_valid F v) hb hx,
    roomRead_decode (stride_valid F u)]
  exact hr

abbrev wireDigit (F : Level) (c : Coords σ) (u : ℝ) (p : Nat.Primes) (x : ℝ) :
    wire F c u ⟶ digits F c p x := digit F c (width σ u) p x

lemma feed_digit {F : Level} {u v : ℝ} {M : Mat c d} (h : Allowed σ F (v-u) M)
    {f : Mat c d (𝓞 F)} (hf : IntegralRep F M f)
    (p : Nat.Primes) (x : ℝ) :
    feed F u v M ≫ wireDigit F d v p x =
      wireDigit F c u p x ≫ ofAdd _ (digits F d p x)
        (dMap F c F d p le_rfl (fun n => (f n).mulVecLin.toAddMonoidHom)) := by
  obtain ⟨r,hr⟩ := exists_rep (feed F u v M)
  refine digit_natural (M := width σ u) (N := width σ v) hr _ ?_ p le_rfl
  change cost σ (fun n (z : wire F c u n) =>
    unpack F d (width σ v) n (r n z) - (f n).mulVec (unpack F c (width σ u) n z)) = 0
  refine le_antisymm ((cost_le_of_fibers ?_).trans (feed_cost h hr).le) zero_le
  filter_upwards [hf] with n hf z z' he
  funext i
  apply asQbar_injective F
  simp only [Pi.sub_apply, Matrix.mulVec,dotProduct,map_sub,map_sum,map_mul,hf, ← lift_agrees]
  simpa only [Pi.sub_apply,neg_sub] using! congrArg (fun a => -a i) he

end BSD.H.Model

end OAI.NumberTheory.BirchSwinnertonDyer
