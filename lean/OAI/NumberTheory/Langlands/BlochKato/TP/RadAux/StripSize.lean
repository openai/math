module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Sound
import OAI.NumberTheory.Langlands.BlochKato.TP.Calibration
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.TidyMeet

/-!
# Strip dilation calibration and continuity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped ENNReal

namespace RadAux
theorem le_size_inf {E : Point} {G : Type} [AddCommGroup G] [Module E.R G]
    {ι : Type} [Nonempty ι] {X : ι → AddSubgroup G}
    (hx : ∀ i, E.Tidy (X i)) (hd : Directed (· ≥ ·) X)
    {r : ℝ≥0∞} (hr : ∀ i, r ≤ E.size (X i)) :
    r ≤ E.size (⨅ i, X i) := by
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  have hf := ((hr i).trans_lt (hx i).finite.lt_top).ne
  exact (ENNReal.toReal_le_toReal hf (Point.tidy_iInf hx).finite).mp
    (Point.le_dime_iInf hx hd fun j => ENNReal.toReal_mono (hx j).finite (hr j))

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {B : Budget R U} {E : Point} [Module E.R R]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {S : Type} [AddCommGroup S] [Lattice S] [Module ℝ S]
variable [IsOrderedAddMonoid S] [PosSMulMono ℝ S]

variable {X : Shape B S} (h : X.Sound E)
variable {I : Band} (hi : I.Pos)

include h

theorem strip_mono (a : U) {b c : U} (bc : b ≤ c) (s : S) {t v : S} (tv : v ≤ t) :
    X.strip I a b s t ≤ X.strip I a c s v :=
  h.family_mono le_rfl (fun _ _ => add_le_add le_rfl bc) (fun _ _ => add_le_add le_rfl tv)

theorem strip_closed (a b : U) (s t : S) {d : U} {e : S} (hd : 0 ≤ d) (he : 0 ≤ e)
    {x : R} (hx : ∀ ε : ℝ, 0 < ε → x ∈ X.strip I a (b+ε•d) s (t-ε•e)) :
    x ∈ X.strip I a b s t := by
  apply h.family_closed hd he
  simpa only [Shape.strip, add_assoc, add_sub_assoc] using hx

variable [B.toSpectrum.Resonates E] [B.FiniteLength E]
include hi

theorem le_strip_size (a b : U) (s t : S) {d : U} {e : S} (hd : 0 ≤ d) (he : 0 ≤ e)
    {r : ℝ≥0∞} (hr : ∀ ε : ℝ, 0 < ε → r ≤ E.size (X.strip I a (b+ε•d) s (t-ε•e))) :
    r ≤ E.size (X.strip I a b s t) := by
  let f (z : Set.Ioi (0 : ℝ)) := X.strip I a (b+z.val•d) s (t-z.val•e)
  have le : (⨅ z, f z) ≤ X.strip I a b s t :=
    fun _ hx => strip_closed h _ _ _ _ hd he (fun ε hε => iInf_le f ⟨ε,hε⟩ hx)
  have m : Monotone f := fun z y hz => strip_mono h _
    (add_le_add le_rfl (smul_le_smul_of_nonneg_right (show z.val ≤ y.val from hz) hd)) _
    (sub_le_sub le_rfl (smul_le_smul_of_nonneg_right (show z.val ≤ y.val from hz) he))
  exact le_trans (le_size_inf (X := f) (fun _ => h.tidy_strip hi ..) m.directed_ge
    (fun z => hr _ z.2)) (E.size_mono le)

theorem strip_size (a b : U) (s t : S) (n : ℕ) (hn : 0 < n) :
    E.size (X.strip (I.stretch n hn) a (n • b) s (n • t)) =
      E.size (X.strip I a b s t) := by
  simp_rw [Shape.strip, h.to_layer]
  refine h.calibrated_layer.size_family h.measured_layer h.layer_closed hi hn
    (Shape.lip_pair (I.lip_affine ..) (Shape.lip_neg (Shape.lip_pos (I.lip_affine ..))))
    (Shape.lip_pair (Band.lip_affine ..) (Shape.lip_neg (Shape.lip_pos (Band.lip_affine ..))))
    ?_
  intro r _
  simp only [← Nat.cast_smul_eq_nsmul ℝ, mul_smul, ← smul_add, Shape.pos_smul (Nat.cast_nonneg n)]
  ext <;> simp

end RadAux
end OAI.NumberTheory.Langlands.BlochKato.TP
