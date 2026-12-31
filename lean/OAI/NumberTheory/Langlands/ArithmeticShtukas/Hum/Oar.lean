module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum.Scuttle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Twig
public import OAI.NumberTheory.Langlands.TFun
public import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.NumberTheory.Langlands.ScoreCAT
/-! Shear chime applied to wire-system twigs. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum

open CategoryTheory.Langlands
open scoped Ac
open Row FB Cyc BLine Rack
universe u

variable [GenericKit.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)]
variable {N : Ac.{u}} [Tensor N] (g : TFun N (FB C)) {X Q Y : N}
local notation "S" => TFun.wireSys (TFun.seq g (genT C))

lemma oar_mass (ha : Active (g X)) :
    ha.row.dim = (S).mass X := by
  change _ = rk (⊤ : Sb (gen C (g X)))
  rw [Sb.rk_top, len_gen]
  rfl

abbrev rope (X Q : N) := (gen C).iso (g.mul X Q)

omit [TensorMeasured (FG C)] in
lemma seq_rope (X Q : N) : (g.seq (genT C)).mul X Q = rope g X Q := by
  change (IsoA.refl _).trans _ = _
  simp; rfl

lemma rope_cyl (x : (S).Flag X) :
    FG.tensorFlag x (0 : (S).Flag Q) =
      through (rope g X Q) (((S).rankCyl Q).mapScore2 x) := by
  rw [FG.tensorFlag, FG.rightFlag]
  have hz : (FG.leftSlice ((gen C) (g X)) ((gen C) (g Q))).mapScore2 0 = 0 := by
    apply Score2.ext
    ext t : 1
    simp [Score.zero_def]
    split <;> simp
  erw [hz]
  rw [add_zero]
  ext u a
  rw [FG.ge_leftFlag, through_mem]
  change _ ↔ _ ∈ ((g.seq (genT C)).mul X Q).sub ((tRight _).sub (x.ge u))
  rw [seq_rope, IsoA.mem_sub, ← Mor.seq_apply, IsoA.hom_inv]
  simp


variable [VelocityKit.{u}] [LMS.CompletionTheory.{u}] [MarkGeoAPI.{u,0}]
variable {p : ℕ} [Fact p.Prime]
variable {W : Set (BLine (K p)) → Gens (system C) (K p) → Prop}

lemma oar (ha : Active (g X)) (hq : Active (g Q)) (hy : Active (g Y))
    (f : Mor (X ⊗ₒ Q) Y) (lo hi v ε : ℝ)
    {bg : K p → ℝ → system C hy.row} (hb : Lit W bg) :
    ∃ χ : Chime W ha.row, ∀ (a : K p) z j x, Twig S f lo hi v ε z j x →
      Flaring (bg a) z → χ.Cross ε a x := by
  have s : (ha.row * hq.row).Same hy.row := Subsingleton.elim _ _
  let h : (ha.row * hq.row).Burst := through (rope g X Q) (.constant hi)
  refine ⟨scuttle s ((g.mul X Q).hom ≫ₐ g.map f) (.constant lo) h v hb, ?_⟩
  intro a z j x ht hz
  apply crosses _ _ _ _ _ _ z (through (rope g X Q) j) hz ht.le ht.mean
  · intro u x
    rw [through_mem, through_mem, ht.pre_all]
    rw [AF.map_seq, Mor.seq_apply]
    rfl
  · rw [div_le_iff₀ (Real.sqrt_pos.mpr (ha.row * hq.row).dim_pos),
        Row.dim_mul, oar_mass, oar_mass]
    rw [rope_cyl g x, through_dist]
    exact ht.near

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum
