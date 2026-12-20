module
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Spread
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Defs
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.SpreadAmple
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.MonoEval
import OAI.NumberTheory.BSD.RADCOM.EC.AG.DenseBundle
import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Grid
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Ample
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Const
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Rename

/-!
# Spreading on products of curves

Any line on a finite product; also pullbacks of such lines to an
infinite product. In particular width lines.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open CategoryTheory AG AG.Space UnaryAux

variable {A K : Type} [CommRing A] [IsLocalRing A] [Field K] {φ : A →+* K}

theorem spread (E : Curve) (h : (E.X A).Dense Set.univ)
    (hinj : Function.Injective φ) (L : Line (E.X A)) : L.Spread φ :=
  .of_ample (E.ampleCover A) h hinj (fun n _ => E.spread_nsmul_theta h φ n) L

variable {ι κ : Type}


theorem spread_pi [Finite ι] (E : ι → Curve) (h : ∀ i, ((E i).X A).Dense Set.univ)
    (hinj : Function.Injective φ) (L : Line (pi fun i => (E i).X A)) :
    L.Spread φ := by
  let := Fintype.ofFinite ι
  have hd := Dense.pi h
  have hd' : Detect (pi fun i => (E i).X K) := by
    intro _ _ _ _ _ _ hs ht e
    exact (hd.base φ).eq_hom_value hs ht (fun _ _ => e _)
  apply Line.Spread.of_ample (Line.AmpleCover.pi_sum fun i => (E i).ampleCover A)
    (hd.mono (Set.subset_univ _)) hinj
  intro n _
  change (n • box _).Spread φ
  rw [nsmul_box]
  choose x hs hi using fun i => (E i).exists_eval_grid (h i) φ n
  apply Line.Spread.of_eval (grid x)
  · exact ev_box_surjective _ _ hs
  · have e : (box (fun i => n • (E i).theta A)).base φ =
        box (fun i => n • (E i).theta K) := by
      simp only [box, Line.base_sum, Line.base_pull, Line.base_nsmul]; rfl
    rw [e]
    exact ev_box_injective _ _ hd' (fun i p => by rw [Line.pull_nsmul, theta_pt, smul_zero]) hi

variable (E : Curve) [E.Smooth A]

theorem spread_axes [Finite κ] (c : ι → Color)
    (h : ∀ i, (((c i).curve E).X A).Dense Set.univ)
    (hinj : Function.Injective φ) {f : κ → ι} (hf : Function.Injective f)
    (L : Line (E.powX A (c ∘ f))) :
    (L.pull (E.axes A c f)).Spread φ := by
  have := E.smooth_map φ
  apply Line.Spread.of_restrict (E.pad A c f) (E.axes A c f)
  · exact spread_pi _ (fun j => h (f j)) hinj _
  · rw [← L.pull_comp, E.pad_axes A c hf, Line.pull_id]
  intro s hs
  rw [Line.base_pull] at hs
  rw [E.base_pad]
  exact E.axes_sect c hf hs

theorem width_spread (I : OptI A) (c : ι → Color) (W : HMat ι)
    (h : ∀ i, (((c i).curve E).X A).Dense Set.univ)
    (hinj : Function.Injective φ) :
    (E.width I c W).Spread φ := by
  obtain ⟨s,hs⟩ := W.exists_on
  rw [← E.width_restr_of_on I c hs]
  exact E.spread_axes _ h hinj Subtype.val_injective _

end OAI.NumberTheory.BSD.RADCOM.Curve
