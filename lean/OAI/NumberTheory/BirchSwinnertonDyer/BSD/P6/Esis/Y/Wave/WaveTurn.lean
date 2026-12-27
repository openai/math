module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Wave.WaveLeaf
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Change.Change

/-!
# Marking changes and level transitions

Given a map `d` from markings to markings preserving weight packets,
we get a morphism between our leaf models. On cubic fibers the morphism
is a scaling, from the ratio of weight normalizations.

We apply this to deck transformations and (later) reduction in level.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Wave

open BSD.Common Cubic BSD.Modular GF Auto
open CategoryTheory WeierstrassCurve Edge
open Garden (Tall)
open scoped UpperHalfPlane

variable {D L : ℕ} [Tall D] [Tall L] (d : Label L → Label D)

/-- Preservation of weight. -/
@[expose] public def Keeps : Prop :=
  ∀ (k : ℤ) (f : Label D → Mer),
    Weight D k (fun g => f g.gl) → Weight L k (fun g => f (d g.gl))

public lemma keeps_deck (m : Label D) : Keeps (m * ·) :=
  fun _ _ h => h.left (GL2.gl.symm m)

namespace Keeps
variable {d} (h : Keeps d)

private def read (h : Keeps d) (a : Shore D) : Shore L :=
  Shore.mk _ (h _ (fun M => Shore.mer M a) a.weight) (fun _ => a.hol _)

private lemma mer_read (M) (a : Shore D) : Shore.mer M (read h a) = Shore.mer (d M) a :=
  Shore.mer_mk ..

private def base (h : Keeps d) : Shore D →+* Shore L where
  toFun := read h
  map_zero' := Shore.mer_injective 1 (by simp [mer_read])
  map_one' := Shore.mer_injective 1 (by simp [mer_read])
  map_add' _ _ := Shore.mer_injective 1 (by simp [mer_read])
  map_mul' _ _ := Shore.mer_injective 1 (by simp [mer_read])

private lemma eval_base (M) (z : ℂ) (a : Shore D) :
    Shore.eval M z (base h a) = Shore.eval (d M) z a := by
  change Shore.eval _ _ (read h a) = _
  rw [Shore.eval_eq,Shore.eval_eq,mer_read]

private lemma base_eq (M) (z : ℂ) :
    (Shore.eval M z).comp (base h) = Shore.eval (d M) z :=
  RingHom.ext (eval_base h M z)

private def factor (h : Keeps d) : Shore L :=
  Shore.mk (fun M => scale (d M) / scale M) ((h _ scale wt_scale).div wt_scale)
    (fun M τ => ((hol_scale _ τ).spec.div (hol_scale _ τ).spec (scale_ne M τ)).reg)

private lemma eval_factor (M) (τ : ℍ) :
    Shore.eval M τ (factor h) = scale (d M) τ / scale M τ := by
  rw [factor,Shore.eval_coe, Shore.mer_mk]
  exact ((hol_scale _ τ).spec.div (hol_scale _ τ).spec (scale_ne M τ)).eq

private lemma unit : IsUnit (factor h) :=
  Shore.unit_of_eval fun M z hz => by
    rw [eval_factor h M ⟨z,hz⟩]
    exact div_ne_zero (scale_ne _ _) (scale_ne _ _)

private def vc (h : Keeps d) : VariableChange (Shore L) :=
  ⟨(unit h).unit,0,0,0⟩

private lemma eval_inv (M) (τ : ℍ) :
    Shore.eval M τ (↑((unit h).unit⁻¹)) = scale M τ / scale (d M) τ := by
  rw [← inv_div, ← eval_factor h M τ]
  exact eq_inv_of_mul_eq_one_left (by
    rw [← map_mul, show ↑((unit h).unit⁻¹) * factor h = 1 from (unit h).unit.inv_mul,map_one])

private lemma vc_eq : vc h • (model D).map (base h) = model L := by
  ext <;> simp [vc,variableChange_def]
  · apply Shore.eval_inj 1
    intro z hz
    let τ : ℍ := ⟨z,hz⟩
    rw [map_mul,map_pow,eval_base, eval_inv h 1 τ, a4 _ τ,a4 _ τ]
    field_simp [scale_ne]
  · apply Shore.eval_inj 1
    intro z hz
    let τ : ℍ := ⟨z,hz⟩
    rw [map_mul,map_pow,eval_base, eval_inv h 1 τ, a6 _ τ,a6 _ τ]
    field_simp [scale_ne]

private def hom (h : Keeps d) : grp (model L) ⟶ (grp (model D)).bc (base h) :=
  Change.hom _ (vc_eq h)

private lemma hom_aff (f : Shore L →+* ℂ) (x y : ℂ) (he) :
    ∃ k, (hom h).app f (aff _ _ x y he) =
      aff (model D) (f.comp (base h))
        (Change.xNew ((vc h).map f) x) (Change.yNew ((vc h).map f) x y) k :=
  ⟨Change.affine _ (Change.map_eq _ f (vc_eq h)) he,
    Change.hom_aff _ (vc_eq h) f he⟩

private lemma xy_eq (M) (τ : ℍ) (t : Tor) :
    Change.xNew ((vc h).map (Shore.eval M τ)) (x M τ t) = x (d M) τ t ∧
    Change.yNew ((vc h).map (Shore.eval M τ)) (x M τ t) (y M τ t) = y (d M) τ t := by
  simp [Change.xNew,Change.yNew,vc,eval_factor,x,y]
  constructor <;> field_simp [scale_ne]

private lemma fib_eq (M) {z : ℂ} (hz : 0 < z.im) (t : Tor) :
    (grp (model D)).map (.id ℂ) (base_eq h M z)
      ((hom h).app _ (fib M z t)) = fib (d M) z t := by
  rcases eq_or_ne t 0 with rfl|ht
  · rw [map_zero,map_zero,map_zero,map_zero]
  obtain ⟨k,a⟩ := fib_aff M hz ht
  obtain ⟨_,b⟩ := fib_aff (d M) hz ht
  obtain ⟨_,e⟩ := hom_aff h _ _ _ k
  rw [a,b,e,map_aff,aff_eq_aff]
  exact xy_eq h M ⟨z,hz⟩ t

public def turn (h : Keeps d) : (leaf L).Turn (leaf D) d where
  baseMap := base h
  rel := (hom h).space
  base_eq M z _ := base_eq h M z
  rel_eq := fib_eq h

end Keeps
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Wave
