module

public import OAI.NumberTheory.Langlands.AG.EQC.Exterior
import OAI.NumberTheory.Langlands.AG.QC.Line.Framing
import OAI.NumberTheory.Langlands.AG.QC.Line.Frame.Untwist
import OAI.NumberTheory.Langlands.AG.QC.LocalData

/-!
# Exterior powers after twisting by a line
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.AG.EQC
open CategoryTheory QC

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
variable {M N : EQC G} {n : ℕ}
variable {A B : CommAlgCat.{0} k} {x y : X A} {a : G.arr A}

/-- On a framed line, tautological exterior isomorphism for twist. -/
def tw (M : QC X) {L P : Line X}
    (n : ℕ) (e : L.Frame x) (d : P.Frame x) :
    ((M.tensor L.sheaf).exterior n).obj x ≃ₗ[A] ((M.exterior n).tensor P.sheaf).obj x :=
  Exterior.congr n (e.untwistL M) ≪≫ₗ (d.untwistL (M.exterior n)).symm

open scoped TensorProduct

section
variable (M : QC X) {L P : Line X} (n : ℕ) (e : L.Frame x) (d : P.Frame x)

lemma tw_wedge (v : Fin n → (M.tensor L.sheaf).obj x) :
    tw M n e d ((M.tensor L.sheaf).wedge v) =
      M.wedge (e.untwist ∘ v) ⊗ₜ d.vec :=
  congrArg (d.untwistL (M.exterior n)).symm
    (Exterior.map_ιMulti n (e.untwistL M).toLinearMap v)

lemma tw_map (φ : A ⟶ B) {y : X B} (h : X.map φ x = y)
    (w : ((M.tensor L.sheaf).exterior n).obj x) :
    tw M n (e.map φ h) (d.map φ h) (((M.tensor L.sheaf).exterior n).map φ h w) =
      ((M.exterior n).tensor P.sheaf).map φ h (tw M n e d w) := by
  induction w using exterior_induction with
  | zero => simp
  | add _ _ u v => simp [u,v]
  | smul _ _ u => simp [u]
  | wedge v => simp [tw_wedge, Function.comp_def]


lemma tw_scale (a : Aˣ) (w : ((M.tensor L.sheaf).exterior n).obj x) :
    tw M n (e.scale a) (d.scale (a^n)) w = tw M n e d w := by
  induction w using exterior_induction with
  | zero => simp
  | add _ _ u v => simp [u,v]
  | smul _ _ u => simp [u]
  | wedge v =>
    rw [tw_wedge, tw_wedge, Line.Frame.vec_scale]
    simp only [Function.comp_def, Line.Frame.untwist_scale]
    rw [AlternatingMap.map_smul_univ (c := fun _ => (↑a⁻¹:A)),
      TensorProduct.smul_tmul, smul_smul, Units.val_pow_eq_pow_val]
    simp [← mul_pow]

end

lemma tw_act {L P : ELine G} {e : L.val.Frame x} {d : P.val.Frame x}
    {e' : L.val.Frame y} {d' : P.val.Frame y}
    (h : G.Edge a x y)
    (he : L.sheaf.act h e.vec = e'.vec) (hd : P.sheaf.act h d.vec = d'.vec)
    (w : ((M.tensor L.sheaf).val.exterior n).obj x) :
    tw M.val n e' d' (((M.tensor L.sheaf).exterior n).act h w) =
      ((M.exterior n).tensor P.sheaf).act h (tw M.val n e d w) := by
  induction w using exterior_induction with
  | zero => erw [map_zero,map_zero,map_zero,map_zero]; rfl
  | add _ _ u v => erw [map_add,map_add,u,v,map_add,map_add]; rfl
  | smul _ _ u => erw [map_smul,map_smul,u,map_smul,map_smul]; rfl
  | wedge v =>
    erw [exterior_act_wedge, tw_wedge, tw_wedge, tensor_act_tmul, hd,
      exterior_act_wedge]
    congr 2
    funext i
    simp only [Function.comp_apply]
    induction v i using e.untwist_induction
    rw [tensor_act_tmul, he]
    simp


lemma power_frame (L : ELine G) (n : ℕ) :
    ∃ (P : ELine G) (d : ∀ {A} {x : X A}, L.val.Frame x → P.val.Frame x),
      P.cls = n • L.cls ∧
      (∀ {A B} {x : X A} {y : X B} (φ : A ⟶ B) (h : X.map φ x = y) e,
        (d e).map φ h = d (e.map φ h)) ∧
      (∀ {A} {x : X A} (e : L.val.Frame x) u, d (e.scale u) = (d e).scale (u^n)) ∧
      ∀ {A} {x y : X A} {a} (h : G.Edge a x y)
        (e : L.val.Frame x) (e' : L.val.Frame y),
        L.sheaf.act h e.vec = e'.vec → P.sheaf.act h (d e).vec = (d e').vec := by
  induction n with
  | zero =>
    refine ⟨.one G, fun _ => Line.Frame.one _, by rw [zero_smul]; rfl, ?_, ?_, fun _ _ _ _ => rfl⟩
    · exact fun _ _ _ => Line.Frame.one_map ..
    · intro A x _ u
      rw [pow_zero, Line.Frame.scale_one]
  | succ n ih =>
    obtain ⟨P,d,hc,hm,hs,ha⟩ := ih
    refine ⟨P.mul L, fun e => (d e).mul e, ?_, ?_, ?_, fun h e e' g => ?_⟩
    · rw [ELine.cls_mul, hc, succ_nsmul]
    · intro A B x y φ h e
      erw [Line.Frame.mul_map, hm]
    · intro A x e u
      dsimp only
      erw [hs, Line.Frame.mul_scale, pow_succ]
    · exact congrArg₂ (fun m n => m ⊗ₜ n) (ha h e e' g) g


public lemma iso_of_local_test (i : M.val ≅ N.val)
    (hi : ∀ {A : CommAlgCat.{0} k} [IsLocalRing A] {x y : X A} {a} (h : G.Edge a x y) (v : M.val.obj x),
      i.hom.app y (M.act h v) = N.act h (i.hom.app x v)) :
    Nonempty (M ≅ N) := by
  refine ⟨mkIso i ?_⟩
  intro A x y _ h v
  refine eq_of_map_local _ _ fun B _ φ => ?_
  rw [← i.hom.naturality, M.map_act φ h (h.map φ) rfl rfl rfl,
    N.map_act φ h (h.map φ) rfl rfl rfl, ← i.hom.naturality, hi]

public lemma exterior_twist_aux (M : EQC G) (L : ELine G) (n : ℕ) :
    ∃ (P : ELine G), P.cls = n • L.cls ∧
      Nonempty ((M.tensor L.sheaf).exterior n ≅ (M.exterior n).tensor P.sheaf) := by
  obtain ⟨P,d,hc,hm,hs,ha⟩ := power_frame L n
  refine ⟨P,hc,?_⟩
  obtain ⟨i,hi⟩ := exists_iso_of_local
    (M := ((M.tensor L.sheaf).exterior n).val)
    (N := ((M.exterior n).tensor P.sheaf).val)
    L.val.locallyNonempty_frames (fun e => tw M.val n e (d e))
    (by
      intro A B x y φ h e w
      rw [Line.frames_map, ← hm]
      exact tw_map ..)
    (by
      intro A x e e' w
      rw [← Line.Frame.scale_ratio e e', hs]
      exact (tw_scale ..).symm)
  · refine iso_of_local_test i ?_
    intro A _ x y _ h w
    obtain ⟨e⟩ := L.val.locallyNonempty_frames.nonempty x
    let e' : L.val.Frame y :=
      ⟨(L.sheaf.actEquiv h).symm ≪≫ₗ e.coeffL⟩

    rw [hi e', hi e]
    exact tw_act (L:=L) (P:=P) h rfl (ha h e e' rfl) w

public lemma exterior_twist (M : EQC G) (L : ELine G) (n : ℕ) :
    Nonempty ((M.tensor L.sheaf).exterior n ≅ (M.exterior n).tensor (L.pow n).sheaf) := by
  obtain ⟨P,h,⟨i⟩⟩ := exterior_twist_aux M L n
  rw [← natCast_zsmul, ← ELine.cls_pow] at h
  obtain ⟨j⟩ := (ELine.cls_eq_iff ..).mp h
  exact ⟨i ≪≫ EQC.tensorIso (Iso.refl _) j⟩

public lemma det_twist (h : M.val.HasRank n) (L : ELine G)
    (h' : (M.tensor L.sheaf).val.HasRank n) :
    ((M.tensor L.sheaf).det h').cls = (M.det h).cls + n • L.cls := by
  rw [← natCast_zsmul, ← ELine.cls_pow, ← ELine.cls_mul]
  exact (ELine.cls_eq_iff ..).mpr (exterior_twist ..)

end OAI.NumberTheory.Langlands.AG.EQC
