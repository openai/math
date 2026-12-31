module

public import OAI.NumberTheory.Langlands.ED.Fiber
public import OAI.NumberTheory.Langlands.ED.EDWalk

/-!
# Rigidification condition on width lines

Canonical isomorphisms in the width data are required to respect the
rigidifications at the origin. We deduce coherence.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory AG QC Line LineData Walk

variable [Curve]

@[simp] lemma TE.origin_zero (d : Type) (i : d) : origin d i = 0 := rfl

@[simp] lemma TE.eval_origin {d : Type} [Fintype d] (x : d → GaussRat) :
    (eval x).app (origin d) = 0 := by
  change ∑ i, (origin d i) (x i) = _
  simp

@[simp] lemma TE.change_origin {d e : Type} [Fintype e]
    (T : Matrix d e GaussRat) :
    (TE.change T).app (origin e) = origin d :=
  funext fun i => LinearMap.ext fun _ => by simp

variable [OriginData] [LineData]

/-- The line-data isomorphisms are rigidified at the origin. -/
class Rigid : Prop where
  unit (d : Type) [Fintype d] : (Frame.one _).To (frame 0) (unitIso d).hom
  mul {d : Type} [Fintype d] (W V : Width d) :
    ((frame W).mul (frame V)).To (frame _) (mulIso W V).hom
  eval {d : Type} [Fintype d] (x : d → GaussRat) :
    (framePull _ (TE.eval_origin x) thetaFrame).To (frame _) (evalIso x).hom
  pull {d e : Type} [Fintype d] [Fintype e] (T : Matrix d e GaussRat) (W : Width d) :
    (framePull _ (TE.change_origin T) (frame W)).To (frame _) (pullIso T W).hom
  box {d e : Type} [Fintype d] [Fintype e] (W : Width d) (V : Width e) :
    let fw := framePull (x := TE.origin (d ⊕ e)) (TE.restrict Sum.inl) rfl (frame W)
    let fv := framePull (x := TE.origin (d ⊕ e)) (TE.restrict Sum.inr) rfl (frame V)
    (fw.mul fv).To (frame _) (boxIso W V).hom

namespace Fiber

open scoped TensorProduct

variable {d : Type} [Fintype d] {A : CommAlgCat.{0} K0} {x : TE d A}
  {M N : Line (TE d)} {e : M.Frame (TE.origin d)} {f : N.Frame (TE.origin d)}
  {m : M.sheaf.obj x} {n : N.sheaf.obj x} {a b : Fiber x}

/-- An element realized in a rigidified line. -/
def Represents (e : M.Frame (TE.origin d)) (m : M.sheaf.obj x) (a : Fiber x) : Prop :=
  ∃ (W : Width d) (i : M.sheaf ≅ (L W).sheaf), e.To (frame W) i.hom ∧ Fiber.mk W (i.hom.app x m) = a

lemma Represents.unique (ha : Represents e m a) (hb : Represents e m b)
    (hc : Constants (TE d)) (hw : a.width = b.width) : a = b := by
  obtain ⟨W, i, hi, rfl⟩ := ha
  obtain ⟨V, j, hj, rfl⟩ := hb
  obtain rfl : W = V := hw
  rw [hc.unique hi hj]

lemma represents_mk {W : Width d} (m : (L W).sheaf.obj x) :
    Represents (frame W) m (Fiber.mk W m) :=
  ⟨_, Iso.refl _, rfl, rfl⟩

lemma Represents.iso (h : Represents f n b) (i : M.sheaf ≅ N.sheaf)
    (hi : e.To f i.hom) (he : i.hom.app x m = n) : Represents e m b := by
  subst n
  obtain ⟨W, j, hj, rfl⟩ := h
  exact ⟨_, i ≪≫ j, hi.comp hj, rfl⟩

variable [Rigid]

lemma represents_one :
    Represents (x := x) (Frame.one _) (1 : A) (1 : Fiber x) :=
  ⟨_, unitIso d, Rigid.unit _, rfl⟩

lemma Represents.mul (ha : Represents e m a) (hb : Represents f n b) :
    Represents (e.mul f) (m ⊗ₜ n) (a * b) := by
  obtain ⟨W, i, hi, rfl⟩ := ha
  obtain ⟨V, j, hj, rfl⟩ := hb
  refine ⟨_, tensorIso i j ≪≫ mulIso W V, (hi.mul hj).comp (Rigid.mul ..), ?_⟩
  rw [Iso.trans_hom, comp_app]
  change mk _ ((mulIso W V).hom.app x ((tensorHom ..).app x _)) = _
  rw [tensorHom_app_tmul]
  rfl

end Fiber

open _root_.OAI.NumberTheory.Langlands.ED.Fiber in
lemma fiberLaw [Rigid] (h : ∀ d : Type, [Fintype d] → Constants (TE d)) : FiberLaw where
  one_mul {d} _ _ _ a := by
    rcases a with ⟨W, m⟩
    exact (represents_one.mul (represents_mk m)).unique
      ((represents_mk m).iso (tensorLid _) (Frame.To.lid _) (by rw [tensorLid_hom_tmul, one_smul]))
      (h d) (zero_add _)

  comm := by
    rintro d _ _ _ ⟨W, m⟩ ⟨V, n⟩
    exact ((represents_mk m).mul (represents_mk n)).unique
      (((represents_mk n).mul (represents_mk m)).iso
        (tensorComm ..) (Frame.To.comm ..) (tensorComm_hom_tmul ..))
      (h d) (add_comm W V)
  assoc := by
    rintro d _ _ _ ⟨W, m⟩ ⟨V, n⟩ ⟨U, p⟩
    exact (((represents_mk m).mul (represents_mk n)).mul (represents_mk p)).unique
      (((represents_mk m).mul ((represents_mk n).mul (represents_mk p))).iso
        (tensorAssoc ..) (Frame.To.assoc ..) (tensorAssoc_hom_tmul ..))
      (h d) (add_assoc W V U)

end OAI.NumberTheory.Langlands.ED
