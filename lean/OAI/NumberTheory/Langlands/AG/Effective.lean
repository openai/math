module

public import OAI.NumberTheory.Langlands.AG.VDivBasic
public import OAI.NumberTheory.Langlands.AG.QC.Line.IsFrame
public import OAI.NumberTheory.Langlands.AG.QC.Sec.TensorSec
public import OAI.NumberTheory.Langlands.AG.SpacePoint

/-!
# Effectivity and support
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory
open scoped TensorProduct

variable {k : Type} [CommRing k] {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}

namespace EQC

/-- Invariance of a section -/
def Inv (M : EQC G) (s : M.val.Sec) : Prop :=
  ∀ ⦃A⦄ ⦃x y : X A⦄ ⦃a⦄ (h : G.Edge a x y), M.act h (s.eval x) = s.eval y

variable {M N : EQC G} {s : M.val.Sec} {t : N.val.Sec}

lemma Inv.map (hs : M.Inv s) (f : M ⟶ N) : N.Inv (s.map f.hom) :=
  fun _ _ _ _ h => by
    rw [QC.Sec.eval_map, QC.Sec.eval_map, ← f.app_act, hs h]

lemma Inv.tensor (hs : M.Inv s) (ht : N.Inv t) : (M.tensor N).Inv (s.tensor t) :=
  fun _ _ _ _ h => congrArg₂ (fun v w => v ⊗ₜ w) (hs h) (ht h)

lemma Inv.pull (hs : M.Inv s) {f : Y ⟶ X} (a : GD.Map H G f) :
    ((pull a).obj M).Inv (s.pull f) :=
  fun _ _ _ _ h => hs (h.push a)

end EQC

variable {t : Parameter G} {u : Parameter H} {f : X ⟶ Y}

namespace VLine

abbrev Sec (L : VLine t) := L.line.sheaf.val.Sec

/-- Section extends the framing (automatic invariance if GD.dense) -/
def Extends (L : VLine t) (s : L.Sec) : Prop :=
  ∀ ⦃A⦄ (x : X A) (hx), s.eval x = (L.frame x hx).vec

lemma Extends.mul {L M : VLine t} {s : L.Sec} {v : M.Sec}
    (hs : L.Extends s) (hv : M.Extends v) :
    (L.mul M).Extends (s.tensor v) :=
  fun _ x hx => congrArg₂ (fun a b => a ⊗ₜ b) (hs x hx) (hv x hx)

lemma Extends.pull {L : VLine u} {s : L.Sec} (hs : L.Extends s)
    (a : GD.Map G H f) (h : t.Away u f) :
    (L.pull a h).Extends (s.pull f) :=
  fun _ x hx => hs _ (h x hx)

lemma Extends.map {L M : VLine t} {s : L.Sec} (hs : L.Extends s)
    (e : L.line.sheaf ⟶ M.line.sheaf)
    (he : ∀ ⦃A⦄ (x : X A) (hx), e.hom.app x (L.frame x hx).vec = (M.frame x hx).vec) :
    M.Extends (s.map e.hom) :=
  fun _ x hx => by rw [QC.Sec.eval_map, hs x hx, he]

section
variable {L : ELine G} {s : L.sheaf.val.Sec} (hs : L.sheaf.Inv s)
  (h : ∀ ⦃A⦄ (x : X A), IsUnit (t.val x) → L.val.IsFrame (s.eval x))

/-- From an invariant section framing off the special fiber -/
def ofSec : VLine t where
  line := L
  frame x hx := (h x hx).frame
  map _ _ _ _ := by simp
  act he _ _ := by simp only [QC.Line.IsFrame.vec_frame]; exact hs he

lemma extends_ofSec : (ofSec hs h).Extends s :=
  fun _ x hx => (h x hx).vec_frame.symm
end

end VLine

namespace VDiv

/-- Effective (existence of section; automatic equivariance under density) -/
def Effective (x : VDiv t) :=
  ∃ L : VLine t, L.div = x ∧ ∃ s, L.Extends s

lemma effective_div {L : VLine t} : L.div.Effective ↔ ∃ s, L.Extends s := by
  refine ⟨?_,fun h => ⟨L,rfl,h⟩⟩
  rintro ⟨M,h,s,hs⟩
  obtain ⟨e,he⟩ := (M.div_eq_iff L).mp h
  exact ⟨_,hs.map e.hom he⟩

lemma _root_.OAI.NumberTheory.Langlands.AG.VLine.Extends.effective {L : VLine t} {s : L.Sec}
    (hs : L.Extends s) : L.div.Effective := ⟨L,rfl,s,hs⟩

lemma effective_zero : (0 : VDiv t).Effective :=
  ⟨VLine.one t,rfl,QC.Sec.ofHom (𝟙 (QC.unit X)),fun _ _ _ => rfl⟩

lemma Effective.add {x y : VDiv t} : x.Effective → y.Effective → (x + y).Effective := by
  rintro ⟨L,rfl,s,hs⟩ ⟨M,rfl,v,hv⟩
  exact (hs.mul hv).effective

lemma Effective.pull (a : GD.Map G H f) (h : t.Away u f) {x : VDiv u} :
    x.Effective → (pull a h x).Effective := by
  rintro ⟨L,rfl,s,hs⟩
  exact (hs.pull a h).effective

lemma Effective.nsmul {x : VDiv t} (hx : x.Effective) (n : ℕ) : (n • x).Effective := by
  induction n with
  | zero => simpa using effective_zero
  | succ n ih => rw [succ_nsmul]; exact ih.add hx

/-- Support; intended only for effective divisors with dense generic fiber -/
def supp (x : VDiv t) : Set X.Pt :=
  {p | ∃ L : VLine t, L.div = x ∧ ∃ s, L.Extends s ∧
    ∃ A, ∃ y : X A, s.eval y = 0 ∧ p ∈ Set.range (Space.point y)}

end VDiv

namespace Parameter

def sec (t : Parameter G) : (QC.unit X).Sec :=
  ⟨t.val,fun φ h => (t.map φ _).trans (congrArg t.val h)⟩

lemma sec_inv (t : Parameter G) : (EQC.unit G).Inv t.sec :=
  fun _ _ _ _ h => t.inv h

end Parameter

def VLine.scalar (t : Parameter G) : VLine t :=
  ofSec (L := ELine.one G) t.sec_inv fun _ x hx =>
    (QC.Line.isFrame_iff_coeff (QC.Line.Frame.one x)).mpr hx

lemma VLine.extends_scalar : (VLine.scalar t).Extends t.sec :=
  VLine.extends_ofSec (L := ELine.one G) ..

namespace VDiv

/-- Scalar divisor -/
def scalar (t : Parameter G) := (VLine.scalar t).div

lemma effective_scalar (t : Parameter G) : (scalar t).Effective :=
  VLine.extends_scalar.effective

@[simp] lemma cls_scalar : cls (scalar t) = 0 := rfl

private lemma scalar_pow (m : ℕ) :
    ∃ L : VLine t, L.div = m • scalar t ∧ ∃ e : L.line.sheaf ≅ EQC.unit G,
      ∀ ⦃A⦄ (x : X A) (hx), (e.hom.hom.app x (L.frame x hx).vec : A) = t.val x ^ m := by
  induction m with
  | zero =>
    exact ⟨VLine.one t,by simp,Iso.refl _,fun _ _ _ => (pow_zero _).symm⟩
  | succ n ih =>
    obtain ⟨L,h,e,he⟩ := ih
    refine ⟨L.mul (.scalar t), by rw [succ_nsmul,VLine.div_mul,h]; rfl,
      EQC.tensorIso e (.refl _) ≪≫ EQC.tensorLid _, ?_⟩
    intro A x hx
    exact (congrArg₂ (fun a b : A => a * b) (he x hx) (VLine.extends_scalar x hx).symm).trans
      (pow_succ ..).symm

lemma pull_scalar (a : GD.Map G H f) (h : t.Away u f) (m : ℕ)
    (h' : ∀ ⦃A⦄ (x : X A), u.val (f.app x) = t.val x ^ m) :
    pull a h (scalar u) = m • scalar t := by
  obtain ⟨L,e,d,k⟩ := scalar_pow (t := t) m
  rw [← e, scalar, pull_div, eq_comm, VLine.div_eq_iff]
  refine ⟨d,fun _ x hx => ?_⟩
  exact ((k x hx).trans (h' x).symm).trans (VLine.extends_scalar _ (h x hx))

end VDiv
end OAI.NumberTheory.Langlands.AG
