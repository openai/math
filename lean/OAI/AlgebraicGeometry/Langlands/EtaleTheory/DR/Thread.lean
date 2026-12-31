module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Plot.Capture
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Divisor
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Gm.Frames
public import OAI.NumberTheory.Langlands.AG.MorphismsClosed
public import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp

/-! # Equations in a frame -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG Space QIdeal Gm

variable {U V X : Spc}

namespace Plot

variable (a : Plot V) (b : Plot U) {f : U ⟶ V}

lemma pb (f : U ⟶ V) : IsPullback b.x (sp (a.ringMap b f)) f a.x :=
  IsPullback.of_horiz_isIso ⟨a.w b f⟩

lemma surj (h : ClosedImm f) : Function.Surjective (a.ringMap b f) :=
  (closedImm_spec (ofRingMap (A:=aff a.A) (B:=aff b.A) (a.ringMap b f))).mp
    (h.base (a.pb b f))

lemma ker {I : QIdeal V} (h : I.Defines f) :
    I.val a.pt = RingHom.ker (a.ringMap b f) :=
  h.val_ker a.pt (φ:=ofRingMap (B:=aff b.A) (a.ringMap b f)) (i:=b.x)
    (by rw [a.ofPoint_pt]; exact a.pb b f)

end Plot

namespace Needle

variable (s : Stamp X) {v : V ⟶ X}

def thread (e : Window s.L v) : Func V where
  eval y := s.e.app _ (e.get y rfl).vec
  naturality {_ _ y _} φ h := by
    subst h
    exact (s.e.naturality φ (v.naturality φ y).symm _).symm.trans
      (congrArg _ (e.natural_vec φ rfl rfl rfl _))

lemma thread_res (e : Window s.L v) (f : U ⟶ V) :
    thread s (e.res f rfl) = Func.pull f (thread s e) := rfl

lemma thread_eq (e d : Window s.L v) :
    thread s d = (e.ratio d).toMul.val * thread s e :=
  Func.ext fun _ y => s.app_frame (e.get y rfl) (d.get y rfl).vec

lemma val (e : Window s.L v) {A} (x : V.obj A) :
    (s.ideal.pull v).val x = Ideal.span ({Func.eval x (thread s e)} : Set A) :=
  s.val_frame (e.get x rfl)

lemma isUnit (e : Window s.L v) (hv : s.ideal.pull v = ⊤) :
    IsUnit (thread s e) := by
  apply Func.isUnit
  intro p
  let x := p.x.app (𝟙 _)
  exact (Ideal.span_singleton_eq_top.mp ((val s e x).symm.trans
    (congrArg (fun I => QIdeal.val I x) hv))).ne_zero

lemma cut {K : Type} [CommRing K] (u : V ⟶ spec K) (a : Plot V) (b : Plot U)
    {f : U ⟶ V} (e : Window s.L v) (h : (s.ideal.pull v).Defines f) :
    Forms.Cut (a.base u) (b.base (f ≫ u)) (a.ringMap b f) (a.capture (thread s e)) := by
  have k (x) : a.ringMap b f x = 0 ↔ a.capture (thread s e) ∣ x := by
    rw [← RingHom.mem_ker,← a.ker b h,val s e]
    exact Ideal.mem_span_singleton
  exact ⟨DFunLike.congr_fun (a.base_comp b u f).symm, a.surj b h.closedImm,
    (k _).mpr dvd_rfl,fun _ => (k _).mp⟩

end Needle
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
