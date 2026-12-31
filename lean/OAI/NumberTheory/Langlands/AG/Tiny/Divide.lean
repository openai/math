module

public import OAI.NumberTheory.Langlands.AG.Tiny.FrameCover
public import OAI.NumberTheory.Langlands.AG.Cartier
import OAI.NumberTheory.Langlands.AG.QIdeal.CartierTest
import OAI.NumberTheory.Langlands.AG.QIdealDescent
import OAI.NumberTheory.Langlands.AG.StalkDefs
import OAI.NumberTheory.Langlands.AG.QC.Spec
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Dividing by regular stamp -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

open Filter

variable {k : Type} [Field k] {X Y Z W : Space k}
  {I J : QIdeal X} {z : Z ⟶ X} {ι : Type}

namespace Tiny


open QIdeal

def cut (L : Line X) (v : L.sheaf.Sec) : QIdeal X := (Stamp.ofSec L v).ideal

lemma good_cut (L : Line X) (v : L.sheaf.Sec) :
    (cut L v).good = v.zeroSetᶜ := by simp [cut, Sec.zeroSet_eq]

lemma cut_bot (L : Line X) (v : L.sheaf.Sec) : cut L v = ⊥ ↔ v = 0 := by
  refine ⟨fun e => Sec.ext fun _ x => (Stamp.val_ofSec_bot ..).mp
    (congrArg (fun I => I.val x) e), ?_⟩
  rintro rfl
  exact QIdeal.ext fun _ => (Stamp.val_ofSec_bot ..).mpr rfl

lemma cut_iso (L M : Line X) (v : L.sheaf.Sec) (e : L.sheaf ≅ M.sheaf) :
    cut M (v.map e.hom) = cut L v := by
  apply le_antisymm <;> rw [← zeros_le_iff] <;> intro A x <;>
    simp only [mem_zeros, cut, Stamp.val_ofSec_bot, Sec.eval_map]
  · intro h; rw [h]; simp
  · intro h
    have d := congrArg (fun f => f.app x (v.eval x)) e.hom_inv_id
    change e.inv.app x (e.hom.app x _) = v.eval x at d
    simpa [h] using d.symm

lemma cut_one (v : (unit X).Sec) : cut (.one X) v = spanOne v := by
  refine QIdeal.ext fun x => ?_
  rw [val_spanOne, cut, Stamp.val_ofSec _ _ (Line.Frame.one x)]
  rfl

lemma pull_cut (f : Y ⟶ X) (L : Line X) (v : L.sheaf.Sec) :
    (cut L v).pull f = cut (L.pull f) (v.pull f) := rfl

private lemma local_eq
    (h : ∀ {A : CommAlgCat.{0} k} [IsLocalRing A] (x : X A), I.val x = J.val x) : I = J := by
  refine QIdeal.ext fun {A} x => ?_
  have e (P : Ideal A) [P.IsMaximal] := h (X.map (toAt ⟨P, inferInstance⟩) x)
  simp only [I.naturality, J.naturality] at e
  exact (Ideal.le_of_localization_maximal (fun P _ => (e P).le)).antisymm
    (Ideal.le_of_localization_maximal (fun P _ => (e P).ge))

lemma cut_map (D : Stamp X) (v : D.L.sheaf.Sec) :
    spanOne (v.map D.e) = D.ideal * cut D.L v := by
  refine local_eq fun {_} _ x => ?_
  obtain ⟨b⟩ := Line.Frame.nonempty D.L x
  rw [val_spanOne, Sec.eval_map, val_mul, D.val_frame b, cut, Stamp.val_ofSec _ _ b,
    Ideal.span_singleton_mul_span_singleton, D.app_frame b (v.eval x), mul_comm]

lemma mul_sup (I J K : QIdeal X) : I * (J ⊔ K) = I*J ⊔ I*K :=
  QIdeal.ext fun _ => Ideal.mul_sup ..

lemma mul_iSup (I : QIdeal X) (J : ι → QIdeal X) : I * (⨆ i, J i) = ⨆ i, I * J i :=
  QIdeal.ext fun x => by simp [Ideal.mul_iSup]

structure Firm (D : Stamp X) : Prop where
  charted : Charted X
  dense : Dense D.ideal.good


namespace Firm

variable {D : Stamp X} (r : Firm D)

include r

lemma etale {a : Y ⟶ X} (ha : Etale a) (c : Charted Y) : Firm (D.pull a) :=
  ⟨c, by
    rw [Stamp.ideal_pull, good_pull]
    exact r.dense.preimage (ha.smooth.flat.isOpenMap ha.smooth.locallyFinitePresentation)⟩

variable [CartierAPI] [ChartedAPI k]

lemma back (e : D.ideal * I ≤ D.ideal * J) : I ≤ J := by
  obtain ⟨_, _⟩ := char r.charted
  apply le_test_cartier (ringChar k) r.charted r.dense D.fg D.principal
  intro A _ x d h w y hy
  have f := e x
  rw [val_mul, val_mul, w] at f
  obtain ⟨z, hz, g⟩ := Ideal.mem_span_singleton_mul.mp
    (f (Ideal.mem_span_singleton_mul.mpr ⟨_, hy, rfl⟩))
  exact h.1 g ▸ hz

lemma cancel (e : D.ideal * I = D.ideal * J) : I = J :=
  (r.back e.le).antisymm (r.back e.ge)

lemma regular : D.Regular := by
  obtain ⟨U, a, h, hs⟩ := r.charted.atlas
  have := h.domain.qcSepScheme
  have q := r.etale h.etale h.domain.charted
  exact (CartierAPI.atlas h.etale.smooth.flat (fpqc h.etale hs)
    (CartierAPI.dense q.charted.reduced (D.fg.pull a) (D.principal.pull a) q.dense)).regular D rfl

lemma divide {s : (unit X).Sec} (h : spanOne s ≤ D.ideal) :
    ∃ v : D.L.sheaf.Sec, v.map D.e = s := by
  obtain ⟨g, hg⟩ := r.regular.factor s.hom (by
    refine le_trans ?_ h
    intro A x
    rw [val_spanOne]
    rintro _ ⟨y, rfl⟩
    exact Ideal.mem_span_singleton'.mpr ⟨y, rfl⟩)
  exact ⟨.ofHom g, by rw [Sec.map_ofHom, hg, Sec.ofHom_hom]⟩

set_option backward.isDefEq.respectTransparency.types false in
omit r [CartierAPI] [ChartedAPI k] in
private lemma generators {A : CommAlgCat.{0} k} {I : QIdeal (Spec A)} (h : I.FG) :
    ∃ (κ : Type) (_ : Finite κ) (t : κ → (unit (Spec A)).Sec), I = ⨆ i, spanOne (t i) := by
  obtain ⟨s, e⟩ := h (𝟙 A)
  let t : s → (unit (Spec A)).Sec := fun i => specSec i.val
  let J := ⨆ i, spanOne (t i)
  refine ⟨s, inferInstance, t, QIdeal.ext fun x => ?_⟩
  have w : I.val (𝟙 A) = J.val (𝟙 A) := by
    rw [← e]
    simp only [J, val_iSup, val_spanOne, t]
    change _ = ⨆ i : s, Ideal.span {i.val}
    rw [← Ideal.span_iUnion]
    simp
  change I.val x = J.val x
  simpa using ((I.naturality x (𝟙 A)).trans (by rw [w, J.naturality x (𝟙 A)] :
    _ = J.val ((Spec A).map x (𝟙 A))))


lemma factor [ChartedExtra k] (hi : I.FG) (h : I ≤ D.ideal) :
    ∃ B : QIdeal X, B.FG ∧ I = D.ideal * B := by
  obtain ⟨A, a, ha, hs⟩ := affine r.charted
  have c := ha.domain.charted
  have q := r.etale ha.etale c
  obtain ⟨κ, _, t, e⟩ := generators (hi.pull a)
  choose v hv using fun i => q.divide (s := t i)
    ((e.symm ▸ le_iSup (fun i => spanOne (t i)) i : _ ≤ I.pull a).trans (pull_mono a h))
  let J := ⨆ i, cut _ (v i)
  have f : I.pull a = D.ideal.pull a * J := by
    rw [e, mul_iSup]
    exact iSup_congr fun i => by rw [← hv]; exact cut_map ..
  obtain ⟨B, hB⟩ := hs.joint.exists_ideal_pb (fun _ => J) (by
    intro _ _
    apply (q.etale (ha.etale.base (pb.isPullback a a).flip) (c.pb c r.charted a a)).cancel
    rw [Stamp.ideal_pull, Stamp.ideal_pull, ← pull_mul, ← f, ← QIdeal.pull_comp, pb.condition]
    conv_rhs => rw [← QIdeal.pull_comp, pb.condition, QIdeal.pull_comp, ← pull_mul, ← f]
    rfl)
  exact ⟨B, hs.joint.ideal_fg fun i => by rw [hB i]; exact fg_iSup fun _ => Stamp.fg _,
    hs.joint.ideal_ext fun i => by rw [pull_mul, hB i]; exact f⟩

end Firm
end Tiny
end OAI.NumberTheory.Langlands.AG
