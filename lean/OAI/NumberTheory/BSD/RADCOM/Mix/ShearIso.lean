module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Shear
public import OAI.NumberTheory.BSD.RADCOM.Mix.GenericMap
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Ren

/-!
# Shearing the mixed pencil

The pullback pencil is isomorphic to the original; on the split domain
use horizontal pullback on the marker side and identity on the auxiliary
side. Apply extension of pencil isomorphisms.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet

variable {a : ℕ} {b : Frame a} {Q R A B : HMat ℕ} {i : ℕ} {v : QRow ℕ}
local notation "S" => b.shear i v

namespace Frame.CanShear

lemma pd_mark (h : b.CanShear i v) (hq : Q.PD b.mark) :
    (Q.pull S).PD b.mark :=
  ⟨⟨hq.allowed.pull h.integral.coeff, h.on hq.on⟩, h.pd hq.pd⟩

lemma pull_rear (h : b.CanShear i v) (hB : B.On b.aux) :
    B.pull S = B :=
  Frame.pull_shear_eq hB b.aux_sub (Finset.disjoint_left.mp h.disj h.mem) _

lemma pull_add (h : b.CanShear i v) (A) (hB : b.rear.OK B) :
    (A+B).pull S = A.pull S + B := by
  rw [HMat.add_pull, h.pull_rear (ok_mk_aux.mp hB).on]

lemma fitsPull (h : b.CanShear i v) : Pen.FitsPull b.axes b.axes S where
  allowed := h.integral.coeff
  width {u} k := ⟨k.allowed.pull h.integral.coeff, u.on_pull h.shear_cols⟩

lemma canPull (h : b.CanShear i v) (hA : A.PD b.mark) : Coh.CanPull A S :=
  ⟨h.integral, _, _, hA, h.pd_mark hA, rfl⟩

lemma pull_sec (h : b.CanShear i v) {T : Tower} [T.BasicLaws] {x}
    (hB : B.On b.aux) (hx : x ∈ T.H B) : T.pull S x = x := by
  rw [← T.pull_diagId hB hx, T.pull_pull h.fitsPull.allowed (.diagId _),
    Frame.mul_shear_eq (QMat.cols_diagId _) b.aux_sub (Finset.disjoint_left.mp h.disj h.mem)]

variable (W : Coh) [W.Coords] (E : Curve) [Coh.MarkerAPI]

lemma hpull_comp (h : b.CanShear i v) (hA : A.PD b.mark) :
    W.hpull E (A.pull S) (b.shear i (-v)) ⊚ W.hpull E A S = (W.horiz E A).id := by
  have d : Coh.CanPull A (.diagId b.axes) :=
    ⟨.diagId _, _, b.mark, hA, by rw [(hA.on.mono b.mark_sub).pull_diagId]; exact hA, rfl⟩
  rw [W.hpull_comp E (h.canPull hA) (h.neg.canPull (h.pd_mark hA)), h.mul_eq,
    ← W.hpull_cut E hA d, ((QMat.cols_diagId _).mono b.mark_sub).mul_diagId, W.hpull_diagId E hA]

lemma iso_hpull (h : b.CanShear i v) (hA : A.PD b.mark) : (W.hpull E A S).Iso := by
  have k := h.neg.hpull_comp W E (h.pd_mark hA)
  rw [h.unshear (hA.on.mono b.mark_sub), neg_neg] at k
  constructor
  · apply Arr.mono_of_left_inv (g := W.hpull E (A.pull S) (b.shear i (-v)))
    rw [h.hpull_comp W E hA, W.src_hpull]
  · apply Arr.epi_of_right_inv (g := W.hpull E (A.pull S) (b.shear i (-v)))
    rw [k, W.tgt_hpull]

end Frame.CanShear

variable {T : Tower} {W : Coh} [W.Coords] (M : Mix T W a)

structure ShearIso (b : Frame a) (S₀ : QMat ℕ ℕ) (f : HMat ℕ → W.C.Arr) : Prop where
  typed {Q : _} : b.OK Q → f Q :ₒ M.obj b Q ⟶ M.obj b (Q.pull S₀)
  iso {Q : _} : b.OK Q → (f Q).Iso
  natural {Q R : _} {x} : b.OK Q → b.OK R → x ∈ T.H (R-Q) →
    (M.pen b).map (Q.pull S₀) (R.pull S₀) (T.pull S₀ x) ⊚ f Q = f R ⊚ (M.pen b).map Q R x
  box {A B : HMat ℕ} : A.PD b.mark → b.rear.OK B →
    f (A+B) = W.hpull T.E A S₀ * (M.obj b.rear B).id

variable [T.Laws] [T.Levels] [T.Bridge] [M.Preliminary] [Coh.MarkerAPI]

open Pen

lemma shear_isoBox (h : b.CanShear i v) :
    (M.pen b).IsoBox ((M.pen b).pull b.axes S 0)
      (fun A B => W.hpull T.E A S * (M.obj b.rear B).id)
      (W.marker T b.mark).dom (M.pen b.rear).dom := by
  have j := M.product_marker h.toValid
  have rear {B} := (M.mem_dom (Q := B) h.toValid.apart.right).mp
  have aux {B} (k : B ∈ (M.pen b.rear).dom) := (Frame.ok_mk_aux.mp (rear k)).on
  refine ⟨HomBox.of_mul ?_ ?_, fun hA _ => (h.iso_hpull W T.E hA).mul (by wt)⟩
  · intro A B hA hB
    rw [pull_obj, add_zero, h.pull_add _ (rear hB),
      j.obj hA hB, j.obj (h.pd_mark hA) hB, W.marker_obj]
    wt
  · intro A A' B B' x y hA hA' hB hB' hx hy
    have px : T.pull S x ∈ T.H (A'.pull S - A.pull S) := by
      rw [← HMat.sub_pull]; exact T.pull_mem h.fitsPull.allowed hx
    rw [pull_map, add_zero, add_zero, h.pull_add _ (rear hB),
      h.pull_add _ (rear hB'), _root_.map_mul, h.pull_sec ((aux hB').sub (aux hB)) hy,
      j.map hA hA' hB hB' hx hy,
      j.map (h.pd_mark hA) (h.pd_mark hA') hB hB' px hy, W.marker_map]
    rwₒ [← Arr.comp_mul_comp, ← Arr.comp_mul_comp,
      W.hpull_mark T hA hA' hx h.integral rfl (h.pd_mark hA) (h.pd_mark hA'),
      Arr.id_comp, Arr.comp_id]

lemma exists_shearIso [Pen.Laws] (h : b.CanShear i v) :
    ∃ f, M.ShearIso b S f := by
  have hv := h.toValid
  have hv' := hv.apart.right
  have j := M.product_marker hv
  have lex := (M.ex hv).toLex
  have board₁ := (W.marker_pd T b.mark).toDomain.board
    ⟨_, hv.ok_front.mp hv.apart.left.ok_diag⟩
  have board₂ := (M.ex hv').toDomain.board ⟨_, hv'.ok_diag.mem M⟩
  have cof := (j.board board₁ board₂).cofinal
  rw [M.supp hv] at cof
  have fits : FitsPull b.axes (M.pen b).supp S := by rw [M.supp hv]; exact h.fitsPull
  have mem {Q} (hq : b.OK Q) :
      Q ∈ (M.pen b).dom ∩ ((M.pen b).pull b.axes S 0).dom :=
    ⟨hq.mem M, hq.width, by rw [add_zero]; exact (h.ok hq).mem M⟩
  obtain ⟨g,e⟩ := (M.shear_isoBox h).extend board₁.toWidths board₂.toWidths
    j.disjoint lex (lex.pull fits _)
    (fun _ hq => mem ((M.mem_dom hv).mp (j.subset hq))) cof
  refine ⟨_, ?_, fun hq => g.isIso (mem hq), ?_, fun hA hB => e hA (hB.mem M)⟩
  · intro Q hq
    simpa only [obj, pull_obj, add_zero] using g.on (mem hq)
  · intro Q R x hq hr hx
    simpa only [pull_map, add_zero] using g.natural (mem hq) (mem hr) hx

end OAI.NumberTheory.BSD.RADCOM.Mix
