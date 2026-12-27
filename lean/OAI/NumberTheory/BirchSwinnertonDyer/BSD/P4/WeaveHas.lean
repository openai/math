module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SlotWeave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coherence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Derived

/-!
# Conjugating a slot operation by weaves
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 SharedCat _root_.CategoryTheory CategoryTheory

variable {I : Type}

namespace WOp
variable {x y a b : Wrd I} (f : WOp x y)
variable (u : WW.Weave a x) (v : WW.Weave b y)

def viaWeave : WOp a b :=
  ((weave u).comp f).comp (weave v.symm)

lemma mat_viaWeave (p : Nat.Primes) (ℓ : I → GQ) :
    (f.viaWeave u v).mat p ℓ =
      (f.mat p ℓ).submatrix v.e u.e := by
  rw [viaWeave, mat_comp, mat_comp, mat_weave, mat_weave,
    u.mul_cast_mat, v.symm.cast_mat_mul]
  rfl

end WOp

variable {R : Realization} [R.World] {α : Type} {b : Log.Budget α}
variable [Finite I] [LinearOrder I] {A : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable {D : Dial b I T} {S : Station R A D} [S.Standard] {ps : List (Cut T)} {d : T}
variable {x y r q : α → Wrd I} {f : ∀ i, WOp (x i) (y i)}

lemma Sonde.Zoned.viaWeave {s : Sonde R b A} {z} (h : s.Zoned D ps f z)
    (u : ∀ i, WW.Weave (r i) (x i)) (v : ∀ i, WW.Weave (q i) (y i)) :
    s.Zoned D ps (fun i => (f i).viaWeave (u i) (v i)) z where
  wf := h.wf
  restr := h.restr
  fits k hk := by
    simp only [WOp.viaWeave, WOp.keys_comp, WOp.keys_weave, List.mem_append,
      List.mem_singleton] at hk
    rcases hk with ((rfl|hk)|rfl)
    · exact WZone.fits_glob
    · exact h.fits k hk
    · exact WZone.fits_glob

namespace Station

lemma Slot.has_weave (hx : S.Slot ps x) (hy : S.Slot ps y) (w : ∀ i, WW.Weave (x i) (y i)) :
    S.Has ps 0 (fun i => .weave (w i)) :=
  (S.weave hx.valid hy.valid w).has.qslot hx hy

lemma Slot.pt_weave (hx : S.Slot ps x) (hy : S.Slot ps y) (w : ∀ i, WW.Weave (x i) (y i))
    (a : Pt (S.slot x ps)) :
    (S.eval ps 0 (fun i => .weave (w i))).pt a =
      a.ap (QSlot.map ps (S.weaveMap w)) := by
  unfold weaveMap
  rw [(S.weave hx.valid hy.valid w).has.evalX0_qslot hx hy, eval0, Sat.ap_nat]

namespace Has
variable (hf : S.Has ps d f)
variable (hr : S.Valid r) (hq : S.Valid q)
variable (u : ∀ i, WW.Weave (r i) (x i)) (v : ∀ i, WW.Weave (q i) (y i))
include hf hr hq

lemma viaWeave :
    S.Has ps d (fun i => (f i).viaWeave (u i) (v i)) :=
  let a := hf.src.via_weave hr (fun i => (u i).symm)
  let b := hf.tgt.via_weave hq (fun i => (v i).symm)
  (((a.has_weave hf.src u).comp hf).comp (hf.tgt.has_weave b _)).relax (by simp)

lemma pt_viaWeave (p : Pt (S.slot r ps)) :
    ((S.eval ps d (fun i => (f i).viaWeave (u i) (v i))).pt p).ap
        (QSlot.map ps (S.weaveMap v)) =
      (S.eval ps d f).pt (p.ap (QSlot.map ps (S.weaveMap u))) := by
  let a := hf.src.via_weave hr (fun i => (u i).symm)
  let b := hf.tgt.via_weave hq (fun i => (v i).symm)
  unfold WOp.viaWeave
  conv_lhs => rw [show d = 0+d+0 from by simp]
  rw [((a.has_weave hf.src u).comp hf).eval_comp (hf.tgt.has_weave b _),
    (a.has_weave hf.src u).eval_comp hf, Sat.pt_comp, Sat.pt_comp,
    hf.tgt.pt_weave b, a.pt_weave hf.src, ← Pt.ap_comp]
  have e : S.weaveMap (fun i => (v i).symm) ≫ S.weaveMap v = 𝟙 _ :=
    (S.weaveIso hq hf.tgt.valid v).inv_hom_id
  rw [← QSlot.map_comp, e, QSlot.map_id, Pt.ap_id]

end Has
end Station
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
