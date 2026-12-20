module

public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Gate
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.BoxAPI
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Root
public import OAI.NumberTheory.BSD.RADCOM.C10.PinSum.Word
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Ranks
import OAI.NumberTheory.BSD.RADCOM.C10.Letter.Cylinder
import OAI.NumberTheory.BSD.RADCOM.C10.PinSum.Weighs
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Interchange
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross

/-!
# Eroding a box

With split geometry the eroded upper endpoint equals the "low box":
the sum where one of the factors is eroded, the other unchanged.
One can also replace individual erosions by a sum of terms giving
the same evaluation.

In particular the layer masses multiply.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Ob Arr
variable {s : Kit} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {M N : Type} [Fintype M] [Fintype N]

namespace Term
variable {P : Pins I} {Q : Pins J} {R : Pins K}
  {i : PinEmb P R} {j : PinEmb Q R} {X Y : s.N.Ob}
  [s.Law] (η : ℝ) (U : Term s P X) (V : Term s Q Y)

private theorem eval_erode_box (h : PinSum i j) {a b c} (d : Ctx.Sum i j a b c) :
    ((box i j U V).erode η).eval c =
      (box i j (U.erode η) V).eval c ⊔ (box i j U (V.erode η)).eval c := by
  rw [eval_erode, eval_box _ _ d, d.gate h.pin d.left_comm d.right_comm,
    Ob.id_mul, ← Arr.map_inf_comap]
  rwₒ [← ker_comp, ← interchange_nat_on _ _ _ _ (a' := (a.gate s η).tgt)
    (b' := X) (c' := (b.gate s η).tgt) (d' := Y), Mono.ker_comp, ker_mul_pure]
  have ha := U.eval_le_full a
  have hb := V.eval_le_full b
  rwₒ [Cut.mul_inf_cross, Arr.map_sup, eval_box _ _ d, eval_box _ _ d,
    eval_erode, eval_erode]

omit [s.Law] [Fintype M] in
private theorem eval_join (l : Finset M) (f : M → Term s P X) (c : Ctx P) :
    (l.sup f).eval c = l.sup (fun k => (f k).eval c) := by
  classical
  induction l using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.sup_insert, eval_sup, ih, Finset.sup_insert]

omit [s.Law] [Fintype M] in
private theorem map_join (l : Finset M) (f : M → Term s P X) (Z : s.N.Ob) (g : s.N.Arr) :
    (l.sup f).map Z g = l.sup (fun k => (f k).map Z g) := by
  classical
  induction l using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Finset.sup_empty, map_bot]
  | insert _ _ _ ih => rw [Finset.sup_insert, map_sup, ih, Finset.sup_insert]

variable {A : HMat I} {B : HMat J} (h : PinSum i j) (ha : P.Legal A) (hb : Q.Legal B)

include ha hb

private theorem pack_box {f : M → Term s P X} {g : N → Term s Q Y}
    (hu : rdist A (U.erode η) (Finset.univ.sup f) = 0)
    (hv : rdist B (V.erode η) (Finset.univ.sup g) = 0) :
    rdist (h.anc.block A B) ((box i j U V).erode η)
      (Finset.univ.sup (fun k => box i j (f k) V) ⊔
        Finset.univ.sup (fun k => box i j U (g k))) = 0 := by
  obtain ⟨a,b,c,wa,wb,⟨d⟩⟩ := h.exists_sum (ha.exists_ctx s) (hb.exists_ctx s)
  rw [← (d.weighs h wa wb).eval_eq (h.legal ha hb), eval_erode_box η U V h d, eval_sup]
  simp only [eval_join, eval_box _ _ d, (wa.eval_eq ha _ _).mpr hu,
    (wb.eval_eq hb _ _).mpr hv, Cut.finset_sup_mul, Cut.mul_finset_sup, map_finset_sup]

private theorem layer_box :
    (box i j U V).rk (h.anc.block A B) - ((box i j U V).erode η).rk (h.anc.block A B) =
      (U.rk A - (U.erode η).rk A) * (V.rk B - (V.erode η).rk B) := by
  obtain ⟨a,b,c,wa,wb,⟨d⟩⟩ := h.exists_sum (ha.exists_ctx s) (hb.exists_ctx s)
  have w := d.weighs h wa wb
  have hl := h.legal ha hb
  have he : ((box i j U V).erode η).rk (h.anc.block A B) =
      (box i j (U.erode η) V ⊔ box i j U (V.erode η)).rk (h.anc.block A B) := by
    apply mul_left_cancel₀ (w.pos_core s).ne'
    rw [← w.len_eval hl, ← w.len_eval hl, eval_erode_box η U V h d, eval_sup]
  rw [he, rk_lo_box h ha hb (U.erode_le η) (V.erode_le η), rk_box _ _ h ha hb]
  ring

end Term

open Term

public theorem Term.rdist_monic [s.Law] {P : Pins I} {X Y : s.N.Ob} {A}
    (ha : P.Legal A) (U V : Term s P X) {g : s.N.Arr} (hg : g :ₒ X ⟶ Y) (hm : g.Mono) :
    rdist A (U.map Y g) (V.map Y g) = rdist A U V := by
  rw [rdist, ← Term.map_sup, ← map_inf_of_mono _ _ hg hm, rk_map_of_mono ha hg hm,
    rk_map_of_mono ha hg hm, rdist]

namespace Root
variable (r : Root s)

@[expose] public noncomputable def tie
    (i : I ↪ K) (j : J ↪ K) (U : r.Tpl I 1) (V : r.Tpl J 1) : r.Tpl K 1 :=
  r.cyl i U ⊓ r.cyl j V

variable {i : I ↪ K} {j : J ↪ K} (d : Split i j)
  (U : r.Tpl I 1) (V : r.Tpl J 1) (η : ℝ)
local notation "f" => r.Cf.peel d.equiv 1 1
local notation "i'" => r.geo.P.repeatEmb i
local notation "j'" => r.geo.P.repeatEmb j

public theorem peel_typed :
    f :ₒ r.Cf.letter K 1 ⟶ r.Cf.letter I 1 * r.Cf.letter J 1 := by wt

public theorem peel_tie :
    (r.tie i j U V).map _ f = box i' j' U V := by
  rw [tie, map_inf_of_mono _ _ (r.peel_typed d) (by wt)]
  exact congrArg₂ (· ⊓ ·)
    (r.map_peel_cyl_left d.equiv U) (r.map_peel_cyl_right d.equiv V)

variable [s.Law] {A : HMat (I × r.geo.I)} {B : HMat (J × r.geo.I)}
  (ha : (r.geo.P.repeat I).Legal A) (hb : (r.geo.P.repeat J).Legal B)
include ha hb
local notation "D" => (d.repeat r.geo.P)
local notation "X" => (Split.block (PinSum.anc D) A B)

public theorem pack_tie {G : M → r.Tpl I 1} {H : N → r.Tpl J 1}
    (hu : rdist A (U.erode η) (Finset.univ.sup G) = 0)
    (hv : rdist B (V.erode η) (Finset.univ.sup H) = 0) :
    rdist X ((r.tie i j U V).erode η)
      (Finset.univ.sup (fun k => r.tie i j (G k) V) ⊔
        Finset.univ.sup (fun k => r.tie i j U (H k))) = 0 := by
  have hm : (f).Mono := by wt
  rw [← rdist_monic ((D).legal ha hb) _ _ (r.peel_typed d) hm,
    ← erode_map _ _ (r.peel_typed d) hm, Term.map_sup]
  simp only [map_join, peel_tie]
  exact pack_box _ _ _ D ha hb hu hv

public theorem layer_tie :
    (r.tie i j U V).rk X - ((r.tie i j U V).erode η).rk X =
      (U.rk A - (U.erode η).rk A) * (V.rk B - (V.erode η).rk B) := by
  have hm : (f).Mono := by wt
  rw [← layer_box η U V D ha hb, ← r.peel_tie d, erode_map _ _ (r.peel_typed d) hm,
    rk_map_of_mono ((D).legal ha hb) (r.peel_typed d) hm,
    rk_map_of_mono ((D).legal ha hb) (r.peel_typed d) hm]

public theorem erosion_cross :
    rdist X ((⊤ : r.Tpl K 1).erode η)
      (r.cyl i ((⊤ : r.Tpl I 1).erode η) ⊔ r.cyl j ((⊤ : r.Tpl J 1).erode η)) = 0 := by
  have h := r.pack_tie d ⊤ ⊤ η ha hb
    (G := fun _ : Unit => (⊤ : r.Tpl I 1).erode η)
    (H := fun _ : Unit => (⊤ : r.Tpl J 1).erode η)
  simp only [Finset.univ_unique, Finset.sup_singleton, tie, cyl_top, inf_top_eq, top_inf_eq] at h
  exact h (by simp [rdist]) (by simp [rdist])

end Root
end OAI.NumberTheory.BSD.RADCOM.C10
