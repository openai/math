module
public import OAI.NumberTheory.BSD.C03.Grid.Bundle
public import OAI.NumberTheory.BSD.C03.Interval
public import OAI.NumberTheory.BSD.C03.TensorMaps
public import OAI.NumberTheory.BSD.Cat.Grid.Cell

/-!
# Cell isomorphisms in coherent categories

`Bundle.tensSubIso`, `Bundle.crossQuotIso`, `Bundle.intervalTensIso`:
two-factor isomorphisms, compatible on the nose with the canonical
maps on generic fibers. On arithmetic objects, they are also canonical
(given by the tensor of the presentations).

`Net.Flat.cellStepIso`, `Net.Flat.cellTensIso`: thus in a product of flat nets,
each cell is canonically the tensor of the two cell subquotients, taken
at the principal downsets; each of these canonically identifies with
the quotient at any step adding that cell.

For coherence of any iterated cell identifications one can use faithfulness
on generic fibers (`Hom.ext_fiber`), then the elementary formulas and
`ToInterval` API there; in particular, an iteration of cell
tensor isos (at principal downsets, optionally followed by a final
step iso)
is characterized as acting on representatives (via `ToInterval.tens`,
`ToInterval.diamondIso` and `ToInterval.unique`).
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD
variable {A : AC}

namespace AC.Bundle

/-! ## Diamond isomorphism -/

section
variable (B : A.Bundle) {w x y z : B.Cut}
  (d : B.D.Diamond x y)
  (hw : w = x ⊓ y) (hz : z = x ⊔ y)

theorem diamondGoodLo (d : B.D.Diamond x y) (hw : w = x ⊓ y) : B.Good w :=
  hw.symm ▸ B.D.reg_inf d.left d.right

theorem diamondGoodHi (d : B.D.Diamond x y) (hz : z = x ⊔ y) : B.Good z :=
  hz.symm ▸ B.D.reg_sup d.left d.right

/-- Canonical isomorphism associated to a diamond. -/
def diamondIso :
    B.interval w x (B.diamondGoodLo d hw) d.left ≅ᵦ
      B.interval y z d.right (B.diamondGoodHi d hz) where
  obj := Obj.Cut.diamondIso (by rw [hw, B.sat_inf d.left d.right]) (by rw [hz, d.sat_sup])
  fiber := Obj.Cut.diamondIso hw hz
  comm := AddFun.Link.rel_diamondIso
    ((B.diamondGoodLo d hw).generic_sat)
    (B.generic_sat d.left) (B.generic_sat d.right)
    ((B.diamondGoodHi d hz).generic_sat)
    (by rw [hw, B.sat_inf d.left d.right])
    (by rw [hz, d.sat_sup])

@[simp] theorem diamondIso_obj :
    (B.diamondIso d hw hz).obj = Obj.Cut.diamondIso
      (by rw [hw, B.sat_inf d.left d.right]) (by rw [hz, d.sat_sup]) := rfl

@[simp] theorem diamondIso_fiber :
    (B.diamondIso d hw hz).fiber = Obj.Cut.diamondIso hw hz := rfl

theorem diamondIso_hom :
    (B.diamondIso d hw hz).hom =
      B.id.intervalMap (B.diamondGoodLo d hw) d.left d.right (B.diamondGoodHi d hz)
        (by simp [hw]) (by simp [hz]) := rfl

end

/-! ## Tensor product of subbundles and quotient bundles -/

variable [A.Tensor] (B D : A.Bundle)
  {a x : B.Cut} {b y : D.Cut}

section
variable (hx : B.Good x) (hy : D.Good y)

/-- Tensor of subbundles as a subbundle. -/
def tensSubIso :
    B.sub x hx ⊗ᵦ D.sub y hy ≅ᵦ (B ⊗ᵦ D).sub (x ⊗ₛ y) (hx.tens hy) :=
  (B.incl x hx ⊗ₕᵦ D.incl y hy).subIso (hx.tens hy)
    ((B.sat x).incl_tens_injective_of_tf (D.sat y) B.free D.free)
    (show TF (B.sat x ⊗ₛ D.sat y).quot from
      (B.free_quot_sat x).quot_tens (D.free_quot_sat y) B.free D.free)
    rfl

@[simp] theorem tensSubIso_fiber :
    (B.tensSubIso D hx hy).fiber = x.tensSubIso y := rfl

theorem tensSubIso_obj_hom :
    (B.tensSubIso D hx hy).obj.hom =
      ((B.sat x).incl ⊗ₕ (D.sat y).incl).restrict _ (B.sat_tens D hx hy).ge := rfl

theorem incl_tensSubIso :
    (B ⊗ᵦ D).incl _ (hx.tens hy) ∘ᵦ (B.tensSubIso D hx hy).hom =
      B.incl x hx ⊗ₕᵦ D.incl y hy := rfl

/-- Tensor of quotient bundles as a quotient bundle. -/
def crossQuotIso :
    (B ⊗ᵦ D).quot (x.cross y) (hx.cross hy) ≅ᵦ B.quot x hx ⊗ᵦ D.quot y hy :=
  (B.proj x hx ⊗ₕᵦ D.proj y hy).quotIso (hx.cross hy)
    (Obj.Hom.tens_surjective (B.sat x).proj_surjective (D.sat y).proj_surjective)
    (x.ker_proj_tens_proj y)

@[simp] theorem crossQuotIso_fiber :
    (B.crossQuotIso D hx hy).fiber = x.crossQuotIso y := rfl

theorem crossQuotIso_obj_hom :
    (B.crossQuotIso D hx hy).obj.hom =
      ((B.sat x).proj ⊗ₕ (D.sat y).proj).descend _
        (by rw [Obj.Cut.ker_proj_tens_proj, B.sat_cross D hx hy]) := rfl

theorem crossQuotIso_proj :
    (B.crossQuotIso D hx hy).hom ∘ᵦ (B ⊗ᵦ D).proj _ (hx.cross hy) =
      B.proj x hx ⊗ₕᵦ D.proj y hy := rfl

end

/-! ## Tensor product of interval bundles

As a minor generalization we allow even the unordered endpoints of
`Bundle.interval`; then we do not assume the corner denominator already
saturated, so we map on into the interval with the saturated denominator.
The resulting map is injective because it is so on the generic fiber.
-/

variable (ha : B.Good a) (hx : B.Good x) (hb : D.Good b) (hy : D.Good y)
  {s t : (B ⊗ᵦ D).Cut} (hs : s = a ⊗ₛ y ⊔ x ⊗ₛ b) (ht : t = x ⊗ₛ y)

include ha hx hb hy hs in
theorem good_tens_sup_of_eq : (B ⊗ᵦ D).Good s :=
  hs.symm ▸ B.good_tens_sup D ha hx hb hy

include hx hy ht in
theorem good_tens_of_eq : (B ⊗ᵦ D).Good t :=
  ht.symm ▸ hx.tens hy

include ha hx hb hy hs ht

theorem exists_intervalTensObj :
    ∃ f : (B.sat a).interval (B.sat x) ⊗ₒ (D.sat b).interval (D.sat y) ⟶ₒ
      ((B ⊗ᵦ D).sat s).interval ((B ⊗ᵦ D).sat t),
      ToInterval ((B.sat x).incl ⊗ₕ (D.sat y).incl)
        ((B.sat a).cls (B.sat x) ⊗ₕ (D.sat b).cls (D.sat y)) f := by
  apply ToInterval.exists_hom (Obj.Cut.cls_tens_surjective _ _ _ _)
  · rw [Obj.Cut.map_ker_cls_tens, hs]
    apply le_trans _ ((B ⊗ᵦ D).sup_sat_le (ha.tens hy) (hx.tens hb))
    rw [B.sat_tens D ha hy, B.sat_tens D hx hb]
    exact sup_le_sup (Obj.Cut.tens_mono inf_le_right le_rfl)
      (Obj.Cut.tens_mono le_rfl inf_le_right)
  · rw [ht, B.sat_tens D hx hy]
    exact le_rfl

/-- The underlying canonical map on cell objects. -/
def intervalTens :
    B.interval a x ha hx ⊗ᵦ D.interval b y hb hy ⟶ᵦ
      (B ⊗ᵦ D).interval s t (B.good_tens_sup_of_eq D ha hx hb hy hs)
        (B.good_tens_of_eq D hx hy ht) where
  obj := (B.exists_intervalTensObj D ha hx hb hy hs ht).choose
  fiber := a.intervalTens x b y hs ht
  comm := (B.exists_intervalTensObj D ha hx hb hy hs ht).choose_spec.relHom
    (ToInterval.intervalTens a x b y hs ht) (Obj.Cut.cls_tens_surjective _ _ _ _)
    (B.incl x hx ⊗ₕᵦ D.incl y hy).comm
    (B.cls a x ha hx ⊗ₕᵦ D.cls b y hb hy).comm
    (B.good_tens_sup_of_eq D ha hx hb hy hs).generic_sat
    (B.good_tens_of_eq D hx hy ht).generic_sat

theorem toInterval_intervalTens_obj :
    ToInterval ((B.sat x).incl ⊗ₕ (D.sat y).incl)
      ((B.sat a).cls (B.sat x) ⊗ₕ (D.sat b).cls (D.sat y))
      (B.intervalTens D ha hx hb hy hs ht).obj :=
  (B.exists_intervalTensObj D ha hx hb hy hs ht).choose_spec

theorem intervalTens_bijective :
    Bijective (B.intervalTens D ha hx hb hy hs ht).obj := by
  constructor
  · exact (Hom.injective_iff _).mp (a.intervalTens_injective x b y hs ht)
  · refine (B.toInterval_intervalTens_obj D ha hx hb hy hs ht).surjective ?_
    rw [ht, B.sat_tens D hx hy]
    rfl

/-- Canonical cell isomorphism to the cell between the corner and the box.
We allow specifying target endpoints by equalities. -/
def intervalTensIso :
    B.interval a x ha hx ⊗ᵦ D.interval b y hb hy ≅ᵦ
      (B ⊗ᵦ D).interval s t (B.good_tens_sup_of_eq D ha hx hb hy hs)
        (B.good_tens_of_eq D hx hy ht) :=
  (B.intervalTens D ha hx hb hy hs ht).toIso (B.intervalTens_bijective D ha hx hb hy hs ht)

theorem intervalTensIso_hom :
    (B.intervalTensIso D ha hx hb hy hs ht).hom = B.intervalTens D ha hx hb hy hs ht := rfl

@[simp] theorem intervalTensIso_fiber :
    (B.intervalTensIso D ha hx hb hy hs ht).fiber = a.intervalTensIso x b y hs ht := rfl

@[simp] theorem intervalTens_fiber :
    (B.intervalTens D ha hx hb hy hs ht).fiber = a.intervalTens x b y hs ht := rfl

theorem intervalTens_obj (hax : a ≤ x) (hby : b ≤ y) :
    (B.intervalTens D ha hx hb hy hs ht).obj =
      (B.sat a).intervalTens (B.sat x) (D.sat b) (D.sat y)
        (by rw [hs, B.sat_tens_sup D ha hx hb hy hax hby])
        (by rw [ht, B.sat_tens D hx hy]) :=
  (B.toInterval_intervalTens_obj D ha hx hb hy hs ht).unique
    (ToInterval.intervalTens _ _ _ _
      (by rw [hs, B.sat_tens_sup D ha hx hb hy hax hby])
      (by rw [ht, B.sat_tens D hx hy]))
    (Obj.Cut.cls_tens_surjective _ _ _ _)

omit ht in
theorem intervalTens_cls :
    B.intervalTens D ha hx hb hy hs rfl ∘ᵦ (B.cls a x ha hx ⊗ₕᵦ D.cls b y hb hy) =
      (B ⊗ᵦ D).cls s (x ⊗ₛ y) (B.good_tens_sup_of_eq D ha hx hb hy hs) (hx.tens hy)
        ∘ᵦ (B.tensSubIso D hx hy).hom :=
  Hom.ext (B.toInterval_intervalTens_obj D ha hx hb hy hs rfl).w

end AC.Bundle

namespace Net.Flat
variable {ι : Type*} [PartialOrder ι]
  {B : A.Bundle} {N : Net ι B.Cut} (h : N.Flat B.D)

/-- Cell object of a saturated net. -/
abbrev cellBundle (i : ι) : A.Bundle :=
  B.interval (N.lo i) (N.hi i) (h.good_lo i) (h.good_hi i)

theorem cellBundle_obj (i : ι) : (h.cellBundle i).obj = h.sat.cellObj i := rfl

theorem cellBundle_fiber (i : ι) : (h.cellBundle i).fiber = N.cellObj i := rfl

theorem rank_cellBundle (i : ι) : (h.cellBundle i).rank = N.wt i :=
  N.vol_cellObj i

theorem mass_cellBundle (i : ι) : (h.cellBundle i).mass = N.dw B.D i :=
  B.mass_interval_of_le _ _ (N.lo_le_hi i)

variable {i : ι} {s t : LowerSet ι} (hst : LowerSet.Single i s t)

/-- Canonical isomorphism to the step quotient at any single-cell extension. -/
def cellStepIso (hst : LowerSet.Single i s t) :
    h.cellBundle i ≅ᵦ B.interval (N s) (N t) (h.good s) (h.good t) :=
  B.diamondIso (h.diamond _ _)
    (by rw [inf_comm]; exact (N.inf_hi hst).symm)
    (by rw [sup_comm]; exact (N.sup_hi hst).symm)

@[simp] theorem cellStepIso_obj :
    (h.cellStepIso hst).obj = h.sat.cellStepIso hst := rfl

@[simp] theorem cellStepIso_fiber :
    (h.cellStepIso hst).fiber = N.cellStepIso hst := rfl

variable [A.Tensor] {κ : Type*} [PartialOrder κ] [Finite ι] [Finite κ]
  {D : A.Bundle} {M : Net κ D.Cut} (k : M.Flat D.D) (p : ι × κ)

/-- Canonical isomorphism identifying the product cell bundle with
the tensor product of the cell bundles. -/
def cellTensIso :
    h.cellBundle p.1 ⊗ᵦ k.cellBundle p.2 ≅ᵦ (h.tens k).cellBundle (B := B ⊗ᵦ D) p :=
  B.intervalTensIso D (h.good_lo _) (h.good_hi _) (k.good_lo _) (k.good_hi _)
    (N.tens_lo M p) (N.tens_hi M p)

@[simp] theorem cellTensIso_fiber :
    (h.cellTensIso k p).fiber = N.cellTensIso M p := rfl

theorem toInterval_cellTensIso_obj :
    ToInterval ((h.sat.hi p.1).incl ⊗ₕ (k.sat.hi p.2).incl)
      ((h.sat.lo p.1).cls _ ⊗ₕ (k.sat.lo p.2).cls _)
      (h.cellTensIso k p).obj.hom :=
  B.toInterval_intervalTens_obj D (h.good_lo _) (h.good_hi _) (k.good_lo _) (k.good_hi _)
    (N.tens_lo M p) (N.tens_hi M p)

end Net.Flat

end OAI.NumberTheory.BSD
