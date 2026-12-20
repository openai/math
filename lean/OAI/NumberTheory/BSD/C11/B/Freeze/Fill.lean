module

public import OAI.NumberTheory.BSD.C11.B.Initial.Run
import OAI.NumberTheory.BSD.C11.B.Freeze.Face
import OAI.NumberTheory.BSD.C08.Slot.Action
import OAI.NumberTheory.BSD.C08.Slot.Canonical
import OAI.NumberTheory.BSD.MRP.Match.Cut
import OAI.NumberTheory.BSD.Cat.Grid.Complete
import OAI.NumberTheory.BSD.Cat.Grid.IntervalTens
import OAI.NumberTheory.BSD.Cat.Mat.Mask
import OAI.NumberTheory.BSD.Cat.CutPi
import OAI.NumberTheory.BSD.C09.Chart.IsoCut
import OAI.NumberTheory.BSD.C10.Local.Basic
import OAI.NumberTheory.BSD.C08.Slot.CoreProof
import OAI.NumberTheory.BSD.MRP.Ledger.Exact

/-!
# Packing the bank

The bank object has a separate tensor for all left sites and all right
sites. The record grading uses this bank as right factor. We give the
packing isomorphism moving kept sites to the front, carrying along all
remaining sites and external objects.

In the first part of this file:

* `Lab.pack`, natural in the external factor
* `Lab.map_pack_pair`: packing carries pair cylinders to pair cylinders
-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C11.Startup

open ShaFiniteness Stage Obj HeckeWeil.AR MRP C10

lemma lr {ι : Type} (i j : ι) : (i, false) ≠ (j, true) := by simp

namespace Lab

/-- Reindex the set of all sites. -/
@[implicit_reducible] def sides (ι : Type) : ι ⊕ ι ≃ ι × Bool where
  toFun
    | .inl i => (i, false)
    | .inr j => (j, true)
  invFun
    | (i, false) => .inl i
    | (j, true) => .inr j
  left_inv
    | .inl _ | .inr _ => rfl
  right_inv
    | (_, false) | (_, true) => rfl

variable {C : Stage} [C.Full] [C.Tensor] {ι : Type} [Finite ι]
  (L : Lab C)

section
variable (ξ : Cube ι)

/-- Bank to host. -/
def batch : (L.bank ξ).obj ≅ₒ L.s.host ξ :=
  (tensorSum (fun p => L.s.H (ξ (sides ι p)))).symm.trans
    (tensorEquiv (sides ι) (fun p => L.s.H (ξ p)))

variable [Slot.Core C]

def wire (p : ι × Bool) : Slot (L.s.H (ξ p)) (L.s.host ξ) :=
  Slot.single (fun p => L.s.H (ξ p)) p

lemma batch_left (i : ι) :
    (Slot.iso (L.batch ξ)).comp ((L.bank ξ).leftSlot i) =
      L.wire ξ (i, false) := by
  dsimp only [wire, batch, Bank.leftSlot, bank, Bank.obj, Sites.host]
  rw [Slot.iso_trans, Slot.comp_assoc]
  have h := Slot.iso_tensorSum_symm_comp_inl (fun p => L.s.H (ξ (sides ι p))) i
  exact (congrArg (Slot.comp _) h).trans
    (Slot.iso_tensorEquiv_comp_single (sides ι) (fun p => L.s.H (ξ p)) (.inl i))

lemma batch_right (j : ι) :
    (Slot.iso (L.batch ξ)).comp ((L.bank ξ).rightSlot j) =
      L.wire ξ (j, true) := by
  dsimp only [wire, batch, Bank.rightSlot, bank, Bank.obj, Sites.host]
  rw [Slot.iso_trans, Slot.comp_assoc]
  have h := Slot.iso_tensorSum_symm_comp_inr (fun p => L.s.H (ξ (sides ι p))) j
  exact (congrArg (Slot.comp _) h).trans
    (Slot.iso_tensorEquiv_comp_single (sides ι) (fun p => L.s.H (ξ p)) (.inr j))

lemma map_batch_pair [C.TensorVol] (i j : ι) (c : Tip) :
    (L.batch ξ).hom.map
      (((L.bank ξ).pairSlot i j).cut (c.value L.s (ξ (i, false)) (ξ (j, true)))) =
        c.basePair L.s (i, false) (j, true) ξ := by
  have ha : (L.wire ξ (i, false)).Apart (L.wire ξ (j, true)) :=
    (Slot.joint_single (fun p => L.s.H (ξ p))).apart (lr i j)
  change _ = c.put L.s (L.wire ξ (i, false)) (L.wire ξ (j, true))
  rw [← Slot.iso_cut, ← Slot.comp_cut, c.put_eq L.s ha]
  apply congrArg (fun p : Slot _ (L.s.host ξ) => p.cut _)
  apply Slot.ext_lr
  · rw (transparency := .implicit) [Slot.pair_comp_left,
      Bank.pairSlot, Slot.comp_assoc, Slot.tens_comp_left]
    exact L.batch_left ξ i
  · rw (transparency := .implicit) [Slot.pair_comp_right,
      Bank.pairSlot, Slot.comp_assoc, Slot.tens_comp_right]
    exact L.batch_right ξ j

end

variable [Slot.Core C] {A : Type} [Finite A] (d : Face (ι × Bool) A)
  (θ : A → Θ)

/-- External coefficients after packing. -/
abbrev extra (X : C.Obj) := d.ice L.s X

/-- Pack the bank plus one external coefficient on a face. -/
def pack (X : C.Obj) :
    X ⊗ₒ (L.bank (d.full θ)).obj ≅ₒ L.s.ambient θ (L.extra d X) :=
  ((X.braid _).trans ((L.batch (d.full θ)).tens (.refl _))).trans
    (d.chart L.s θ X)

/-- Act outside the frozen host. -/
def liftExt {X X' : C.Obj} (g : X ⟶ₒ X') :
    L.extra d X ⟶ₒ L.extra d X' :=
  (L.s.host d.frozen).id ⊗ₕ g

lemma pack_sq {X X' : C.Obj} (g : X ⟶ₒ X') :
    Sq (L.pack d θ X).hom (L.pack d θ X').hom (g ⊗ₕ (Obj.id _))
      ((L.s.host θ).id ⊗ₕ L.liftExt d g) :=
  ((braid_sq g (Obj.id _)).vert ((Sq.hid (L.batch (d.full θ)).hom).tens (.vid g))).vert
    (Face.grow_sq _ g)

lemma map_pack {X : C.Obj} (U : X.Cut) (V : (L.bank (d.full θ)).obj.Cut) :
    (L.pack d θ X).hom.map (U ⊗ₛ V) =
      (d.chart L.s θ X).hom.map ((L.batch (d.full θ)).hom.map V ⊗ₛ U) := by
  rw [pack, Iso.trans_hom, Iso.trans_hom, Hom.comp_map, Hom.comp_map, map_braid_tens]
  rw [Iso.tens_hom, Iso.refl_hom, Hom.map_tens, Hom.id_map]

lemma map_pack_pair [C.TensorVol] (X : C.Obj) (i j : ι) (c : Tip) :
    (L.pack d θ X).hom.map (⊤ ⊗ₛ ((L.bank (d.full θ)).pairSlot i j).cut
        (c.value L.s (d.full θ (i, false)) (d.full θ (j, true)))) =
      d.pair L.s X c (i, false) (j, true) θ := by
  rw [map_pack, map_batch_pair, Face.pair, c.pair_eq L.s X (lr i j)]

/-! ## Grammar in packed coordinates -/

variable {X : C.Obj}

def Packed (U : ∀ θ, (X ⊗ₒ (L.bank (d.full θ)).obj).Cut) : Prop :=
  L.s.Adm (fun θ => (L.pack d θ X).hom.map (U θ))

lemma packed_ext (U : X.Cut) :
    L.Packed d (fun _ => U ⊗ₛ ⊤) := by
  apply (Sites.Adm.outside ((⊤ : (L.s.host d.frozen).Cut) ⊗ₛ U)).congr
  intro θ
  symm
  rw [map_pack, Hom.map_top, Iso.range_hom]
  exact Face.map_grow _ U

variable {L d} {U V : ∀ θ, (X ⊗ₒ (L.bank (d.full θ)).obj).Cut}

lemma Packed.inf (hU : L.Packed d U) (hV : L.Packed d V) :
    L.Packed d (fun θ => U θ ⊓ V θ) := by
  apply (Sites.Adm.inf hU hV).congr
  exact fun θ => (map_inf (L.pack d θ X).cut _ _).symm

lemma Packed.sup (hU : L.Packed d U) (hV : L.Packed d V) :
    L.Packed d (fun θ => U θ ⊔ V θ) := by
  apply (Sites.Adm.sup hU hV).congr
  exact fun _ => (Hom.map_sup ..).symm

lemma Packed.iSup {J : Type} [Finite J]
    {U : J → ∀ θ, (X ⊗ₒ (L.bank (d.full θ)).obj).Cut}
    (hU : ∀ j, L.Packed d (U j)) :
    L.Packed d (fun θ => ⨆ j, U j θ) := by
  apply (Sites.Adm.pi_iSup hU).congr
  exact fun _ => (Hom.map_iSup ..).symm

lemma Packed.map (hU : L.Packed d U) {Y : C.Obj} (g : X ⟶ₒ Y) :
    L.Packed d (fun θ => (g ⊗ₕ Obj.id _).map (U θ)) := by
  apply (Sites.Adm.map hU (L.liftExt d g)).congr
  intro θ
  exact ((L.pack_sq d θ g).w_map (U θ)).symm

/-- Length continuity on a face. Use identity face for the whole cube. -/
lemma Packed.continuous_len (hU : L.Packed d U) :
    Continuous (fun θ => len (U θ)) := by
  simpa only [← Iso.cut_eq_map, Iso.len_cut] using L.good.continuous_len hU

end Lab

/-! ## Outcome boundaries -/

def hi (o : Fin 3) : Tip :=
  if o = 0 then .point false else if o = 1 then .point true else .top

def lo (o : Fin 3) : Tip :=
  if o = 0 then .bot else if o = 1 then .point false else .point true

namespace Lab

variable {C : Stage} [C.Full] [C.Tensor] (L : Lab C)

lemma value_hi (o) (x y : Θ) : (hi o).value L.s x y = L.above x y o := by
  fin_cases o <;> rfl

lemma value_lo (o) (x y : Θ) : (lo o).value L.s x y = L.below x y o := by
  fin_cases o <;> rfl

variable [Slot.Core C] {ι A : Type} [Finite ι] [Finite A]
  (d : Face (ι × Bool) A) (X : C.Obj)
  (r : Log ι) (σ : Equiv.Perm ι)

/-- A pair cylinder for the matched sector, in packed coordinates. -/
def cyl (t : Fin 3 → Tip) (i : ι) (θ : A → Θ) : (L.s.ambient θ (L.extra d X)).Cut :=
  d.pair L.s X (t (r.left i)) (i, false) (σ i, true) θ

/-- Meet over local tops. -/
def upper (θ : A → Θ) : (L.s.ambient θ (L.extra d X)).Cut :=
  ⨅ i, L.cyl d X r σ hi i θ

/-- Join over local bottoms. -/
def lower (θ : A → Θ) : (L.s.ambient θ (L.extra d X)).Cut :=
  ⨆ i, L.cyl d X r σ lo i θ

variable [C.TensorVol]

lemma adm_cyl (t : Fin 3 → Tip) (i : ι) :
    L.s.Adm (L.cyl d X r σ t i) :=
  d.adm_pair L.s X _ (lr i (σ i))

lemma adm_upper :
    L.s.Adm (L.upper d X r σ) :=
  Sites.Adm.pi_iInf (L.adm_cyl d X r σ hi)

end Lab

/-! ## Splitting a successful sector

When we have kept successfully paired sites, those pairs are entirely
internal, while all other pairs are entirely external. Thus `Lab.upper`
is a tensor product with some fixed external cut, and `Lab.lower` is a
cross with some (other) fixed external cut. This is how we read a lane
in terms of the reading system of a Letter.
-/

namespace Keep

variable {ι A S : Type} {π : S → Equiv.Perm ι} {r : Log ι}
  (k : Keep π r A)

/-- Left sites not kept. -/
abbrev Rest := {i // i ∉ Set.range k.left}

lemma iInf_rest {D : Type*} [CompleteLattice D] (f : ι → D) :
    (⨅ i, f i) = (⨅ a, f (k.left a)) ⊓ (⨅ m : k.Rest, f m.val) := by
  apply le_antisymm
  · exact le_inf (le_iInf fun _ => iInf_le _ _) (le_iInf fun _ => iInf_le _ _)
  · apply le_iInf
    intro i
    by_cases h : i ∈ Set.range k.left
    · obtain ⟨a, rfl⟩ := h
      exact inf_le_of_left_le (iInf_le _ a)
    · exact inf_le_of_right_le (iInf_le (fun m : k.Rest => f m.val) ⟨i, h⟩)

lemma iSup_rest {D : Type*} [CompleteLattice D] (f : ι → D) :
    (⨆ i, f i) = (⨆ a, f (k.left a)) ⊔ (⨆ m : k.Rest, f m.val) :=
  k.iInf_rest (D := Dᵒᵈ) f

namespace Frozen

variable {k} {η : Cube A → Cube ι} (h : k.Frozen η)

/-- The face, with given full-noise functions. -/
@[implicit_reducible]
def face : Face (ι × Bool) (A × Bool) where
  embed := k.emb
  frozen i := η (fun _ => ⟨0, by constructor <;> norm_num⟩) i
  full := η
  full_keep := h.kept
  full_freeze θ i := h.outside i.property θ _

def restL (m : k.Rest) : h.face.More :=
  ⟨(m, false), by
    rintro ⟨⟨b, t⟩, e⟩
    change k.emb (b, t) = _ at e
    cases t <;> simp at e
    exact m.property ⟨b, e⟩⟩

def restR (a : r.Compatible π) (m : k.Rest) : h.face.More :=
  ⟨(π a m, true), by
    rintro ⟨⟨b, t⟩, e⟩
    change k.emb (b, t) = _ at e
    cases t <;> simp at e
    obtain ⟨b, rfl⟩ := (k.mate a).surjective b
    exact m.property ⟨b, (π a).injective ((k.mate_eq a b).trans e)⟩⟩

lemma rest_ne (a : r.Compatible π) (m : k.Rest) : h.restL m ≠ h.restR a m :=
  fun e => lr m.val (π a m) (congrArg Subtype.val e)

variable {C : Stage} [C.Full] [C.Tensor]
  [Finite ι] [Finite A] (L : Lab C) (X : C.Obj) (a : r.Compatible π)

/-- External pair cylinder. -/
def extPair (t : Fin 3 → Tip) (m : k.Rest) : (L.extra h.face X).Cut :=
  (t (r.left m)).pair L.s X (h.restL m) (h.restR a m) h.face.frozen

def extTop : (L.extra h.face X).Cut :=
  ⨅ m, h.extPair L X a hi m

def extBot : (L.extra h.face X).Cut :=
  ⨆ m, h.extPair L X a lo m

variable [Slot.Core C] [C.TensorVol] (θ : Cube A)

lemma cyl_left (t : Fin 3 → Tip) (b : A) :
    L.cyl h.face X r (π a) t (k.left b) θ =
      (t 1).pair L.s (L.extra h.face X) (b, false) (k.mate a b, true) θ := by
  rw [Lab.cyl, k.mate_eq, k.success]
  exact h.face.pair_keep L.s X _ (lr _ _) θ

lemma cyl_rest (t : Fin 3 → Tip) (m : k.Rest) :
    L.cyl h.face X r (π a) t m θ = ⊤ ⊗ₛ h.extPair L X a t m :=
  h.face.pair_freeze L.s X _ (h.rest_ne a m) θ

lemma upper [C.TensorFlat] :
    L.upper h.face X r (π a) θ =
      box L.s (k.mate a) θ ⊗ₛ h.extTop L X a := by
  rw [Lab.upper, k.iInf_rest, Cut.tens_eq_inf, box_ext, extTop, top_box_iInf]
  exact congrArg₂ (· ⊓ ·) (iInf_congr (h.cyl_left L X a θ hi))
    (iInf_congr (h.cyl_rest L X a θ hi))

lemma lower :
    L.lower h.face X r (π a) θ =
      (cross L.s (k.mate a) θ).cross (h.extBot L X a) := by
  rw [Lab.lower, k.iSup_rest, Cut.cross, cross_ext, extBot, Cut.tens_iSup]
  exact congrArg₂ (· ⊔ ·) (iSup_congr (h.cyl_left L X a θ lo))
    (iSup_congr (h.cyl_rest L X a θ lo))

end Frozen
end Keep

end OAI.NumberTheory.BSD.C11.Startup

/-!
# Admissibility of grading on faces

Compute the range of the left leg and kernel of the right leg for the span
defining each lane. In particular we get:

* After packing, the left ranges are admissible.
  Therefore also certain cuts computing rank statistics on the graded.
  This will give continuity.
* The inputs for reading as a Letter in the kept-success case
  (`Repack.Presents`).
-/

namespace OAI.NumberTheory.BSD.C11.Startup

open C10 MRP ShaFiniteness Stage Obj HeckeWeil.AR Function

variable {C : Stage} [C.Tensor] {ι : Type}

/-! ## Assemble local kernels -/

section
variable [C.TensorFlat]

lemma tensor_ker [Finite ι] {A B D : ι → C.Obj} {Y : C.Obj}
    (f : ∀ i, A i ⟶ₒ D i) (g : ∀ i, A i ⟶ₒ B i) (e : tensor D ≅ₒ Y)
    (V : ∀ i, (D i).Cut) (h : ∀ i, (g i).ker = (f i).comap (V i)) :
    (Hom.tensor g).ker =
      (e.hom ∘ₒ Hom.tensor f).comap (e.hom.map (Cut.crossMany V)) := by
  rw [Hom.comp_comap, Hom.comap_map_of_injective e.injective, Hom.comap_crossMany,
    Hom.ker_tensor, funext h]

lemma tens_ker {A B X Y D : C.Obj} {f : A ⟶ₒ D} {g : A ⟶ₒ B}
    (e : X ⊗ₒ D ≅ₒ Y) (V : D.Cut) (h : g.ker = f.comap V) :
    (X.id ⊗ₕ g).ker = (e.hom ∘ₒ (X.id ⊗ₕ f)).comap (e.hom.map (⊤ ⊗ₛ V)) := by
  rw [Hom.comp_comap, Hom.comap_map_of_injective e.injective, ← Cut.bot_cross,
    Hom.comap_cross, Hom.ker_tens, h, Hom.comap_bot]

end

namespace Lab

variable [C.Full] {A S : Type} (L : Lab C)

section
variable [Fintype ι] (π : S → Equiv.Perm ι) (X : S → C.Obj)
    (r : Log ι)

abbrev sources (ξ : Cube ι) := (L.stencil π ξ).sources X r

/-- Left leg at one sector. -/
def leftLeg (ξ : Cube ι) (a : r.Compatible π) :
    L.sources π X r ξ a ⟶ₒ X a ⊗ₒ (L.bank ξ).obj :=
  (X a).id ⊗ₕ (L.stencil π ξ).left r a

/-- Right leg at one sector. -/
def rightLeg (ξ : Cube ι) (a : r.Compatible π) :
    L.sources π X r ξ a ⟶ₒ L.lanes π X r ξ a :=
  (X a).id ⊗ₕ (L.stencil π ξ).right r a

variable [C.TensorFlat]

/-- Boundary of one outcome at the matched pair. -/
def tip (ξ : Cube ι) (a : r.Compatible π) (t : Fin 3 → Tip) (i : ι) :
    ((L.bank ξ).pair i (π a i)).Cut :=
  (t (r.left i)).value L.s _ _

section
variable (ξ : Cube ι) (a : r.Compatible π)

omit [C.TensorFlat] in
lemma range_left :
    ((L.stencil π ξ).left r a).range =
      (L.bank ξ).cut (π a) (L.tip π r ξ a hi) := by
  let f := fun i => (L.spans ξ i (π a i)).incl (r.left i)
  change (((L.bank ξ).join (π a)).hom ∘ₒ Hom.tensor f).range = _
  have h (i) : (f i).range = L.tip π r ξ a hi i :=
    (L.range_incl _ _ _).trans (L.value_hi _ _ _).symm
  rw [Hom.range_comp, Hom.range_tensor, funext h, Bank.cut]

lemma ker_right :
    ((L.stencil π ξ).right r a).ker =
      ((L.stencil π ξ).left r a).comap
        (((L.bank ξ).join (π a)).hom.map (Cut.crossMany (L.tip π r ξ a lo))) := by
  let f := fun i => (L.spans ξ i (π a i)).incl (r.left i)
  let g := fun i => (L.spans ξ i (π a i)).proj (r.left i)
  refine tensor_ker f g _ (L.tip π r ξ a lo) (fun i => ?_)
  rw [tip, value_lo]
  exact Cut.cls_ker_eq _ _

omit [C.TensorFlat] in
lemma surj_rightLeg : Surjective (L.rightLeg π X r ξ a) := by
  let g := fun i => (L.spans ξ i (π a i)).proj (r.left i)
  have h (i) : Surjective (g i) := Cut.cls_surjective _ _
  exact Hom.tens_surjective (show Surjective (X a).id from surjective_id)
    (Hom.tensor_surjective h)

end

variable [C.TensorVol] [Slot.Core C]
    [Finite A] (d : Face (ι × Bool) A) (θ : A → Θ) (a : r.Compatible π)

def packedLeg :
    L.sources π X r (d.full θ) a ⟶ₒ L.s.ambient θ (L.extra d (X a)) :=
  (L.pack d θ (X a)).hom ∘ₒ L.leftLeg π X r (d.full θ) a

/-- Upper boundary calculation. -/
lemma range_packedLeg :
    (L.packedLeg π X r d θ a).range = L.upper d (X a) r (π a) θ := by
  rw [packedLeg, Hom.range_comp, leftLeg, Hom.range_tens, Hom.range_id, range_left,
    Bank.cut_eq_iInf, top_box_iInf, ← Iso.cut_eq_map, map_iInf, upper]
  exact iInf_congr (fun i => L.map_pack_pair d θ (X a) i (π a i) (hi (r.left i)))

/-- Lower boundary calculation. -/
lemma ker_rightLeg :
    (L.rightLeg π X r (d.full θ) a).ker =
      (L.packedLeg π X r d θ a).comap (L.lower d (X a) r (π a) θ) := by
  rw [rightLeg, tens_ker (L.pack d θ (X a)) _ (L.ker_right π r (d.full θ) a)]
  refine congrArg (L.packedLeg π X r d θ a).comap ?_
  rw [Bank.join_map_crossMany, Cut.tens_iSup, Hom.map_iSup, lower]
  exact iSup_congr (fun i => L.map_pack_pair d θ (X a) i (π a i) (lo (r.left i)))

lemma packed_leftLeg :
    L.Packed d (fun θ => (L.leftLeg π X r (d.full θ) a).range) := by
  apply (L.adm_upper d (X a) r (π a)).congr
  intro θ
  rw [← range_packedLeg L π X r d θ a, packedLeg, Hom.range_comp]

end

/-! ## Sum over sectors -/

omit [C.Tensor] in
lemma range_pi {R : Type} [Finite R] [DecidableEq R] {W : R → C.Obj} {Z : C.Obj}
    (F : C.pi W ⟶ₒ Z) :
    F.range = ⨆ r, (F ∘ₒ single W r).range := by
  rw [← Hom.map_top, ← Cut.pi_top, Cut.pi_eq_iSup, Hom.map_iSup]
  exact iSup_congr (fun r => by rw [← Hom.comp_map, Hom.map_top])

variable [Fintype ι] [Fintype S] (π : S → Equiv.Perm ι)
    (X : S → C.Obj) (r : Log ι)

abbrev span (ξ : Cube ι) := (L.stencil π ξ).span X

lemma incl_single [DecidableEq S] [DecidableEq (r.Compatible π)]
    (ξ : Cube ι) (a : r.Compatible π) :
    (L.span π X ξ).incl r ∘ₒ single (L.sources π X r ξ) a =
      (single X a.val ⊗ₕ Obj.id _) ∘ₒ L.leftLeg π X r ξ a := by
  rw [leftLeg, Hom.tens_comp_tens, Hom.id_comp, Hom.comp_id]
  exact (L.stencil π ξ).span_incl_single X r a

section
variable [Slot.Core C] [Finite A] (d : Face (ι × Bool) A)

def inclPacked (θ : A → Θ) :
    C.pi (L.sources π X r (d.full θ)) ⟶ₒ L.s.ambient θ (L.extra d (C.pi X)) :=
  (L.pack d θ (C.pi X)).hom ∘ₒ (L.span π X (d.full θ)).incl r

lemma inclPacked_single [DecidableEq S] [DecidableEq (r.Compatible π)]
    (θ : A → Θ) (a : r.Compatible π) :
    L.inclPacked π X r d θ ∘ₒ single (L.sources π X r (d.full θ)) a =
      ((L.s.host θ).id ⊗ₕ L.liftExt d (single X a.val)) ∘ₒ
        L.packedLeg π X r d θ a := by
  rw [inclPacked, Hom.assoc, incl_single]
  exact (L.pack_sq d θ (single X a.val)).w_assoc _

variable [C.TensorFlat] [C.TensorVol]

lemma packed_range :
    L.Packed d (fun θ => ((L.span π X (d.full θ)).incl r).range) := by
  classical
  have eq (θ : A → Θ) :
      ((L.span π X (d.full θ)).incl r).range =
        ⨆ a : r.Compatible π, (single X a.val ⊗ₕ Obj.id _).map
          (L.leftLeg π X r (d.full θ) a).range :=
    (range_pi (W := L.sources π X r (d.full θ)) _).trans
      (iSup_congr fun a => by rw [incl_single, Hom.range_comp])
  simp only [eq]
  exact Packed.iSup (fun a => (L.packed_leftLeg π X r d a).map (single X a.val))

lemma packed_prior :
    L.Packed d (fun θ => (L.span π X (d.full θ)).prior r) := by
  have eq (ξ) : (L.span π X ξ).prior r = ⨆ i : {i // i < r}, ((L.span π X ξ).incl i).range := by
    symm; exact iSup_subtype
  simp only [eq]
  exact Packed.iSup (fun i : {i // i < r} => L.packed_range π X i d)

end

variable [C.TensorFlat] [C.TensorVol] [Recording] [Stencil.Grading]

/-- Extend and add earlier ranges. -/
def addPrior (ξ : Cube ι) (U : (C.pi X).Cut) :=
  (U ⊗ₛ ⊤) ⊔ (L.span π X ξ).prior r

omit [C.TensorFlat] [C.TensorVol] [Recording] [Stencil.Grading] in
lemma gradeCut_eq (ξ : Cube ι) (U : (C.pi X).Cut) :
    L.gradeCut π r ξ U = (L.span π X ξ).gradeCut r (U ⊗ₛ ⊤) := by
  rw [gradeCut, Stencil.gradeCut, tensRight_cut]

/-- Preimage as a lattice expression. -/
lemma nov (ξ : Cube ι) (U : (C.pi X).Cut) :
    ((L.span π X ξ).incl r).map
        (((L.span π X ξ).proj r).comap (L.gradeCut π r ξ U)) =
      ((L.span π X ξ).incl r).range ⊓ L.addPrior π X r ξ U := by
  have h : (L.span π X ξ).Valid := (L.laws π X ξ).valid
  rw [gradeCut_eq, h.comap_gradeCut, Hom.map_comap, addPrior]

lemma len_grade_inf (ξ : Cube ι) (U V : (C.pi X).Cut) :
    len (L.gradeCut π r ξ U ⊓ L.gradeCut π r ξ V) =
      (C.pi (L.lanes π X r ξ)).vol -
        gap ((L.span π X ξ).incl r).range
          (L.addPrior π X r ξ U ⊓ L.addPrior π X r ξ V) := by
  have h : (L.span π X ξ).Valid := (L.laws π X ξ).valid
  rw [gradeCut_eq, gradeCut_eq, addPrior, addPrior, ← h.codim_gradeCut_inf]
  exact (sub_sub_cancel _ _).symm

variable [Slot.Core C]

section
variable [Finite A] (d : Face (ι × Bool) A)

omit [Recording] [Stencil.Grading] in
lemma packed_addPrior (U : (C.pi X).Cut) :
    L.Packed d (fun θ => L.addPrior π X r (d.full θ) U) :=
  (L.packed_ext d U).sup (L.packed_prior π X r d)

lemma adm_nov (U : (C.pi X).Cut) :
    L.s.Adm (fun θ => (L.inclPacked π X r d θ).map
      ((Hom.piMap (L.rightLeg π X r (d.full θ))).comap
        (L.gradeCut π r (d.full θ) U))) := by
  apply Sites.Adm.congr ((L.packed_range π X r d).inf (L.packed_addPrior π X r d U))
  intro θ
  rw [inclPacked, Hom.comp_map]
  exact congrArg (Hom.map _) (L.nov π X r (d.full θ) U).symm

end

lemma continuous_grade_inf (U V : (C.pi X).Cut) :
    Continuous (fun ξ => len (L.gradeCut π r ξ U ⊓ L.gradeCut π r ξ V)) := by
  simp only [len_grade_inf, Obj.vol_pi, gap]
  have h := L.packed_range π X r (.refl _)
  have k := (L.packed_addPrior π X r (.refl _) U).inf (L.packed_addPrior π X r (.refl _) V)
  exact (continuous_finsetSum _ (fun i _ => L.continuous_vol π X r i)).sub
    (h.continuous_len.sub (h.inf k).continuous_len)

omit [Slot.Core C] in
lemma grade_mask (ξ : Cube ι) (s : Set (r.Compatible π)) :
    L.gradeCut π r ξ ((sectors X).mask (Subtype.val '' s)) =
      (sectors (L.lanes π X r ξ)).mask s := by
  classical
  rw [sectors_mask_pi, sectors_mask_pi, gradeCut, (L.laws π X ξ).gradeCut_pi]
  apply congrArg Cut.pi
  funext a
  rw [tensRight_cut]
  have h : a.val ∈ Subtype.val '' s ↔ a ∈ s := Subtype.val_injective.mem_set_image
  by_cases ha : a ∈ s <;> simp [ha, h]

lemma continuous_mask (U : (C.pi X).Cut) (s : Set (r.Compatible π)) :
    Continuous (fun ξ =>
      len (L.gradeCut π r ξ U ⊓ (sectors (L.lanes π X r ξ)).mask s)) := by
  simp only [← grade_mask]
  exact L.continuous_grade_inf π X r _ _

/-! ## Freezing -/

variable [Finite A] {k : Keep π r A} {η : Cube A → Cube ι} (h : k.Frozen η)

omit [Recording] [Stencil.Grading] [Fintype S] in
lemma presents (θ : Cube A) (a : r.Compatible π) :
    Repack.Presents (box L.s (k.mate a) θ) (cross L.s (k.mate a) θ)
      (h.extTop L (X a) a) (h.extBot L (X a) a)
      (L.packedLeg π X r h.face θ a) (L.rightLeg π X r (h.face.full θ) a) where
  range := (L.range_packedLeg ..).trans (h.upper L (X a) a θ)
  ker := by rw [ker_rightLeg, h.lower]
  surj := L.surj_rightLeg π X r _ _

include h in
lemma freeze :
    ∃ coeff : r.Compatible π → C.Obj, ∀ w,
      let ℓ := k.letter coeff w
      ∃ e : ∀ θ a, L.lanes π X r (η θ) a ≅ₒ ℓ.rowObj L.s θ a,
        ∀ U : (C.pi X).Cut,
          ℓ.Adm L.s (fun θ => (Iso.pi (e θ)).hom.map (L.gradeCut π r (η θ) U)) := by
  classical
  let P (a : r.Compatible π) := h.extTop L (X a) a
  let Q (a : r.Compatible π) := h.extBot L (X a) a
  let coeff a := ((Q a).proj.map (P a)).sub
  refine ⟨coeff, fun w => ?_⟩
  obtain ⟨e, he⟩ := Repack.read (k.letter coeff w) L.s (L.presents π X r h)
    (fun a => Repack.Coefficient.standard (P a) (Q a))
    (L.inclPacked_single π X r h.face)
    (Repack.select X (L.s.host h.face.frozen) Subtype.val_injective (fun a => (Q a).proj))
  exact ⟨e, fun U => he _ (L.adm_nov π X r h.face U)⟩

end Lab
end OAI.NumberTheory.BSD.C11.Startup

namespace OAI.NumberTheory.BSD.C11.Startup

open C10 MRP ShaFiniteness Stage Obj HeckeWeil.AR

lemma Lab.continuous_perm {C : Stage} [C.Full] [C.Tensor] [C.TensorVol] [C.TensorFlat]
    [Recording] [Stencil.Grading]
    {ι S : Type} [Fintype ι] [Fintype S]
    (L : Lab C) (π : S → Equiv.Perm ι) (X : S → C.Obj) (r : Log ι)
    (U V : (C.pi X).Cut) {col : Type} [Finite col] (σ : r.Compatible π → Equiv.Perm col) :
    Continuous (fun ξ => permLen σ (L.gradeCut π r ξ U) (L.gradeCut π r ξ V)) := by
  let τ := Function.extend (Subtype.val : r.Compatible π → S) σ (fun _ => 1)
  have eq : τ ∘ (Subtype.val : r.Compatible π → S) = σ :=
    funext (fun a => Subtype.val_injective.extend_apply σ (fun _ => 1) a)
  rw [← eq]
  have valid (ξ : Cube ι) : (L.stencil π ξ).Valid := Recording.valid (L.valid ξ) π
  simp only [permLen, Lab.gradeCut, (valid _).permLen_gradeCut]
  exact L.continuous_grade_inf π _ r _ _

public theorem freeze [Recording] [Stencil.Grading] : Freeze where
  laws L π X r :=
    ⟨L.continuous_mask π X r, L.continuous_perm π X r, L.freeze π X r⟩

end OAI.NumberTheory.BSD.C11.Startup
