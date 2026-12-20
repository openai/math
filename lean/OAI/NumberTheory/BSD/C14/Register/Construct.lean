module

public import OAI.NumberTheory.BSD.C14.Register.Coherent
public import OAI.NumberTheory.BSD.C14.Register.Frames
public import OAI.NumberTheory.BSD.C03.Slope.Conv

import OAI.NumberTheory.BSD.C14.Register.Operator
import OAI.NumberTheory.BSD.C14.Register.Base
import OAI.NumberTheory.BSD.C14.Register.Forward
import OAI.NumberTheory.BSD.C14.Dual.Tensor
import OAI.NumberTheory.BSD.Prob.Flags.Rect

/-!
# Building the register bank

At each finite support the leaf lattice is that of dual cuts on the
base tensor. Include a smaller leaf lattice in a larger one by the
cylinder operation (tensor with top on a spectator block). This
gives a rank net; the assertions are ordinary coherence (using
`Word.Coherent`) and laws of tensor boxes on cuts.

The finite automorphisms reindexing addresses and acting by gates
are compatible with enlarging support. And we have a neutral
sublattice in each leaf (the clear cuts); the detector prevents
membership from changing in the limit. So `LocalBank` applies, and
we check the laws required by `Frames`.
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C14.Word
open Coherent
open scoped Across

variable {A : AC} [A.Tensor]

omit [A.Tensor] in
theorem dc_trans {X Y Z : A.G.Obj} (e : X ≅ₒ Y) (f : Y ≅ₒ Z) (x) :
    (e ≪≫ₒ f).hom.dcomap x = f.hom.dcomap (e.hom.dcomap x) :=
  Hom.comp_dcomap ..

omit [A.Tensor] in
theorem dc_refl {X : A.G.Obj} (x) :
    (Iso.refl X).hom.dcomap x = x := by simp

theorem dc_tens {X X' Y Y' : A.G.Obj}
    (e : X ≅ₒ X') (f : Y ≅ₒ Y') (x y) :
    (e ⊗ᵢ f).hom.dcomap (x ⊗ᵈ y) = e.hom.dcomap x ⊗ᵈ f.hom.dcomap y := by
  rw [Iso.tens_hom]
  exact Hom.dcomap_tens_epi e.surjective f.surjective x y

theorem dc_assoc {X Y Z : A.G.Obj} (x y z) :
    (assoc X Y Z).hom.dcomap ((x ⊗ᵈ y) ⊗ᵈ z) = x ⊗ᵈ (y ⊗ᵈ z) := by
  rw [← dmap_assoc_tens, Iso.dcomap_dmap]

theorem dc_braid {X Y : A.G.Obj} (x y) :
    (braid X Y).hom.dcomap (x ⊗ᵈ y) = y ⊗ᵈ x := by
  rw [← dmap_braid_tens, Iso.dcomap_dmap]

variable (w : Word A) {S T U : Sites A}

/-! ## The net -/

def rise (h : S ⊆ T) (x : w.Leaf S) : w.Leaf T :=
  w.combine Finset.disjoint_sdiff (Finset.union_sdiff_of_subset h) x ⊤

theorem rise_embed (h : S ⊆ T) :
    Embed (w.coeff S / w.coeff T) (w.rise h) := by
  have d : Disjoint S (T \ S) := Finset.disjoint_sdiff
  have k := Finset.union_sdiff_of_subset h
  have eq : w.coeff S / w.coeff T = 1 * total (w.Leaf (T \ S)) := by
    rw [div_eq_iff (w.coeff_pos T).ne', one_mul, total_leaf, mul_comm, w.coeff_spectate d k]
  rw [eq]
  exact (w.merge d k).dcomap_embed.comp
    ((w.base S).fiber.drect (w.base (T \ S)).fiber).embed_left

theorem rise_left (d : Disjoint S T) (h : S ∪ T = U) (x) :
    w.rise (in_left h) x = w.combine d h x ⊤ := by
  have := eq_diff d h; subst T; rfl

variable [w.Coherent]

theorem rise_right (d : Disjoint S T) (h : S ∪ T = U) (y) :
    w.rise (in_right h) y = w.combine d h ⊤ y := by
  rw [w.rise_left d.symm (flip_union h), combine, combine,
    merge_braid d.symm (flip_union h) h, dc_trans, dc_braid]

theorem merge_box (d : Disjoint S T) (h : S ∪ T = U) (x y) :
    w.rise (in_left h) x ⊓ w.rise (in_right h) y = w.combine d h x y := by
  rw [w.rise_left d h, w.rise_right d h, combine, combine, combine,
    ← Hom.dcomap_inf, ← DCut.tens_eq_inf]

theorem merge_indep (d : Disjoint S T) (h : S ∪ T = U) (x y) :
    w.coeff U * len (w.rise (in_left h) x ⊓ w.rise (in_right h) y) =
      (w.coeff S * len x) * (w.coeff T * len y) := by
  rw [w.merge_box d h, w.coeff_merge d h, combine, Iso.len_dcomap, DCut.len_tens]
  ring

theorem combine_assoc {E F V : Sites A}
    (d : Disjoint S T) (h : S ∪ T = E)
    (e : Disjoint T U) (k : T ∪ U = F)
    (d' : Disjoint E U) (h' : E ∪ U = V)
    (e' : Disjoint S F) (k' : S ∪ F = V) (x y z) :
    w.combine d' h' (w.combine d h x y) z = w.combine e' k' x (w.combine e k y z) := by
  have eq := congrArg (fun f => Iso.hom f |>.dcomap ((x ⊗ᵈ y) ⊗ᵈ z))
    (merge_assoc (w := w) d h e k d' h' e' k')
  simpa only [combine, dc_trans, dc_tens, dc_refl, dc_assoc] using eq

theorem rise_chain {B D : Sites A} (d : Disjoint S B) (h : S ∪ B = T)
    (e : Disjoint T D) (k : T ∪ D = U) (x) :
    w.rise (in_left k) (w.rise (in_left h) x) = w.rise ((in_left h).trans (in_left k)) x := by
  have f : Disjoint B D := e.mono_left (in_right h)
  have g : Disjoint S (B ∪ D) := Finset.disjoint_union_right.mpr ⟨d, e.mono_left (in_left h)⟩
  have t : S ∪ (B ∪ D) = U := by rw [← Finset.union_assoc, h, k]
  have eq : w.combine f rfl ⊤ ⊤ = ⊤ := by rw [combine, DCut.top_tens_top, Hom.dcomap_top]
  rw [w.rise_left e k, w.rise_left d h, w.combine_assoc d h f rfl e k g t,
    eq, ← w.rise_left g t]

@[implicit_reducible] def net : RankNet.{2,1} (Sites A) where
  A := w.Leaf
  scale := w.coeff
  pos := w.coeff_pos
  up := w.rise
  embed := w.rise_embed
  up_up h k := w.rise_chain Finset.disjoint_sdiff (Finset.union_sdiff_of_subset h)
    Finset.disjoint_sdiff (Finset.union_sdiff_of_subset k)

/-! ## Extending the actions -/

omit [w.Coherent] in
theorem combine_nat {S' T' U' : Sites A}
    {i : (w.base S).fiber ≅ₒ (w.base S').fiber}
    {j : (w.base T).fiber ≅ₒ (w.base T').fiber}
    {l : (w.base U).fiber ≅ₒ (w.base U').fiber}
    {d : Disjoint S T} {h : S ∪ T = U}
    {d' : Disjoint S' T'} {h' : S' ∪ T' = U'}
    (e : w.merge d h ≪≫ₒ l = i ⊗ᵢ j ≪≫ₒ w.merge d' h') (x y) :
    l.hom.dcomap (w.combine d h x y) =
      w.combine d' h' (i.hom.dcomap x) (j.hom.dcomap y) := by
  rw [combine, combine, ← dc_trans, e, dc_trans, dc_tens]

theorem rise_op (h : S ⊆ T) (g) (hg : Hosted S g) (x) :
    (w.op T g (hg.mono h)).hom.dcomap (w.rise h x) =
      w.rise h ((w.op S g hg).hom.dcomap x) := by
  have e := w.across_op_left Finset.disjoint_sdiff (Finset.union_sdiff_of_subset h) hg
  rw [rise, rise, w.combine_nat e.eq.symm, dc_refl]

theorem rise_fix {g : Gate} (d : Disjoint S T) (hg : Hosted S g) (x) :
    (w.op (S ∪ T) g (hg.mono Finset.subset_union_left)).hom.dcomap
        (w.rise Finset.subset_union_right x) =
      w.rise Finset.subset_union_right x := by
  rw [w.rise_right d rfl, w.combine_nat (w.across_op_left d rfl hg).eq.symm,
    Hom.dcomap_top, dc_refl]

theorem rise_reindex (h : S ⊆ T) (r : Rename (Register A)) (x) :
    (w.reindex r rfl).hom.dcomap (w.rise h x) =
      w.rise (r.map_mono h) ((w.reindex r rfl).hom.dcomap x) := by
  have d : Disjoint S (T \ S) := Finset.disjoint_sdiff
  have k := Finset.union_sdiff_of_subset h
  have d' := (Rename.map_disjoint (r := r)).mpr d
  have k' : r.map S ∪ r.map (T \ S) = r.map T := by rw [← r.map_union, k]
  rw [w.rise_left d k, w.combine_nat (merge_reindex r rfl rfl rfl d k d' k'), Hom.dcomap_top,
    ← w.rise_left d' k']

theorem net_up (h : S ⊆ T) : w.net.up h = w.rise h := rfl

variable [A.Tilted]

attribute [local irreducible] rise

@[implicit_reducible] def system : LocalBank.{2,1} w.net where
  normalized := w.coeff_total
  indep d := w.merge_indep d rfl
  clean S := {x | (w.base S).DClear x}
  basis := w.clear_basis
  test := w.detector
  test_zero := w.detector_zero
  test_up h x := by
    rw [net_up, rise]
    exact w.detector_spectate _ _ x
  test_lip := w.detector_lip
  op S g h := (w.op S g h).dcomapRIso
  op_clean S g h := fun {x} => (w.clear_iff (w.real_op h).iso x).mpr
  op_one S x := by rw [w.op_one]; exact dc_refl x
  op_mul hg hk x := by rw [w.op_mul hg hk]; exact dc_trans _ _ x
  op_up := w.rise_op
  op_fix {S g} d := w.rise_fix d (.of_on g.on_bits subset_rfl)
  relabel r h := (w.reindex r h).dcomapRIso
  rel_clean r h := fun {x} => (w.clear_iff (w.real_reindex r h).iso x).mpr
  rel_one x := by rw [reindex_one]; exact dc_refl x
  rel_mul r s hs hr ht x := by rw [reindex_mul r s hs hr ht]; exact dc_trans _ _ x
  rel_congr r s hr hs h x := by rw [reindex_congr r s hr hs h]
  rel_up := w.rise_reindex
  rel_op_fixed r hr S g hg x := by
    change (w.reindex r rfl).hom.dcomap ((w.op S g hg).hom.dcomap x) =
      (w.op _ g (hg.move_fixed hr)).hom.dcomap ((w.reindex r rfl).hom.dcomap x)
    rw [← dc_trans, (w.across_op_reindex_of_bit r hr hg).eq, dc_trans]
  op_addr hg _ ha x := by rw [w.op_addr hg ha]

/-! ## Frames -/

variable {w} (b : w.system.Build)

set_option backward.isDefEq.respectTransparency false in
theorem put_pair {X Y : A.G.Obj}
    (e : X ≅ₒ (w.base S).fiber) (f : Y ≅ₒ (w.base T).fiber)
    (d : Disjoint S T) (x y) :
    b.put (S ∪ T) ((w.pair e f d).hom.dcomap (x ⊗ᵈ y)) =
      b.put S (e.hom.dcomap x) ⊓ b.put T (f.hom.dcomap y) := by
  rw [pair, dc_trans, dc_tens, ← combine, ← merge_box]
  rw [← net_up, ← net_up, (b.embed _).inf, b.put_up, b.put_up]

theorem put_gate {X : A.G.Obj} {g} {hg : Hosted S g}
    {e : X ≅ₒ (w.base S).fiber} {a : X ≅ₒ X}
    (h : Across e a (w.op S g hg)) (x) :
    b.put S (e.hom.dcomap (a.hom.dcomap x)) =
      b.bank.gate g (b.put S (e.hom.dcomap x)) := by
  rw [← dc_trans, h.eq, dc_trans]
  exact b.put_op hg _

def assemble (b : w.system.Build) : Frames w where
  B := b.bank
  dense_fin := b.dense_fin
  neutral_dense := b.neutral_dense
  real_tensor := Realized.tens
  real_merge d := w.real_merge d rfl
  real_one := w.real_one
  real_empty := w.real_empty
  real_reindex _ r := w.real_reindex r rfl
  real_page := w.real_page
  pos_base := w.base_pos
  neutral_iso := w.via_neutral
  put := b.put
  put_embed := b.embed
  put_here := b.here
  put_onto := b.onto
  put_neutral e x := (b.neutral _ _).trans (w.clear_iff e x)
  put_pair := put_pair b
  put_reindex _ r := b.put_relabel r
  gate_page _ _ hg := put_gate b (w.across_op_page hg)
  gate_left _ _ hg _ _ e d := put_gate b
    (((w.across_op_page hg).tens (.id e)).trans (w.across_op_left d rfl _))
  gate_right _ _ hg _ _ e d := put_gate b
    (((Across.id e).tens (w.across_op_page hg)).trans (w.across_op_right d rfl _))

variable (w)

/-- Existence of frames, assuming structural coherence. -/
public theorem nonempty_frames : Nonempty (Frames w) :=
  ⟨assemble w.system.build⟩

end OAI.NumberTheory.BSD.C14.Word
