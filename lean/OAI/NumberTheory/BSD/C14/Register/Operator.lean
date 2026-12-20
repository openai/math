module

public import OAI.NumberTheory.BSD.Cat.Exact
public import OAI.NumberTheory.BSD.C14.Register.Coherent
public import OAI.NumberTheory.BSD.C14.Register.Realize
public import OAI.NumberTheory.BSD.C14.Register.Local

/-!
# Operators at a finite stage

Automorphisms on a block tensor extend to any larger block tensor
by spectator slots. This extension is transitive in nested supports.
Use this particularly to extend a gate action on a page. We choose
the *minimal* page (gate support); thanks to transitivity and the
word extension law, the action on any other page containing it
gives the same extension. This lets us check the action law on the
maximal page, and prove compatibility for any smaller page.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14
open ShaFiniteness Stage Obj
open scoped Across

/-! ## Intertwining automorphisms -/

section
variable {C : Stage} {X Y Z : C.Obj}

/-- Automorphisms matched across an isomorphism. -/
def Across (e : X ≅ₒ Y) (x : X ≅ₒ X) (y : Y ≅ₒ Y) : Prop :=
  x ≪≫ₒ e = e ≪≫ₒ y

namespace Across

theorem pre_inj (e : X ≅ₒ Y) : Function.Injective (fun f : Y ≅ₒ Z => e ≪≫ₒ f) := by
  intro f g h
  have k := congrArg (e.symm.trans ·) h
  simpa only [← Iso.trans_assoc, Iso.symm_trans_self, Iso.refl_trans] using k

variable {e : X ≅ₒ Y} {f : Y ≅ₒ Z} {x x' : X ≅ₒ X} {y y' : Y ≅ₒ Y} {z : Z ≅ₒ Z}

theorem eq (h : Across e x y) : x ≪≫ₒ e = e ≪≫ₒ y := h

theorem refl (x : X ≅ₒ X) : Across (.refl X) x x := by rw [Across, Iso.refl_trans, Iso.trans_refl]

theorem id (e : X ≅ₒ Y) : Across e (.refl X) (.refl Y) := by
  rw [Across, Iso.refl_trans, Iso.trans_refl]

theorem trans (h : Across e x y) (k : Across f y z) : Across (e ≪≫ₒ f) x z := by
  rw [Across, ← Iso.trans_assoc, h.eq, Iso.trans_assoc, k.eq, Iso.trans_assoc]

theorem symm (h : Across e x y) : Across e.symm y x := by
  rw [Across]
  apply pre_inj e
  dsimp only
  rw [← Iso.trans_assoc, ← h.eq, Iso.trans_assoc, ← Iso.trans_assoc e, Iso.trans_symm,
    Iso.trans_refl, Iso.refl_trans]

theorem prod (h : Across e x y) (k : Across e x' y') :
    Across e (x ≪≫ₒ x') (y ≪≫ₒ y') := by
  rw [Across, Iso.trans_assoc, k.eq, ← Iso.trans_assoc, h.eq, Iso.trans_assoc]

theorem unique (h : Across e x y) (k : Across e x y') : y = y' :=
  pre_inj e (h.eq.symm.trans k.eq)

/-- Transport automorphism along identification. -/
def over (e : X ≅ₒ Y) (x : X ≅ₒ X) : Y ≅ₒ Y :=
  e.symm ≪≫ₒ x ≪≫ₒ e

theorem send (e : X ≅ₒ Y) (x : X ≅ₒ X) : Across e x (over e x) := by
  rw [Across, over, ← Iso.trans_assoc e, Iso.trans_symm, Iso.refl_trans]

/-- Cancel the first isomorphism. -/
theorem tail (h : Across e x y) (k : Across (e ≪≫ₒ f) x z) : Across f y z := by
  have p := h.symm.trans k
  rwa [← Iso.trans_assoc, Iso.symm_trans_self, Iso.refl_trans] at p

variable [C.Tensor]

theorem tens (h : Across e x y)
    {X' Y' : C.Obj} {f : X' ≅ₒ Y'} {u v} (k : Across f u v) :
    Across (e ⊗ᵢ f) (x ⊗ᵢ u) (y ⊗ᵢ v) := by
  rw [Across, ← Iso.trans_tens, ← Iso.trans_tens, h.eq, k.eq]

/-! Naturality in iso form. -/

theorem assoc_nat {X' Y' Z' : C.Obj}
    (a : X ≅ₒ X') (b : Y ≅ₒ Y') (c : Z ≅ₒ Z') :
    (a ⊗ᵢ b) ⊗ᵢ c ≪≫ₒ assoc _ _ _ = assoc _ _ _ ≪≫ₒ a ⊗ᵢ b ⊗ᵢ c := by
  apply Iso.ext_hom
  simp only [Iso.trans_hom, Iso.tens_hom]
  exact Obj.assoc_nat ..

theorem braid_nat {X' Y' : C.Obj} (a : X ≅ₒ X') (b : Y ≅ₒ Y') :
    a ⊗ᵢ b ≪≫ₒ braid _ _ = braid _ _ ≪≫ₒ b ⊗ᵢ a := by
  apply Iso.ext_hom
  simp only [Iso.trans_hom, Iso.tens_hom]
  exact Obj.braid_nat ..

theorem unitLeft_nat (a : X ≅ₒ Y) :
    Iso.refl _ ⊗ᵢ a ≪≫ₒ unitLeft _ = unitLeft _ ≪≫ₒ a := by
  apply Iso.ext_hom
  simp only [Iso.trans_hom, Iso.tens_hom, Iso.refl_hom]
  exact Obj.unitLeft_nat ..

theorem unitRight_nat (a : X ≅ₒ Y) :
    a ⊗ᵢ Iso.refl _ ≪≫ₒ unitRight _ = unitRight _ ≪≫ₒ a := by
  apply Iso.ext_hom
  simp only [Iso.trans_hom, Iso.tens_hom, Iso.refl_hom]
  exact Obj.unitRight_nat ..

theorem assoc (x : X ≅ₒ X) (y : Y ≅ₒ Y) (z : Z ≅ₒ Z) :
    Across (Obj.assoc X Y Z) ((x ⊗ᵢ y) ⊗ᵢ z) (x ⊗ᵢ y ⊗ᵢ z) := assoc_nat ..

theorem braid (x : X ≅ₒ X) (y : Y ≅ₒ Y) :
    Across (Obj.braid X Y) (x ⊗ᵢ y) (y ⊗ᵢ x) := braid_nat ..

theorem unitRight (x : X ≅ₒ X) :
    Across (Obj.unitRight X) (x ⊗ᵢ Iso.refl _) x := unitRight_nat ..

end Across
end

variable {A : AC}

theorem Realized.over {X Y : A.Bundle} {e x}
    (h : Realized X Y e) (k : Realized X X x) :
    Realized Y Y (Across.over e x) :=
  h.symm.trans (k.trans h)

/-! ## Supports as unions -/

namespace Word
section
variable {ι : Type*} [DecidableEq ι] {S T U : Finset ι}

theorem in_left (h : S ∪ T = U) : S ⊆ U := h ▸ Finset.subset_union_left
theorem in_right (h : S ∪ T = U) : T ⊆ U := h ▸ Finset.subset_union_right
theorem flip_union (h : S ∪ T = U) : T ∪ S = U := (Finset.union_comm ..).trans h

theorem eq_diff (d : Disjoint S T) (h : S ∪ T = U) : T = U \ S := by
  subst U; ext i
  rw [Finset.mem_sdiff, Finset.mem_union]
  exact ⟨fun hi => ⟨.inr hi, fun hs => Finset.disjoint_left.mp d hs hi⟩,
    fun hi => hi.1.resolve_left hi.2⟩

end

variable [A.Tensor] (w : Word A) {S T U : Sites A}

abbrev Auto (S : Sites A) := (w.base S).fiber ≅ₒ (w.base S).fiber

/-! ## Extend an automorphism by spectators -/

def pad (h : S ⊆ T) (x : w.Auto S) : w.Auto T :=
  Across.over (w.merge Finset.disjoint_sdiff (Finset.union_sdiff_of_subset h)) (x ⊗ᵢ Iso.refl _)

theorem real_pad (h : S ⊆ T) {x} (hx : Realized (w.base S) (w.base S) x) :
    Realized (w.base T) (w.base T) (w.pad h x) :=
  (w.real_merge ..).over (hx.tens (.refl _))

theorem across_pad (d : Disjoint S T) (h : S ∪ T = U) (x : w.Auto S) :
    Across (w.merge d h) (x ⊗ᵢ Iso.refl _) (w.pad (in_left h) x) := by
  have := eq_diff d h
  subst T
  rw [pad]
  exact Across.send ..

theorem pad_id (h : S ⊆ T) : w.pad h (.refl _) = Iso.refl _ := by
  have p := w.across_pad Finset.disjoint_sdiff (Finset.union_sdiff_of_subset h) (.refl _)
  rw [Iso.refl_tens_refl] at p
  exact p.unique (.id _)

theorem pad_prod (h : S ⊆ T) (x y : w.Auto S) :
    w.pad h (x ≪≫ₒ y) = w.pad h x ≪≫ₒ w.pad h y := by
  have p := w.across_pad Finset.disjoint_sdiff (Finset.union_sdiff_of_subset h)
  refine (p _).unique ?_
  have q := (p x).prod (p y)
  rwa [← Iso.trans_tens, Iso.trans_refl] at q

section
variable [w.Coherent]
open Coherent

theorem across_pad' (d : Disjoint S T) (h : S ∪ T = U) (x : w.Auto T) :
    Across (w.merge d h) (Iso.refl _ ⊗ᵢ x) (w.pad (in_right h) x) := by
  rw [merge_braid d h (flip_union h)]
  exact (Across.braid _ _).trans (w.across_pad d.symm (flip_union h) x)

theorem pad_self (x : w.Auto S) : w.pad (by exact subset_rfl) x = x := by
  have p := ((Across.refl x).tens (.id w.empty)).trans
    (w.across_pad (Finset.disjoint_empty_right S) (Finset.union_empty S) x)
  rw [merge_empty_right] at p
  exact p.unique (.unitRight x)

private theorem pad_chain {B D : Sites A} (d : Disjoint S B) (h : S ∪ B = T)
    (e : Disjoint T D) (k : T ∪ D = U) (x : w.Auto S) :
    w.pad (in_left k) (w.pad (in_left h) x) =
      w.pad ((in_left h).trans (in_left k)) x := by
  have f : Disjoint B D := e.mono_left (in_right h)
  have g : Disjoint S (B ∪ D) := Finset.disjoint_union_right.mpr ⟨d, e.mono_left (in_left h)⟩
  have t : S ∪ (B ∪ D) = U := by rw [← Finset.union_assoc, h, k]
  have p := ((w.across_pad d h x).tens (.refl _)).trans (w.across_pad e k _)
  rw [merge_assoc d h f rfl e k g t] at p
  refine p.unique ((Across.assoc x _ _).trans ?_)
  rw [Iso.refl_tens_refl]
  exact ((Across.refl x).tens (.id _)).trans (w.across_pad g t x)

theorem pad_pad (h : S ⊆ T) (k : T ⊆ U) (x : w.Auto S) :
    w.pad k (w.pad h x) = w.pad (h.trans k) x :=
  w.pad_chain Finset.disjoint_sdiff (Finset.union_sdiff_of_subset h)
    Finset.disjoint_sdiff (Finset.union_sdiff_of_subset k) x

end

/-! ## Gate action -/

variable {s t u : Finset ℕ} {g k : Gate}

def pageOp (g : Gate) (hg : g.On s) : w.Auto (bits s) :=
  Across.over (w.pageIso s) (w.act s g hg).fiber

theorem real_pageOp (hg : g.On s) :
    Realized (w.base (bits s)) (w.base (bits s)) (w.pageOp g hg) :=
  (w.real_page s).over (.of_iso _)

theorem across_pageOp (hg : g.On s) :
    Across (w.pageIso s) (w.act s g hg).fiber (w.pageOp g hg) :=
  Across.send ..

/-- The gate action in base coordinates. -/
def op (S : Sites A) (g : Gate) (hg : Hosted S g) : w.Auto S :=
  w.pad (Hosted.iff_bits.mp hg) (w.pageOp g g.on_bits)

theorem real_op (hg : Hosted S g) :
    Realized (w.base S) (w.base S) (w.op S g hg) :=
  w.real_pad _ (w.real_pageOp g.on_bits)

theorem op_one (S : Sites A) : w.op S 1 (.one S) = Iso.refl _ := by
  have p := w.across_pageOp (1 : Gate).on_bits
  rw [w.act_one] at p
  rw [op, p.unique (.id _), pad_id]

variable [w.Coherent]
open Coherent

theorem pad_op (h : S ⊆ T) (hg : Hosted S g) :
    w.pad h (w.op S g hg) = w.op T g (hg.mono h) := by
  rw [op, op, pad_pad]

theorem across_op_left (d : Disjoint S T) (h : S ∪ T = U) (hg : Hosted S g) :
    Across (w.merge d h) (w.op S g hg ⊗ᵢ Iso.refl _) (w.op U g (hg.mono (in_left h))) := by
  rw [← w.pad_op (in_left h) hg]
  exact w.across_pad ..

theorem across_op_right (d : Disjoint S T) (h : S ∪ T = U) (hg : Hosted T g) :
    Across (w.merge d h) (Iso.refl _ ⊗ᵢ w.op T g hg) (w.op U g (hg.mono (in_right h))) := by
  rw [← w.pad_op (in_right h) hg]
  exact w.across_pad' ..

/-- Key finite compatibility: growth of a page by spectator bits. -/
theorem pad_pageOp (hsu : s ⊆ u) (hg : g.On s) :
    w.pad (bits_mono hsu) (w.pageOp g hg) = w.pageOp g (hg.mono hsu) := by
  have d : Disjoint s (u \ s) := Finset.disjoint_sdiff
  have h := Finset.union_sdiff_of_subset hsu
  have k : (bits s : Sites A) ∪ bits (u \ s) = bits u := by rw [← bits_union, h]
  have p := ((w.across_pageOp hg).tens (.id (w.pageIso _))).trans
    (w.across_pad (disjoint_bits.mpr d) k _)
  rw [pageIso_merge d h k] at p
  refine p.unique (Across.trans ?_ (w.across_pageOp (hg.mono hsu)))
  exact w.act_union d h hg _

theorem op_bits (hg : g.On s) :
    w.op (bits s) g (.of_on hg subset_rfl) = w.pageOp g hg :=
  w.pad_pageOp (g.on_iff.mp hg) g.on_bits

theorem across_op_page (hg : g.On s) :
    Across (w.pageIso s) (w.act s g hg).fiber
      (w.op (bits s) g (.of_on hg subset_rfl)) := by
  rw [w.op_bits hg]
  exact w.across_pageOp hg

theorem op_of_page (h : bits s ⊆ S) (hg : g.On s) :
    w.op S g (.of_on hg h) = w.pad h (w.pageOp g hg) := by
  rw [← w.op_bits hg, pad_op]

theorem op_mul (hg : Hosted S g) (hk : Hosted S k) :
    w.op S (g*k) (hg.mul hk) = w.op S k hk ≪≫ₒ w.op S g hg := by
  have h := bits_bitPart S
  rw [w.op_of_page h (hg.mul hk), w.op_of_page h hg, w.op_of_page h hk, ← pad_prod]
  have p := w.across_pageOp (s := bitPart S) (g := g*k) (hg.mul hk)
  rw [w.act_mul _ hg hk] at p
  rw [p.unique ((w.across_pageOp hk).prod (w.across_pageOp hg))]

/-! ## Reindexing -/

variable (r : Rename (Register A))

theorem reindex_self (hr : Set.EqOn r id S) :
    w.reindex r (Rename.map_eq_self hr) = Iso.refl _ := by
  rw [reindex_congr r 1 _ (Rename.one_map S) hr, reindex_one]

theorem across_pad_reindex {S' T' : Sites A} (h : S ⊆ T) (h' : S' ⊆ T')
    (hs : r.map S = S') (ht : r.map T = T')
    {x : w.Auto S} {x' : w.Auto S'}
    (p : Across (w.reindex r hs) x x') :
    Across (w.reindex r ht) (w.pad h x) (w.pad h' x') := by
  subst S'; subst T'
  have d : Disjoint S (T \ S) := Finset.disjoint_sdiff
  have k := Finset.union_sdiff_of_subset h
  have d' := (Rename.map_disjoint (r := r)).mpr d
  have k' : r.map S ∪ r.map (T \ S) = r.map T := by rw [← r.map_union, k]
  refine (w.across_pad d k x).tail ?_
  rw [merge_reindex r rfl rfl rfl d k d' k']
  exact (p.tens (.id _)).trans (w.across_pad d' k' x')

/-- If renaming leaves the gate's support pointwise fixed, it
intertwines the actions. -/
theorem across_op_reindex_fixed (h : r.map S = T) (hg : Hosted S g) (ht : Hosted T g)
    (hr : Set.EqOn r id (bits g.bits : Sites A)) :
    Across (w.reindex r h) (w.op S g hg) (w.op T g ht) := by
  rw [op, op]
  refine w.across_pad_reindex r _ _ (Rename.map_eq_self hr) h ?_
  rw [w.reindex_self r hr]
  exact .refl _

theorem across_op_reindex_of_bit (hr : r.bit = 1) (hg : Hosted S g) :
    Across (w.reindex r rfl) (w.op S g hg) (w.op (r.map S) g (hg.move_fixed hr)) := by
  refine w.across_op_reindex_fixed r rfl hg _ ?_
  intro a ha; obtain ⟨i, _, rfl⟩ := mem_bits.mp ha
  rw [Rename.apply_bit, hr]; rfl

/-- Extending a renaming by identity is padding. -/
theorem pad_reindex (h : S ⊆ T)
    (hs : r.map S = S) (ht : r.map T = T) (hr : Set.EqOn r id (T \ S : Sites A)) :
    w.pad h (w.reindex r hs) = w.reindex r ht := by
  have d : Disjoint S (T \ S) := Finset.disjoint_sdiff
  have k := Finset.union_sdiff_of_subset h
  refine (w.across_pad d k _).unique ?_
  rw [Across, merge_reindex r hs (Rename.map_eq_self hr) ht d k d k, w.reindex_self r hr]

/-- For address gates the action *is* the structural rearrangement. -/
theorem op_addr (hg : Hosted S g) {p} (ha : g.Addr p) :
    w.op S g hg = w.reindex (.ofBit p) (hg.map_addr ha) := by
  let s := bitPart S
  have hgs : g.On s := hg
  have hs : Hosted (bits s : Sites A) g := .of_on hgs subset_rfl
  let e : Equiv.Perm s := p.subtypeEquiv (fun i => (hg.preserves_of_addr ha i).symm)
  have he : ∀ i : s, (Rename.ofBit p : Rename (Register A)).bit i = (e i : ℕ) := fun _ => rfl
  have hp : w.pageOp g hgs = w.reindex (.ofBit p) (hs.map_addr ha) := by
    refine (w.across_pageOp hgs).unique ?_
    rw [Across, w.act_addr s hgs e (fun x i => ha x i), pageIso_reindex _ e he]
  rw [w.op_of_page (bits_bitPart S) hgs, hp]
  refine w.pad_reindex _ _ _ _ ?_
  intro a ha
  cases a using Addr.cases_bit_slot with
  | bit i =>
    obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp ha
    exact False.elim (hn (bit_mem_bits.mpr (mem_bitPart.mpr hi)))
  | slot => rfl

end Word
end OAI.NumberTheory.BSD.C14
