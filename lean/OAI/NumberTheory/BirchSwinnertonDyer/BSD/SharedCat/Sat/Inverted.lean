module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Clear

/-!
# Homogeneous inverse pairs with cost

Two saturated transformations of degrees d and e are mutual inverses
with cost d+e if both composites are the respective canonical increases.
Includes uniqueness under regularity, cost-changing by sliding, and
ordinary invertibility when the cost acts invertibly.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat
open CategoryTheory CategoryTheory.Limits
open scoped Cut

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* C]
variable {F G H : T ⥤ C} {x y z d e d' e' : T}

/-- A mutual inverse pair with cost d+e. -/
structure InvertedBy (f : Sat F G d) (g : Sat G F e) : Prop where
  nonneg : 0 ≤ d + e
  left : f.comp g = (id F).relax nonneg
  right : g.comp f = (id G).relax ((add_comm d e) ▸ nonneg)

namespace InvertedBy

variable {f : Sat F G d} {g : Sat G F e} (h : f.InvertedBy g)

include h

lemma symm : g.InvertedBy f :=
  ⟨(add_comm d e) ▸ h.nonneg, h.right, h.left⟩

abbrev cost : Cut T := ⟨d + e, h.nonneg⟩

lemma symm_cost : h.symm.cost = h.cost := Subtype.ext (add_comm ..)

lemma le (p : x + d ≤ y) (q : y + e ≤ z) : x ≤ z :=
  (le_add_of_nonneg_right h.nonneg).trans <|
    (add_assoc x d e).ge.trans <| (add_le_add_left p _).trans q

@[reassoc]
lemma left_app (p : x + d ≤ y) (q : y + e ≤ z) :
    f.app x y p ≫ g.app y z q = F.map (homOfLE (h.le p q)) := by
  have r : x + (d + e) ≤ z :=
    (add_assoc ..).ge.trans <| (add_le_add_left p _).trans q
  rw [← comp_app (h := r), h.left]
  rfl

@[reassoc]
lemma right_app (p : x + e ≤ y) (q : y + d ≤ z) :
    g.app x y p ≫ f.app y z q = G.map (homOfLE (h.symm.le p q)) :=
  h.symm.left_app p q

lemma relax (p : d ≤ d') (q : e ≤ e') :
    (f.relax p).InvertedBy (g.relax q) := by
  refine ⟨h.nonneg.trans (add_le_add p q), ?_, ?_⟩
  · rw [relax_comp, h.left, relax_relax]
  · rw [relax_comp, h.right, relax_relax]

lemma map {D : Type*} [Category* D] (B : C ⥤ D) :
    (f.map B).InvertedBy (g.map B) := by
  refine ⟨h.nonneg, ?_, ?_⟩
  · ext
    rw [comp_app', map_app, map_app]
    erw [← B.map_comp, h.left_app]
    rfl
  · ext
    rw [comp_app', map_app, map_app]
    erw [← B.map_comp, h.right_app]
    rfl

lemma qslot [HasZeroMorphisms C] [HasCokernels C] (ps : List (Cut T)) :
    (f.qslot ps).InvertedBy (g.qslot ps) := by
  refine ⟨h.nonneg, ?_, ?_⟩
  · rw [← comp_qslot, h.left, relax_qslot, id_qslot]
  · rw [← comp_qslot, h.right, relax_qslot, id_qslot]

lemma reindex₂ {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    {a b : U} (i j : U ⥤ T)
    (p : ∀ x, i.obj x + d ≤ j.obj (x + a))
    (q : ∀ x, j.obj x + e ≤ i.obj (x + b))
    (r : 0 ≤ a + b) :
    (f.reindex₂ i j p).InvertedBy (g.reindex₂ j i q) := by
  refine ⟨r, ?_, ?_⟩
  · ext; exact h.left_app ..
  · ext; exact h.right_app ..

omit h in
lemma refl (F : T ⥤ C) : (id F).InvertedBy (id F) :=
  ⟨by simp, id_comp _, id_comp _⟩

omit h in
lemma iso (i : F ≅ G) : (ofNat i.hom).InvertedBy (ofNat i.inv) := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [← ofNat_id, ← i.hom_inv_id, ofNat_comp, relax_relax]
    rfl
  · rw [← ofNat_id, ← i.inv_hom_id, ofNat_comp, relax_relax]
    rfl

section
variable {u : Sat G H d'} {v : Sat H G e'} (k : u.InvertedBy v)

include k
private lemma comp_left (r : 0 ≤ d + d' + (e' + e)) :
    (f.comp u).comp (v.comp g) = (id F).relax r := by
  ext x w hw
  let z := x + d + d'
  have hx : x + (d + d') ≤ z := (add_assoc ..).ge
  have hz : z + (e' + e) ≤ w := by
    dsimp [z]; rwa [add_assoc x d, add_assoc]
  rw [comp_app _ _ hx hz, comp_app', comp_app', Category.assoc,
    k.left_app_assoc, g.pre, h.left_app]
  rfl

lemma comp : (f.comp u).InvertedBy (v.comp g) := by
  have hh : 0 ≤ d + d' + (e' + e) := by
    rw [add_assoc, ← add_assoc d', add_comm _ e, ← add_assoc]
    exact add_nonneg h.nonneg k.nonneg
  exact ⟨hh, h.comp_left k _, k.symm.comp_left h.symm _⟩

end

open QSlot

lemma mono_app (hp : Reg F h.cost)
    (p : x + d ≤ y) (p' : y ≤ x + d) : Mono (f.app x y p) := by
  have : Mono (f.app x y p ≫ g.app y (y + e) le_rfl) := by
    rw [h.left_app]
    exact hp.mono_map _ ((add_le_add_left p' e).trans (add_assoc ..).le)
  exact mono_of_mono _ (g.app y (y + e) le_rfl)

lemma cancel (hp : Reg F h.cost) (u v : Sat H F d')
    (he : u.comp f = v.comp f) : u = v := by
  apply ext'
  intro x
  let y := x + d'
  have := h.mono_app hp (x := y) le_rfl le_rfl
  exact (cancel_mono (f.app y _ le_rfl)).mp <|
    congrArg (fun a => a.app x (y + d) (add_assoc ..).ge) he

lemma unique (hp : Reg F h.cost) {v : Sat G F e} (k : f.InvertedBy v) : g = v :=
  h.cancel hp _ _ (h.right.trans k.right.symm)

lemma iso_app_zero (hh : d + e ≤ 0) (p : x + d ≤ y) (p' : y ≤ x + d) :
    IsIso (f.app x y p) := by
  have q : y + e ≤ x :=
    (add_le_add_left p' e).trans <| (add_assoc x d e).le.trans <| add_le_of_nonpos_right hh
  exact ⟨g.app y x q, (h.left_app p q).trans (F.map_id _),
    (h.right_app q p).trans (G.map_id _)⟩

lemma iso_app (p : x + d ≤ y) (p' : y ≤ x + d)
    (hp : Reg F h.cost) (hi : IsIso (inc G h.cost y)) : IsIso (f.app x y p) := by
  have q : y - h.cost + e ≤ x := by
    change y - (d + e) + e ≤ x
    rwa [← sub_sub, sub_add_cancel, sub_le_iff_le_add]
  have := h.mono_app hp p p'
  have : IsSplitEpi (f.app x y p) := by
    refine ⟨⟨⟨inv (inc G h.cost y) ≫ g.app _ _ q, ?_⟩⟩⟩
    rw [Category.assoc, h.right_app]
    exact IsIso.inv_hom_id (inc G h.cost y)
  exact isIso_of_mono_of_isSplitEpi _

/-- Changing both maps to earlier representatives that agree upon
increasing by regular denominators preserves inversion with the
new total cost. -/
lemma refine {f' : Sat F G d'} {g' : Sat G F e'} {p q : Cut T}
    (hf : f'.Refines f p) (hg : g'.Refines g q) (hn : 0 ≤ d' + e')
    (r : Reg F (p + q)) (s : Reg G (p + q)) :
    f'.InvertedBy g' := by
  refine ⟨hn, ?_, ?_⟩
  · have k := hf.comp hg
    rw [h.left] at k
    exact (Refines.from_relax _ k).unique ((Refines.refl _ _).relax hn) r r
  · have k := hg.comp hf
    rw [h.right, add_comm q] at k
    exact (Refines.from_relax _ k).unique ((Refines.refl _ _).relax _) s s

lemma slide {p : Cut T} (hs : Slides F d' p) (hn : 0 ≤ d + (e + d'))
    (r : Reg F p) (s : Reg G p) :
    f.InvertedBy (hs.slide g) :=
  h.refine (Refines.refl f 0) (hs.slide_refines g) hn
    (by simpa only [zero_add]) (by simpa only [zero_add])

/-- Change the cost to q when q kills modulo the old one. -/
lemma exists_of_killed [Abelian C] {q : Cut T}
    (r : Reg F h.cost) (s : Reg G h.cost)
    (k : Killed (QSlot F [h.cost]) q) :
    ∃ g' : Sat G F (q - d), f.InvertedBy g' ∧ g'.Refines g h.cost := by
  have hn : 0 ≤ d + ((q : T) - d) := by rw [add_comm, sub_add_cancel]; exact q.2
  have he : e + ((q : T) - h.cost) = (q : T) - d := by
    change e + ((q : T) - (d + e)) = (q : T) - d
    rw [← sub_sub, add_comm, sub_add_cancel]
  rw [← he] at hn ⊢
  have a := Slides.of_killed r k
  exact ⟨_, h.slide a hn r s, a.slide_refines g⟩

end InvertedBy

open QSlot
variable {p q : Cut T}

lemma Refines.inverted {u : Sat F F d} (h : u.Refines (id F) p) :
    u.InvertedBy ((id F).relax p.2) := by
  refine ⟨h.le, ?_, ?_⟩
  · rw [relax_comp_right, comp_id, relax_relax]
    exact h.eq_relax
  · rw [relax_comp_left, id_comp, relax_relax]
    simpa only [relax_relax] using
      congrArg (·.relax (add_comm d (p : T)).le) h.eq_relax

lemma Slides.inverted (h : Slides F d p) :
    ((id F).relax p.2).InvertedBy h.sat :=
  h.refines.inverted.symm

lemma Slides.nsmul (h : Slides F d p) (n : ℕ) : Slides F (n • d) (n • p) := by
  induction n with
  | zero =>
    rw [zero_smul]
    exact Slides.nonneg F le_rfl _
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact ih.add h

lemma Slides.transfer_killed [HasZeroMorphisms C] (h : Slides F ((q : T) - p) p)
    (k : Killed F p) : Killed F q := by
  intro x
  have a : x - q + ((q : T) - p) ≤ x - p := by
    rw [← add_sub_assoc, sub_add_cancel]
  exact (h.inverted.right_app a (sub_add_cancel ..).le).symm.trans (by
    rw [relax_app, id_app, k.eq_zero _ (sub_add_cancel ..).le, Limits.comp_zero])

lemma Slides.killed [HasZeroMorphisms C] [HasCokernels C]
    (h : Slides F ((q : T) - p) p) :
    Killed (QSlot F [p]) q :=
  (h.qslot [p]).transfer_killed (QSlot.killed F (by simp))

/-- In particular Killed transfers through powers in the regular case. -/
lemma killed_power [Abelian C] (r : Reg F p) (h : Killed (QSlot F [p]) q) (n : ℕ) :
    Killed (QSlot F [n • p]) (n • q) := by
  have s := (Slides.of_killed r h).nsmul n
  rw [smul_sub] at s
  exact Slides.killed s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat
