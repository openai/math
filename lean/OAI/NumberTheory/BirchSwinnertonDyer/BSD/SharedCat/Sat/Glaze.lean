module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Snip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian

/-!
# Squares of restriction type with weakly increasing Sat degree

Also: clearing with denominator on a pin-quotient.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat

open _root_.CategoryTheory CategoryTheory QSlot

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* C]
variable {F F' G G' H H' : T ⥤ C} {d d' e e' : T}

/-- Vertical natural transformations and horizontal Sat arrows.
The degree can increase in the restriction. -/
structure Touches (u : F ⟶ F') (v : G ⟶ G') (f : Sat F G d) (g : Sat F' G' e) : Prop where
  le : d ≤ e
  sq (x y) (p : x + e ≤ y) :
    f.app x y ((add_le_add_right le _).trans p) ≫ v.app y =
      u.app x ≫ g.app x y p

namespace Touches

variable {u : F ⟶ F'} {v : G ⟶ G'} {w : H ⟶ H'}
variable {f : Sat F G d} {g : Sat F' G' e}

lemma relax (h : Touches u v f g) (i : d ≤ d') (j : e ≤ e') (k : d' ≤ e') :
    Touches u v (f.relax i) (g.relax j) :=
  ⟨k,fun _ _ _ => h.sq ..⟩

lemma relax_right (h : Touches u v f g) (j : e ≤ e') :
    Touches u v f (g.relax j) :=
  h.relax le_rfl j (h.le.trans j)

lemma of_agrees {f' : Sat F G d'} (h : Touches u v f g) (hf : f.Agrees f') (le : d' ≤ e) :
    Touches u v f' g :=
  ⟨le,fun _ _ p => (congrArg (· ≫ _) (hf.symm _ _ _ _)).trans (h.sq _ _ p)⟩

lemma id (u : F ⟶ F') : Touches u u (id _) (id _) :=
  ⟨le_rfl,fun _ _ _ => u.naturality _⟩

lemma comp (h : Touches u v f g) {f' : Sat G H d'} {g' : Sat G' H' e'}
    (k : Touches v w f' g') :
    Touches u w (f.comp f') (g.comp g') := by
  refine ⟨add_le_add h.le k.le,fun x y p => ?_⟩
  have i : x+d ≤ x+e := add_le_add_right h.le x
  have j : x+e+e' ≤ y := (add_assoc ..).le.trans p
  rw [comp_app _ _ i ((add_le_add_right k.le _).trans j),comp_app _ _ le_rfl j,
    Category.assoc,k.sq _ _ j,← Category.assoc,h.sq _ _ le_rfl, Category.assoc]

lemma trans (h : Touches u v f g) {u' : F' ⟶ H} {v' : G' ⟶ H'} {i : Sat H H' d'}
    (k : Touches u' v' g i) :
    Touches (u ≫ u') (v ≫ v') f i := by
  refine ⟨h.le.trans k.le,fun _ _ p => ?_⟩
  rw [NatTrans.comp_app,NatTrans.comp_app, ← Category.assoc,
    h.sq _ _ ((add_le_add_right k.le _).trans p), Category.assoc, k.sq _ _ p, Category.assoc]

lemma cancel [∀ x, Epi (u.app x)]
    (h : Touches u v f g) {u' : F' ⟶ H} {v' : G' ⟶ H'} {i : Sat H H' d'}
    (k : Touches (u ≫ u') (v ≫ v') f i) (le : e ≤ d') :
    Touches u' v' g i := by
  refine ⟨le,fun x y p => ?_⟩
  rw [← cancel_epi (u.app x), ← Category.assoc, ← h.sq,
    Category.assoc, ← NatTrans.comp_app, k.sq _ _ p,NatTrans.comp_app,Category.assoc]

lemma prepend_left (h : Touches u v f g) (a : H ⟶ F) :
    Touches (a ≫ u) v (f.prepend a) g :=
  ⟨h.le,fun _ _ p => by
    rw [prepend_app,Category.assoc,h.sq _ _ p,NatTrans.comp_app,Category.assoc]⟩

open Limits
variable [Preadditive C]

lemma zero (le : d ≤ e) : Touches u v (0 : Sat _ _ d) (0 : Sat _ _ e) :=
  ⟨le,fun _ _ _ => Limits.zero_comp.trans Limits.comp_zero.symm⟩

lemma add (h : Touches u v f g) {f' : Sat F G d} {g' : Sat F' G' e}
    (k : Touches u v f' g') :
    Touches u v (f+f') (g+g') :=
  ⟨h.le,fun _ _ p => by
    rw [add_app,add_app,Preadditive.add_comp,Preadditive.comp_add,h.sq _ _ p,k.sq _ _ p]⟩

lemma neg (h : Touches u v f g) : Touches u v (-f) (-g) :=
  ⟨h.le,fun _ _ p => by
    rw [neg_app,neg_app,Preadditive.neg_comp,Preadditive.comp_neg,h.sq _ _ p]⟩

lemma eq_zero (h : Touches u v f g) (e : g = 0) :
    (f.append v).relax h.le = 0 := by
  ext x y k
  rw [relax_app,append_app,h.sq _ _ k,e,zero_app,zero_app,Limits.comp_zero]

variable [HasCokernels C]

lemma snip {p q} (h : f.Snips p q) :
    Touches (π _ [p]) (π _ [q]) f (f.snip p q) :=
  ⟨le_rfl,fun _ _ _ => (h.comm ..).symm⟩

lemma desc {ps qs} (f : Sat (QSlot F ps) (QSlot G ps) d)
    (h : Restr F ps qs) (k : Restr G ps qs) :
    Touches (res _ _ _ h) (res _ _ _ k) f (f.descend h k) :=
  ⟨le_rfl,fun _ _ _ => (f.res_descend ..).symm⟩

end Touches

open scoped Cut
open Limits

lemma Slides.factor {p q : Cut T}
    (h : Slides G (↑q-↑p) p) {x y : T} (le : x+q ≤ y) :
    G.map (homOfLE ((le_add_of_nonneg_right q.2).trans le)) =
      G.map (homOfLE (le_add_of_nonneg_right p.2)) ≫
        h.sat.app (x+p) y (by simpa [← add_assoc] using le) := by
  let z := x + (↑q - ↑p)
  have zy : z + p ≤ y := by simpa [z,add_assoc] using le
  rw [pre]
  have k := (h.refines x z le_rfl).eq
  rw [post] at k
  exact ((id G).post _ (homOfLE zy)).symm.trans <|
    (congrArg (· ≫ _) k.symm).trans (post ..)

section
variable [HasZeroMorphisms C]

/-- Vanishes after post-increasing by the cut. -/
@[expose] def Dries (f : Sat F G d) (p : Cut T) : Prop :=
  f.relax (le_add_of_nonneg_right p.2) = 0

namespace Dries
variable {f : Sat F G d} {p q : Cut T}

lemma app (h : f.Dries p) {x y : T} (le : x+d+p ≤ y) :
    f.app x y ((le_add_of_nonneg_right p.2).trans le) = 0 :=
  congrArg (fun a : Sat F G (d+p) => a.app x y ((add_assoc ..).ge.trans le)) h

lemma post (h : f.Dries p) (x y l) :
    f.app x y l ≫ G.map (homOfLE (le_add_of_nonneg_right p.2)) = 0 :=
  (f.post ..).trans <| h.app (add_le_add_left l _)

lemma iff_post : f.Dries p ↔
    ∀ x y l, f.app x y l ≫ G.map (homOfLE (le_add_of_nonneg_right p.2)) = 0 :=
  ⟨post, fun h => Sat.ext fun x z k => by
    have i : x+d+p ≤ z := (add_assoc ..).le.trans k
    have m := h x (x+d) le_rfl
    rw [f.post] at m
    rw [relax_app, ← f.post (le_add_of_nonneg_right p.2) (homOfLE i), m, Limits.zero_comp, zero_app]⟩

lemma slides (h : f.Dries p) (s : Slides G (↑q-↑p) p) : f.Dries q := by
  rw [iff_post]
  intro x y l
  rw [s.factor le_rfl, ← Category.assoc, h.post, Limits.zero_comp]

lemma sub (h : f.Dries (p+q)) (hr : Reg G q) : f.Dries p := by
  rw [iff_post]
  intro x y l
  let i : y+p ⟶ y+↑(p+q) :=
    homOfLE (add_le_add_right (le_add_of_nonneg_right q.2) _)
  have := hr.mono_map i (add_assoc ..).ge
  rw [← cancel_mono (G.map i), Category.assoc, ← G.map_comp, Limits.zero_comp]
  exact h.post ..

lemma zero (h : f.Dries p) (hr : Reg G p) : f = 0 :=
  Sat.ext fun x y l => by
    have := hr.mono_map (homOfLE (le_add_of_nonneg_right p.2 (a := y))) le_rfl
    rw [zero_app,← cancel_mono (G.map (homOfLE (le_add_of_nonneg_right p.2))),
      h.post,Limits.zero_comp]

end Dries
end

variable [Abelian C]

lemma Dries.shrink {r p q : Cut T} {f : Sat F (QSlot G [r]) d}
    (h : f.Dries q) (hr : Reg G q) (e : p + q = r) (hp : p ≤ r) :
    f.append (shrink G hp) = 0 :=
  Sat.ext fun x y l => by
    have := hr.mono_tailTo e.ge e.le (x := y) le_rfl le_rfl
    rw [append_app, ← cancel_mono ((tailTo G p q r e.ge).app y _ le_rfl),
      zero_app, Limits.zero_comp, Category.assoc,
      shrink_tailTo,h.post]

namespace Touches
attribute [local instance_reducible] QSlot

variable {ps qs rs : List (Cut T)} {p q : Cut T}

lemma res_cons₁ (i : Restr F ps rs) (j : Restr F (p :: ps) rs) :
    res F ps rs i = π (QSlot F ps) [p] ≫ res F (p :: ps) rs j := by
  have l : π F ps ≫ π (QSlot F ps) [p] = π F (p::ps) := by
    rw [show π (QSlot F ps) [p] = singleπ _ p from Category.id_comp _,π_cons]
  rw [← cancel_epi (π F ps), ← Category.assoc,l,π_res,π_res]

lemma res_cons₂ (h : q ≤ p) (i : Restr F (p :: ps) (q :: ps)) :
    res _ _ _ i = shrink (QSlot F ps) h := by
  rw [← cancel_epi (π (QSlot F ps) [p]),π_res]
  refine (res_cons₁ (by exact killed_of_subset F (by simp)) i).symm.trans ?_
  have e : Restr F (q::ps) (q::ps) := killed_of_subset F (by simp)
  rw [res_cons₁ _ e,res_self]
  exact Category.comp_id _

lemma res_snip {f : Sat (QSlot F ps) (QSlot G qs) d} (hf : f.Snips p q)
    {g : Sat (QSlot F rs) (QSlot G rs) e}
    {i : Restr F ps rs} {j : Restr G qs rs}
    (h : Touches (res _ _ _ i) (res _ _ _ j) f g)
    (i' : Restr F (p::ps) rs) (j' : Restr G (q::qs) rs) :
    Touches (res _ _ _ i') (res _ _ _ j') (f.snip p q) g := by
  refine (snip hf).cancel ?_ h.le
  rw [← res_cons₁ i i', ← res_cons₁ j j']
  exact h

lemma desc_restrict (f : Sat (QSlot F qs) (QSlot G qs) d)
    (j : Restr F ps qs)
    (fp : Restr F ps rs) (fq : Restr F qs rs) (gq : Restr G qs rs) :
    Touches (res _ _ _ fp) (res _ _ _ gq)
      (f.prepend (res _ _ _ j)) (f.descend fq gq) := by
  have := (desc f fq gq).prepend_left (res _ _ _ j)
  rw [res_comp] at this
  exact this

lemma res_snip_advance
    {f : Sat (QSlot F ps) (QSlot G qs) d}
    (c : Credit (QSlot G qs) (d'-d)) (s : (f.advance d').Snips p q)
    {g : Sat (QSlot F rs) (QSlot G rs) d}
    {i : Restr F ps rs} {j : Restr G qs rs}
    (h : Touches (res _ _ _ i) (res _ _ _ j) f g)
    (i' : Restr F (p::ps) rs) (j' : Restr G (q::qs) rs)
    (he : d ≤ e) (he' : d' ≤ e) :
    Touches (res _ _ _ i') (res _ _ _ j') ((f.advance d').snip p q) (g.relax he) :=
  res_snip s ((h.relax_right he).of_agrees (c.agrees f).symm he') i' j'

end Touches
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat
