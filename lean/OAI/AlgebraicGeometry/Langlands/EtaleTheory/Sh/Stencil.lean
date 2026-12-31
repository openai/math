module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adjunction
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Support

/-!
# Supported cochain stamp

A closed-locus section of the left factor cupped with a right-hand cocycle
supported there gives a cocycle, strictly functorial for pullback.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh

set_option autoImplicit false
open CategoryTheory Site Function

variable {S : Site} {X Z Y W : Spc}
variable {A B C : Sh S X} {i : Z ⟶ X}

section Mask

def mask (A : Sh S X) (i : Z ⟶ X) : A.Hom ((A.pull i).image i 0) :=
  A.adjoint i (A.pull i).id

lemma mask_inj (A : Sh S X) (i : Z ⟶ X) (q : S.Pt Z) :
    Injective ((A.mask i).pt (q.map i)) :=
  LeftInverse.injective (g := ((A.pull i).review i).pt q)
    (fun x => congrArg (fun m => m.pt q x) (A.review_adjoint i (A.pull i).id))

variable (A)

lemma mask_reviewR (n a) :
    ((A.pull i).review i).R.f n
      ((((A.pull i).image i 0).pullR i).f n ((A.mask i).R.f n a)) = (A.pullR i).f n a := by
  rw [(A.mask i).pullR]
  have e := congrArg Hom.R (A.review_adjoint i (A.pull i).id)
  rw [Hom.comp_R, id_R] at e
  exact congrArg (fun r => Cx.Hom.f r n ((A.pullR i).f n a)) e

lemma mask_reviewH (n a) :
    ((A.pull i).review i).H n
      (((A.pull i).image i 0).pullH i n ((A.mask i).H n a)) = A.pullH i n a := by
  induction a using Cx.induction
  exact Cx.cls_congr _ (A.mask_reviewR n _)

private lemma bij_of_eq {α β : Type*} {f g : α → β} (hf : Bijective f) (e : ∀ a, f a = g a) :
    Bijective g := funext e ▸ hf

lemma gamma_review (F : Sh S Z) (i : Z ⟶ X) :
    Bijective (fun t => (F.review i).gamma ((F.image i 0).gammaPull i t)) :=
  (((F.zero_edge_bijective i).comp F.enter_bijective).of_comp_iff' _).mp
    (bij_of_eq bijective_id fun t => (F.review_edge i t).symm)

lemma review_cycle (F : Sh S Z) (i : Z ⟶ X) :
    Bijective (fun t => (F.review i).R.cycles 0 (((F.image i 0).pullR i).cycles 0 t)) := by
  apply (((F.image i 0).includeCycles_bijective).of_comp_iff _).mp
  refine bij_of_eq (F.includeCycles_bijective.comp (gamma_review F i)) fun t => ?_
  refine Subtype.ext ?_
  change _ = (F.review i).R.f 0
    (((F.image i 0).pullR i).f 0 ((F.image i 0).includeCycles t))
  rw [pullR_include, Hom.R_include]
  rfl

end Mask

/-- A 0-cochain lifting the indicated section, closed modulo the open part. -/
structure Lifts (A : Sh S X) (i : Z ⟶ X) (a : A.R.X 0) (t : (A.pull i).Γ) : Prop where
  res : (A.pullR i).f 0 a = (A.pull i).includeCycles t
  closed : (A.mask i).R.f 0 a ∈ ((A.pull i).image i 0).R.cycles 0

lemma exists_lift (h : (A.mask i).Surjective) (t) : ∃ a, A.Lifts i a t := by
  obtain ⟨⟨c,hc⟩,e⟩ := (review_cycle (A.pull i) i).2 ((A.pull i).includeCycles t)
  obtain ⟨a,rfl⟩ := h.surj_R 0 c
  exact ⟨a, (A.mask_reviewR _ _).symm.trans (congrArg Subtype.val e), hc⟩

lemma Lifts.unique {a b t} (h : A.Lifts i a t) (g : A.Lifts i b t) :
    (A.mask i).R.f 0 a = (A.mask i).R.f 0 b := by
  suffices (⟨_,h.closed⟩ : ((A.pull i).image i 0).R.cycles 0) = ⟨_,g.closed⟩ from
    congrArg Subtype.val this
  exact (review_cycle (A.pull i) i).1 (Subtype.ext (
    ((A.mask_reviewR (i := i) 0 a).trans h.res).trans
      (((A.mask_reviewR (i := i) 0 b).trans g.res).symm)))

lemma Lifts.add {a b t s} (h : A.Lifts i a t) (g : A.Lifts i b s) :
    A.Lifts i (a + b) (t + s) where
  res := by rw [map_add, h.res, g.res, map_add]; rfl
  closed := by rw [map_add]; exact (((A.pull i).image i 0).R.cycles 0).add_mem h.closed g.closed

lemma Lifts.global (s : A.Γ) :
    A.Lifts i (A.includeCycles s) (A.gammaPull i s) where
  res := A.pullR_include i s
  closed := by rw [Hom.R_include]; exact (Subtype.property _)

lemma Lifts.map {a t} (h : A.Lifts i a t) (f : A.Hom B) :
    B.Lifts i (f.R.f 0 a) ((f.pull i).gamma t) where
  res := by rw [f.pullR, h.res, Hom.R_include]
  closed := by
    have e : (B.mask i).comp f = ((f.pull i).image i 0).comp (A.mask i) :=
      (adjoint_natural i (A.pull i).id (B.pull i).id (f.pull i) f rfl).symm
    have er := congrArg Hom.R e
    rw [Hom.comp_R,Hom.comp_R] at er
    change ((B.mask i).R.comp f.R).f 0 a ∈ _
    rw [er]
    exact ((f.pull i).image i 0).R.cocycle h.closed

/-- If a quotient map splits after restriction then any cochain closed in
that quotient is closed after masking. -/
lemma mask_closed {a} {f : A.Hom B}
    (split : ∃ g, Hom.comp g (f.pull i) = (A.pull i).id)
    (hc : f.R.f 0 a ∈ B.R.cycles 0) :
    (A.mask i).R.f 0 a ∈ ((A.pull i).image i 0).R.cycles 0 := by
  obtain ⟨g,hg⟩ := split
  have e : A.mask i = (B.adjoint i g).comp f := by
    symm
    apply (eq_adjoint ..).mpr
    rw [Hom.pull_comp, ← Hom.comp_assoc, review_adjoint, hg]
  rw [e, Hom.comp_R]
  exact (B.adjoint i g).R.cocycle hc

variable {j : W ⟶ Y} {v : W ⟶ Z} {u : Y ⟶ X}

lemma mask_split (e : v ≫ i = j ≫ u) :
    ∃ g, Hom.comp g (((A.mask i).pull u).pull j) = ((A.pull u).pull j).id := by
  change ∃ g, Hom.comp g ((A.mask i).pull (j ≫ u)) = (A.pull (j ≫ u)).id
  rw [← e]
  exact ⟨((A.pull i).review i).pull v,
    congrArg (fun f => Hom.pull f v) (A.review_adjoint i (A.pull i).id)⟩

lemma move_R_pull {w} (e : u = w) (k a) :
    (A.move e).R.f k ((A.pullR u).f k a) = (A.pullR w).f k a := by
  cases e
  rw [show A.move rfl = (A.pull u).id from rfl, id_R]
  rfl

/-- Pull section along a square. -/
def squareGamma (A : Sh S X) (e : v ≫ i = j ≫ u) :
    (A.pull i).gammaObj →+ ((A.pull u).pull j).gammaObj :=
  (A.move e).gamma.comp ((A.pull i).gammaPull v)

lemma Lifts.pull {a t} (h : A.Lifts i a t) (e : v ≫ i = j ≫ u) :
    (A.pull u).Lifts j ((A.pullR u).f 0 a) (A.squareGamma e t) where
  res := by
    rw [A.pullR_pullR, ← move_R_pull e, ← A.pullR_pullR, h.res, pullR_include]
    exact (A.move e).R_include _
  closed := by
    apply mask_closed (mask_split e)
    rw [← (A.mask i).pullR]
    exact (pullR _ _).cocycle h.closed

variable {n : ℕ}

/-- Support and lifting hypothesis. -/
def Stencil (i : Z ⟶ X) (z : B.R.cycles n) : Prop :=
  ∃ (U : Spc) (w : U ⟶ X), S.Chart w ∧
  (B.pullR w).f n z = 0 ∧ ∀ A : Sh S X, Focus (A.mask i) w

namespace Stencil

variable {z : B.R.cycles n} (h : Stencil i z) (p : A.Pair B C)
include h

lemma lift (t : (A.pull i).Γ) : ∃ a, A.Lifts i a t := by
  obtain ⟨_,_,_,_,hf⟩ := h
  exact exists_lift (hf A).surj t

lemma closed {t a} (l : A.Lifts i a t) :
    p.R.cup (zero_add n) a z ∈ C.R.cycles n := by
  obtain ⟨_,_,hw,hz,hf⟩ := h
  exact (hf A).cycle p _ hw l.closed z.property hz

lemma unique {t a b} (l : A.Lifts i a t) (r : A.Lifts i b t) :
    p.R.cup (zero_add n) a z = p.R.cup (zero_add n) b z := by
  obtain ⟨_,_,hw,hz,hf⟩ := h
  exact (hf A).congr p _ hw (l.unique r) hz

def stamp : (A.pull i).gammaObj →+ C.R.cycles n :=
  AddMonoidHom.mk' (fun t => ⟨_, h.closed p (h.lift t).choose_spec⟩)
    (fun s t => Subtype.ext
      ((h.unique p (h.lift (s+t)).choose_spec ((h.lift s).choose_spec.add (h.lift t).choose_spec)).trans
        (DFunLike.congr_fun (map_add _ _ _) _)))

lemma val_stamp {t a} (l : A.Lifts i a t) :
    (h.stamp p t).val = p.R.cup (zero_add n) a z :=
  h.unique p (h.lift t).choose_spec l

lemma pull (e : v ≫ i = j ≫ u)
    (k : Stencil j ((B.pullR u).cycles n z)) (t) :
    (C.pullR u).cycles n (h.stamp p t) =
      k.stamp (p.pull u) (A.squareGamma e t) := by
  obtain ⟨a,l⟩ := h.lift t
  refine Subtype.ext ?_
  change (C.pullR u).f n (h.stamp p t).val = _
  rw [h.val_stamp p l, k.val_stamp _ (l.pull e)]
  exact p.pullR u _ _ _

lemma map {D E F : Sh S X} {q : D.Pair E F}
    {f : A.Hom D} {g : B.Hom E} {w : C.Hom F}
    (c : p.Comm q f g w)
    {y : E.R.cycles n} (k : Stencil i y) (e : g.R.cycles n z = y)
    (t) :
    w.R.cycles n (h.stamp p t) = k.stamp q ((f.pull i).gamma t) := by
  subst y
  obtain ⟨a,l⟩ := h.lift t
  refine Subtype.ext ?_
  change w.R.f n (h.stamp p t).val = _
  rw [h.val_stamp p l, k.val_stamp _ (l.map f)]
  exact c.R _ _ _

omit h in
lemma id_cycle (c : B.R.cycles n) :
    B.id.R.cycles n c = c := by rw [id_R]; rfl

lemma change {D E : Sh S X} (q : D.Pair E C)
    (f : D.Hom A) (g : B.Hom E)
    (c : ∀ r x y, p.pt r (f.pt r x) y = q.pt r x (g.pt r y))
    {y : E.R.cycles n} (k : Stencil i y) (e : g.R.cycles n z = y)
    (t) :
    h.stamp p ((f.pull i).gamma t) = k.stamp q t := by
  let m : D.Pair B C := {
    pt := fun r => (p.pt r).comp (f.pt r)
    mem := fun a b => p.mem (f.mem a) b }
  have hp : m.Comm p f B.id C.id := fun _ _ _ => rfl
  have hq : m.Comm q D.id g C.id := c
  exact (h.map _ hp h (id_cycle z) t).symm.trans (h.map _ hq k e t)

end Stencil

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh
