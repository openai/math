module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Detector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WireBatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.UrnOps

/-!
# Joint implementation of the cover and marker conditions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.SharedCat.QSlot.Step
open P2 _root_.CategoryTheory CategoryTheory

variable {I T C : Type*} [Finite I] [Category* C] [Abelian C]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {X : Sh I T C} {ps qs : List (Cut T)} {x y x' y' : T}

lemma arrow_inc (s : Step X x ps y ps) (h : x ≤ y) :
    s.arrow = (Γ (QSlot X ps)).map (homOfLE h) :=
  congrArg (sections I _).map s.hom_eq_map

lemma arrow_square (s : Step X x ps y qs) (t : Step X x' ps y' qs)
    (hx : x ≤ x') (hy : y ≤ y') :
    (Γ (QSlot X ps)).map (homOfLE hx) ≫ t.arrow =
      s.arrow ≫ (Γ (QSlot X qs)).map (homOfLE hy) := by
  rw [← arrow_inc (.inc hx), ← arrow_inc (.inc hy)]
  exact (arrow_trans (.inc hx) t).trans (arrow_trans s (.inc hy)).symm

end BSD.SharedCat.QSlot.Step

namespace BSD.P4
open P2 Log SharedCat Short _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.CategoryTheory CategoryTheory

variable {R : Realization} [R.World]
    {α γ I : Type} [Finite I] [LinearOrder I]
    {b : Budget α} {B : α → AxBlock ℝ I}
    {w v : α → Wrd I}

lemma Sense.Vote.arrow_square {p : Nat.Primes} {S : Sense R p I}
    {a c : Wrd I} {f : WOp a c} {ps : List (Cut (STw p I))} {x y x' y'}
    (s : S.Vote ps x y f) (t : S.Vote ps x' y' f)
    (hx : x ≤ x') (hy : y ≤ y') :
    (Γ (QSlot (S.X a) ps)).map (homOfLE hx) ≫ t.arrow =
      s.arrow ≫ (Γ (QSlot (S.X c) ps)).map (homOfLE hy) := by
  rw [← QSlot.Step.arrow_inc (.inc hx), ← QSlot.Step.arrow_inc (.inc hy)]
  exact s.step_arrow t _ _

variable {P Q : Panel b I}

section Into
variable (r : γ → α)
    {x y : OTb (b.comp r) I} {x' y' : OTb b I}
    (hx : x ≤ higherTw r x') (hy : y ≤ higherTw r y')

namespace Short

abbrev Panel.higher (P : Panel b I) := P.pull r .rfl

variable (w) in
lemma Step.into_square (s : Step R (B ∘ r) x (P.higher r) y (Q.higher r))
    (t : Step R B x' P y' Q) :
    into R B w P r hx ≫ (Seen.reindex r).map (t.arrow w) =
      s.arrow (w ∘ r) ≫ into R B w Q r hy :=
  funext fun z => without_expected_type
    (s.on z (w (r z.i))).arrow_square (t.on (z.over b B r) _)
      (plate_into r hx z) (plate_into r hy z)

lemma Vote.into_square {g : ∀ i, WOp (w i) (v i)}
    (s : Vote R (B ∘ r) (P.higher r) x y (fun i => g (r i)))
    (t : Vote R B P x' y' g) :
    into R B w P r hx ≫ (Seen.reindex r).map t.arrow =
      s.arrow ≫ into R B v P r hy :=
  funext fun z => without_expected_type
    (s.on z).arrow_square (t.on (z.over b B r))
      (plate_into r hx z) (plate_into r hy z)

lemma OpenOn.into_square {V} (a : OpenOn R B P V) (g : BrushAll V w v) :
    into R B w P r hx ≫ (Seen.reindex r).map (a.arrow g x') =
      (a.pull r .rfl).arrow (fun i => g (r i)) x ≫ into R B v P r hx :=
  Vote.into_square r hx hx _ _


variable (R B w P)

lemma into_peek :
    into R B w .nil r hx ≫ (Seen.reindex r).map (peek R B w x' P) =
      peek R (B ∘ r) (w ∘ r) x (P.higher r) ≫ into R B w P r hx :=
  Step.into_square (w := w) r hx hx _ _

end Short

namespace Urn

variable {u : Urn R b B w}
    {t : Urn R (b.comp r) (B ∘ r) (w ∘ r)}

lemma lift_rise (u : Urn R b B w)
    (hp : P.Safe) (le : x' ≤ y') :
    (u.rig hp x').Lift (u.rig hp y') (rise R B w P le) := by
  rw [rise_eq]; exact u.step hp hp _

lemma lsm_rise (u : Urn R b B w)
    (hp : P.Safe) (le : x' ≤ y')
    {d : Cut (OTb b I)} (hc : P.Clears d) (he : y' = x' + d.val) :
    (u.rig hp x').LSM (u.rig hp y') (rise R B w P le) := by
  rw [rise_eq]
  exact (u.lIso_clears hp hc (.inc le) he).lsm

variable {r}
    (p : u.Pulls r .rfl t)
    (hp : P.Safe) (hq : (P.higher r).Safe)

include p

lemma Pulls.lift_into :
    (t.rig hq x).Lift ((u.rig hp x').reindex r) (into R B w P r hx) :=
  without_expected_type (t.lift_rise hq hx).replace (Rig.lIso_refl _) (p.atSeat hp hq x').symm

lemma Pulls.lsm_into {d} (hc : (P.higher r).Clears d) (he : higherTw r x' = x + d.val) :
    (t.rig hq x).LSM ((u.rig hp x').reindex r) (into R B w P r hx) :=
  without_expected_type (t.lsm_rise hq hx hc he).replace (Rig.lIso_refl _) (p.atSeat hp hq x').symm

end Urn
end Into

variable {x : I} {m : Profile b.u I} {c : α → ℝ}

lemma Short.Panel.Armed.clears_arch (hp : P.Safe) (arm : P.Armed {x})
    (f : Cut (Ctrl b.u Pole))
    (ha : ∀ d : Ctrl b.u ℝ, apart f.val (d • Ctrl.const b.u Pole.H)) :
    P.Clears (unaryCut x f) := by
  obtain ⟨d,h⟩ := arm x rfl
  rw [archMark_eq] at h
  exact h.apart hp (Apart.symm (ha d.val))

namespace Urn

/-- Frame bound, with stability under reindexing. -/
structure Sturdy (u : Urn R b B w) (m : Profile b.u I) : Prop where
  frame : u.Frame m
  pull {γ : Type} (r : γ → α) :
    ∃ t, u.Pulls r .rfl t ∧ t.Frame (Ctrl.reindex r (.refl _) ∘ m)

variable {u : Urn R b B w}

lemma Pure.sturdy {k} (h : u.Pure k) :
    u.Sturdy (h.ctrl.tab k) :=
  ⟨h.frame, fun r =>
    let ⟨_,t,p⟩ := h.pull r
    ⟨_,p,t.frame⟩⟩


variable {f : Fringe b} {A D : OTb b I} {N : OTb f.top I}
    (F : f.Fan x A N D)
    {t : Urn R f.top (B ∘ f.drop) (w ∘ f.drop)}

lemma Pulls.lsm_inward (p : u.Pulls f.drop .rfl t)
    (hp : P.Safe) (hq : (P.higher f.drop).Safe) (arm : (P.higher f.drop).Armed {x}) :
    (t.rig hq N).LSM ((u.rig hp D).reindex f.drop) (F.inward R B w P) :=
  p.lsm_into F.ND hp hq
    (arm.clears_arch hq ⟨_, f.rest_nonneg⟩ f.apart_rest_arch) F.up_eq

/-- One-axis detection, to be used with an individual marker. -/
lemma hatch
    (p : u.Pulls f.drop .rfl t)
    (g : u.Frame m) (hw : A.WideWith m)
    (hp : P.Safe) (hto : P.Toast D m)
    (hq : (P.higher f.drop).Safe)
    (arm : (P.higher f.drop).Armed {x})
    (read : (t.rig Panel.safe_nil N).LSM (t.rig hq N) (peek R (B ∘ f.drop) (w ∘ f.drop) N (P.higher f.drop))) :
    Rig.Hatch f.fiber (u.wire D) (u.rig hp D)
      (peek R B w D P) (F.inward R B w .nil) := by
  have c := g.conc (F.wideD hw)
  refine ⟨u.wire_repr c,(g.warm hp hto).repr _,u.step Panel.safe_nil hp _,_,p.cover F (g.conc hw) c,?_⟩
  erw [Fringe.Fan.inward, into_peek R B w P f.drop F.ND]
  exact read.comp (p.lsm_inward F hp hq arm)

lemma Sturdy.wire (g : u.Sturdy m) (hc : Lin b.u c) (hw : A.WideWith m)
    {s : Span b.u} (hs : hc.mult 1 + m x + (A.width x + f.depth) ≤ s.val) :
    Rig.Hatch f.fiber (u.wire D) (u.rig (Panel.safe_beacon x s) D)
      (peek R B w D (Panel.beacon x s)) (F.inward R B w .nil) := by
  obtain ⟨t,p,g'⟩ := g.pull f.drop
  let z := s.onIndex f.drop f.lin
  refine hatch F p g.frame hw (Panel.safe_beacon x s)
    ((Panel.toast_nil (F.wideD hw)).flag x s)
    (Panel.safe_beacon x z) (Panel.armed_beacon x z)
    (without_expected_type g'.detect (x := x) (s := z) (F.wideN hw) ?_)
  rw [F.widthN]
  have e : 0 ≤ hc.mult 1 := map_nonneg _ zero_le_one
  exact f.dup.monotone' ((add_le_add (le_add_of_nonneg_left e) le_rfl).trans hs)

end Urn

namespace Lantern

variable (hc : Lin b.u c) (y : Ctrl b.u ℝ)

def torch : Span b.u :=
  let e := hc.mult 1
  ⟨(e + y + (y + e + e)) ⊔ 0, le_sup_right⟩

lemma slate_torch (hy : Slate c y) : Slate c (torch hc y).val :=
  let he := Slate.mult hc 1
  ((he.add hy).add ((hy.add he).add he)).sup .zero

open Filter

omit [LinearOrder I] in
lemma torch_high (x : I) (m : Profile b.u I) :
    ∀ᶠ D in (Dial.ord b I).rays.high,
      ∃ f : Fringe b, ∃ A N, f.Fan x A N D ∧ A.WideWith m ∧
        hc.mult 1 + m x + (A.width x + f.depth) ≤ (torch hc (m x)).val := by
  filter_upwards [Broad.nimble_high hc x m, Broad.width_high x (m x + hc.mult 1)] with D k w
  obtain ⟨f,A,N,F,a,d⟩ := Fringe.exists_fan w hc
  have d' : f.depth ≤ hc.mult 1 := fun i => by simpa using d i
  refine ⟨f,A,N,F,(F.nimbleA k).wide a.ge,?_⟩
  rw [a]
  exact (add_le_add le_rfl (add_le_add le_rfl d')).trans le_sup_left

end Lantern

namespace Urn

open Filter Lantern

variable {n : Profile b.u I}
    {u : Urn R b B w} {t : Urn R b B v} {V : Set I}

lemma via_hatch (a : BrushAll ∅ w v) (hp : P.Safe)
    {f : Fringe b} {A D : OTb b I} {N : OTb f.top I} (F : f.Fan x A N D)
    (L : Rig.Hatch f.fiber (u.wire D) (u.rig hp D)
      (peek R B w D P) (F.inward R B w .nil))
    (R' : Rig.Hatch f.fiber (t.wire D) (t.rig hp D)
      (peek R B v D P) (F.inward R B v .nil))
    (k : (u.rig hp D).Lift (t.rig hp D) ((openOn_empty R B _).arrow a D)) :
    (u.rig Panel.safe_nil D).Lift (t.rig Panel.safe_nil D)
      ((openOn_empty R B _).arrow a D) :=
  L.test f.fits R' k ((openOn_empty R B _).step (openOn_empty R B _) a _).symm
    ⟨_, (openOn_empty R B _).into_square f.drop F.ND a⟩

lemma Sturdy.paints_of_beacon
    (hu : u.Sturdy m) (ht : t.Sturdy n) (x : I) (hc : Lin b.u c)
    (hm : Slate c (m x)) (hn : Slate c (n x))
    {g : BrushAll ∅ w v}
    (h : ∀ s : Span b.u, Slate c s.val → u.Paints t (Panel.safe_beacon x s) g) :
    u.Paints t Panel.safe_nil g := by
  let s := torch hc (m x ⊔ n x)
  apply Paints.of_high (openOn_empty R B _)
  filter_upwards [torch_high hc x (m ⊔ n)] with D geo
  obtain ⟨f,A,N,F,wid,bnd⟩ := geo
  exact via_hatch g (Panel.safe_beacon x s) F
    (hu.wire F hc (wid.mono le_sup_left)
      ((add_le_add (add_le_add le_rfl le_sup_left) le_rfl).trans bnd))
    (ht.wire F hc (wid.mono le_sup_right)
      ((add_le_add (add_le_add le_rfl le_sup_right) le_rfl).trans bnd))
    ((h s (slate_torch hc _ (hm.sup hn))).run D)

end Urn
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
