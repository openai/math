import OAI.CategoryTheory.DG.MarkedSections
import OAI.CategoryTheory.DG.SubsetProbe

/-!
Compatible values of a section on elementary objects extend along binary cuts.
-/

/-! ## Refinement and induction -/

namespace OAI.CategoryTheory.BigradedDG.SectionExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false

section
open _root_.CategoryTheory Category DG

variable {J : Type*} [Category* J] [HasProjections J] {x y a b c ab bc : J}

lemma tripleCut
    {i : x ⟶ ab} {h : x ⟶ c}
    {l : x ⟶ a} {j : x ⟶ bc}
    (f : Cuts i h) (g : Cuts l j) (e : live l ⊆ live i) :
    ∃ (b : J) (p : ab ⟶ a) (q : ab ⟶ b) (r : bc ⟶ b) (s : bc ⟶ c),
      Cuts p q ∧ Cuts r s ∧
      i ≫ p = l ∧ i ≫ q = j ≫ r ∧ j ≫ s = h := by
  induction f using SubsetProbe.cutInduction
  rename_i I _ P ab c f
  induction g using P.cutCases
  rename_i a bc g
  have sub : a ⊆ ab := fun t ht =>
    (P.proj_live f.left_sub ⟨t, trivial⟩).mp
      (e ((P.proj_live g.left_sub ⟨t, trivial⟩).mpr ht))
  have sub' : c ⊆ bc := by
    intro t ht
    have : t ∈ a ∪ bc := by rw [g.union_eq]; trivial
    exact this.resolve_left fun h => Set.disjoint_left.mp f.disj (sub h) ht
  have l : DisjointUnion ab a (ab ∩ bc) := by
    refine ⟨g.disj.mono_right Set.inter_subset_right,
      Set.Subset.antisymm (Set.union_subset sub Set.inter_subset_left) ?_⟩
    intro t ht
    have : t ∈ a ∪ bc := by rw [g.union_eq]; trivial
    exact this.imp_right fun h => ⟨ht, h⟩
  have r : DisjointUnion bc (ab ∩ bc) c := by
    refine ⟨f.disj.mono_left Set.inter_subset_left,
      Set.Subset.antisymm (Set.union_subset Set.inter_subset_right sub') ?_⟩
    intro t ht
    have : t ∈ ab ∪ c := by rw [f.union_eq]; trivial
    exact this.imp_left fun h => ⟨h, ht⟩
  exact ⟨_, _, _, _, _, P.cuts l, P.cuts r, P.proj_comp _ _,
    (P.proj_comp _ _).trans (P.proj_comp _ _).symm, P.proj_comp _ _⟩

lemma vacant {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) (e : IsEmpty (Slot a)) :
    ∃ h : x = b, eqToHom h = q := by
  have t := (HasProjections.proj_inert c.fst).isEmpty_iff.mp e
  simpa using HasProjections.proj_unique (proj_id x) c.snd
    (by rw [c.compl, t, Set.compl_empty, live_id])

structure BinaryCut (x : J) where
  left : J
  right : J
  fst : x ⟶ left
  snd : x ⟶ right
  cuts : Cuts fst snd
  arity_left : arity left = 1

namespace BinaryCut

def choose (x : J) (e : arity x ≠ 0) : BinaryCut x := by
  haveI : Nonempty (Slot x) := not_isEmpty_iff.mp fun z => e (arity_eq_zero.mpr z)
  let i : Slot x := Classical.ofNonempty
  let p := ProjectionFrom.get x {i}
  let q := ProjectionFrom.get x ({i}ᶜ)
  exact ⟨_, _, p.map, q.map, ⟨p.good,
        q.good, by rw [ProjectionFrom.live_get, ProjectionFrom.live_get]⟩,
    by rw [← p.inert.ncard_live, ProjectionFrom.live_get, Set.ncard_singleton]⟩

variable (n : BinaryCut x)

lemma left_lt (e : 2 ≤ arity x) : arity n.left < arity x :=
  n.arity_left ▸ e

lemma right_lt : arity n.right < arity x := by
  have := n.cuts.arity
  have := n.arity_left
  omega

lemma sub {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    live n.fst ⊆ live p ∨ live n.fst ⊆ live q := by
  obtain ⟨s, e⟩ := Set.ncard_eq_one.mp
    ((HasProjections.proj_inert n.cuts.fst).ncard_live.trans n.arity_left)
  rw [e, c.compl, Set.singleton_subset_iff, Set.singleton_subset_iff]
  exact em _

end BinaryCut

variable (Q : ∀ {x y : J} {f : x ⟶ y}, Active f → Prop)

/-- Property can be reconstructed by cutting the target. -/
structure ExtensionCriterion : Prop where
  of_empty {x y : J} {f : x ⟶ y} (hf : Active f) :
    IsEmpty (Slot y) → Q hf
  cuts {x y a b a' b' : J} {f : x ⟶ y} {l : a ⟶ a'} {r : b ⟶ b'}
      {p : x ⟶ a} {q : x ⟶ b} {p' : y ⟶ a'} {q' : y ⟶ b'}
      (cx : Cuts p q) (cy : Cuts p' q')
      (hf : Active f) (hl : Active l) (hr : Active r)
      (el : f ≫ p' = p ≫ l) (er : f ≫ q' = q ≫ r) :
    Q hl → Q hr → Q hf

private def CompatibleOnCuts {f : x ⟶ y} (hf : Active f) : Prop :=
  ∀ {a} {p : y ⟶ a} (hp : Projects p), arity a = 1 →
    ∀ S : (PreservesSlots.id J).LiftedProjection (x := x) hf hp, Q S.active

variable {Q}

private lemma CompatibleOnCuts.smaller {f : x ⟶ y} {hf : Active f}
    (hc : CompatibleOnCuts Q hf) {p : y ⟶ a} {hp : Projects p}
    (S : (PreservesSlots.id J).LiftedProjection (x := x) hf hp) : CompatibleOnCuts Q S.active :=
  fun {_ _} hq u T => hc (proj_comp hp hq) u (S.composed T)

private lemma CompatibleOnCuts.all (g : ExtensionCriterion Q) {f : x ⟶ y} {hf : Active f}
    (hc : CompatibleOnCuts Q hf) : Q hf := by
  induction hy : arity y using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    rcases n with _ | _ | n
    · exact g.of_empty hf (arity_eq_zero.mp hy)
    · exact hc (proj_id y) hy (PreservesSlots.LiftedProjection.id _ hf)
    · have e : 2 ≤ arity y := by omega
      let n := BinaryCut.choose y (by omega)
      let S : (PreservesSlots.id J).LiftedProjection (x := x) hf n.cuts.fst := default
      let T : (PreservesSlots.id J).LiftedProjection (x := x) hf n.cuts.snd := default
      exact g.cuts (S.cuts T n.cuts) n.cuts hf S.active T.active S.w.symm T.w.symm
        (ih _ (hy ▸ n.left_lt e) (hc.smaller S) rfl)
        (ih _ (hy ▸ n.right_lt) (hc.smaller T) rfl)

lemma ExtensionCriterion.all (g : ExtensionCriterion Q) {f : x ⟶ y} (hf : Active f)
    (h : ∀ k : Slot y, ∃ (a b : J) (p : x ⟶ a) (t : a ⟶ b) (q : y ⟶ b) (ht : Active t),
      Projects q ∧ live q = {k} ∧ Projects p ∧ p ≫ t = f ≫ q ∧ Q ht) : Q hf := by
  apply CompatibleOnCuts.all g
  intro b q hq e S
  obtain ⟨k, hk⟩ := Set.ncard_eq_one.mp ((HasProjections.proj_inert hq).ncard_live.trans e)
  obtain ⟨a, c, p, t, r, ht, hr, hk', hp, eq, h⟩ := h k
  obtain ⟨rfl, he⟩ := HasProjections.proj_unique hq hr (hk.trans hk'.symm)
  obtain rfl : q = r := by simpa using he
  let T : (PreservesSlots.id J).LiftedProjection (x := x) hf hq := ⟨a, p, t, hp, ht, eq⟩
  rw [Subsingleton.elim S T]
  exact h

end

section
open _root_.CategoryTheory Category MonoidalCategory DG
open DG.TotalRepOver DG.RepLift

section Rock

variable {X Y Z : TotalRep} (r : BundledFiberH X) (s : BundledFiberH Y) (t : BundledFiberH Z)

lemma pair_at :
    (BundledFiberH.pair r s).at' = (r.at', s.at') := rfl

lemma unbraid :
    BundledFiberH.map (β_ X Y).hom (BundledFiberH.pair r s) = BundledFiberH.pair s r :=
  BundledFiberH.ext rfl (heq_of_eq (GrassmannH.arrow_braiding r.val s.val))

lemma regroup :
    BundledFiberH.map (α_ X Y Z).hom (BundledFiberH.pair (BundledFiberH.pair r s) t)
      = BundledFiberH.pair r (BundledFiberH.pair s t) :=
  BundledFiberH.ext rfl (heq_of_eq (GrassmannH.arrow_associator r.val s.val t.val))

lemma leftUnitor_unit :
    BundledFiberH.map (λ_ X).hom (BundledFiberH.pair BundledFiberH.seed r) = r :=
  BundledFiberH.ext rfl (heq_of_eq (GrassmannH.arrow_leftUnitor r.val))

lemma of_iso (f : X ⟶ Y) [IsIso f] : Function.Injective (BundledFiberH.map f) := by
  intro r s e
  simpa [← BundledFiberH.map_comp, BundledFiberH.map_id] using congrArg
    (BundledFiberH.map (inv f)) e

lemma whiskV (f : X ⟶ Z) :
    BundledFiberH.map (f ▷ Y) (BundledFiberH.pair r s) = BundledFiberH.pair
      (BundledFiberH.map f r) s := by
  rw [← tensorHom_id, BundledFiberH.map_tensor, BundledFiberH.map_id]

lemma whiskH (f : Y ⟶ Z) :
    BundledFiberH.map (X ◁ f) (BundledFiberH.pair r s) = BundledFiberH.pair r
      (BundledFiberH.map f s) := by
  rw [← id_tensorHom, BundledFiberH.map_tensor, BundledFiberH.map_id]

end Rock

variable {J : Type*} [Category* J] [HasProjections J]
  {A B : SplitDiagram J DG.DGCat} (s : Marking B) (P : SplitLift A) (φ : B ⟶ A)
  {x y a b a' b' : J} {p : x ⟶ a} {q : x ⟶ b}

abbrev BinaryCompatible := ∀ ⦃x a b : J⦄ {p : x ⟶ a} {q : x ⟶ b}
  (c : Cuts p q), FiberQuasi (P.total.split c)

@[ext] structure AdmissibleObject (x : J) where
  d : (B.obj x).Obj
  ok : s.accepts d

structure SectionValue (x : J) where
  eval : AdmissibleObject s x → BundledFiberH (P.total.obj x)
  compatible (t) : (eval t).at' = (φ.app x).obj t.d

variable {s P φ}

namespace AdmissibleObject

abbrev push {f : x ⟶ y} (hf : Active f) (t : AdmissibleObject s x) : AdmissibleObject s y :=
  ⟨_, s.map hf t.ok⟩

abbrev left (c : Cuts p q) (t : AdmissibleObject s x) : AdmissibleObject s a :=
  ⟨_, s.fst c t.ok⟩

abbrev right (c : Cuts p q) (t : AdmissibleObject s x) : AdmissibleObject s b :=
  ⟨_, s.snd c t.ok⟩

private lemma eval {D E : DG.DGCat} {f g : D ⟶ E} (e : f = g)
    (d : D.Obj) : f.obj d = g.obj d := e ▸ rfl

lemma flip (c : Cuts p q) (t : AdmissibleObject s x) :
    t.left c.flip = t.right c ∧ t.right c.flip = t.left c := by
  have e := eval (B.flip c) t.d
  exact ⟨AdmissibleObject.ext (congrArg Prod.fst e), AdmissibleObject.ext (congrArg Prod.snd e)⟩

lemma cons (c : Cuts p (𝟙 x)) (he : IsEmpty (Slot a)) (t : AdmissibleObject s x) :
    t.right c = t :=
  AdmissibleObject.ext (congrArg Prod.snd (eval (B.cons c rfl he) t.d))

lemma natural {p' : y ⟶ a'} {q' : y ⟶ b'} {f : x ⟶ y} {l : a ⟶ a'} {r : b ⟶ b'}
    (cx : Cuts p q) (cy : Cuts p' q')
    (hf : Active f) (hl : Active l) (hr : Active r)
    (el : f ≫ p' = p ≫ l) (er : f ≫ q' = q ≫ r) (t : AdmissibleObject s x) :
    (t.push hf).left cy = (t.left cx).push hl ∧
    (t.push hf).right cy = (t.right cx).push hr := by
  have e := eval (B.natural cx cy hf hl hr el er) t.d
  exact ⟨AdmissibleObject.ext (congrArg Prod.fst e), AdmissibleObject.ext (congrArg Prod.snd e)⟩

lemma refine {x a b c ab bc : J} {i : x ⟶ ab} {j : x ⟶ bc}
    {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {s' : bc ⟶ c}
    {l : x ⟶ a} {h : x ⟶ c} (d : Cuts p q) (e : Cuts r s')
    (f : Cuts i h) (g : Cuts l j) (e₁ : i ≫ p = l)
    (e₂ : i ≫ q = j ≫ r) (e₃ : j ≫ s' = h) (t : AdmissibleObject s x) :
    (t.left f).left d = t.left g ∧
    (t.left f).right d = (t.right g).left e ∧
    t.right f = (t.right g).right e := by
  have z := eval (B.coassoc d e f g e₁ e₂ e₃) t.d
  have z' := congrArg Prod.snd z
  exact ⟨AdmissibleObject.ext (congrArg Prod.fst z), AdmissibleObject.ext (congrArg Prod.fst z'),
    AdmissibleObject.ext (congrArg Prod.snd z')⟩

end AdmissibleObject

namespace SectionValue

def Part (c : Cuts p q) (m : SectionValue s P φ x)
    (l : SectionValue s P φ a) (r : SectionValue s P φ b) : Prop :=
  ∀ t, BundledFiberH.map (P.total.split c) (m.eval t) =
      BundledFiberH.pair (l.eval (t.left c)) (r.eval (t.right c))

lemma part_compatible (c : Cuts p q) (l : SectionValue s P φ a) (r : SectionValue s P φ b)
    (t : AdmissibleObject s x) :
    (P.total.split c).base.obj ((φ.app x).obj t.d)
      = (BundledFiberH.pair (l.eval (t.left c)) (r.eval (t.right c))).at' := by
  rw [pair_at, l.compatible, r.compatible]
  exact AdmissibleObject.eval (φ.split c) t.d

lemma compose (hp : BinaryCompatible P) (c : Cuts p q)
    (l : SectionValue s P φ a) (r : SectionValue s P φ b) :
    ∃ m, Part c m l r := by
  choose m hm hs using fun t => BundledFiberH.lift (hp c) _ _ (part_compatible c l r t)
  exact ⟨⟨m, hm⟩, hs⟩

def Unital (h : IsEmpty (Slot x)) (m : SectionValue s P φ x) : Prop :=
  ∀ t, BundledFiberH.map (P.total.unit h).hom (m.eval t) = BundledFiberH.seed

lemma exists_empty_marking (h : IsEmpty (Slot x)) : ∃ m : SectionValue s P φ x, Unital h m := by
  choose m hm hs using fun t : AdmissibleObject s x =>
    BundledFiberH.lift (FiberQuasi.ofIso (P.total.unit h).hom) ((φ.app x).obj t.d) BundledFiberH.seed (by rfl)
  exact ⟨⟨m, hm⟩, hs⟩

lemma flip {c : Cuts p q} {m : SectionValue s P φ x}
    {l : SectionValue s P φ a} {r : SectionValue s P φ b} (h : Part c m l r) :
    Part c.flip m r l := by
  intro t
  rw [P.total.flip c, BundledFiberH.map_comp, h, unbraid, (t.flip c).1, (t.flip c).2]

lemma cons (c : Cuts p (𝟙 x)) (m : SectionValue s P φ x) (l : SectionValue s P φ a)
    (e : IsEmpty (Slot a)) (hw : Unital e l) :
    Part c m l m := by
  intro t
  apply of_iso (((P.total.unit e).hom ▷ _) ≫ (λ_ _).hom)
  rw [← BundledFiberH.map_comp, P.total.cons_assoc c rfl e, Iso.inv_hom_id, BundledFiberH.map_id,
    BundledFiberH.map_comp, whiskV, hw, leftUnitor_unit, t.cons _ e]

/-- Diamond transports respect from g to f. -/
lemma diamond (hp : BinaryCompatible P) (m : ∀ x, SectionValue s P φ x)
    {x a b c ab bc : J} {i : x ⟶ ab} {j : x ⟶ bc}
    {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {s' : bc ⟶ c}
    {l : x ⟶ a} {h : x ⟶ c} (d : Cuts p q) (e : Cuts r s')
    (f : Cuts i h) (g : Cuts l j) (e₁ : i ≫ p = l)
    (e₂ : i ≫ q = j ≫ r) (e₃ : j ≫ s' = h)
    (ha : Part d (m ab) (m a) (m b)) (hb : Part e (m bc) (m b) (m c))
    (hg : Part g (m x) (m a) (m bc)) : Part f (m x) (m ab) (m c) := by
  intro t
  have hd : FiberQuasi (P.total.split d ▷ P.total.obj c) := by
    rw [← tensorHom_id]
    exact (hp d).tensor (FiberQuasi.ofIso _)
  apply BundledFiberH.ext_fiberQuasi (hd.comp (FiberQuasi.ofIso (α_ _ _ _).hom))
  · rw [BundledFiberH.map_at', (m x).compatible]
    exact part_compatible ..
  obtain ⟨z₁, z₂, z₃⟩ := t.refine d e f g e₁ e₂ e₃
  rw [← BundledFiberH.map_comp, P.total.coassoc d e f g e₁ e₂ e₃,
    BundledFiberH.map_comp, hg, whiskH, hb, BundledFiberH.map_comp, whiskV, ha, regroup, z₁, z₂, z₃]

private lemma induction {α : Type*} {C : α → Type*} {r : α → α → Prop} (w : WellFounded r)
    (p : (x : α) → ((y : α) → r y x → C y) → C x → Prop)
    (h : ∀ x f, ∃ z, p x f z) :
    ∃ m : ∀ x, C x, ∀ x, p x (fun y _ => m y) (m x) := by
  choose s hs using h
  refine ⟨w.fix s, fun x => ?_⟩
  conv => rhs; rw [w.fix_eq]
  exact hs ..

lemma fill (hp : BinaryCompatible P) (sing : ∀ x, arity x = 1 → SectionValue s P φ x) :
    ∃ m : ∀ x, SectionValue s P φ x,
      (∀ x h, m x = sing x h) ∧
      (∀ {x} (h : IsEmpty (Slot x)), Unital h (m x)) ∧
      (∀ {x a b} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q),
        Part c (m x) (m a) (m b)) := by
  let R (x) (f : ∀ y, arity y < arity x → SectionValue s P φ y) (z : SectionValue s P φ x) :=
    (∀ h : arity x = 1, z = sing x h) ∧
    (∀ h : IsEmpty (Slot x), Unital h z) ∧
    (∀ h : 2 ≤ arity x, ∃ n : BinaryCut x,
      Part n.cuts z (f _ (n.left_lt h)) (f _ n.right_lt))
  have step x f : ∃ z, R x f z := by
    by_cases he : IsEmpty (Slot x)
    · have := arity_eq_zero.mpr he
      obtain ⟨z, hz⟩ := exists_empty_marking (s := s) (P := P) (φ := φ) he
      exact ⟨z, by intro; omega, fun _ => hz, by intro; omega⟩
    by_cases hs : arity x = 1
    · exact ⟨sing x hs, fun _ => rfl, fun h => (he h).elim, by intro; omega⟩
    have e := mt arity_eq_zero.mp he
    let n := BinaryCut.choose x e
    obtain ⟨z, hz⟩ := compose hp n.cuts (f _ (n.left_lt (by omega))) (f _ n.right_lt)
    exact ⟨z, fun h => (hs h).elim, fun h => (he h).elim, fun _ => ⟨n, hz⟩⟩
  have w : WellFounded (fun y x : J => arity y < arity x) := (measure arity).wf
  obtain ⟨m, hm⟩ := induction w R step
  refine ⟨m, fun x => (hm x).1, fun {x} => (hm x).2.1, ?_⟩
  have vac {x a b} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) (h : arity a = 0) :
      Part c (m x) (m a) (m b) := by
    obtain ⟨rfl, rfl⟩ := vacant c (arity_eq_zero.mp h)
    exact cons c _ _ _ ((hm a).2.1 (arity_eq_zero.mp h))
  intro x
  induction x using w.induction with
  | h x ih =>
    intro a b p q c
    by_cases ha : arity a = 0
    · exact vac c ha
    by_cases hb : arity b = 0
    · exact flip (vac c.flip hb)
    have := c.arity
    obtain ⟨n, hn⟩ := (hm x).2.2 (by omega)
    have transfer {a b} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
        (sub : live n.fst ⊆ live p) (h : arity a < arity x) :
        Part c (m x) (m a) (m b) := by
      obtain ⟨_, _, _, _, _, d, e, l, r, s⟩ := tripleCut c n.cuts sub
      exact diamond hp m d e c n.cuts l r s
        (ih _ h d) (ih _ n.right_lt e) hn
    rcases n.sub c with h | h
    · exact transfer c h (by omega)
    · exact flip (transfer c.flip h (by omega))

end SectionValue

def evalSection (m : MarkedSection s P φ) {x : J} (t : AdmissibleObject s x) :
    BundledFiberH (P.total.obj x) :=
  m.get t.d t.ok

lemma evalSection_unit (m : MarkedSection s P φ) (h : IsEmpty (Slot x)) (t : AdmissibleObject s x) :
    BundledFiberH.map (P.total.unit h).hom (evalSection m t) = BundledFiberH.seed :=
  m.unit h t.d t.ok

lemma evalSection_part (m : MarkedSection s P φ) (c : Cuts p q) (t : AdmissibleObject s x) :
    BundledFiberH.map (P.total.split c) (evalSection m t) =
      BundledFiberH.pair (evalSection m (t.left c)) (evalSection m (t.right c)) :=
  m.split c t.d t.ok

lemma stretch (hp : BinaryCompatible P) (sing : ∀ x, arity x = 1 → SectionValue s P φ x) :
    ∃ m : MarkedSection s P φ, ∀ x h t, evalSection m t = (sing x h).eval t := by
  obtain ⟨m, h, u, v⟩ := SectionValue.fill hp sing
  refine ⟨{
    get := fun {x} d l => (m x).eval ⟨d, l⟩
    at' := fun {x} d l => (m x).compatible ⟨d, l⟩
    unit := fun b d l => u b ⟨d, l⟩
    split := fun c d l => v c ⟨d, l⟩
  }, fun x a t => ?_⟩
  rw [← h x a]; rfl

variable (m : MarkedSection s P φ) {f : x ⟶ y}

lemma natural_iff (hf : Active f) :
    m.NaturalAt hf ↔
      ∀ t, BundledFiberH.map (P.total.map hf) (evalSection m t) = evalSection m (t.push hf) :=
  ⟨fun h t => h t.d t.ok, fun h d l => h ⟨d, l⟩⟩

lemma evalSection_at (t : AdmissibleObject s x) :
    (evalSection m t).at' = (φ.app x).obj t.d :=
  m.at' ..

lemma push_at (hf : Active f) (t : AdmissibleObject s x) :
    (BundledFiberH.map (P.total.map hf) (evalSection m t)).at' =
      (evalSection m (t.push hf)).at' := by
  rw [BundledFiberH.map_at', evalSection_at, evalSection_at]
  exact AdmissibleObject.eval (φ.natural hf).symm t.d

lemma natural_extensionCriterion (hp : BinaryCompatible P) : ExtensionCriterion m.NaturalAt where
  of_empty hf hy := by
    rw [natural_iff]
    intro t
    apply of_iso (P.total.unit hy).hom
    rw [evalSection_unit, ← BundledFiberH.map_comp,
      P.total.unit_natural hf (hf.isEmpty hy), evalSection_unit]
  cuts cx cy hf hl hr el er := by
    rw [natural_iff, natural_iff, natural_iff]
    intro l r t
    apply BundledFiberH.ext_fiberQuasi (hp cy) (push_at m hf t)
    obtain ⟨e₁, e₂⟩ := t.natural cx cy hf hl hr el er
    rw [evalSection_part, e₁, e₂, ← BundledFiberH.map_comp,
      P.total.natural cx cy hf hl hr el er, BundledFiberH.map_comp,
      evalSection_part, BundledFiberH.map_tensor, l, r]

lemma active_extensionCriterion (hp : BinaryCompatible P) :
    ExtensionCriterion (fun hf => FiberQuasi (P.total.map hf)) where
  of_empty hf hy := by
    apply (FiberQuasi.ofIso (P.total.unit hy).hom).cancel
    rw [P.total.unit_natural hf (hf.isEmpty hy)]
    exact FiberQuasi.ofIso _
  cuts cx cy hf hl hr el er l r := by
    apply (hp cy).cancel
    rw [P.total.natural cx cy hf hl hr el er]
    exact (hp cx).comp (l.tensor r)

lemma AdmissibleObject.push_comp {z : J} {g : y ⟶ z}
    (hf : Active f) (hg : Active g) (t : AdmissibleObject s x) :
    t.push (hf.comp hg) = (t.push hf).push hg :=
  AdmissibleObject.ext (AdmissibleObject.eval (B.map_comp hf hg) t.d)

lemma natural_comp {z : J} {g : y ⟶ z} {hf : Active f} {hg : Active g} :
    m.NaturalAt hf → m.NaturalAt hg → m.NaturalAt (hf.comp hg) := by
  rw [natural_iff, natural_iff, natural_iff]
  intro hf' hg' t
  rw [P.total.map_comp hf hg, BundledFiberH.map_comp, hf', hg', AdmissibleObject.push_comp hf hg]

lemma natural_iff_after {z : J} {g : y ⟶ z} {l : x ⟶ z}
    (hf : Active f) (hg : Active g) (hl : Active l) (e : f ≫ g = l)
    (h : m.NaturalAt hg) (b : FiberQuasi (P.total.map hg)) :
    m.NaturalAt hf ↔ m.NaturalAt hl := by
  subst l
  refine ⟨fun hf' => natural_comp m hf' h, ?_⟩
  rw [natural_iff] at h
  rw [natural_iff, natural_iff]
  intro hh t
  apply BundledFiberH.ext_fiberQuasi b (push_at m hf t)
  rw [← BundledFiberH.map_comp, ← P.total.map_comp hf hg, hh, h, AdmissibleObject.push_comp hf hg]

end

open _root_.CategoryTheory Category MonoidalCategory DG
open DG.TotalRepOver DG.RepLift DG.GrassmannH

section

structure Transports {X : TotalRep} (r s : BundledFiberH X) {a b : X.base.Obj}
    (g : GrassmannHomH X.base a b) : Prop where
  src : r.at' = a
  tgt : s.at' = b
  map_eq : ∀ j : GrassmannHomH X.base r.at' s.at', HEq j g → act X.rep j r.val = s.val

variable {X Y : TotalRep}

namespace Transports

variable {r s t : BundledFiberH X} {a b c : X.base.Obj} {g : GrassmannHomH X.base a b}

lemma map_eq' {g : GrassmannHomH X.base r.at' s.at'} (h : Transports r s g) :
    act X.rep g r.val = s.val := h.map_eq _ .rfl

lemma of_map_eq {g : GrassmannHomH X.base r.at' s.at'}
    (h : act X.rep g r.val = s.val) : Transports r s g :=
  ⟨rfl, rfl, fun _ e => eq_of_heq e ▸ h⟩

lemma unique (h : Transports r s g) (h' : Transports r t g) : s = t := by
  obtain ⟨_, _⟩ := s; obtain ⟨_, _⟩ := t
  cases h.src; cases h.tgt; cases h'.tgt
  exact BundledFiberH.ext rfl (heq_of_eq (h.map_eq'.symm.trans h'.map_eq'))

lemma one (r : BundledFiberH X) (e : r.at' = a) : Transports r r (ident X.base a) := by
  cases e; exact of_map_eq (act_ident _)

lemma trans {k : GrassmannHomH X.base b c} (h : Transports r s g) (h' : Transports s t k) :
    Transports r t (k ⋄ₕ g) := by
  cases h.src; cases h.tgt; cases h'.tgt
  apply of_map_eq
  rw [act_mul, h.map_eq', h'.map_eq']

lemma heq {a' b' : X.base.Obj} {k : GrassmannHomH X.base a' b'}
    (h : Transports r s g) (w : HEq g k) (e : r.at' = a') (e' : s.at' = b') :
    Transports r s k :=
  ⟨e, e', fun j t => h.map_eq j (t.trans w.symm)⟩

lemma pair {v w : BundledFiberH Y} {a' b' : Y.base.Obj} {k : GrassmannHomH Y.base a' b'}
    (h : Transports r s g) (h' : Transports v w k) :
    Transports (BundledFiberH.pair r v) (BundledFiberH.pair s w)
      (without_expected_type tensorHom g k :
        GrassmannHomH (X.base ⊗ Y.base) (Prod.mk a a') (Prod.mk b b')) := by
  cases h.src; cases h.tgt; cases h'.src; cases h'.tgt
  apply of_map_eq
  have e := @tensorClass_act X Y r.at' v.at' s.at' w.at' g k r.val v.val
  rw [h.map_eq', h'.map_eq'] at e; exact e

lemma map (f : X ⟶ Y) (h : Transports r s g) :
    Transports (BundledFiberH.map f r) (BundledFiberH.map f s) (via f.base g) := by
  cases h.src; cases h.tgt
  apply of_map_eq
  have e := send_over_act f.hom g r.val
  rw [h.map_eq'] at e; exact e.symm

lemma pull {f : X ⟶ Y} (bh : FiberQuasi f)
    (e : r.at' = a) (e' : s.at' = b)
    {c d : Y.base.Obj} {k : GrassmannHomH Y.base c d} (w : HEq (via f.base g) k)
    (h : Transports (BundledFiberH.map f r) (BundledFiberH.map f s) k) : Transports r s g := by
  cases e; cases e'
  apply of_map_eq
  apply ((arrow_bij _).mpr (bh s.at')).injective
  exact (send_over_act f.hom g r.val).trans (h.map_eq _ w)

end Transports

end

variable {J : Type*} [Category* J] [HasProjections J] {x y z : J}

def activeMap (T : SplitDiagram J TotalRep) {f : x ⟶ y} (hf : Active f) :=
  BundledFiberH.map (T.map hf)

section
variable (T : SplitDiagram J TotalRep) {f : x ⟶ y} {g : y ⟶ z}

lemma map_eq {l : x ⟶ y} (hf : Active f) (hl : Active l) (e : f = l) :
    T.map hf = T.map hl := by subst e; rfl

lemma activeMap_after (hf : Active f) (hg : Active g) {l : x ⟶ z} (hl : Active l)
    (e : f ≫ g = l) (r : BundledFiberH (T.obj x)) :
    activeMap T hg (activeMap T hf r) = activeMap T hl r := by
  unfold activeMap
  subst l; rw [T.map_comp hf hg, BundledFiberH.map_comp]

lemma activeMap_square (hf : Active f) (hg : Active g)
    {w : J} {k : x ⟶ w} {l : w ⟶ z} (hk : Active k) (hl : Active l)
    (e : f ≫ g = k ≫ l) (r : BundledFiberH (T.obj x)) :
    activeMap T hg (activeMap T hf r) = activeMap T hl (activeMap T hk r) :=
  (activeMap_after T hf hg (hk.comp hl) e r).trans (activeMap_after T hk hl _ rfl r).symm

lemma activeMap_id (r : BundledFiberH (T.obj x)) : activeMap T (Active.id _) r = r := by
  unfold activeMap; rw [T.map_id, BundledFiberH.map_id]

def unitElement (hx : IsEmpty (Slot x)) : BundledFiberH (T.obj x) :=
  BundledFiberH.map (T.unit hx).inv BundledFiberH.seed

lemma unitElement_in (hx : IsEmpty (Slot x)) :
    BundledFiberH.map (T.unit hx).hom (unitElement T hx) = BundledFiberH.seed := by
  unfold unitElement
  rw [← BundledFiberH.map_comp, Iso.inv_hom_id, BundledFiberH.map_id]

lemma unitElement_cut (hx : IsEmpty (Slot x)) {p : y ⟶ x} (c : Cuts p (𝟙 y))
    (r : BundledFiberH (T.obj y)) :
    BundledFiberH.map (T.split c) r = BundledFiberH.pair (unitElement T hx) r := by
  apply of_iso (((T.unit hx).hom ▷ _) ≫ (λ_ _).hom)
  rw [← BundledFiberH.map_comp, T.cons_assoc c rfl hx, Iso.inv_hom_id, BundledFiberH.map_id,
    BundledFiberH.map_comp, whiskV, unitElement_in, leftUnitor_unit]

lemma activeMap_split
    {x y a b a' b' : J} {f : x ⟶ y} {l : a ⟶ a'} {r : b ⟶ b'}
    {p : x ⟶ a} {q : x ⟶ b} {p' : y ⟶ a'} {q' : y ⟶ b'}
    (cx : Cuts p q) (cy : Cuts p' q')
    (hf : Active f) (hl : Active l) (hr : Active r)
    (el : f ≫ p' = p ≫ l) (er : f ≫ q' = q ≫ r)
    (v : BundledFiberH (T.obj x)) (s : BundledFiberH (T.obj a)) (t : BundledFiberH (T.obj b))
    (e : BundledFiberH.map (T.split cx) v = BundledFiberH.pair s t) :
    BundledFiberH.map (T.split cy) (activeMap T hf v) =
      BundledFiberH.pair (activeMap T hl s) (activeMap T hr t) := by
  unfold activeMap; rw [← BundledFiberH.map_comp, T.natural cx cy hf hl hr el er, BundledFiberH.map_comp, e, BundledFiberH.map_tensor]

end

variable {A : SplitDiagram J DG.DGCat}

structure CartesianConditions (P : SplitLift A) (F : PointedCospan J) : Prop where
  cartesian : Cartesian forgetRep (P.total.map F.active)
  cocartesian : Cocartesian forgetRep (P.total.map F.pointMap_active)

abbrev inducedElement (T : SplitDiagram J TotalRep) (F : PointedCospan J) :=
  activeMap T F.pointMap_active (unitElement T F.emptyBase)

namespace CartesianConditions

variable {P : SplitLift A} {F G : PointedCospan J} (f : CartesianConditions P F)

def cartesianComparison : RepresentableLift (F.evalDiagram A) (P.rep F.src) (P.rep F.tgt) where
  stack := P.structureMaps.map F.active
  unit := (P.total.unit F.emptyBase).inv ≫ P.total.map F.pointMap_active
  point := rfl
  cartesian := f.cartesian
  cocartesian := (Cocartesian.ofIso _).comp f.cocartesian

variable {a : (F.evalDiagram A).src.Obj}

def markOfArrow (u : (F.evalDiagram A).PointedHom a) : BundledFiberH (P.total.obj F.src) :=
  ⟨a, f.cartesianComparison.classEquiv a u⟩

lemma markOfArrow_at (u : (F.evalDiagram A).PointedHom a) : (f.markOfArrow u).at' = a := rfl

lemma inducedElement_eq :
    inducedElement P.total F = (⟨(F.evalDiagram A).basepoint,
          f.cartesianComparison.universalClass⟩ : BundledFiberH (P.total.obj F.tgt)) := by
  unfold inducedElement activeMap unitElement; rw [← BundledFiberH.map_comp]
  rfl

lemma transports_markOfArrow (u : (F.evalDiagram A).PointedHom a) :
    Transports (inducedElement P.total F) (activeMap P.total F.active (f.markOfArrow u)) u := by
  rw [f.inducedElement_eq]
  apply Transports.of_map_eq
  exact (f.cartesianComparison.mapH_classEquiv u).symm

lemma recognize {r : BundledFiberH (P.total.obj F.src)} (u : (F.evalDiagram A).PointedHom a)
    (e : r.at' = a)
    (h : Transports (inducedElement P.total F) (activeMap P.total F.active r) u) :
    r = f.markOfArrow u :=
  BundledFiberH.ext_fiberQuasi (FiberQuasi.ofCartesian f.cartesian)
    (e.trans (f.markOfArrow_at u).symm) (h.unique (f.transports_markOfArrow u))

variable (g : CartesianConditions P G) (k : F.Map G)

lemma map_markOfArrow (u : (F.evalDiagram A).PointedHom a) :
    RepLift.mapH (P.total.map k.src_active) (f.cartesianComparison.classEquiv a u) =
      g.cartesianComparison.classEquiv _ ((k.evalDiagram A).send rfl u) := by
  refine f.cartesianComparison.classEquiv_natural g.cartesianComparison (k.evalDiagram A)
    (P.structureMaps.map k.src_active) (P.structureMaps.map k.tgt_active) ?_ ?_ rfl u
  · change P.total.map F.active ≫ P.total.map k.tgt_active = P.total.map k.src_active ≫
      P.total.map G.active
    rw [← P.total.map_comp, ← P.total.map_comp]
    exact map_eq _ _ _ k.arrow_comm
  · change ((P.total.unit F.emptyBase).inv ≫ P.total.map F.pointMap_active) ≫
      P.total.map k.tgt_active =
      (P.total.unit G.emptyBase).inv ≫ P.total.map G.pointMap_active
    have hb : Active k.base := .of_isEmpty F.emptyBase
    rw [assoc, ← P.total.map_comp, map_eq _ _ (hb.comp G.pointMap_active) k.point_comm,
        P.total.map_comp hb G.pointMap_active, ← assoc]
    congr 1
    rw [← cancel_mono (P.total.unit G.emptyBase).hom, assoc,
      P.total.unit_natural hb F.emptyBase G.emptyBase, Iso.inv_hom_id, Iso.inv_hom_id]

lemma map_mark_eq (u : (F.evalDiagram A).PointedHom a) {b} (v : (G.evalDiagram A).PointedHom b)
    (w : HEq ((k.evalDiagram A).send rfl u) v)
    (e : (activeMap P.total k.src_active (f.markOfArrow u)).at' = b) :
    activeMap P.total k.src_active (f.markOfArrow u) = g.markOfArrow v := by
  subst b; cases w
  exact BundledFiberH.ext rfl (heq_of_eq (f.map_markOfArrow g k u))

include f g in
lemma fiberQuasi_of_fullyFaithful (h : DGCat.QuasiFullyFaithful (A.map k.tgt_active)) :
    FiberQuasi (P.total.map k.src_active) := by
  intro a
  apply (arrow_bij _).mp
  change Function.Bijective (RepLift.mapH (a := a) (P.total.map k.src_active))
  apply (Function.Bijective.of_comp_iff _ (f.cartesianComparison.classEquiv a).bijective).mp
  rw [show RepLift.mapH (P.total.map k.src_active) ∘ (f.cartesianComparison.classEquiv a) =
    g.cartesianComparison.classEquiv _ ∘ (k.evalDiagram A).send rfl from funext (f.map_markOfArrow g k)]
  exact (g.cartesianComparison.classEquiv _).bijective.comp ((k.evalDiagram A).send_bijective h rfl)

end CartesianConditions

end

end OAI.CategoryTheory.BigradedDG.SectionExtension
