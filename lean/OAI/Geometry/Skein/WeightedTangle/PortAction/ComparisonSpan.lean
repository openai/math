import OAI.CategoryTheory.StrictBar.Subdiagrams
import OAI.Geometry.Skein.WeightedTangle.PortAction.DotAction

/-!
A span of comparisons transports the dot action while preserving the degree of the dot and its
behavior under reversal.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
section
open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)
open PortShape OAI.CategoryTheory.DG _root_.CategoryTheory Category

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DGCat
  OAI.CategoryTheory.StrictBar OAI.CategoryTheory.DG.DGCat
variable {A B C : DGCat}

section

variable {y z o : A.Obj} {x x' x'' : B.Obj}

private abbrev send (f : A ⟶ B) (e : f.obj y = x) (d : f.obj z = x') :=
  Morita.CohomologyMap.ofMap (DGCat.on f e d)

private lemma send_bij {f : A ⟶ B} (w : QuasiFullyFaithful f) (e : f.obj y = x) (d : f.obj z = x') :
    Bijective (send f e d) :=
  (quasi_iff_total _).mp (w.on e d)

private lemma sent (f : A ⟶ B) (a : A.bundled.cohomology y z) :
    (quasiFunctor f).underlying.mapCohomology a = send f rfl rfl a :=
  Morita.toQuasiFunctor_cohomology (show A.bundled ⥤₀ B.bundled from f) y z a

private lemma send_mul (f : A ⟶ B) (e : f.obj y = x) (d : f.obj z = x')
    (u : f.obj o = x'') (a : A.bundled.cohomology z o) (b : A.bundled.cohomology y z) :
    send f e u (a ⋄ b) = B.bundled.underlying.mul (send f d u a) (send f e d b) := by
  subst x x' x''
  exact ((sent f _).symm.trans ((quasiFunctor f).underlying.mapCohomology_mul a b)).trans
    (congrArg₂ (fun x y => B.bundled.underlying.mul x y) (sent f a) (sent f b))

private lemma send_one (f : A ⟶ B) (e : f.obj y = x) :
    send f e e (A.bundled.underlying.one y) = B.bundled.underlying.one x := by
  subst x
  rw [← sent]
  exact (quasiFunctor f).underlying.mapCohomology_one _

end

def Central {y : A.Obj} (a : EndClass A y) : Prop :=
  ∀ b, Morita.Homogeneous 0 b → mulClass b a = mulClass a b

lemma invariant_under_reframing {y z : A.Obj} {c : EndClass A y} {d : EndClass A z}
    {x : B.Obj} {a : EndClass B x} {u : C.Obj} {b : EndClass C u}
    {f : A ⟶ B} {g : A ⟶ C} (w : QuasiFullyFaithful f) (i : MapsClass f c a) (j : MapsClass f d a)
    (k : MapsClass g c b) (h : Central b) (e : g.obj z = u) :
    MapsClass g d b := by
  obtain ⟨t, ht⟩ := (send_bij w i.obj j.obj).2 (B.bundled.underlying.one x)
  obtain ⟨s, hs⟩ := (send_bij w j.obj i.obj).2 (B.bundled.underlying.one x)
  have gt : Morita.Homogeneous 0 t :=
    (send f _ _).reflects_degree (send_bij w i.obj j.obj).1
      (ht.symm ▸ B.bundled.underlying.one_degree x)

  have ts : A.bundled.underlying.mul t s = A.bundled.underlying.one z :=
    (send_bij w j.obj j.obj).1 (by
      rw [send_mul f _ i.obj, send_one, ht, hs]
      exact Morita.cohomComp_id _)
  have de : d = A.bundled.underlying.mul (A.bundled.underlying.mul t c) s :=
    (send_bij w j.obj j.obj).1 (by
      rw [send_mul f _ i.obj, send_mul f _ i.obj, ht, hs, Morita.cohomComp_id, Morita.id_cohomComp]
      exact j.sends.trans i.sends.symm)
  refine ⟨e, ?_⟩
  have bc : send g k.obj k.obj c = b := k.sends
  change send g e e d = b
  rw [de, send_mul g _ k.obj, send_mul g _ k.obj, bc]
  have eq :
      C.bundled.underlying.mul (send g k.obj e t) b = C.bundled.underlying.mul b
        (send g k.obj e t) :=
    h _ ((send g _ _).map_degree gt)
  rw [eq, Morita.cohomComp_assoc, ← send_mul, ts, send_one]
  exact Morita.cohomComp_id _

variable {J : Type*} [Category* J] [HasProjections J] {U G F : SplitDiagram J DGCat}
  {S : ActionDiagram J} {f : S.pair ⟶ S.site} {h : Active f}
  {b : EndClass _ (insertedUnit U S)} {c : EndClass _ (insertedUnit G S)}
  {u : U ⟶ G}

lemma intertwine (actor : MapsClass (u.app _) b c)
    (keep : QuasiFullyFaithful (G.split S.cuts))
    {x y : (U.obj S.site).Obj} {z v : (G.obj S.site).Obj}
    {a : EndClass _ y} {n : EndClass _ v} (t : CategoryTheory.StrictBar.ActsBy U S h x b a)
    (e : (u.app _).obj x = z) (t' : CategoryTheory.StrictBar.ActsBy G S h z c n) :
    MapsClass (u.app _) a n := by
  have r := MapsClass.here (u.app _) a
  have k := t.naturality u e actor r
  obtain rfl : v = (u.app _).obj y := t'.obj.symm.trans k.obj
  exact k.unique keep t' ▸ r

def ActsBy (F : SplitDiagram J DGCat) (S : ActionDiagram J)
    {f : S.pair ⟶ S.site} (h : Active f) (d : EndClass _ (insertedUnit F S)) : Prop :=
  ∀ x, ∃ a : EndClass _ x, CategoryTheory.StrictBar.ActsBy F S h x d a ∧ Central a

lemma actsBy {d : EndClass _ (insertedUnit F S)}
    (w : QuasiFullyFaithful (F.split S.cuts)) (e : S.fill ≫ f = 𝟙 _)
      (g : Morita.Homogeneous (0, 2) d) :
    PortAction.ActsBy F S h d := by
  intro x
  obtain ⟨a, t⟩ := exists_actsBy_of F S w h e x d
  exact ⟨a, t, fun _ hv => ActsBy.comm w e t hv g (koszulSign_zero _)⟩

lemma preserves_dot_action {y : U ⟶ F} {d : EndClass _ (insertedUnit F S)}
    {α : A ⟶ B} {γ : A ⟶ U.obj S.site}
    {β : B ⟶ G.obj S.site} {δ : B ⟶ F.obj S.site}
    (src : α ≫ β = γ ≫ u.app _) (tgt : α ≫ δ = γ ≫ y.app _)
    (cleanU : QuasiFullyFaithful (U.split S.cuts)) (cleanG : QuasiFullyFaithful (G.split S.cuts))
    (cleanF : QuasiFullyFaithful (F.split S.cuts))
    (faithful : QuasiFullyFaithful (u.app S.site)) (fine : QuasiFullyFaithful α)
      (surj : Surjective α.obj)
    (actor : MapsClass (u.app _) b c) (actor' : MapsClass (y.app _) b d)
    (ok : PortAction.ActsBy F S h d) (x : B.Obj) (q : EndClass _ x)
    (w : CategoryTheory.StrictBar.ActsBy G S h (β.obj x) c (mapClass β rfl q)) :
    CategoryTheory.StrictBar.ActsBy F S h (δ.obj x) d (mapClass δ rfl q) := by
  obtain ⟨z, rfl⟩ := surj x
  obtain ⟨v, s, -⟩ := MapsClass.lift fine rfl q
  have sz := MapsClass.here γ v
  have bz := s.comp (MapsClass.here β q)
  rw [src] at bz
  have dz := s.comp (MapsClass.here δ q)
  rw [tgt] at dz
  obtain ⟨p, t⟩ := exists_actsBy U S cleanU h (γ.obj z) b rfl
  obtain ⟨n, tn, r⟩ := ok (δ.obj (α.obj z))
  have j := invariant_under_reframing faithful
    (intertwine actor cleanG t bz.obj w) (sz.right bz)
    (intertwine actor' cleanF t dz.obj tn) r dz.obj
  rwa [(sz.right dz).unique j]

end

open OAI.CategoryTheory.DG _root_.CategoryTheory Category OAI.CategoryTheory.StrictBar
  OAI.CategoryTheory.DG.DGCat OAI.CategoryTheory.DG.SubstitutionSystem Set Function

lemma map_congr {J : Type*} [Category* J] [HasProjections J] (F : SplitDiagram J DGCat)
    {x y : J} {f g : x ⟶ y} {h : Active f} {k : Active g} (e : f = g) :
    F.map h = F.map k := by subst g; rfl

namespace StrandInsertion
variable {C : Type*} [SubstitutionSystem C] (d : Fin 2 → C)

private abbrev projectEmpty := drop (fun _ => d 1)

variable (u : Term (nil (d 1)) (d 1))
  (v : Term (nil (d 1)) (d 0))

def weakenUnit : Term (single (d 1)) (d 0) :=
  sub v (projectEmpty d).term (projectEmpty d).apart

lemma used_weakenUnit : used (weakenUnit d v) = ∅ := by
  rw [weakenUnit, used_sub]
  exact Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨i, _⟩ => i.elim0

private lemma either (i : Fin 2) : i = 0 ∨ i = 1 := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i

def inputPair : single (d 1) ⟶ pair d where
  term := Fin.cases (weakenUnit d v) <|
    Fin.cases (var (single (d 1)) (0 : Fin 1)) (fun i => i.elim0)
  apart := by
    intro i j t h k
    have nope : t ∉ used (weakenUnit d v) := by rw [used_weakenUnit]; simp
    rcases StrandInsertion.either i with rfl|rfl
    · exact (nope h).elim
    rcases StrandInsertion.either j with rfl|rfl
    · exact (nope k).elim
    rfl

lemma inputPair_active : Active (inputPair d v) :=
  (TermContext.active_iff _).mpr fun i => ⟨(1 : Fin 2), show i ∈ used (var _ _) by
    rw [used_var]
    exact @Subsingleton.elim (Fin 1) _ _ _⟩

lemma inputPair_p : inputPair d v ≫ proj d 0 = projectEmpty d ≫ asArrow v :=
  TermContext.hom_ext fun _ => var_sub (x := pair d) (0 : Fin 2) _ (inputPair d v).apart

lemma inputPair_q : inputPair d v ≫ proj d 1 = 𝟙 _ :=
  TermContext.hom_ext fun i => by
    obtain rfl := @Subsingleton.elim (Fin 1) _ i 0
    exact var_sub (x := pair d) (1 : Fin 2) _ (inputPair d v).apart

lemma pair_ext {x : TermContext C} (a b : x ⟶ pair d)
    (h : ∀ i, a ≫ proj d i = b ≫ proj d i) : a = b :=
  TermContext.hom_ext fun i => by
    rw [← var_sub (x := pair d) i _ a.apart, ← var_sub (x := pair d) i _ b.apart]
    exact congrArg (fun t => t.term (0 : Fin 1)) (h i)

lemma inputPair_fill : asArrow u ≫ inputPair d v = asArrow v ≫ fill d u := by
  apply pair_ext
  intro i
  rw [assoc, assoc]
  rcases StrandInsertion.either i with rfl|rfl
  · have : asArrow u ≫ projectEmpty d = 𝟙 _ := TermContext.hom_ext fun j => Fin.elim0 j
    rw [inputPair_p, ← assoc, this, Category.id_comp, fill_p, Category.comp_id]
  · have : asArrow v ≫ drop d = 𝟙 _ := TermContext.hom_ext fun j => Fin.elim0 j
    rw [fill_q, ← assoc _ (drop d), this, Category.id_comp, inputPair_q, Category.comp_id]

lemma asArrow_site : Active (asArrow v) := fun i => Fin.elim0 i

variable (F : SplitDiagram (TermContext C) DGCat)
open OAI.CategoryTheory.BigradedDG.Curved (includeRight)

abbrev siteRest : (F.obj (single (d 0))).Obj :=
  (F.map (asArrow_site d v)).obj (emptyObject F (inferInstanceAs (IsEmpty (Fin 0))))

lemma split_inputPair : F.map (inputPair_active d v) ≫ F.split (actionDiagram d u).cuts =
    includeRight (siteRest d v F) _ := by
  have c : Cuts (projectEmpty d) (𝟙 _) :=
    (actionDiagram (fun _ => d 1) u).base_cuts.flip
  rw [F.natural c (actionDiagram d u).cuts (inputPair_active d v) (asArrow_site d v)
    (Active.id _) (inputPair_p d v) ((inputPair_q d v).trans (Category.comp_id _).symm),
    split_nil_left F c (actionDiagram d u).empty_slots,
    OAI.CategoryTheory.BigradedDG.Curved.includeRight_nat, F.map_id, Category.id_comp]

  rfl

lemma tapped
    {f : pair d ⟶ single (d 0)} {h : Active f}
    {x y : (F.obj (single (d 0))).Obj}
    {c : EndClass _ (insertedUnit F (actionDiagram d u))} {n : EndClass _ y}
    (e : siteRest d v F = x)
    (w : MapsClass (F.map ((inputPair_active d v).comp h)) c n) :
    CategoryTheory.StrictBar.ActsBy F (actionDiagram d u) h x c n := by
  subst x
  have eq : F.map (actionDiagram d u).active_unit ≫ F.map (inputPair_active d v) =
      F.map (asArrow_site d v) ≫ F.map (actionDiagram d u).active := by
    rw [← F.map_comp, ← F.map_comp]
    exact map_congr F (inputPair_fill d u v)
  have p : (F.map (inputPair_active d v)).obj (insertedUnit F (actionDiagram d u)) =
      (F.map (actionDiagram d u).active).obj (siteRest d v F) :=
    obj_congr eq (emptyObject F (actionDiagram d u).empty_slots)
  have s : MapsClass _ c (mapClass (F.map (inputPair_active d v)) p c) := ⟨p, rfl⟩
  refine ⟨_, s.right ?_, s.right ?_⟩
  · rw [split_inputPair]
    exact MapsClass.here _ _
  · rw [← F.map_comp]
    exact w

end StrandInsertion

section Test

variable {A B C : DGCat}
open MonoidalCategory

def InducedByFactor (fill : A ⟶ C) (split : C ⟶ A ⊗ B) (read : C ⟶ A)
    (x : A.Obj) {z : B.Obj} (d : EndClass B z) {y : A.Obj} (a : EndClass A y) : Prop :=
  ∃ r : EndClass _ (fill.obj x), MapsClass split r (MapsClass.rightEndClass x d) ∧
    MapsClass read r a

lemma inducedByFactor_eq {f g : A ⟶ C} {s t : C ⟶ A ⊗ B} {r r' : C ⟶ A}
    {z z' : B.Obj} {d : EndClass _ z} {d' : EndClass _ z'} (e : MapsClass (𝟙 _) d d')
    (i : f = g) (j : s = t) (k : r = r')
    (x : A.Obj) {y : A.Obj} (a : EndClass A y) :
    InducedByFactor f s r x d a ↔ InducedByFactor g t r' x d' a := by
  obtain rfl : z = z' := e.obj
  rw [i, j, k, e.unique (MapsClass.id _)]

lemma split_eq {J : Type*} [Category* J] [HasProjections J] (F : SplitDiagram J DGCat)
    {a b c : J} {p p' : a ⟶ b} {q q' : a ⟶ c}
    {h : Cuts p q} {h' : Cuts p' q'} (i : p = p') (j : q = q') :
    F.split h = F.split h' := by subst p' q'; rfl

end Test

open StrandInsertion
section

variable {I J : Type*} [Category* I] [Category* J]
  {C : I → Type*} [∀ i, SubstitutionSystem (C i)] [IndexedSubstitution C]
  {D : J → Type*} [∀ j, SubstitutionSystem (D j)] [IndexedSubstitution D]
  {φ : I ⥤ J}
  (p : IndexedSubstitution.Map C D φ)
  (F : SplitDiagram (TotalContext D) DGCat)

abbrev pullbackContext := p.strictOnSlots.preservesSlots.toPreservesCuts.pullObj F

variable {i : I}

abbrev contextInclusion :=
  (Grothendieck.strictOnSlots_fiberInclusion (IndexedSubstitution.indexedCat C)
      i).preservesSlots.toPreservesCuts

abbrev pullAtIndex (F : SplitDiagram (TotalContext C) DGCat) (i : I) :=
  (contextInclusion (i := i)).pullObj F

lemma scan_map {x y : TermContext (C i)}
    {f : x ⟶ y}
    {g : ((p.map i).raw.obj x) ⟶ ((p.map i).raw.obj y)}
    {h : Active f} {k : Active g} (e : (p.map i).raw.map f = g) :
    (pullAtIndex (pullbackContext p F) i).map h = (pullAtIndex F _).map k := by
  subst g
  exact map_congr F (p.change.map_fiber f)

variable (d : Fin 2 → C i)
  {u : Term (nil (d 1)) (d 1)} {f : pair d ⟶ single (d 0)}
  {v : Term (nil (p.send i (d 1))) (p.send i (d 1))}
  {g : pair (p.send i ∘ d) ⟶ single (p.send i (d 0))}
  {b : EndClass _ (insertedUnit (pullAtIndex (pullbackContext p F) i) (actionDiagram d u))}
  {c : EndClass _ (insertedUnit (pullAtIndex F _) (actionDiagram (p.send i ∘ d) v))}

lemma tracks_pullAtIndex {h : Active f} {k : Active g}
    (hv : (p.map i).term u = v) (hg : (p.map i).raw.map f = g)
    (e : MapsClass (𝟙 _) b c)
    (x : ((pullAtIndex (pullbackContext p F) i).obj (single (d 0))).Obj)
    {y : ((pullAtIndex (pullbackContext p F) i).obj (single (d 0))).Obj} (a : EndClass _ y) :
    CategoryTheory.StrictBar.ActsBy (pullAtIndex (pullbackContext p F) i)
      (actionDiagram d u) h x b a ↔
      CategoryTheory.StrictBar.ActsBy (pullAtIndex F _) (actionDiagram (p.send i ∘ d) v) k x c
        a := by
  subst v
  refine inducedByFactor_eq e (scan_map p F (raw_fill d u _)) ?_ (scan_map p F hg) x a
  exact split_eq F
    ((p.change.map_fiber (proj d 0)).trans
      (congrArg (fiberIncl D _).map (raw_proj d (p.map i) 0)))
    ((p.change.map_fiber (proj d 1)).trans
      (congrArg (fiberIncl D _).map (raw_proj d (p.map i) 1)))

end

open OAI.Algebra.BigradedComplex

variable {A B U V : DGCat}
  {a : A.Obj} {b : B.Obj}

structure ComparisonSpan (a : A.Obj) (b : B.Obj) (u : U.Obj)
    (src : A ⟶ V) (inlet : U ⟶ V) (outlet : U ⟶ B) : Prop where
  src_ff : QuasiFullyFaithful src
  inlet_ff : QuasiFullyFaithful inlet
  outlet_ff : QuasiFullyFaithful outlet
  match_in : inlet.obj u = src.obj a
  match_out : outlet.obj u = b

namespace ComparisonSpan
variable {u : U.Obj} {s : A ⟶ V} {i : U ⟶ V} {l : U ⟶ B}
  (g : ComparisonSpan a b u s i l)

def strandInsertion (g : ComparisonSpan a b u s i l) (p : EndClass A a) : EndClass U u :=
  (MapsClass.lift g.inlet_ff g.match_in (mapClass s rfl p)).exists.choose

lemma strandInsertion_in (p : EndClass A a) :
    MapsClass i (g.strandInsertion p) (mapClass s rfl p) :=
  (MapsClass.lift g.inlet_ff g.match_in (mapClass s rfl p)).exists.choose_spec

def scale (g : ComparisonSpan a b u s i l) (p : EndClass A a) : EndClass B b :=
  mapClass l g.match_out (g.strandInsertion p)

lemma strandInsertion_out (p : EndClass A a) :
    MapsClass l (g.strandInsertion p) (g.scale p) := ⟨g.match_out, rfl⟩

lemma degree {p : EndClass A a} {d : Degree} (h : CategoryTheory.BigradedDG.Morita.Homogeneous d
      p) :
    CategoryTheory.BigradedDG.Morita.Homogeneous d (g.scale p) := by
  refine (mapClass l _).map_degree ((mapClass i g.match_in).reflects_degree
    (MapsClass.bij g.inlet_ff _).1 ?_)
  rw [(g.strandInsertion_in p).sends]
  exact (mapClass s rfl).map_degree h

include g in
lemma preserves_concentratedEnd (h : ConcentratedCohomology (A.homComplex a a)) :
    ConcentratedCohomology (B.homComplex b b) :=
  (concentratedCohomology_iff g.match_out (MapsClass.bij g.outlet_ff _)).mp
    ((concentratedCohomology_iff g.match_in (MapsClass.bij g.inlet_ff _)).mpr
      ((concentratedCohomology_iff rfl (MapsClass.bij g.src_ff _)).mp h))

variable {A' B' U' V' : DGCat} {a' : A'.Obj} {b' : B'.Obj} {u' : U'.Obj}
  {s' : A' ⟶ V'} {i' : U' ⟶ V'} {l' : U' ⟶ B'}
  {f : A ⟶ A'} {k : U ⟶ U'} {r : B ⟶ B'} {t : V ⟶ V'}

lemma sends_aux {p : EndClass A a} {p' : EndClass A' a'}
    {v : V'.Obj} {x : EndClass _ v} {d : EndClass _ u'} {q : EndClass _ b'}
    (y : MapsClass s' p' x) (z : MapsClass i' d x) (w : MapsClass l' d q)
    (c : QuasiFullyFaithful i')
    (st : s ≫ t = f ≫ s')
    (it : i ≫ t = k ≫ i')
    (lr : l ≫ r = k ≫ l')
    (e : k.obj u = u') (h : MapsClass f p p') :
    MapsClass r (g.scale p) q := by
  have a := h.comp y
  rw [← st] at a
  have b := (g.strandInsertion_in p).comp ((MapsClass.here s p).right a)
  rw [it] at b
  exact (g.strandInsertion_out p).right (by rw [lr]; exact (MapsClass.left c z e b).comp w)

lemma sends (g' : ComparisonSpan a' b' u' s' i' l') {p : EndClass A a} {p' : EndClass A' a'}
    (st : s ≫ t = f ≫ s')
    (it : i ≫ t = k ≫ i')
    (lr : l ≫ r = k ≫ l')
    (e : k.obj u = u') (h : MapsClass f p p') :
    MapsClass r (g.scale p) (g'.scale p') :=
  g.sends_aux (MapsClass.here _ p') (g'.strandInsertion_in p') (g'.strandInsertion_out p')
    g'.inlet_ff st it lr e h

lemma equivariant
    {f : A ⟶ opp.obj A} {k : U ⟶ opp.obj U}
    {r : B ⟶ opp.obj B} {t : V ⟶ opp.obj V}
    {p : EndClass A a}
    (st : s ≫ t = f ≫ opp.map s)
    (it : i ≫ t = k ≫ opp.map i)
    (lr : l ≫ r = k ≫ opp.map l)
    (e : k.obj u = u) (h : MapsClass f (y := a) p p) :
    MapsClass r (y := b) (g.scale p) (g.scale p) :=
  g.sends_aux (sendOpp (MapsClass.here _ p)) (sendOpp (g.strandInsertion_in p))
    (sendOpp (g.strandInsertion_out p))
    (show QuasiFullyFaithful (opp.map i) from fun y z => g.inlet_ff z y) st it lr e h

end ComparisonSpan

end

end OAI.Geometry.Skein.WeightedTangle.PortAction
