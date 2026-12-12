import OAI.CategoryTheory.DG.CoherentSections.Restriction
import OAI.CategoryTheory.DG.SubsetProbe

/-!
Morphisms between the values of sections on complementary pieces glue by a commutative square at the
cut.
-/

/-! ## Transporting lift squares -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace CoherentSections

open MonoidalCategory BarGluing

variable {J : Type u} [Category.{v} J] [HasProjections J]
  {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
  (F : SplitDiagram J C) (Φ : C ⥤ DG.DGCat) [Φ.LaxBraided]

variable {F Φ}

structure CommSquare {A : DG.DGCat} (u v m n : BundledGrassmannHom A) : Prop where
  topLeft : m.src = u.src
  bottomLeft : m.dst = v.src
  topRight : n.src = u.dst
  bottomRight : n.dst = v.dst
  w : m.compTotal v = u.compTotal n

namespace CommSquare
variable {A B : DG.DGCat} {u v m n : BundledGrassmannHom A}

theorem identity (m : BundledGrassmannHom A) : CommSquare (.one m.src) (.one m.dst) m m :=
  ⟨rfl, rfl, rfl, rfl, by rw [BundledGrassmannHom.compTotal_one, BundledGrassmannHom.one_compTotal]⟩

theorem pushforward (p : CommSquare u v m n) (f : A ⟶ B) :
    CommSquare (u.map f) (v.map f) (m.map f) (n.map f) := by
  refine ⟨congrArg f.obj p.topLeft, congrArg f.obj p.bottomLeft, congrArg f.obj p.topRight,
      congrArg f.obj p.bottomRight, ?_⟩
  rw [← BundledGrassmannHom.map_compTotal _ p.bottomLeft, p.w,
      BundledGrassmannHom.map_compTotal _ p.topRight.symm]

theorem pair {u' v' m' n' : BundledGrassmannHom B} (p : CommSquare u v m n)
    (q : CommSquare u' v' m' n') :
    CommSquare (u.pair u') (v.pair v') (m.pair m') (n.pair n') := by
  refine ⟨Prod.ext p.topLeft q.topLeft, Prod.ext p.bottomLeft q.bottomLeft,
      Prod.ext p.topRight q.topRight,
    Prod.ext p.bottomRight q.bottomRight, ?_⟩
  rw [BundledGrassmannHom.compTotal_pair p.bottomLeft q.bottomLeft, p.w, q.w,
      BundledGrassmannHom.compTotal_pair p.topRight.symm q.topRight.symm]

theorem chain {u' v' l : BundledGrassmannHom A} (p : CommSquare u v m n)
    (q : CommSquare u' v' n l) :
    CommSquare (u.compTotal u') (v.compTotal v') m l := by
  refine ⟨p.topLeft, p.bottomLeft, q.topRight, q.bottomRight, ?_⟩
  rw [← BundledGrassmannHom.assoc p.bottomLeft (p.bottomRight.symm.trans q.bottomLeft), p.w,
    BundledGrassmannHom.assoc p.topRight.symm q.bottomLeft, q.w,
    ← BundledGrassmannHom.assoc (p.topRight.symm.trans q.topLeft) q.topRight.symm]

theorem unique {m' : BundledGrassmannHom A} (p : CommSquare u v m n) (q : CommSquare u v m' n)
    (b : Invertible v) :
    m = m' :=
  b.solve_right m m' p.bottomLeft q.bottomLeft (p.w.trans q.w.symm)

theorem fill (b : Invertible v) (tr : n.src = u.dst) (br : n.dst = v.dst) :
    ∃ m, CommSquare u v m n := by
  obtain ⟨i, p⟩ := b
  refine ⟨(u.compTotal n).compTotal i, rfl, p.at_src, tr, br, ?_⟩
  exact p.flip.cancel' _ (by simpa only [BundledGrassmannHom.compTotal_dst] using br.trans p.at_dst)

end CommSquare

variable {x : J} {T U : Section F Φ x}

structure Component (T U : Section F Φ x) {y : J} (f : x ⟶ y) where
  component : BundledGrassmannHom (dgFiber F Φ y)
  src : component.src = T.val f
  dst : component.dst = U.val f

namespace Component
variable {y a b : J} {f : x ⟶ y}

theorem blank_eq (e : IsEmpty (Slot y)) : T.val f = U.val f := by
  let i := Φ.mapIso (F.unit e)
  have r := congrArg i.inv.obj ((T.blank f e).trans (U.blank f e).symm)
  change (i.hom ≫ i.inv).obj (T.val f) = (i.hom ≫ i.inv).obj (U.val f) at r
  rw [i.hom_inv_id] at r
  exact r

def blank (e : IsEmpty (Slot y)) : Component T U f :=
  ⟨.one (T.val f), rfl, blank_eq e⟩

@[ext]
theorem ext {v w : Component T U f} (h : v.component = w.component) : v = w := by
  cases v; cases w; cases h; rfl

end Component

def CompatibleSplit {y a b : J} {f : x ⟶ y} {p : y ⟶ a} {q : y ⟶ b}
    (d : Cuts p q) (u : Component T U (f ≫ p)) (v : Component T U (f ≫ q))
    (w : Component T U f) : Prop :=
  CommSquare (T.splitIso f d) (U.splitIso f d) (w.component.map (Φ.map (F.split d)))
    (tensorArrow Φ u.component v.component)

namespace CompatibleSplit
variable {y a b : J} {f : x ⟶ y}
section
variable {p : y ⟶ a} {q : y ⟶ b}

lemma exists_compatible (h : TensorSegal F Φ) (d : Cuts p q)
    (u : Component T U (f ≫ p)) (v : Component T U (f ≫ q)) :
    ∃ w : Component T U f, CompatibleSplit d u v w := by
  have tr : (tensorArrow Φ u.component v.component).src = (T.splitIso f d).dst := by
    rw [tensorArrow_src, u.src, v.src, T.dst]
  obtain ⟨k, g⟩ :=
    CommSquare.fill (U.invertible f d) tr (by rw [tensorArrow_dst, u.dst, v.dst, U.dst])
  have tl := (g.topLeft.trans (T.src f d)).symm
  have bl := (g.bottomLeft.trans (U.src f d)).symm
  have s := (h.split d).1
  refine ⟨⟨BundledGrassmannHom.lift s _ _ k tl bl, rfl, rfl⟩, ?_⟩
  change CommSquare _ _ ((BundledGrassmannHom.lift s _ _ k tl bl).map _) _
  rw [BundledGrassmannHom.lift_map]
  exact g

variable {d : Cuts p q} {u : Component T U (f ≫ p)}
  {v : Component T U (f ≫ q)} {w w' : Component T U f}

lemma unique (h : TensorSegal F Φ) (s : CompatibleSplit d u v w) (t : CompatibleSplit d u v w') :
    w = w' :=
  Component.ext (BundledGrassmannHom.same (h.split d).1 (w.src.trans w'.src.symm)
      (w.dst.trans w'.dst.symm)
    (CommSquare.unique s t (U.invertible _ _)))

lemma flip (s : CompatibleSplit d u v w) : CompatibleSplit d.flip v u w := by
  unfold CompatibleSplit
  rw [T.flip, U.flip, F.flip, map_comp, BundledGrassmannHom.map_comp,
      ← tensorArrow_flip Φ u.component]
  exact CommSquare.pushforward s _

lemma of_w
    (e : (w.component.map (Φ.map (F.split d))).compTotal (U.splitIso f d) =
      (T.splitIso f d).compTotal (tensorArrow Φ u.component v.component)) :
    CompatibleSplit d u v w := by
  refine ⟨?_, ?_, ?_, ?_, e⟩
  · rw [BundledGrassmannHom.map_src, w.src, T.src]
  · rw [BundledGrassmannHom.map_dst, w.dst, U.src]
  · rw [tensorArrow_src, u.src, v.src, T.dst]
  · rw [tensorArrow_dst, u.dst, v.dst, U.dst]

lemma unit {e : IsEmpty (Slot a)} {d : Cuts p (𝟙 y)}
    (v : Component T U (f ≫ 𝟙 y)) (ev : w.component = v.component) :
    CompatibleSplit d (Component.blank e) v w := by
  let gate := (F.unit e).hom ▷ F.obj y
  let out := Φ.map (gate ≫ (λ_ _).hom)
  have iso : IsIso out := by unfold out gate; infer_instance
  have sw : (w.component.map (Φ.map (F.split d))).map out = w.component := by
    have eq := F.cons d rfl e
    unfold out gate
    rw [← BundledGrassmannHom.map_comp, ← map_comp, ← assoc, eq, Iso.inv_hom_id, Φ.map_id,
        BundledGrassmannHom.map_id]

  have j :
      tensorArrow Φ (.one (T.val (f ≫ p))) v.component = w.component.map (Φ.map (F.split d)) := by
    have sj : (tensorArrow Φ (.one (T.val (f ≫ p))) v.component).map out = v.component := by
      unfold out gate
      rw [map_comp, BundledGrassmannHom.map_comp, tensorArrow_right, BundledGrassmannHom.map_one,
          T.blank, tensorArrow_unit]
    have elt := congrArg (fun z => z.map (inv out)) (sj.trans (ev.symm.trans sw.symm))
    simpa only [← BundledGrassmannHom.map_comp (f := out), IsIso.hom_inv_id,
        BundledGrassmannHom.map_id] using elt
  apply of_w
  dsimp only [Component.blank]
  rw [j, T.trivialize f d e, U.trivialize f d e, compose_id, id_compose]
  · rw [BundledGrassmannHom.map_src, w.src]
  · rw [BundledGrassmannHom.map_dst, w.dst]

end
variable {w w' : Component T U f}

variable {c ab bc : J} {i : y ⟶ ab} {j : y ⟶ bc}
    {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {s : bc ⟶ c}
    {l : y ⟶ a} {k : y ⟶ c}
    {d : Cuts p q} {e : Cuts r s}
    {m : Cuts i k} {n : Cuts l j}
    {u : Component T U (f ≫ i)} {v : Component T U (f ≫ k)}
    {u₁ : Component T U ((f ≫ i) ≫ p)} {u₂ : Component T U ((f ≫ i) ≫ q)}
    {a' : Component T U (f ≫ l)} {o : Component T U (f ≫ j)}
    {b' : Component T U ((f ≫ j) ≫ r)} {c' : Component T U ((f ≫ j) ≫ s)}

lemma left_commSquare (ht : CompatibleSplit m u v w) (hu : CompatibleSplit d u₁ u₂ u) :
    CommSquare
      (splitLeft Φ (F.split d) (T.splitIso f m) (T.splitIso (f ≫ i) d) (T.val (f ≫ k)))
      (splitLeft Φ (F.split d) (U.splitIso f m) (U.splitIso (f ≫ i) d) (U.val (f ≫ k)))
      (w.component.map (Φ.map (F.split m ≫ (F.split d ▷ _) ≫ (α_ _ _ _).hom)))
      (tensorArrow Φ u₁.component (tensorArrow Φ u₂.component v.component)) := by

  rw [Φ.map_comp, Φ.map_comp, BundledGrassmannHom.map_comp, BundledGrassmannHom.map_comp,
      ← tensorArrow_coassoc]
  apply CommSquare.pushforward
  have h := CommSquare.pushforward ht (Φ.map (F.split d ▷ F.obj c))
  rw [tensorArrow_right] at h
  have g := CommSquare.identity v.component
  rw [v.src, v.dst] at g
  exact h.chain ((CommSquare.pair hu g).pushforward _)

lemma right_commSquare (ht : CompatibleSplit n a' o w) (ho : CompatibleSplit e b' c' o) :
    CommSquare
      (splitRight Φ (F.split e) (T.splitIso f n) (T.val (f ≫ l)) (T.splitIso (f ≫ j) e))
      (splitRight Φ (F.split e) (U.splitIso f n) (U.val (f ≫ l)) (U.splitIso (f ≫ j) e))
      (w.component.map (Φ.map (F.split n ≫ (F.obj a ◁ F.split e))))
      (tensorArrow Φ a'.component (tensorArrow Φ b'.component c'.component)) := by
  rw [Φ.map_comp, BundledGrassmannHom.map_comp]
  have h := CommSquare.pushforward ht (Φ.map (F.obj a ◁ F.split e))
  rw [tensorArrow_left] at h
  have g := CommSquare.identity a'.component
  rw [a'.src, a'.dst] at g
  exact h.chain ((g.pair ho).pushforward _)

lemma splitLeft_invertible :
    Invertible (splitLeft Φ (F.split d) (T.splitIso f m) (T.splitIso (f ≫ i) d)
      (T.val (f ≫ k))) := by
  apply Invertible.pushforward
  refine ((T.invertible _ _).pushforward _).compose
    (invertible_tensorArrow (T.invertible _ _) (inversePair_one _).invertible) ?_
  rw [tensorArrow_src, BundledGrassmannHom.map_dst, T.dst, tensorObj_right, T.src]; rfl

lemma reassociate
    (h : TensorSegal F Φ) (e₁ : i ≫ p = l)
    (e₂ : i ≫ q = j ≫ r) (e₃ : j ≫ s = k)
    (ha : a'.component = u₁.component) (hb : b'.component = u₂.component) (hc : c'.component =
        v.component)
    (left : CompatibleSplit m u v w) (hu : CompatibleSplit d u₁ u₂ u)
    (right : CompatibleSplit n a' o w') (ho : CompatibleSplit e b' c' o) :
    w = w' := by
  have L := left.left_commSquare hu
  have R := right.right_commSquare ho
  have rule (T : Section F Φ x) :
      splitLeft Φ (F.split d) (T.splitIso f m) (T.splitIso (f ≫ i) d) (T.val (f ≫ k)) =
      splitRight Φ (F.split e) (T.splitIso f n) (T.val (f ≫ l)) (T.splitIso (f ≫ j) e) :=
    T.coassoc f d e m n e₁ e₂ e₃
  rw [← rule T, ← rule U, ← F.coassoc d e m n e₁ e₂ e₃, ha, hb, hc] at R
  have g := CommSquare.unique L R splitLeft_invertible

  have dk : DGCat.DKEquivalence
      (Φ.map (F.split m ≫ (F.split d ▷ F.obj c) ≫ (α_ _ _ _).hom)) := by
    let := DGCat.relativeDK
    rw [Φ.map_comp, Φ.map_comp]
    change WeakEq (Φ.map (F.split m) ≫ Φ.map (F.split d ▷ F.obj c) ≫ Φ.map (α_ _ _ _).hom)
    exact WeakEq.comp (h.split m) (WeakEq.comp (h.split_right d _) (WeakEq.iso _))
  exact Component.ext (BundledGrassmannHom.same dk.1 (w.src.trans w'.src.symm)
      (w.dst.trans w'.dst.symm) g)

end CompatibleSplit

omit [Φ.LaxBraided] in
lemma TensorSegal.restrict
    {I : Type u''} [Category.{v''} I] [HasProjections I]
    {j : I ⥤ J} (g : TensorSegal F Φ) (h : PreservesCuts j) :
    TensorSegal (h.pullObj F) Φ where
  split d := g.split (h.cuts d)
  split_right d := g.split_right (h.cuts d)

namespace SubsetGluing

variable {I : Type} [Finite I]

abbrev full : SubsetIndex I := ⟨Set.univ⟩

abbrev projection (s : Set I) : full ⟶ SubsetIndex.mk s :=
  SubsetIndex.proj (Set.subset_univ s)

variable {G : SplitDiagram (SubsetIndex I) C} {T U : Section G Φ full}

abbrev At (T U : Section G Φ full) (s : Set I) := Component T U (projection s)

abbrev Compatible {a b s : Set I} (d : DisjointUnion s a b)
    (u : At T U a) (v : At T U b) (w : At T U s) :=
  CompatibleSplit (f := projection s) (SubsetIndex.cuts d) u v w

variable (L : ∀ i : I, At T U {i})

inductive Glues : ∀ {s}, At T U s → Prop
  | nil : Glues (s := ∅) (.blank SubsetIndex.empty_nil)
  | one (i) : Glues (L i)
  | more {a b s} {u : At T U a} {v : At T U b} {w : At T U s}
      (d : DisjointUnion s a b) (mix : Compatible d u v w)
      (ga : Glues u) (gb : Glues v) :
      Glues w

variable (g : TensorSegal G Φ)

omit [Finite I] in
lemma singletonSplit (i : I) {s : Set I} (m : i ∈ s) : DisjointUnion s {i} (s \ {i}) :=
  ⟨disjoint_sdiff_self_right,
    Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr m)⟩

include g in
lemma glues_exists (s : Set I) : ∃ w : At T U s, Glues L w := by
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty => exact ⟨_,.nil⟩
  | @insert i s hi _ ih =>
    have d : DisjointUnion (insert i s) {i} s :=
      ⟨Set.disjoint_singleton_left.mpr hi, Set.singleton_union⟩
    obtain ⟨u, m⟩ := ih
    obtain ⟨v, t⟩ := CompatibleSplit.exists_compatible g
      (f := projection (insert i s)) (SubsetIndex.cuts d) (L i) u
    exact ⟨v, .more d t (.one i) m⟩

include g

private lemma leftDrop {a b s : Set I} {u : At T U a} {v : At T U b} {w : At T U s}
    (m : DisjointUnion s a b) (mix : Compatible m u v w) (gb : Glues L v)
    (i : I) (ha : i ∈ a) (hs : i ∈ s)
    (ih : ∃ u₂, Glues L u₂ ∧ Compatible (singletonSplit i ha) (L i) u₂ u) :
    ∃ o, Glues L o ∧ Compatible (singletonSplit i hs) (L i) o w := by
  obtain ⟨u₂, gu, hu⟩ := ih
  have e : DisjointUnion (s \ {i}) (a \ {i}) b := by
    have h : i ∉ b := fun h => Set.disjoint_left.mp m.disj ha h
    refine ⟨m.disj.mono_left Set.sdiff_subset, ?_⟩
    rw [← m.union_eq, Set.union_sdiff_distrib,
      (Set.disjoint_singleton_right.mpr h).sdiff_eq_left]
  obtain ⟨o, ho⟩ :=
    CompatibleSplit.exists_compatible g (f := projection _) (SubsetIndex.cuts e) u₂ v
  obtain ⟨w', hw'⟩ :=
    CompatibleSplit.exists_compatible g (f := projection _) (SubsetIndex.cuts (singletonSplit i hs))
      (L i) o
  have eq : w = w' := by
    exact CompatibleSplit.reassociate (m := SubsetIndex.cuts m) (e := SubsetIndex.cuts e)
      (n := SubsetIndex.cuts (singletonSplit i hs)) (d := SubsetIndex.cuts (singletonSplit i ha))
      (u := u) (v := v) (u₁ := L i) (u₂ := u₂) (a' := L i) (b' := u₂) (c' := v)
      g rfl rfl rfl rfl rfl rfl mix hu hw' ho
  subst w'
  exact ⟨o, .more e ho gu gb, hw'⟩

lemma removeOne {s : Set I} {w : At T U s} (o : Glues L w) (i : I) (h : i ∈ s) :
    ∃ v, Glues L v ∧ Compatible (singletonSplit i h) (L i) v w := by
  induction o with
  | nil => exact h.elim
  | one j =>
    obtain rfl : i = j := h
    suffices ∀ {b : Set I} (m : DisjointUnion {i} {i} b),
        ∃ v, Glues L v ∧ Compatible m (L i) v (L i) from this _
    intro b m
    obtain rfl : b = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun _ hb =>
        Set.disjoint_left.mp m.disj (m.right_sub hb) hb)
    refine ⟨_, .nil, ?_⟩
    have t : Compatible m.flip (.blank SubsetIndex.empty_nil) (L i) (L i) :=
      CompatibleSplit.unit (e := SubsetIndex.empty_nil) (L i) rfl
    exact CompatibleSplit.flip t
  | more m mix ga gb ih jh =>
    rcases Set.mem_union .. |>.mp (m.union_eq.symm ▸ h) with hi | hi
    · exact leftDrop L g m mix gb i hi h (ih hi)
    · exact leftDrop L g m.flip (CompatibleSplit.flip mix) ga i hi h (jh hi)

lemma nil_unique {s : Set I} {w : At T U s} (o : Glues L w) (e : s = ∅) :
    w.component = .one (T.val (projection s)) := by
  induction o with
  | nil => rfl
  | one i => simp at e
  | @more a b s u v w m mix ga gb ih jh =>
    obtain rfl := e
    obtain rfl : a = ∅ := Set.Subset.antisymm m.left_sub (Set.empty_subset _)
    obtain rfl : b = ∅ := Set.Subset.antisymm m.right_sub (Set.empty_subset _)
    have eu : u = .blank SubsetIndex.empty_nil := Component.ext (ih rfl)
    rw [eu] at mix
    have t : Compatible m (.blank SubsetIndex.empty_nil) v v :=
      CompatibleSplit.unit (e := SubsetIndex.empty_nil) v rfl
    rw [CompatibleSplit.unique g mix t]
    exact jh rfl

lemma glues_unique (s : Set I) (v w : At T U s) (u : Glues L v) (o : Glues L w) :
    v = w := by
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty => exact Component.ext ((nil_unique L g u rfl).trans (nil_unique L g o rfl).symm)
  | @insert i s hi _ ih =>
    have aux (b : Set I) (hb : b = s) (v w : At T U b)
        (x : Glues L v) (y : Glues L w) : v = w := by
      subst b; exact ih _ _ x y
    obtain ⟨c, x, m⟩ := removeOne L g u i (Set.mem_insert ..)
    obtain ⟨d, y, n⟩ := removeOne L g o i (Set.mem_insert ..)
    obtain rfl := aux _ (Set.insert_sdiff_self_of_notMem hi) c d x y
    exact CompatibleSplit.unique g m n

lemma exists_hom :
    ∃ s : CoherentSections.Hom T U, ∀ i : I, s.component (projection {i}) = (L i).component := by
  choose B hb using glues_exists L g
  have mix {a b s} (m : DisjointUnion s a b) : Compatible m (B a) (B b) (B s) := by
    obtain ⟨w, mw⟩ := CompatibleSplit.exists_compatible g
      (f := projection s) (SubsetIndex.cuts m) (B a) (B b)
    exact (glues_unique L g _ _ _ (.more m mw (hb _) (hb _)) (hb _)) ▸ mw
  let s : CoherentSections.Hom T U := {
    component := fun {y} _ => (B y.val).component
    src := fun {y} _ => (B y.val).src
    dst := fun {y} _ => (B y.val).dst
    natural := by
      intro y z f l h
      obtain rfl := SubsetIndex.eq_active h
      obtain rfl : f = 𝟙 _ := Subsingleton.elim ..
      rw [G.map_id, Φ.map_id, BundledGrassmannHom.map_id]
    blank := fun {_} _ e => nil_unique L g (hb _) ((SubsetIndex.empty_iff _).mp e)
    square := fun _ c => (mix ((SubsetIndex.cuts_iff _ _).mp c)).w
  }
  exact ⟨s, fun i => congrArg Component.component (glues_unique L g _ _ _ (hb _) (.one i))⟩

end SubsetGluing

/-- A singleton projection. -/
structure UnaryProjection (x : J) extends ProjectionFrom x where
  size : arity obj = 1

namespace UnaryProjection

variable {x : J}

@[ext]
theorem ext {p q : UnaryProjection x} (e : p.toProjectionFrom = q.toProjectionFrom) : p = q := by
  cases p; cases q; cases e; rfl

def atSlot (s : Slot x) : UnaryProjection x where
  toProjectionFrom := ProjectionFrom.get x {s}
  size := by rw [← (ProjectionFrom.inert _).ncard_live, ProjectionFrom.live_get, Set.ncard_singleton]

lemma at_bijective (x : J) : Function.Bijective (atSlot (x := x)) := by
  have sp (s : Slot x) : live (atSlot s).map = {s} := ProjectionFrom.live_get _ _
  constructor
  · intro s t e
    have : ({s} : Set _) = {t} := by rw [← sp, e, sp]
    exact Set.singleton_injective this
  · intro p
    have h := p.inert.ncard_live.trans p.size
    obtain ⟨s, e⟩ := Set.ncard_eq_one.mp h
    exact ⟨s, ext (ProjectionFrom.ext ((sp s).trans e.symm))⟩

variable {I : Type} [Finite I]

def subsetProbe (P : SubsetProbe I J) (i : I) : UnaryProjection P.root where
  obj := P.obj {i}
  map := P.proj (Set.subset_univ _)
  good := P.good _
  size := by rw [P.arity_obj,Set.ncard_singleton]

theorem subsetProbe_surjective (P : SubsetProbe I J) : Function.Surjective (subsetProbe P) := by
  rintro ⟨q, n⟩
  obtain ⟨⟨a, h⟩, rfl⟩ := (P.projectionEquiv _).surjective q
  change arity (P.obj a) = 1 at n
  rw [P.arity_obj] at n
  obtain ⟨i, rfl⟩ := Set.ncard_eq_one.mp n
  exact ⟨i, rfl⟩

end UnaryProjection

variable {x : J} {T U : Section F Φ x}

lemma hom_exists (g : TensorSegal F Φ)
    (L : ∀ p : UnaryProjection x, Component T U p.map) :
    ∃ s : CoherentSections.Hom T U, ∀ p : UnaryProjection x, s.component p.map =
      (L p).component := by
  induction x using SubsetProbe.induction with
  | @step I _ P =>
    obtain ⟨s, r⟩ := SubsetGluing.exists_hom (T := T.restrict P.preservesSlots.toPreservesCuts)
      (U := U.restrict P.preservesSlots.toPreservesCuts)
      (fun i =>
        let v := L (.subsetProbe P i)
        ⟨v.component, v.src, v.dst⟩)
      (g.restrict _)
    obtain ⟨t, rfl⟩ := (Hom.restrict_bijective P.preservesSlots).surjective s
    refine ⟨t, fun p => ?_⟩
    obtain ⟨i, rfl⟩ := (UnaryProjection.subsetProbe_surjective P) p
    exact r _

theorem unary_induction
    {M : ∀ {y : J}, (x ⟶ y) → Prop}
    (single : ∀ p : UnaryProjection x, M p.map)
    (blank : ∀ {y} (p : x ⟶ y), IsEmpty (Slot y) → M p)
    (peel : ∀ {y a b} (f : x ⟶ y) {l : y ⟶ a} {r : y ⟶ b} (_ : Cuts l r),
      Projects f → arity a = 1 → M (f ≫ l) → M (f ≫ r) → M f)
    (acting : ∀ {y z} (p : x ⟶ y) (u : y ⟶ z), Projects p → Active u →
      M p → M (p ≫ u)) :
    ∀ {y} (f : x ⟶ y), M f := by
  suffices core : ∀ n, ∀ {y} (p : x ⟶ y), Projects p → arity y = n → M p by
    intro y f
    obtain ⟨a, p, u, h, e, rfl⟩ := HasProjections.factor f
    exact acting p u h e (core _ p h rfl)
  intro n
  induction n with
  | zero => intro _ p _ w; exact blank p (arity_eq_zero.mp w)
  | succ n ih =>
    intro y f hf w
    have t : Nonempty (Slot y) := by
      by_contra h; rw [arity_eq_zero.mpr (not_nonempty_iff.mp h)] at w; simp at w
    let p := UnaryProjection.atSlot t.some
    let q := ProjectionFrom.get y (live p.map)ᶜ
    have c : Cuts p.map q.map := ⟨p.good, q.good, ProjectionFrom.live_get _ _⟩
    refine peel f c hf p.size ?_ ?_
    · exact single ⟨⟨_, _, proj_comp hf p.good⟩, p.size⟩
    · exact ih _ (proj_comp hf q.good) (by
        have h := c.arity; rw [p.size] at h; omega)

lemma Hom.ext_singles (g : TensorSegal F Φ)
    (s t : CoherentSections.Hom T U) (e : ∀ p : UnaryProjection x, s.component p.map =
        t.component p.map) :
    s = t := by
  suffices h : ∀ {y} (f : x ⟶ y), s.component f = t.component f from
    Hom.ext (by funext; apply h)
  refine unary_induction (M := fun f => s.component f = t.component f) e ?_ ?_ ?_
  · intro _ p z
    rw [s.blank p z, t.blank p z]
  · intro _ _ _ f _ _ c _ _ hl hr
    apply BundledGrassmannHom.same (g.split c).1
      ((s.src f).trans (t.src f).symm)
      ((s.dst f).trans (t.dst f).symm)
    apply (U.invertible f c).solve_right
    · rw [U.src, BundledGrassmannHom.map_dst, s.dst]
    · rw [U.src, BundledGrassmannHom.map_dst, t.dst]
    · rw [s.square, t.square, hl, hr]
  · intro _ _ p u _ hu h
    rw [s.natural p hu, t.natural p hu, h]

end CoherentSections

end

end OAI.CategoryTheory.DG
