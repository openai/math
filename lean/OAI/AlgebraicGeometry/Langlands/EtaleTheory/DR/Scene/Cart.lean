module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Scene
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Entree
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.ImageCover

/-! # Zariski reduction for de Rham excision -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Scene

open NumberTheory.Langlands

open _root_.CategoryTheory AG Cx MVI

variable {K : Type} [Field K] {Y U V W : Over (spec K)}

abbrev PB (a : W ⟶ U) (b : W ⟶ V) (c : U ⟶ Y) (d : V ⟶ Y) :=
  IsPullback a.left b.left c.left d.left

lemma PB.comm {a : W ⟶ U} {b : W ⟶ V} {c : U ⟶ Y} {d : V ⟶ Y}
    (h : PB a b c d) : a ≫ c = b ≫ d := Over.OverMorphism.ext h.w

/-- Restricting a scene by pullback. -/
structure Cart (S : Scene Y) (T : Scene U) (f : U ⟶ Y) where
  x : T.X ⟶ S.X
  b : T.B ⟶ S.B
  center : PB T.i x f S.i
  total : PB T.π b f S.π

namespace Cart

def comp {S : Scene Y} {T : Scene U} {R : Scene V} {f : U ⟶ Y} {g : V ⟶ U}
    (p : Cart S T f) (q : Cart T R g) : Cart S R (g ≫ f) where
  x := q.x ≫ p.x
  b := q.b ≫ p.b
  center := q.center.paste_vert p.center
  total := q.total.paste_vert p.total

lemma exists_cart (S : Scene Y) (f : U ⟶ Y) : ∃ T, Nonempty (Cart S T f) := by
  obtain ⟨X,i,x,hx⟩ := MVI.pull f S.i
  obtain ⟨B,π,b,hb⟩ := MVI.pull f S.π
  obtain ⟨E,j,p,h⟩ := MVI.pull π i
  exact ⟨⟨X,B,E,i,π,j,p,h⟩,⟨⟨x,b,hx,hb⟩⟩⟩

lemma get {a : W ⟶ U} {b : W ⟶ V} {c : U ⟶ Y} {d : V ⟶ Y} (h : PB a b c d)
    {Z : Over (spec K)} (i : Z ⟶ U) (j : Z ⟶ V) (w : i ≫ c = j ≫ d) :
    ∃ e : Z ⟶ W, e ≫ a = i ∧ e ≫ b = j := by
  have k : i.left ≫ c.left = j.left ≫ d.left := congrArg (fun t => t.left) w
  refine ⟨Over.homMk (h.lift _ _ k) ?_,Over.OverMorphism.ext (h.lift_fst ..),
    Over.OverMorphism.ext (h.lift_snd ..)⟩
  rw [← Over.w a,h.lift_fst_assoc,Over.w]

variable {S : Scene Y} {T : Scene U} {f : U ⟶ Y}

lemma gets (c : Cart S T f) :
    ∃ e : T.E ⟶ S.E, PB T.j e c.b S.j ∧ PB T.p e c.x S.p := by
  obtain ⟨e,h,g⟩ := get S.pb (T.j ≫ c.b) (T.p ≫ c.x) (by
    rw [Category.assoc, Category.assoc, ← c.total.comm, ← c.center.comm,
      ← Category.assoc, T.w, Category.assoc])
  have w : T.j.left ≫ c.b.left = e.left ≫ S.j.left :=
    congrArg (fun t => t.left) h.symm
  have v : T.p.left ≫ c.x.left = e.left ≫ S.p.left :=
    congrArg (fun t => t.left) g.symm
  refine ⟨e,IsPullback.of_bot ?_ w S.pb,IsPullback.of_bot ?_ v S.pb.flip⟩
  · rw [← v, ← c.total.w]
    exact T.pb.paste_vert c.center
  · rw [← w, ← c.center.w]
    exact T.pb.flip.paste_vert c.total

def e (c : Cart S T f) := (gets c).choose

lemma ej (c : Cart S T f) : PB T.j c.e c.b S.j := c.gets.choose_spec.1
lemma ep (c : Cart S T f) : PB T.p c.e c.x S.p := c.gets.choose_spec.2

def inMap (c : Cart S T f) (I) := edgeMap I f c.x c.center.comm
def outMap (c : Cart S T f) (I) := edgeMap I c.b c.e c.ej.comm

lemma comm (c : Cart S T f) (I) : Edge.Comm (S.map I) (T.map I) (c.inMap I) (c.outMap I) :=
  ⟨pull_f_sq I c.total.comm.symm,pull_f_sq I c.ep.comm.symm⟩

end Cart

section
variable {Y' U' V' W' : Over (spec K)}
  {a : U ⟶ Y} {b : V ⟶ Y} {c : W ⟶ U} {d : W ⟶ V}
  {a' : U' ⟶ Y'} {b' : V' ⟶ Y'} {c' : W' ⟶ U'}
  {y : Y' ⟶ Y} {u : U' ⟶ U} {v : V' ⟶ V} {w : W' ⟶ W}
  (h : Binary a b c d) (ha : PB u a' a y) (hb : PB v b' b y) (hc : PB w c' c u)

include h ha hb hc

lemma square_bin : ∃ d' : W' ⟶ V', w ≫ d = d' ≫ v ∧ Binary a' b' c' d' := by
  obtain ⟨d',k,l⟩ := Cart.get hb (w ≫ d) (c' ≫ a') (by
    rw [Category.assoc,Category.assoc,← PB.comm h.inter,← ha.comm,← Category.assoc,hc.comm,
      Category.assoc])
  refine ⟨d',k.symm, h.fst.base ha, h.snd.base hb, ?_, ?_⟩
  · intro x
    rw [ha.flip.range_ptMap,hb.flip.range_ptMap]
    exact h.cover _
  · have K' : d'.left ≫ v.left = w.left ≫ d.left := congrArg (fun t => t.left) k
    refine IsPullback.of_bot ?_ (congrArg (fun t => t.left) l.symm) hb.flip
    rw [K',← ha.w]
    exact hc.flip.paste_vert h.inter

lemma pair_bin [Entree] (I : Band) :
    ∃ D, Cx.Split (edgeMap I a a' ha.comm).rel (edgeMap I b b' hb.comm).rel
      (edgeMap I c c' hc.comm).rel D := by
  obtain ⟨d',k,g⟩ := square_bin h ha hb hc
  exact ⟨(edgeMap I d d' k).rel, Edge.split (Entree.binary I h) (Entree.binary I g)⟩
end

def locality (S : Scene Y) (I : Band) ⦃U⦄ (f : U ⟶ Y) : Prop :=
  ∀ T : Scene U, Cart S T f → T.Pass I

lemma stable [Entree] (S : Scene Y) (I) : Stable (locality S I) := by
  intro U _ _ _ f a b c d h _ _ _ _ _ ha hb hc T tt
  obtain ⟨A,⟨aa⟩⟩ := Cart.exists_cart T a
  obtain ⟨B,⟨bb⟩⟩ := Cart.exists_cart T b
  obtain ⟨C,⟨cc⟩⟩ := Cart.exists_cart A c
  obtain ⟨_,m⟩ := pair_bin h aa.center bb.center cc.center I
  obtain ⟨_,_,hb'⟩ := square_bin h aa.total bb.total cc.total
  obtain ⟨_,n⟩ := pair_bin hb' aa.ej bb.ej cc.ej I
  exact m.qi n
    (u := (T.map I).rel) (v := (A.map I).rel)
    (w := (B.map I).rel) (t := (C.map I).rel)
    ((aa.comm I).rel) ((bb.comm I).rel) ((cc.comm I).rel)
    (ha _ (tt.comp aa)) (hb _ (tt.comp bb)) (hc _ ((tt.comp aa).comp cc))

def Cart.id (S : Scene Y) : Cart S S (𝟙 Y) where
  x := 𝟙 _
  b := 𝟙 _
  center := by simp only [PB,Over.id_left]; exact IsPullback.of_vert_isIso ⟨by simp⟩
  total := by simp only [PB,Over.id_left]; exact IsPullback.of_vert_isIso ⟨by simp⟩

lemma qi_empty (I) (f : U ⟶ Y) (h : IsEmpty Y.left.Pt) : (pullChain I f).f.QI := by
  have g : IsEmpty U.left.Pt := ⟨fun x => h.false (Space.ptMap f.left x)⟩
  exact Cx.Hom.qi_of_bijective _ fun i => ⟨fun _ _ _ => (DR.empty I (X:=Y) h i).allEq _ _,
    fun _ => ⟨0,(DR.empty I (X:=U) g i).allEq _ _⟩⟩

lemma pass_empty (S : Scene Y) (I) (h : IsEmpty Y.left.Pt) : S.Pass I :=
  Edge.Map.qi (qi_empty I S.π h) (qi_empty I S.p ⟨fun x => h.false (Space.ptMap S.i.left x)⟩)

lemma locality_pass [Entree] [QcSepScheme Y.left] (S : Scene Y) (I)
    (h : ∀ y : Y.left.Pt, ∃ s, IsOpen s ∧ y ∈ s ∧
      ∀ ⦃U⦄ (f : U ⟶ Y), OpenImm f.left → IsAffine U.left →
        Set.range (Space.ptMap f.left) ⊆ s → S.locality I f) :
    S.Pass I :=
  MVI.induction _ (stable S I) (fun _ _ _ _ g T _ => pass_empty T I g) h S (Cart.id S)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Scene
