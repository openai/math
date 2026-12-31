module

public import OAI.NumberTheory.Langlands.AG.PushPull
public import OAI.NumberTheory.Langlands.AG.Expansion
import OAI.NumberTheory.Langlands.AG.Op.OverProj
public import OAI.NumberTheory.Langlands.AG.SpaceZariski

/-!
# Action of ordinary operational cohomology via an invariant map
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set _root_.CategoryTheory AG Space

open locus

variable {k : Type} [Field k]
  {X Y Z S T : Space k}
  {G : GD X} {H : GD Y}
  {p : X ⟶ Z} {q : Y ⟶ Z}

def GD.Steady (G : GD X) (p : X ⟶ Z) : Prop :=
  G.src ≫ p = G.tgt ≫ p

lemma GD.Steady.pre (h : G.Steady p) {f : Y ⟶ X} (m : GD.Map H G f) :
    H.Steady (f ≫ p) := by
  ext A a
  change p.app (f.app _) = p.app (f.app _)
  rw [← m.src, ← m.tgt]
  exact congrArg (fun r => r.app (m.arr.app a)) h

namespace EO
variable [Zariski Z]

namespace Profile

lemma exists_rest (P : Profile G S) (h : G.Steady p) :
    ∃ r, P.cover ≫ r = P.f ≫ p :=
  P.surj.exists_desc _ fun x y e =>
    congrArg (fun u => u.app ⟨(x,y),e⟩) (h.pre P.map)

def rest (P : Profile G S) (h : G.Steady p) : S ⟶ Z :=
  (P.exists_rest h).choose

@[reassoc] lemma cover_rest (P : Profile G S) (h : G.Steady p) :
    P.cover ≫ P.rest h = P.f ≫ p :=
  (P.exists_rest h).choose_spec

lemma Over.rest {P : Profile G S} {Q : Profile G T}
    {f : S ⟶ T} (o : P.Over Q f) (h : G.Steady p) :
    f ≫ Q.rest h = P.rest h := by
  obtain ⟨v,e,⟨a⟩⟩ := o
  apply P.surj.hom_ext
  rw [cover_rest, ← Category.assoc, ← e, Category.assoc, cover_rest,
    ← Category.assoc]
  ext A x
  change p.app ((v ≫ Q.f).app x) = p.app (P.f.app x)
  rw [← (a.edge x).tgt, ← (a.edge x).src]
  exact (congrArg (fun u => u.app (a.obj.app x)) h).symm

lemma post_rest (P : Profile H S) (h : G.Steady p) (h' : H.Steady q)
    {f : Y ⟶ X} (m : GD.Map H G f) (e : f ≫ p = q) :
    (P.post m).rest h = P.rest h' := by
  subst q
  exact P.surj.hom_ext (((P.post m).cover_rest h).trans (P.cover_rest h').symm)

end Profile

variable [ChowBM k] [Biv (Space k)]
  {s : Set X.Pt} {t : Set Y.Pt}
  (hs : Support G s) (h : G.Steady p)
  [BMLaws (Space k)] [CycleAPI k]

def tint (hs : Support G s) (h : G.Steady p) (r : A Z) :
    EO G s →ₗ[ℚ] EO G s where
  toFun x := mk (fun t =>
    Op.scale (A.pull (t.profile.rest h) r) (eval t x)) (by
      intro a b f o _ sq
      have e : a.profile.Over b.profile f := o
      dsimp only
      have rep := (Carries.of_closed (b.cut.closed hs.closed)).rep
      change (Op.capIn (A.pull (b.profile.rest h) r) _ (eval b x)).base sq = _
      rw [Op.capIn_base sq rep,
        base x o sq, ← A.pull_comp, e.rest]
      rfl)
  map_add' x y := ext fun t =>
    map_add (Op.scale _) (eval t x) (eval t y)
  map_smul' c x := ext fun t =>
    map_smul (Op.scale _) c (eval t x)

lemma act_tint (r : A Z) (x) (P : Profile G S) {u} (e : P.Cut s u) :
    P.act e (tint hs h r x) = Op.scale (A.pull (P.rest h) r) (P.act e x) := rfl

lemma tint_one (x) : tint hs h 1 x = x := by
  refine ext' fun {_} P _ e => ?_
  rw [act_tint, map_one, Op.scale_one (Carries.of_closed (e.closed hs.closed)).rep]

lemma tint_zero (x) : tint hs h 0 x = 0 := by
  refine ext' fun {_} P _ e => ?_
  rw [act_tint, map_zero, map_zero, map_zero]
  rfl

lemma HasDegree.tint {i j} {r : A Z} {x} (hx : HasDegree x i) (hr : r.HasDegree j) :
    HasDegree (EO.tint hs h r x) (j + i) := fun t => (hx t).capIn (hr.pull _)

lemma pull_tint {f : Y ⟶ X} (m : GD.Map H G f) (e : f ≫ p = q)
    (h' : H.Steady q)
    (a : ptMap f ⁻¹' s = t) (r : A Z) (x) :
    pull m a (tint hs h r x) =
      tint (hs.pull m a) h' r (pull m a x) := by
  refine ext' fun {_} P _ c => ?_
  rw [act_tint, Profile.act_pull, Profile.act_pull, act_tint, P.post_rest h h' m e]

lemma tint_enlarge {u} (hu : Support G u) (a : s ⊆ u) (r : A Z) (x) :
    tint hu h r (enlarge a x) = enlarge a (tint hs h r x) := by
  refine ext' fun {_} P _ c => ?_
  have d := P.cut hs.stable
  have cs := Carries.of_closed (d.closed hs.closed)
  have cu := Carries.of_closed (c.closed hu.closed)
  have pr : BProper (sub (d.mono c a)) := .of_comp cs.proper cu.rep
  rw [act_tint, act_enlarge hs hu a _ d c, act_enlarge hs hu a _ d c, act_tint]
  exact Op.scale_post pr cu.rep _ _ _

lemma pullLE_tint {f : Y ⟶ X} (m : GD.Map H G f) (e : f ≫ p = q)
    (ht : Support H t) (h' : H.Steady q)
    (a : ptMap f ⁻¹' s ⊆ t) (r : A Z) (x) :
    pullLE m a (tint hs h r x) = tint ht h' r (pullLE m a x) := by
  rw [pullLE_apply, pullLE_apply, pull_tint hs h m e h', tint_enlarge (hs.preimage m)]

lemma tint_bind {u} (hu : Support G u) {w} (hw : Support (G.restrict (incl u)) w)
    (a : w ⊆ ptMap (incl u) ⁻¹' s) (r : A Z) (x) (y) :
    tint hs h r (bind a x y) =
      bind a x (tint hw (h.pre (G.restrictMap _)) r y) := by
  refine ext' fun {T} P v c => ?_
  have d := P.cut hu.stable
  have b := (P.focus d).cut hw.stable
  have e : incl _ ≫ P.rest h = (P.focus d).rest (h.pre (G.restrictMap _)) := by
    refine ((P.over_base (incl _)).rest h).trans ?_
    exact (P.focus d).post_rest h _ (G.restrictMap _) rfl
  rw [act_tint, act_bind hs hu hw a _ c d b, act_bind hs hu hw a _ c d b, act_tint,
    ← e, A.pull_comp, SupOp.bind_apply, SupOp.bind_apply]
  have cs := Carries.of_closed (c.closed hs.closed)
  have cu := Carries.of_closed (d.closed hu.closed)
  have cw := Carries.of_closed (b.closed hw.closed)
  rw [Op.scale_post _ cs.rep, Op.scale_thenAs cw.rep cu.rep,
    Op.scale_pull cu.rep, Op.assoc _ _ _ cu.rep (.id _) cw.rep _ _ (Category.comp_id _) rfl]
  · rfl
  · exact .of_comp (cw.proper.comp cu.proper) cs.rep

end EO
end OAI.NumberTheory.Langlands.AG
