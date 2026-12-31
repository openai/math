module

public import OAI.NumberTheory.Langlands.AG.EO.Basic
public import OAI.NumberTheory.Langlands.AG.SpaceZariski

/-!
# Invariance under full restriction
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.EO

open CategoryTheory Space

variable {k : Type} [CommRing k] {X Y Z W : Space k} {G : GD X} {s : Set X.Pt}

lemma zarFst (f : X ⟶ Z) {g : Y ⟶ Z} (h : ZarSurj g) : ZarSurj (pb.fst f g) := by
  intro A x
  refine (h (f.app x)).mono ?_
  rintro _ φ ⟨y,e⟩
  exact ⟨⟨(_, y), (f.naturality φ x).trans e.symm⟩, rfl⟩

namespace Test

def refine (t : Test G s) {v : W ⟶ t.U} (hv : ZarSurj v) : Test G s where
  space := t.space
  U := W
  cover := v ≫ t.cover
  surj := hv.comp t.surj
  f := v ≫ t.f
  map := (GD.pairMap (u := v) (g := t.cover) (f := v ≫ t.cover) (v := 𝟙 _) rfl).trans t.map
  locus := t.locus
  cart := by
    ext z
    simp only [Set.mem_preimage,ptMap_comp]
    exact Set.ext_iff.mp t.cart _

lemma over_refine (t : Test G s) {v : W ⟶ t.U} (hv : ZarSurj v) :
    (t.refine hv).Over t (𝟙 t.space) :=
  ⟨v,rfl,⟨.ofEq rfl rfl⟩⟩

variable {f : Y ⟶ X} (hf : ZarSurj f)

def lift (t : Test G s) (hf : ZarSurj f) :
    Test (G.restrict f) (ptMap f ⁻¹' s) where
  space := t.space
  U := pb t.f f
  cover := pb.fst .. ≫ t.cover
  surj := (zarFst t.f hf).comp t.surj
  f := pb.snd ..
  map := (t.refine (zarFst t.f hf)).map.lift (pb.snd ..) (pb.condition t.f f).symm
  locus := t.locus
  cart := by
    ext z
    simp only [Set.mem_preimage,ptMap_comp]
    rw [←ptMap_comp (pb.snd ..),←pb.condition,ptMap_comp]
    exact Set.ext_iff.mp t.cart _

lemma post_lift (t : Test G s) :
    ((t.lift hf).post (G.restrictMap f) rfl).Over t (𝟙 _) :=
  ⟨pb.fst ..,rfl,⟨.ofEq (pb.condition t.f f).symm rfl⟩⟩

lemma lift_post (u : Test (G.restrict f) (ptMap f ⁻¹' s)) :
    u.Over ((u.post (G.restrictMap f) rfl).lift hf) (𝟙 _) :=
  ⟨pb.lift (𝟙 _) u.f rfl,rfl,⟨.intoRestriction (.ofEq rfl rfl)⟩⟩


private theorem transform_congr {H : GD Z}
    {a a' b b' : Z ⟶ X} {A : GD.Map H G a} {A' : GD.Map H G a'} {B : GD.Map H G b}
    {B' : GD.Map H G b'} (t : GD.Transform A B)
    (e : a' = a) (e' : b' = b) (d : A'.arr = A.arr) (d' : B'.arr = B.arr) :
    Nonempty (GD.Transform A' B') := by
  subst a' b'
  refine ⟨⟨t.obj,t.edge,?_⟩⟩
  intro _ z; simpa only [d,d'] using t.natural z

lemma Over.lift {t u : Test G s} {g : t.space ⟶ u.space} (h : t.Over u g) :
    ∃ (W : Space k) (v : W ⟶ (t.lift hf).U) (hv : ZarSurj v),
      ((t.lift hf).refine hv).Over (u.lift hf) g := by
  obtain ⟨j,h,⟨a⟩⟩ := h
  let w := pb.fst t.f f ≫ j
  let v := pb.fst (w ≫ u.f) f
  have hv : ZarSurj v := zarFst _ hf
  let q := pb.lift (f:=u.f) (g:=f) (v ≫ w) (pb.snd ..) (pb.condition (w ≫ u.f) f)
  have e : q ≫ (u.lift hf).cover = (v ≫ (t.lift hf).cover) ≫ g :=
    congrArg (fun r => v ≫ pb.fst t.f f ≫ r) h
  refine ⟨_,v,hv,q,e,Nonempty.map GD.Transform.intoRestriction ?_⟩
  let p := GD.pairMap (f:=v ≫ (t.lift hf).cover) (g:=t.cover)
    (u:=v ≫ pb.fst t.f f) (v:=𝟙 _) rfl
  exact transform_congr (a.pre p)
    (congrArg (fun r => v ≫ r) (pb.condition t.f f).symm)
    (pb.condition (w ≫ u.f) f).symm rfl rfl

end Test

variable [BM (Space k)] [Biv (Space k)] {f : Y ⟶ X}

lemma pull_restrict (hf : ZarSurj f) :
    Function.Bijective
      (pull (G.restrictMap f) (s' := s) rfl) := by
  constructor
  · intro a b e
    refine ext fun t => ?_
    have z := congrArg (eval (t.lift hf)) e
    rw [eval_pull,eval_pull,
      ←base a (t.post_lift hf) (.id_horiz _),←base b (t.post_lift hf) (.id_horiz _)] at z
    rw [←Op.base_id (eval t a),←Op.base_id (eval t b)]
    exact z
  · intro a
    refine ⟨mk (fun t => eval (t.lift hf) a) ?_, ext fun u => ?_⟩
    · intro t u g h _ b
      obtain ⟨W,v,hv,e⟩ := h.lift hf
      exact (base a e b).trans
        ((base a ((t.lift hf).over_refine hv) (.id_horiz _)).symm.trans (Op.base_id _))
    · exact (Op.base_id _).symm.trans (base a (u.lift_post hf) (.id_horiz _))

lemma hasDegree_of_pull_restrict (hf : ZarSurj f) {a : EO G s} {i}
    (h : HasDegree (pull (G.restrictMap f) rfl a) i) : HasDegree a i := by
  intro t
  have z := h (t.lift hf)
  rw [eval_pull, ←base a (t.post_lift hf) (.id_horiz _)] at z
  rw [←Op.base_id (eval t a)]
  exact z

end OAI.NumberTheory.Langlands.AG.EO
