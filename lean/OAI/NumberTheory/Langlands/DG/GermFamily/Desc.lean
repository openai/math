module

public import OAI.NumberTheory.Langlands.DG.GermFamily.Cat

/-! Coordinatewise strict functors induce strict functors on germs. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.GermFamily

open Filter DGCat

variable (s : GermFamily)

theorem strict_ext {C D : DGCat} {F G : Strict C D}
    (h : ∀ x, F.obj x = G.obj x) (k : ∀ x y (f : C.hom x y), F.map f ≍ G.map f) : F = G := by
  obtain ⟨v,m,_⟩ := F
  obtain ⟨w,n,_⟩ := G
  obtain rfl : v = w := funext h
  congr
  funext x y
  exact Chain.ext fun f => eq_of_heq (k x y f)

theorem q_comp_eq {D : DGCat.{0}} (F G : Strict D s.P)
    (h : ∀ᶠ i in s.l, (s.p i).comp F = (s.p i).comp G) : s.q.comp F = s.q.comp G := by
  have obj (x) : s.q.obj (F.obj x) = s.q.obj (G.obj x) :=
    s.q_obj_eq.mpr (h.mono fun _ e => congrArg (fun H => H.obj x) e)
  refine strict_ext obj fun x y f => (s.q_heq (obj x) (obj y) (F.map f) (G.map f)).mpr
    (h.mono fun i e => ?_)
  change ((s.p i).comp F).map f ≍ ((s.p i).comp G).map f
  rw [e]

variable {D : DGCat.{0}} (F : Strict s.P D)

structure Respects : Prop where
  obj {x y} : (∀ᶠ i in s.l, (s.p i).obj x = (s.p i).obj y) → F.obj x = F.obj y
  map {x y a b} (f : s.P.hom x y) (g : s.P.hom a b)
    (ha : ∀ᶠ i in s.l, (s.p i).obj x = (s.p i).obj a)
    (hb : ∀ᶠ i in s.l, (s.p i).obj y = (s.p i).obj b) :
    (∀ᶠ i in s.l, (s.p i).map f ≍ (s.p i).map g) → F.map f ≍ F.map g

def post (h : s.Respects F) (x y) : s.V x y →ₗ[ℚ] D.hom (F.obj x) (F.obj y) :=
  s.desc F.map.val fun f g e =>
    eq_of_heq (h.map f g (.of_forall fun _ => rfl) (.of_forall fun _ => rfl)
      ((s.eq.mp e).mono fun _ => heq_of_eq))

theorem post_wt (h : s.Respects F) (x y) (f) :
    (D.hom ..).wt (s.post F h x y f) = s.post F h x y (s.wt f) := by
  obtain ⟨f,rfl⟩ := s.surj f
  change (D.hom ..).wt (F.map f) = F.map ((s.P.hom ..).wt f)
  induction f using Gr.induction with
  | pure _ _ k => rw [F.map.deg k,k,map_smul]
  | add _ _ a b => rw [map_add,map_add,a,b,map_add,map_add]

def postChain (h : s.Respects F) (x y) : Chain (s.hom x y) (D.hom (F.obj x) (F.obj y)) where
  val := s.post F h x y
  deg k := by rw [Deg,post_wt,k,map_smul]
  d f := by
    obtain ⟨f,rfl⟩ := s.surj f
    exact F.map.d f

def factor (h : s.Respects F) : Strict s.cat D where
  obj x := F.obj x.1
  map := s.postChain F h _ _
  map_id x := F.map_id _
  map_comp {x y z} g f := by
    obtain ⟨f,rfl⟩ := s.surj (x := x.1) (y := y.1) f
    obtain ⟨g,rfl⟩ := s.surj (x := y.1) (y := z.1) g
    exact F.map_comp g f

theorem factor_q (h : s.Respects F) : (s.factor F h).comp s.q = F :=
  Eq.symm (strict_ext (fun x => h.obj (s.agrees x))
    (fun x y f => h.map f (s.move f) (s.agrees x) (s.agrees y) (s.move_ok f)))

abbrev over (A : s.I → DGCat.{0}) : GermFamily := ⟨s.I,s.l,A⟩

variable {A : s.I → DGCat.{0}} (u : ∀ i, Strict (s.C i) (A i))

def actPi : Strict s.P (s.over A).P :=
  Strict.pi fun i => (u i).comp (s.p i)

theorem act_respects : s.Respects ((s.over A).q.comp (s.actPi u)) := by
  have obj {x y} (h : ∀ᶠ i in s.l, (s.p i).obj x = (s.p i).obj y) :
      (s.over A).q.obj ((s.actPi u).obj x) = (s.over A).q.obj ((s.actPi u).obj y) :=
    (s.over A).q_obj_eq.mpr (h.mono fun i => congrArg (u i).obj)
  refine ⟨obj,fun f g ha hb h => ((s.over A).q_heq (obj ha) (obj hb)
    ((s.actPi u).map f) ((s.actPi u).map g)).mpr ?_⟩
  refine ((ha.and hb).and h).mono fun i ⟨⟨a,b⟩,e⟩ => ?_
  have lem {m n p q : (s.C i).Obj} (hm : m=p) (hn : n=q)
      {t : (s.C i).hom m n} {v : (s.C i).hom p q} (h : t ≍ v) :
      (u i).map t ≍ (u i).map v := by subst p q; cases h; rfl
  exact lem a b e

def act : Strict s.cat (s.over A).cat :=
  s.factor _ (s.act_respects u)

theorem act_q : (s.act u).comp s.q = (s.over A).q.comp (s.actPi u) :=
  s.factor_q _ (s.act_respects u)

end OAI.NumberTheory.Langlands.DG.GermFamily
