module

public import OAI.NumberTheory.Langlands.ChartSplit

/-!
Covariantly oriented open cells.
-/

@[expose] public section
noncomputable section
open CategoryTheory


namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
variable {X Y Z U V W : Space k}

/-- An oriented open subspace. -/
structure Canvas (x : AbsOp X) (u : AbsOp U) (f : U ⟶ X) : Prop where
  openImm : OpenImm f
  chain : x.chain (flatOp f) = u
  rep : BRep (toPt X)

namespace Canvas
variable [FlatBasic k] {x : AbsOp X} {y : AbsOp Y} {u : AbsOp U} {v : AbsOp V}
  {f : U ⟶ X} {g : V ⟶ U}

lemma rep' (s : Canvas x u f) : BRep (toPt U) := s.openImm.bsmooth.rep.comp s.rep

lemma comp (s : Canvas x u f) (t : Canvas u v g) : Canvas x v (g ≫ f) where
  openImm := t.openImm.comp s.openImm
  rep := s.rep
  chain := by
    rw [← t.chain, ← s.chain,
      Op.chain_assoc _ _ _ s.rep s.openImm.bsmooth.rep t.openImm.bsmooth.rep rfl,
      flatOp_thenAs s.openImm.bsmooth.flat t.openImm.bsmooth.flat]

lemma base {p : Y ⟶ X} {p' : V ⟶ U} {f' : V ⟶ Y}
    (s : Canvas x u f) (z : Op p) (hp : BRep p)
    (r : IsPullback f' p' p f) :
    Canvas (x.chain z) (u.chain (z.base r)) f' where
  openImm := s.openImm.base r.flip
  rep := hp.comp s.rep
  chain := by
    have hf := s.openImm.bsmooth
    rw [← s.chain, ← flatOp_base hf.flat r.flip,
      Op.chain_assoc _ _ _ s.rep hp (hf.rep.base r.flip) r.w,
      Op.chain_assoc _ _ _ s.rep hf.rep (hp.base r) rfl]
    congr 1
    exact Op.interchange _ _ hf.rep hp _ _ _

lemma push {p : Y ⟶ X} {f : U ⟶ Y} {q : U ⟶ X}
    (x : AbsOp X) (hx : BRep (toPt X)) (z : Op p) (hp : BRep p)
    (hf : OpenImm f) (e : f ≫ p = q) :
    Canvas (x.chain z) (x.chain (z.thenAs (flatOp f) e)) f where
  openImm := hf
  rep := hp.comp hx
  chain := Op.chain_assoc _ _ _ hx hp hf.bsmooth.rep e

lemma box {a : Z ⟶ X} {b : Z ⟶ Y} {c : W ⟶ U} {d : W ⟶ V}
    {g : V ⟶ Y} {h : W ⟶ Z}
    (s : Canvas x u f) (t : Canvas y v g)
    (r : Rect a b) (q : Rect c d) (e : c ≫ f = h ≫ a) (e' : d ≫ g = h ≫ b) :
    Canvas (boxOp r x y) (boxOp q u v) h where
  openImm := by
    obtain ⟨P,k,l,R⟩ := obtain_pb f a
    obtain ⟨j,hk,hl⟩ := R.exists_lift c h e
    let R' := R.paste_vert r
    have u : d ≫ g = j ≫ (l ≫ b) := by rw [e',← Category.assoc,hl]
    rw [← hl]
    exact (t.openImm.base (rect_factor R'.flip q.flip u hk)).comp (s.openImm.base R)
  rep := (s.rep.base r).comp t.rep
  chain := by
    rw [← s.chain, ← t.chain]
    exact (boxOp_flat r q _ _ s.rep t.rep s.openImm.bsmooth.flat t.openImm.bsmooth.flat e e').symm

end Canvas
end OAI.NumberTheory.Langlands.AG
