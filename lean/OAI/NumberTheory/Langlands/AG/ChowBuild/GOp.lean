module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.BMLibrary
public import OAI.NumberTheory.Langlands.AG.ChowBuild.Commute
public import OAI.NumberTheory.Langlands.AG.Weights
public import OAI.NumberTheory.Langlands.AG.ChowHomotopy

/-!
# Operations via G
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}

/-- G operation, unbundled naturality.
Although we only use it on QP tests, it is convenient to define it
on all squares. -/
def GOp (f : Y ⟶ X) :=
  ∀ ⦃T U : Space k⦄ ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃g : U ⟶ T⦄,
    IsPullback v g f u → G.all T →ₗ[ℚ] G.all U

variable {f : Y ⟶ X} {g : S ⟶ Z}

def GOp.Natural (a : GOp f) : Prop :=
  ∀ ⦃T U T' U' : Space k⦄ [QP T] [QP U] [QP T'] [QP U']
    ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃i : U ⟶ T⦄
    ⦃u' : T' ⟶ X⦄ ⦃v' : U' ⟶ Y⦄ ⦃i' : U' ⟶ T'⦄
    (s : IsPullback v i f u) (t : IsPullback v' i' f u')
    (l : T ⟶ T') (r : U ⟶ U'),
    Proper l → l ≫ u' = u → r ≫ v' = v → IsPullback r i i' l →
      ∀ x, a t (fwd l x) = fwd r (a s x)

def GOp.Commutes (a : GOp f) (b : GOp g) : Prop :=
  ∀ ⦃T U V W : Space k⦄ [QP T] [QP U] [QP V] [QP W]
    ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃i : U ⟶ T⦄
    ⦃d : T ⟶ Z⦄ ⦃e : V ⟶ S⦄ ⦃j : V ⟶ T⦄
    ⦃l : W ⟶ U⦄ ⦃r : W ⟶ V⦄
    (s : IsPullback v i f u) (t : IsPullback e j g d) (q : IsPullback l r i j) x,
    a (q.paste_horiz s) (b t x) = b (q.flip.paste_horiz t) (a s x)

variable [ChowField k] [ChowBM k] [BMLibrary k]
variable [QP X] [QP Y]

/-- Comparison of actions on ordinary tests. -/
structure Extends (α : Raw f) (a : GOp f) : Prop where
  nat : α.Natural
  act_rr ⦃T U : Space k⦄ [QP T]
    ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃i : U ⟶ T⦄
    (s : IsPullback v i f u) (z : G.all T) :
    α.act s (G.rr T z) = G.rr U (a s z)

variable [Refinement k]

lemma GOp.Natural.extends_op [ProperPE k] {a : GOp f} (h : a.Natural) :
    ∃ α : Raw f, Extends α a := by
  classical
  let γ : Raw f := fun s => if _ : QP s.T then
    (G.rr s.U).comp ((a s.pb).comp (G.rrEquiv s.T).symm.toLinearMap) else 0
  have act ⦃T U : Space k⦄ [ht : QP T] ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄ ⦃i : U ⟶ T⦄
      (s : IsPullback v i f u) (z : G.all T) : γ.act s (G.rr T z) = G.rr U (a s z) := by
    simp [Raw.act,γ,ht]
  obtain ⟨α,n,m⟩ := raw_extend (BMLaws.rep_good f) γ (by
    intro T U T' U' _ _ _ _ _ _ _ _ s t l r hl el er q x
    have := Refinement.pullback s
    have := Refinement.pullback t
    obtain ⟨x,rfl⟩ := (G.rr_bijective T).2 x
    rw [← rr_fwd hl, act, act, h s t l r hl el er q, rr_fwd]
    exact (hl.bproper.base q.flip).proper)
  exact ⟨α,n,fun _ _ _ _ _ _ s z => by rw [m,act]⟩

lemma Extends.commutes [QP Z] [QP S] {a : GOp f} {α} (ha : Extends α a)
    {b : GOp g} {β} (hb : Extends β b) (h : a.Commutes b) :
    α.Commutes β := by
  apply commute_qp ha.nat hb.nat
  intro T U V W _ _ _ _ _ _ _ _ _ _ _ _ s t l x
  obtain ⟨x,rfl⟩ := (G.rr_bijective T).2 x
  rw [ha.act_rr,hb.act_rr,ha.act_rr,hb.act_rr,h s t l]

lemma raw_ext {α β : Raw f} (ha : α.Natural) (hb : β.Natural)
    (h : ∀ (T U : Space k) [QP T] [QP U] (u : T ⟶ X) (v : U ⟶ Y)
      (g : U ⟶ T) (s : IsPullback v g f u) x, α.act s x = β.act s x) :
    α = β := by
  funext sq
  rcases sq with ⟨T,U,_,u,v,i,s⟩
  change α.act s = β.act s
  have := testAPI (k := k)
  refine LinearMap.ext fun x => ?_
  obtain ⟨W,S,_,_,a,b,u',ea,eb,e⟩ := ChowTestAPI.span u
  obtain ⟨x,rfl⟩ := (ea.bijective (.id_horiz a)).2 x
  obtain ⟨_,_,_,l⟩ := obtain_pb i a
  obtain ⟨_,_,_,t⟩ := obtain_pb f u'
  have := Refinement.pullback t
  have r := l.paste_horiz s
  rw [ha r s ea.proper rfl rfl l.w,hb r s ea.proper rfl rfl l.w]
  obtain ⟨_,q,eq⟩ := map_pb r t e.symm
  congr 1
  apply (eb.bijective q.flip).1
  rw [← ha r t eb.proper e.symm eq q.w, ← hb r t eb.proper e.symm eq q.w,h]

def GOp.part (a : GOp f) (d : ℤ) : GOp f :=
  fun _ _ _ _ _ s => gradePart (G.grading _) (G.grading _) d (a s)

namespace Extends
variable {α β : Raw f} {a b : GOp f}

lemma part (ha : Extends α a) (d : ℤ) : Extends (α.part d) (a.part d) where
  nat := ha.nat.part (BMLaws.rep_good f) d
  act_rr {T U} _ _ _ _ s x := by
    have := Refinement.pullback s
    induction x using (G.split T).inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | homog i x hx =>
      unfold GOp.part
      rw [Raw.part_act,
        (GradeLaw.split T).part _ _ _ (G.rr_grade_iff.mpr hx),
        ha.act_rr s,G.proj_rr,(G.split T).part _ _ _ hx]

lemma eq_smul (ha : Extends α a) (hb : Extends β b) (r : ℚ)
    (h : ∀ (T U : Space k) [QP T] [QP U] (u : T ⟶ X) (v : U ⟶ Y)
      (g : U ⟶ T) (s : IsPullback v g f u) x, a s x = r • b s x) :
    α = r • β := by
  refine raw_ext ha.nat ?_ ?_
  · intro _ _ _ _ _ _ _ _ _ _ _ _ s t _ _ p i j l x
    rw [Raw.smul_act, hb.nat s t p i j l x,Raw.smul_act,map_smul]
  · intro T U _ _ _ _ _ s x
    obtain ⟨x,rfl⟩ := (G.rr_bijective T).2 x
    rw [ha.act_rr,Raw.smul_act,hb.act_rr,h,map_smul]

lemma filtered (ha : Extends α a) (d : ℤ)
    (h : ∀ (T U : Space k) [QP T] [QP U] (u : T ⟶ X) (v : U ⟶ Y)
      (g : U ⟶ T) (s : IsPullback v g f u), FiltMap (G.grading T) (G.grading U) d (a s)) :
    α.Filtered d := by
  have z (i : ℤ) (hi : i < d) : α.part i = 0 := by
    simpa only [zero_smul] using (ha.part i).eq_smul ha 0 (by
      intro T U _ _ u v g s x
      rw [zero_smul,GOp.part,(h T U u v g s).part_zero (G.split T) (G.split U) hi]
      rfl)
  intro T U _ _ _ _ s
  have := BMLaws.rep_good f s
  refine filtMap_mk fun i x hx => (GradeLaw.split U).le_iff.mpr fun j hj => ?_
  have hz : (α.part (i-j)).act s x = 0 := by rw [z _ (by omega), Raw.zero_act]
  rwa [Raw.part_act,(GradeLaw.split T).part _ _ _ hx, sub_sub_cancel] at hz

end Extends
end ChowBuild
end OAI.NumberTheory.Langlands.AG
