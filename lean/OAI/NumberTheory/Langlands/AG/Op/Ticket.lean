module

public import OAI.NumberTheory.Langlands.AG.Expansion
public import OAI.NumberTheory.Langlands.AG.Op.Bind

/-! # Calculus of point expansions on fibers -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Op

open Space
variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)] [ProperCancel (Space k)]
  {K : Type*} [Field K]
  {X Y Z T : Space k} {f : Y ⟶ X} {α : Op f} {φ : A T →+* K}
  {I : Type} [Fintype I]


lemma point_base (rf : BRep f) {v : Z ⟶ Y} {p : Z ⟶ T}
    {s : X ⟶ Y} {t : T ⟶ Z} {x : T ⟶ X} (r : IsPullback v p f x)
    (es : s ≫ f = 𝟙 X) (et : t ≫ p = 𝟙 T) (e : x ≫ s = t ≫ v) :
    (point s es).base r = point t et := by
  have sq : IsPullback x t s v := .of_bot
    (by rw [et,es]; exact .id_vert x) e r
  rw [point,post_base _ (rf.sec es) rf r sq et (.id_vert x),unit_base]; rfl


variable {c : I → K}

lemma Expansion.base {ψ : A X →+* K} {s : I → (X ⟶ Y)} {t : I → (T ⟶ Z)}
    {v : Z ⟶ Y} {p : Z ⟶ T} {x : T ⟶ X}
    {es : ∀ i, s i ≫ f = 𝟙 X} {et : ∀ i, t i ≫ p = 𝟙 T}
    (ha : Expansion ψ α s es c) (rf : BRep f)
    (r : IsPullback v p f x) (e : ∀ i, x ≫ s i = t i ≫ v)
    (τ : K ≃+* K) (hτ : ∀ a, φ (A.pull x a) = τ (ψ a)) :
    Expansion φ (α.base r) t et (fun i => τ (c i)) := by
  intro l hl
  have h := ha (τ.symm.toAddMonoidHom.comp (l.comp (baseₗ r).toAddMonoidHom)) (by
    intro a β
    change τ.symm (l ((scale a β).base r)) = _
    have hb : (scale a β).base r = scale (A.pull x a) (β.base r) :=
      thenAs_base a β (.id _) rf (.id_vert x) r (Category.comp_id _) r
    rw [hb,hl,hτ,map_mul,τ.symm_apply_apply]; rfl)
  apply τ.symm.injective
  refine h.trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_mul,τ.symm_apply_apply, ← point_base rf r (es i) (et i) (e i)]
  rfl

/-- Expansion of `α` after base change to `x`, as point-classes
given by the sections `y`. -/
structure Ticket (φ : A T →+* K) (α : Op f) (x : T ⟶ X)
    (y : I → (T ⟶ Y)) (c : I → K) : Prop where
  rep : BRep f
  exists_chart : ∃ (Z : Space k) (v : Z ⟶ Y) (p : Z ⟶ T)
    (r : IsPullback v p f x)
    (s : I → (T ⟶ Z)) (e : ∀ i, s i ≫ p = 𝟙 T),
    (∀ i, s i ≫ v = y i) ∧ Expansion φ (α.base r) s e c

namespace Ticket

variable {x : T ⟶ X} {y : I → (T ⟶ Y)}
  {v : Z ⟶ Y} {p : Z ⟶ T}

omit [ProperCancel (Space k)] in
lemma over (ha : Ticket φ α x y c) (i) : y i ≫ f = x := by
  obtain ⟨_,_,_,r,_,e,w,-⟩ := ha.exists_chart
  rw [← w,Category.assoc,r.w,← Category.assoc,e,Category.id_comp]

lemma expansion (ha : Ticket φ α x y c) (r : IsPullback v p f x)
    {s : I → (T ⟶ Z)} {e : ∀ i, s i ≫ p = 𝟙 T} (w : ∀ i, s i ≫ v = y i) :
    Expansion φ (α.base r) s e c := by
  obtain ⟨_,_,_,r',s',e',w',h⟩ := ha.exists_chart
  obtain ⟨b,t,eb⟩ := map_pb r r' (Category.id_comp x)
  subst v
  have hsq (i) : 𝟙 T ≫ s' i = s i ≫ b := by
    rw [Category.id_comp]
    exact r'.hom_ext (by rw [w',Category.assoc,w])
      (by rw [e',Category.assoc,t.w,Category.comp_id,e])
  have hb : Expansion φ ((α.base r').base t) s e c :=
    h.base (ha.rep.base r') t hsq (RingEquiv.refl K) (by intro a; rw [A.pull_id]; rfl)
  rw [base_base] at hb; exact hb

lemma chart (ha : Ticket φ α x y c) (r : IsPullback v p f x) :
    ∃ s : I → (T ⟶ Z), ∃ e : ∀ i, s i ≫ p = 𝟙 T,
      (∀ i, s i ≫ v = y i) ∧ Expansion φ (α.base r) s e c := by
  choose s w e using fun i => r.exists_lift (y i) (𝟙 T) (by rw [ha.over,Category.id_comp])
  exact ⟨s,e,w,ha.expansion r w⟩

lemma move (ha : Ticket φ α x y c) (a : T ⟶ T) (τ : K ≃+* K)
    (h : ∀ b, φ (A.pull a b) = τ (φ b)) :
    Ticket φ α (a ≫ x) (fun i => a ≫ y i) (fun i => τ (c i)) := by
  obtain ⟨_,_,p,r,s,e,w,d⟩ := ha.exists_chart
  obtain ⟨_,_,_,t⟩ := obtain_pb p a
  choose u g j using fun i => t.exists_lift (a ≫ s i) (𝟙 T) (by simp [e])
  refine ⟨ha.rep,_,_,_,t.paste_horiz r,u,j,
    fun i => by rw [← Category.assoc,g,Category.assoc,w],?_⟩
  rw [← base_base α r t]
  exact d.base (ha.rep.base r) t (fun i => (g i).symm) τ h

variable {U : Space k}

lemma base {u : U ⟶ X} {g : Z ⟶ U} {a : T ⟶ U}
    (ha : Ticket φ α (a ≫ u) y c) (r : IsPullback v g f u)
    {z : I → (T ⟶ Z)} (h : ∀ i, z i ≫ g = a) (e : ∀ i, z i ≫ v = y i) :
    Ticket φ (α.base r) a z c := by
  obtain ⟨_,_,_,t⟩ := obtain_pb g a
  choose s w j using fun i => t.exists_lift (z i) (𝟙 T) (by rw [h,Category.id_comp])
  refine ⟨ha.rep.base r,_,_,_,t,s,j,w,?_⟩
  rw [base_base]
  exact ha.expansion _ (fun i => by rw [← Category.assoc,w,e])

lemma post {u : Y ⟶ Z} {g : Z ⟶ X}
    (ha : Ticket φ α x y c) (pu : BProper u) (rg : BRep g) (eu : u ≫ g = f) :
    Ticket φ (α.post u eu) x (fun i => y i ≫ u) c := by
  subst f
  obtain ⟨_,v,p,r⟩ := obtain_pb g x
  obtain ⟨_,_,b,t⟩ := obtain_pb u v
  obtain ⟨s,e,w,d⟩ := ha.chart (t.paste_vert r)
  refine ⟨rg,_,_,_,r,(fun i => s i ≫ b), fun i => (Category.assoc ..).trans (e i),
    fun i => by rw [Category.assoc,← t.w,← Category.assoc,w],?_⟩
  rw [post_base _ pu rg r t rfl (t.paste_vert r)]
  exact d.post (pu.base t) (rg.base r) rfl

lemma comp {g : Z ⟶ Y} {β : Op g} {J : I → Type} [∀ i, Fintype (J i)]
    {z : ∀ i, J i → (T ⟶ Z)} {d : ∀ i, J i → K}
    (ha : Ticket φ α x y c) (rg : BRep g)
    (hb : ∀ i, Ticket φ β (y i) (z i) (d i)) :
    Ticket φ (α.thenOp β) x (fun i : Sigma J => z _ i.2) (fun i => c i.1 * d _ i.2) := by
  obtain ⟨_,v,p,r,s,e,w,h⟩ := ha.exists_chart
  obtain ⟨_,u,q,t⟩ := obtain_pb g v
  choose a j k using fun i l => t.exists_lift (z i l) (s i)
    (by rw [(hb i).over,w])
  have l (i b) : a i b ≫ q ≫ p = 𝟙 T := by rw [← Category.assoc,k,e]
  refine ⟨rg.comp ha.rep,_,_,_,t.paste_vert r,(fun i => a i.1 i.2),(fun _ => l ..),
    (fun _ => j ..),?_⟩
  rw [thenOp,thenAs_base _ _ ha.rep rg r t rfl]
  apply h.thenAs (ha.rep.base r) (rg.base t) rfl (ex := l)
  intro i
  have hm := hb i
  rw [← w i] at hm
  obtain ⟨_,_,_,P,_,_,w',d'⟩ := (hm.base t (k i) (j i)).exists_chart
  exact Expansion.fiber (rg.base t) (ha.rep.base r) rfl (e i) P d' w'

variable {V : Space k}

lemma bind {g : V ⟶ U} {h : Z ⟶ X} {a : Y ⟶ U} {b : pb g a ⟶ Z}
    {β : Op g} {J : I → Type} [∀ i, Fintype (J i)]
    {z : ∀ i, J i → (T ⟶ V)} {d : ∀ i, J i → K}
    (ha : Ticket φ α x y c) (rg : BRep g) (rh : BRep h)
    (hb : ∀ i, Ticket φ β (y i ≫ a) (z i) (d i))
    (p : BProper b) (e : b ≫ h = pb.snd _ _ ≫ f) :
    Ticket φ (Op.bind a b e α β) x
      (fun i : Sigma J => pb.lift _ _ ((hb i.1).over i.2) ≫ b)
      (fun i => c i.1 * d _ i.2) := by
  let t (i j) := pb.lift _ _ ((hb i).over j)
  have m i : Ticket φ (β.base (pb.isPullback g a)) (y i) (t i) (d i) :=
    (hb i).base _ (fun j => rfl) (fun j => rfl)
  exact (ha.comp (rg.base (pb.isPullback g a)) m).post p rh e

lemma route {a : U ⟶ X} {b : pb f a ⟶ V} {g : V ⟶ U} {t : T ⟶ U}
    (ha : Ticket φ α (t ≫ a) y c) (p : BProper b) (rg : BRep g)
    (e : b ≫ g = pb.snd _ _) :
    Ticket φ (Op.route a b e α) t (fun i => pb.lift _ _ (ha.over i) ≫ b) c :=
  (ha.base (pb.isPullback f a) (z := fun i => pb.lift _ _ (ha.over i)) (fun _ => rfl)
    (fun _ => rfl)).post p rg e

omit [ProperCancel (Space k)] in
lemma unit (φ : A T →+* K) (x : T ⟶ X) :
    Ticket φ (Op.unit X) x (fun _ : Unit => x) (fun _ => 1) := by
  refine ⟨.id _,_,_,_,.id_vert x,(fun _ => 𝟙 T),fun _ => rfl,fun _ => rfl,?_⟩
  rw [unit_base]
  exact Expansion.one φ

lemma trace (ha : Ticket φ α x y c) (pf : BProper f) (r : A Y) :
    φ (A.pull x ((α.thenAs r (Category.id_comp _)).post f (Category.comp_id _))) =
      ∑ i, c i * φ (A.pull (y i) r) := by
  obtain ⟨_,v,p,t,s,e,w,h⟩ := ha.exists_chart
  rw [A.pull_apply,post_base _ pf (.id _) _ t (Category.comp_id _) t,
    thenAs_base _ _ pf.rep (.id _) t (.id_vert v) (Category.id_comp _)]
  refine ((h.cap (pf.rep.base t) (A.pull v r)).integral (pf.base t)).trans ?_
  simp_rw [← A.pull_comp,w]

end OAI.NumberTheory.Langlands.AG.Op.Ticket
