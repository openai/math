module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Exact.Amplify

/-!
# Rectangular matrices in weak windows

Diagonal transport through a shear constructs a map and comap by
any rectangular matrix. To relate these operations via the enlarged
relation, we can choose the padding size for each concrete argument;
choice independence uses witnesses to the original relation.

This shear formula also shows the synchronization property of
any two exact models.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Cell
open OAI.NumberTheory.HeckeWeil.G SlotsLA
open scoped Classical

variable {I J K L : Slots}
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {P : Slots → Type 1} [∀ I, Lattice (P I)] [∀ I, BoundedOrder (P I)]

namespace Port

def Apart (p : Port I K) (q : Port J K) : Prop :=
  ∀ i j, p.idx i ≠ q.idx j

lemma Apart.symm {p : Port I K} {q : Port J K} (h : p.Apart q) : q.Apart p :=
  fun _ _ => Ne.symm (h _ _)

lemma Apart.comp {p : Port I K} {q : Port J K} (h : p.Apart q) (a : Port L I) :
    (p.comp a).Apart q := fun _ _ => h _ _

lemma exists_apart (I J : Slots) : ∃ (K : Slots) (p : Port I K) (q : Port J K), p.Apart q := by
  obtain ⟨i⟩ := I.ne
  obtain ⟨j⟩ := J.ne
  refine ⟨Slots.two.prod (I.prod J),
    ⟨Slots.two.prod J,(false,j),
      (Equiv.prodAssoc ..).trans (Equiv.prodCongr (.refl _) (.prodComm ..))⟩,
    ⟨Slots.two.prod I,(true,i),Equiv.prodAssoc ..⟩, ?_⟩
  intro _ _ h
  exact Bool.false_ne_true (congrArg Prod.fst h)

variable (p : Port I K)

variable (V) in
def project : (K → V) →ₗ[ℚ] I → V where
  toFun y i := y (p.idx i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma project_inc (x : I → V) :
    p.project V (p.inc V x) = x := funext (p.inc_idx x)

lemma eval_inc (φ : V →ₗ[ℚ] ℚ) (x : I → V) (k : K) :
    φ (p.inc V x k) = p.inc ℚ (fun i => φ (x i)) k := by
  by_cases h : k ∈ Set.range p.idx
  · obtain ⟨_,rfl⟩ := h
    rw [inc_idx,inc_idx]
  · rw [p.inc_off _ h,p.inc_off _ h,map_zero]

variable {p} {q : Port J K}

lemma Apart.project_inc (h : p.Apart q) (x : J → V) :
    p.project V (q.inc V x) = 0 := by
  funext i
  refine q.inc_off x ?_
  rintro ⟨j,e⟩
  exact h i j e.symm

namespace Apart

variable (h : p.Apart q) (f : Route I J)

def shear (h : p.Apart q) (f : Route I J) : K.GLQ :=
  LinearEquiv.ofLinearMap
    (LinearMap.id + (q.inc ℚ).comp (f.comp (p.project ℚ)))
    (LinearMap.id - (q.inc ℚ).comp (f.comp (p.project ℚ)))
    (LinearMap.ext fun x => by simp [h.project_inc])
    (LinearMap.ext fun x => by simp [h.project_inc])

lemma expand_shear_inc (x : I → V) :
    expand V (h.shear f).toLinearMap (p.inc V x) =
      p.inc V x + q.inc V (expand V f x) := by
  funext k
  refine dual_ext fun φ => ?_
  simp only [eval_expand, Pi.add_apply, map_add, eval_inc]
  simp [shear]

lemma shear_map (B : Submodule ℚ (I → V)) :
    ((B.map (p.inc V)).map (expand V (h.shear f).toLinearMap) ⊔ Submodule.map (p.inc V) ⊤)
       ⊓ Submodule.map (q.inc V) ⊤ =
      (B.map (expand V f)).map (q.inc V) := by
  ext y
  rw [Submodule.mem_inf,Submodule.mem_sup]
  constructor
  · rintro ⟨⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,_,⟨t,-,rfl⟩,e⟩,⟨u,-,rfl⟩⟩
    exact ⟨u,⟨x,hx,by
      simpa [h.expand_shear_inc, h.symm.project_inc] using congrArg (q.project V) e⟩,rfl⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,_,⟨-x,trivial,rfl⟩,?_⟩,⟨_,trivial,rfl⟩⟩
    rw [h.expand_shear_inc,map_neg,add_comm (p.inc V x),add_neg_cancel_right]

lemma shear_comap (B : Submodule ℚ (J → V)) :
    ((Submodule.map (p.inc V) ⊤ ⊔ B.map (q.inc V)).map
      (expand V (h.shear f).symm.toLinearMap) ⊓ Submodule.map (p.inc V) ⊤) =
      (B.comap (expand V f)).map (p.inc V) := by
  ext y
  rw [Submodule.mem_inf]
  constructor
  · rintro ⟨⟨z,hz,e⟩,⟨x,-,rfl⟩⟩
    obtain ⟨_,⟨t,-,rfl⟩,_,⟨u,hu,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
    refine ⟨x,Submodule.mem_comap.mpr ?_,rfl⟩
    have : u = expand V f x := by
      have e' := congrArg (expand V (h.shear f).toLinearMap) e
      rw [expand_apply_symm, h.expand_shear_inc] at e'
      simpa [h.symm.project_inc] using congrArg (q.project V) e'
    exact this ▸ hu
  · rintro ⟨x,hx,rfl⟩
    refine ⟨⟨_,?_,expand_symm_apply (h.shear f) _⟩,⟨_,trivial,rfl⟩⟩
    rw [h.expand_shear_inc]
    apply Submodule.mem_sup.mpr
    exact ⟨_,⟨_,trivial,rfl⟩,_,⟨_,hx,rfl⟩,rfl⟩

def forward (c : Cell P) (x : P I) : P K :=
  (c.mix K (h.shear f) (p.put c x) ⊔ p.put c ⊤) ⊓ q.put c ⊤

def backward (c : Cell P) (y : P J) : P K :=
  c.mix K (h.shear f).symm (p.put c ⊤ ⊔ q.put c y) ⊓ p.put c ⊤

end Port.Apart

variable {c : Cell P}

namespace Cover
variable (w : c.Cover ⊥ ⊤ V)
variable (g : c.Corner)
variable {p : Port I K} {q : Port J K} (h : p.Apart q) (f : Route I J)

lemma rel_forward {x : P I} {B : Submodule ℚ (I → V)}
    (hx : w.rel (p.put c x) (B.map (p.inc V))) :
    w.rel (h.forward f c x) ((B.map (expand V f)).map (q.inc V)) := by
  rw [← h.shear_map]
  exact w.inf (w.sup (w.mix _ _ hx) (w.put p (w.top _))) (w.put q (w.top _))

lemma rel_backward {y : P J} {B : Submodule ℚ (J → V)}
    (hy : w.rel (q.put c y) (B.map (q.inc V))) :
    w.rel (h.backward f c y) ((B.comap (expand V f)).map (p.inc V)) := by
  rw [← h.shear_comap]
  exact w.inf (w.mix _ _ (w.sup (w.put p (w.top _)) hy)) (w.put p (w.top _))

include g

lemma amp_map (x : P I) : ∃ y, ∀ ⦃B⦄, w.Amp x B → w.Amp y (B.map (expand V f)) := by
  obtain ⟨B,b⟩ := w.witness x
  obtain ⟨K,p,q,h⟩ := Port.exists_apart I J
  obtain ⟨y,hy⟩ := w.put_fill g q (y := h.forward f c x) inf_le_right
  have yb : w.Amp y (B.map (expand V f)) := ⟨_,q,by rw [hy]; exact w.rel_forward h f (w.put p b)⟩
  use y
  rintro D ⟨L,r,d⟩
  obtain ⟨K',p',q',h'⟩ := Port.exists_apart L J
  obtain ⟨z,hz⟩ := w.put_fill g q' (y := (h'.comp r).forward f c x) inf_le_right
  have ze : z = y :=
    w.amp_uniq g ⟨_,q',by rw [hz]; exact w.rel_forward _ f (w.put _ b)⟩ yb
  exact ⟨_,q',by rw [← ze,hz]; exact w.rel_forward _ f (w.bigger d p')⟩

lemma amp_comap (x : P J) : ∃ y, ∀ ⦃B⦄, w.Amp x B → w.Amp y (B.comap (expand V f)) := by
  obtain ⟨B,b⟩ := w.witness x
  obtain ⟨K,p,q,h⟩ := Port.exists_apart J I
  obtain ⟨y,hy⟩ := w.put_fill g q (y := h.symm.backward f c x) inf_le_right
  have yb : w.Amp y (B.comap (expand V f)) := ⟨_,q,by rw [hy]; exact w.rel_backward h.symm f (w.put p b)⟩
  use y
  rintro D ⟨L,r,d⟩
  obtain ⟨K',p',q',h'⟩ := Port.exists_apart L I
  obtain ⟨z,hz⟩ := w.put_fill g q' (y := (h'.comp r).symm.backward f c x) inf_le_right
  have ze : z = y :=
    w.amp_uniq g ⟨_,q',by rw [hz]; exact w.rel_backward _ f (w.put _ b)⟩ yb
  exact ⟨_,q',by rw [← ze,hz]; exact w.rel_backward _ f (w.bigger d p')⟩

end Cover

namespace Model

/-- Every model gives in particular the Cover relation. -/
def exactCover (m : Model c) : c.Cover ⊥ ⊤ m.V where
  rel x B := m.read x = B
  total _ _ _ := ⟨_,rfl⟩
  uniq hx hy :=
    ((m.read_le _ _).mp (hx.trans hy.symm).le).antisymm
      ((m.read_le _ _).mp (hy.trans hx.symm).le)
  top := m.read_top
  bot := m.read_bot
  inf hx hy := by rw [m.read_inf,hx,hy]
  sup hx hy := by rw [m.read_sup,hx,hy]
  stack _ _ _ _ h := by rw [m.read_stack,funext h]
  perm _ _ _ _ _ h := by rw [m.read_perm,h]
  mix _ _ _ _ h := by rw [m.read_mix,h]

variable (m : Model c)
variable {p : Port I K} {q : Port J K} (h : p.Apart q) (f : Route I J)

lemma put_map (x : P I) :
    q.put c (m.map f x) = h.forward f c x :=
  m.exactCover.uniq (m.exactCover.put q (m.read_map f x))
    (m.exactCover.rel_forward h f (m.exactCover.put p rfl))

lemma put_comap (x : P J) :
    p.put c (m.comap f x) = h.backward f c x :=
  m.exactCover.uniq (m.exactCover.put p (m.read_comap f x))
    (m.exactCover.rel_backward h f (m.exactCover.put q rfl))

end Model

namespace Sync
variable {Q : Slots → Type 1} [∀ I, Lattice (Q I)] [∀ I, BoundedOrder (Q I)]
variable {d : Cell Q} {r : ∀ I, P I → Q I → Prop} (s : Sync c d r)
include s

lemma put (p : Port I K) {x y} (h : r I x y) :
    r K (p.put c x) (p.put d y) := by
  refine s.perm _ _ _ (s.stack _ _ fun i => ?_)
  unfold Slots.only
  split
  · exact h
  · exact s.bot _

lemma of_put (m : Model c) (n : Model d) (p : Port I K) {x y}
    (h : r K (p.put c x) (p.put d y)) : r I x y := by
  have ht := s.perm _ _ p.place.symm h
  rw [Port.put,Port.put,m.exactCover.perm_symm,n.exactCover.perm_symm] at ht
  exact s.reflect _ _ _ ht

theorem routes (m : Model c) (n : Model d) : SyncRoutes c d r m n where
  map {I J} f _ _ h := by
    obtain ⟨_,p,q,a⟩ := Port.exists_apart I J
    apply s.of_put m n q
    rw [m.put_map a,n.put_map a]
    exact s.inf (s.sup (s.mix _ _ (s.put p h)) (s.put p (s.top _))) (s.put q (s.top _))
  comap {I J} f _ _ h := by
    obtain ⟨_,p,q,a⟩ := Port.exists_apart I J
    apply s.of_put m n p
    rw [m.put_comap a,n.put_comap a]
    exact s.inf (s.mix _ _ (s.sup (s.put p (s.top _)) (s.put q h))) (s.put p (s.top _))

end Sync
end OAI.NumberTheory.BSD.RADCOM.C02.Cell
