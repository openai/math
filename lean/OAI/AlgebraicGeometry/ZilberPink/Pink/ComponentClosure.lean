module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.LinearCharts
public import OAI.AlgebraicGeometry.ZilberPink.Pink.QuotientComponent
public import OAI.AlgebraicGeometry.ZilberPink.Pink.ToricLeaf
public import OAI.AlgebraicGeometry.ZilberPink.Pink.LeafClosed
public import OAI.AlgebraicGeometry.ZilberPink.Pink.CMGerms
public import OAI.AlgebraicGeometry.ZilberPink.Transfer.Optimality
public import OAI.AlgebraicGeometry.ZilberPink.AG.Avoidance

/-!
# Special closure in a chunk
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set AG Analytic

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QuotientComponent
open PointedDomain

variable {s : System} {Y Z : Type} [Var Y] [Var Z] (p : QuotientComponent s Y) {n : PointedDomain}

abbrev camp (f : n.Hom p.m) := range (p.π ∘ f.onDom)

/-- Special subset of component. -/
def Special (A : Set Y) := ∃ (n : PointedDomain) (f : n.Hom p.m), p.camp f = A

abbrev hull := specialClosure p.Special

lemma special (f : n.Hom p.m) : p.Special (p.camp f) := ⟨_,f,rfl⟩

lemma special_full : p.Special univ := ⟨_,Hom.id p.m, range_eq_univ.mpr p.surj⟩

lemma countable_special : {A | p.Special A}.Countable := by
  apply (p.m.countable_leaf.image (p.π '' ·)).mono
  rintro _ ⟨n,f,rfl⟩
  rw [camp, range_comp, f.range_eq n.pt]
  exact ⟨_, mem_iUnion.mpr ⟨_,_,f.mem_grove n.pt,rfl⟩, rfl⟩

lemma preimage_camp (f : n.Hom p.m) :
    p.π ⁻¹' p.camp f = {x | ∃ z g, g ∈ p.m.Gamma p.K ∧ p.m.act g (f.onDom z) = x} :=
  ext fun _ => exists_congr fun _ => p.fiber _ _

variable {p} {A : Set Y}

lemma Special.zc (h : p.Special A) : ZC A := by
  obtain ⟨n,f,rfl⟩ := h
  refine ZK.zc ?_ (p.quo.isQuotientMap.isClosed_preimage.mp ?_)
  · obtain ⟨L,u,hu,e⟩ := p.factor_some f
    rw [camp,show p.π ∘ f.onDom = u ∘ n.proj s L from funext fun x => (e x).symm,
      range_comp,range_eq_univ.mpr (n.proj_surj s L)]
    exact zk_univ.image hu
  · rw [p.preimage_camp]
    exact f.closed_sat p.K

lemma Special.zi (h : p.Special A) : ZI A := by
  obtain ⟨n,f,rfl⟩ := h
  have := n.manifold
  have := n.connected
  exact zi_hol_range (fun x => (p.hol _).comp (f.hol x))

lemma Special.min {W} (h : p.Special W) (i : A ⊆ W) : p.hull A ⊆ W :=
  specialClosure_min_zcl _ h (zcl_minimal i h.zc)

lemma Special.hull (h : p.Special A) : p.hull A = A :=
  subset_antisymm (h.min le_rfl) (subset_specialClosure _)

variable (p)

/-- Image of the distinguished leaf. -/
abbrev dot (x : p.m.dom) := p.π '' spot x

lemma mem_dot (x) : p.π x ∈ p.dot x := ⟨_,trail_self _ _,rfl⟩

lemma dot_shoot (x) : ∃ (n : PointedDomain) (f : n.Hom p.m),
    f.Emb ∧ f.φ.im = (p.m.h x).mumfordTate ∧ f.onDom n.pt = x ∧ p.camp f = p.dot x := by
  obtain ⟨n,f,i,e,rfl⟩ := shoot x
  exact ⟨n,f,i,e,rfl,by rw [dot,spot,camp,range_comp,f.range_eq n.pt,e]⟩

lemma special_dot (x) : p.Special (p.dot x) :=
  let ⟨_,_,_,_,_,e⟩ := p.dot_shoot x; ⟨_,_,e⟩

lemma dot_min (h : p.Special A) {x} (hx : p.π x ∈ A) : p.dot x ⊆ A := by
  obtain ⟨n,f,rfl⟩ := h
  have hz : x ∈ p.π ⁻¹' p.camp f := hx
  rw [preimage_camp] at hz
  obtain ⟨z,g,hg,rfl⟩ := hz
  rw [dot,← f.post_apply ⟨g,hg⟩]
  apply image_subset_iff.mpr
  refine ((f.post _).spot_subset_range z).trans ?_
  rw [preimage_camp]
  rintro _ ⟨y,rfl⟩
  exact ⟨y,_,hg,(f.post_apply ⟨g,hg⟩ y).symm⟩

lemma dot_eq (x) : p.dot x = p.hull {p.π x} := by
  refine subset_antisymm ?_ ((p.special_dot x).min (singleton_subset_iff.mpr (p.mem_dot x)))
  exact subset_iInter fun _ => subset_iInter fun h => subset_iInter fun i =>
    p.dot_min h (i (subset_zcl rfl))

lemma dot_hull (i : ZI A) (k : ZK A) :
    ∃ x, p.π x ∈ A ∧ p.dot x = p.hull A := by
  let T := {W | ∃ x, p.π x ∈ A ∧ p.dot x = W}
  have h : ∀ W ∈ T, p.Special W := by
    rintro _ ⟨x,_,rfl⟩; exact p.special_dot x
  have : Countable T := (p.countable_special.mono (fun _ hv => h _ hv)).to_subtype
  obtain ⟨⟨_,x,hx,rfl⟩,d⟩ := i.subset_iUnion_countable k
    (fun W : T => (h W.val W.property).zc) (by
      intro y hy
      obtain ⟨z,rfl⟩ := p.surj y
      exact mem_iUnion.mpr ⟨⟨_,z,hy,rfl⟩,p.mem_dot z⟩)
  exact ⟨x,hx,subset_antisymm (by rw [dot_eq]; exact specialClosure_mono _ (singleton_subset_iff.mpr hx))
    ((p.special_dot x).min d)⟩

lemma hull_dot (i : ZI A) :
    ∃ x, p.π x ∈ zcl A ∧ p.dot x = p.hull A := by
  simpa only [hull,specialClosure_zcl] using p.dot_hull i.zcl zc_zcl.zk

lemma special_hull (i : ZI A) : p.Special (p.hull A) :=
  let ⟨_,_,e⟩ := p.hull_dot i; e ▸ p.special_dot _

lemma spec : SpecialSpec p.Special where
  irr _ := Special.zi
  closed _ := Special.zc
  least _ i := ⟨⟨p.special_hull i,zcl_subset_specialClosure _⟩,fun _ h => specialClosure_min_zcl _ h.1 h.2⟩

variable {p}

lemma Special.dot (h : p.Special A) : ∃ x, p.dot x = A :=
  let ⟨x,_,e⟩ := p.hull_dot h.zi; ⟨x,e.trans h.hull⟩
lemma Special.emb (h : p.Special A) :
    ∃ (n : PointedDomain) (f : n.Hom p.m), f.Emb ∧ p.camp f = A := by
  obtain ⟨x,rfl⟩ := h.dot
  obtain ⟨_,_,i,-,-,e⟩ := p.dot_shoot x
  exact ⟨_,_,i,e⟩

namespace Arrow
variable {q : QuotientComponent s Z} {f : Y → Z} (r : Arrow p q f)

lemma image_dot (x) : f '' p.dot x = q.dot (r.hom.onDom x) := by
  rw [dot,dot,← r.hom.image_spot, image_image,image_image]
  exact image_congr fun _ _ => (r.sq _).symm

include r

lemma image_special (h : p.Special A) : q.Special (f '' A) := by
  obtain ⟨x,rfl⟩ := h.dot
  rw [r.image_dot]
  exact q.special_dot _

lemma image_hull (i : ZI A) : f '' p.hull A = q.hull (f '' A) := by
  obtain ⟨x,hx,e⟩ := p.hull_dot i
  rw [← e,r.image_dot]
  refine subset_antisymm (q.dot_min (q.special_hull (i.image r.morph)) ?_)
    ((q.special_dot _).min (by rw [← r.image_dot,e]; exact image_mono (subset_specialClosure _)))
  rw [r.sq]
  exact zcl_subset_specialClosure _ (image_zcl_subset r.morph ⟨_,hx,rfl⟩)
