module

public import OAI.NumberTheory.BSD.Cat.Cyl.Rel
public import OAI.NumberTheory.BSD.C09.Chart.IsoCut

/-!
# Exhibiting an object as a subquotient

Wrapper around `Corr.Cover`, so there is extensionality on elements.
`q : X.Subquot Y` has `q.r x y` if the class of x is y.
We can equally use the span description: `q.incl`, `q.proj` are maps
from `q.span`, mono to X and epi to Y. In either language we get the
map `q.pull` back from cuts of Y to an interval of cuts of X.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj
variable {C : Stage} {X Y X' Y' Z : C.Obj}

structure Subquot (X Y : C.Obj) where
  r : Corr X Y
  cover : r.Cover

namespace Subquot
open Function HeckeWeil.AR

lemma extR {q q' : X.Subquot Y} (h : q.r = q'.r) : q = q' := by cases q; cases q'; congr

@[ext] lemma ext {q q' : X.Subquot Y} (h : ∀ x y, q.r x y ↔ q'.r x y) : q = q' :=
  extR (Corr.ext h)

variable (q : X.Subquot Y) (q' : X'.Subquot Y')

@[implicit_reducible] def span : C.Obj := q.r.cut.sub

def incl : q.span ⟶ₒ X := (fst X Y).comp q.r.cut.incl
def proj : q.span ⟶ₒ Y := (snd X Y).comp q.r.cut.incl

lemma incl_proj (a) : q.r (q.incl a) (q.proj a) := a.2
lemma span_ext {a b} (h : q.incl a = q.incl b) (k : q.proj a = q.proj b) :
    a = b := Subtype.ext (Prod.ext h k)

lemma incl_injective : Injective q.incl := by
  intro a b h
  exact q.span_ext h (q.cover.unique (q.incl_proj _) (h.symm ▸ q.incl_proj b))

lemma proj_surjective : Surjective q.proj := by
  intro y
  obtain ⟨x,h⟩ := q.cover.hit y
  exact ⟨⟨(x,y),h⟩,rfl⟩

lemma r_iff {x y} : q.r x y ↔ ∃ a, q.incl a = x ∧ q.proj a = y := by
  refine ⟨fun h => ⟨⟨(x,y),h⟩,rfl,rfl⟩,?_⟩
  rintro ⟨a,rfl,rfl⟩
  exact q.incl_proj a

def pull (U : Y.Cut) : X.Cut := q.incl.map (q.proj.comap U)
def part (U : X.Cut) : Y.Cut := q.proj.map (q.incl.comap U)

lemma mem_pull {x U} : x ∈ q.pull U ↔ ∃ y, q.r x y ∧ y ∈ U := by
  simp only [pull, Hom.mem_map, Hom.mem_comap, r_iff]
  constructor
  · rintro ⟨a,h,rfl⟩
    exact ⟨_, ⟨a,rfl,rfl⟩, h⟩
  · rintro ⟨y,⟨a,rfl,rfl⟩,h⟩
    exact ⟨a,h,rfl⟩

lemma mem_pull_of {x y U} (h : q.r x y) : x ∈ q.pull U ↔ y ∈ U :=
  q.mem_pull.trans ⟨fun ⟨_,h',hy⟩ => q.cover.unique h' h ▸ hy,fun hy => ⟨_,h,hy⟩⟩

@[simp] lemma mem_pull_bot {x} : x ∈ q.pull ⊥ ↔ q.r x 0 := by simp [mem_pull]

@[simp] lemma mem_pull_top {x} : x ∈ q.pull ⊤ ↔ ∃ y, q.r x y := by simp [mem_pull]

lemma pull_mono : Monotone q.pull :=
  fun _ _ h => q.incl.map_mono (q.proj.comap_mono h)

lemma part_mono : Monotone q.part :=
  fun _ _ h => q.proj.map_mono (q.incl.comap_mono h)

@[simp] lemma part_pull (U) : q.part (q.pull U) = U := by
  rw [part, pull, Hom.comap_map_of_injective q.incl_injective,
    Hom.map_comap_of_surjective q.proj_surjective]

lemma pull_part (U) : q.pull (q.part U) = q.pull ⊥ ⊔ (q.pull ⊤ ⊓ U) := by
  rw [part, pull, pull, pull, Hom.comap_map, Hom.map_sup, Hom.map_comap]
  simp

lemma pull_part_of {U} (hb : q.pull ⊥ ≤ U) (ht : U ≤ q.pull ⊤) :
    q.pull (q.part U) = U := by rw [pull_part, inf_eq_right.mpr ht, sup_eq_right.mpr hb]

@[simp] lemma pull_le_pull {U V} : q.pull U ≤ q.pull V ↔ U ≤ V :=
  ⟨fun h => by simpa using q.part_mono h, fun h => q.pull_mono h⟩

lemma pull_injective : Injective q.pull := LeftInverse.injective q.part_pull

def icc : Y.Cut ≃o Set.Icc (q.pull ⊥) (q.pull ⊤) where
  toFun U := ⟨q.pull U, q.pull_mono bot_le, q.pull_mono le_top⟩
  invFun U := q.part U
  left_inv := q.part_pull
  right_inv U := Subtype.ext (q.pull_part_of U.2.1 U.2.2)
  map_rel_iff' := q.pull_le_pull

lemma pull_inf (U V) : q.pull (U ⊓ V) = q.pull U ⊓ q.pull V :=
  congrArg Subtype.val (map_inf q.icc U V)

lemma pull_sup (U V) : q.pull (U ⊔ V) = q.pull U ⊔ q.pull V :=
  congrArg Subtype.val (map_sup q.icc U V)

@[simp] lemma gap_pull (U V) : gap (q.pull U) (q.pull V) = gap U V := by
  rw [pull, pull, Hom.gap_map, Hom.comap_map_of_injective q.incl_injective, ← Hom.gap_map,
    Hom.map_comap_of_surjective q.proj_surjective]

lemma len_pull (U) : len (q.pull U) - len (q.pull ⊥) = len U := by
  rw [← gap_of_ge (q.pull_mono bot_le), gap_pull]
  simp [gap]

@[fun_prop] lemma continuous_pull [C.Full] : Continuous q.pull :=
  q.incl.continuous_map.comp q.proj.continuous_comap

def refl (X : C.Obj) : X.Subquot X := ⟨Corr.diag X, Corr.cover_diag⟩

@[simp] lemma refl_r {x y} : (refl X).r x y ↔ x = y := .rfl

@[simp] lemma refl_pull (U) : (refl X).pull U = U := by ext; simp [mem_pull]

def trans (p : Y.Subquot Z) : X.Subquot Z := ⟨q.r.trans p.r, q.cover.trans p.cover⟩

lemma trans_r (p : Y.Subquot Z) {x z} : (q.trans p).r x z ↔ ∃ y, q.r x y ∧ p.r y z := .rfl

@[simp] lemma trans_pull (p : Y.Subquot Z) (U) :
    (q.trans p).pull U = q.pull (p.pull U) := by
  ext
  simp only [mem_pull, trans_r]
  constructor
  · rintro ⟨z,⟨y,h,h'⟩,hz⟩; exact ⟨y,h,z,h',hz⟩
  · rintro ⟨y,h,z,h',hz⟩; exact ⟨z,⟨y,h,h'⟩,hz⟩

def epi (f : X ⟶ₒ Y) (hf : Surjective f) : X.Subquot Y :=
  ⟨f.corr, Corr.cover_of_surjective hf⟩

def mono (f : Y ⟶ₒ X) (hf : Injective f) : X.Subquot Y :=
  ⟨f.corr.rev, Corr.cover_rev_of_injective hf⟩

@[simp] lemma epi_r (f : X ⟶ₒ Y) (hf) {x y} : (epi f hf).r x y ↔ f x = y := .rfl

@[simp] lemma mono_r (f : Y ⟶ₒ X) (hf) {x y} : (mono f hf).r x y ↔ f y = x := .rfl

@[simp] lemma epi_pull (f : X ⟶ₒ Y) (hf U) : (epi f hf).pull U = f.comap U := by
  ext
  simp [mem_pull]

@[simp] lemma mono_pull (f : Y ⟶ₒ X) (hf U) : (mono f hf).pull U = f.map U := by
  ext
  simp [mem_pull, Hom.mem_map, and_comm]

def iso (e : X ≅ₒ Y) := epi e.hom e.surjective

@[simp] lemma iso_r (e : X ≅ₒ Y) {x y} : (iso e).r x y ↔ e x = y := .rfl

@[simp] lemma iso_pull (e : X ≅ₒ Y) (U) : (iso e).pull U = e.symm.cut U := by
  rw [iso, epi_pull, e.comap_eq_cut]

def ofSpan (i : Z ⟶ₒ X) (p : Z ⟶ₒ Y) (hi : Injective i) (hp : Surjective p) :=
  (mono i hi).trans (epi p hp)

lemma ofSpan_r (i : Z ⟶ₒ X) (p : Z ⟶ₒ Y) (hi hp) {x y} :
    (ofSpan i p hi hp).r x y ↔ ∃ z, i z = x ∧ p z = y := .rfl

lemma ofSpan_pull (i : Z ⟶ₒ X) (p : Z ⟶ₒ Y) (hi hp U) :
    (ofSpan i p hi hp).pull U = i.map (p.comap U) := by simp [ofSpan]

lemma ofSpan_self :
    ofSpan q.incl q.proj q.incl_injective q.proj_surjective = q :=
  ext fun _ _ => q.r_iff.symm

def prod : (X ×ₒ X').Subquot (Y ×ₒ Y') :=
  ofSpan (q.incl.prodMap q'.incl) (q.proj.prodMap q'.proj)
    (q.incl_injective.prodMap q'.incl_injective)
    (q.proj_surjective.prodMap q'.proj_surjective)

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma prod_r {x y} : (q.prod q').r x y ↔ q.r x.1 y.1 ∧ q'.r x.2 y.2 := by
  rw [prod, ofSpan_r]
  constructor
  · rintro ⟨⟨a,b⟩,rfl,rfl⟩; exact ⟨q.incl_proj a,q'.incl_proj b⟩
  · rw [q.r_iff, q'.r_iff]
    rintro ⟨⟨a,h,g⟩,⟨b,h',g'⟩⟩
    exact ⟨(a,b),Prod.ext h h',Prod.ext g g'⟩

@[simp] lemma prod_pull_prod (U : Y.Cut) (V : Y'.Cut) :
    (q.prod q').pull (U.prod V) = (q.pull U).prod (q'.pull V) := by
  ext
  simp only [Cut.mem_prod, mem_pull, prod_r]
  constructor
  · rintro ⟨y,⟨h,h'⟩,g,g'⟩; exact ⟨⟨_,h,g⟩,_,h',g'⟩
  · rintro ⟨⟨a,h,g⟩,b,h',g'⟩; exact ⟨(a,b),⟨h,h'⟩,g,g'⟩

end Subquot
end OAI.NumberTheory.ShaFiniteness.Stage.Obj

/-! Commutative squares of subquotients. -/

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot

variable {C : Stage} {A X B Y : C.Obj} (q : A.Subquot X) (p : B.Subquot Y)

def Sq (f : A ⟶ₒ B) (g : X ⟶ₒ Y) : Prop :=
  ∀ ⦃a x⦄, q.r a x → p.r (f a) (g x)

def SqIso (e : A ≅ₒ B) (d : X ≅ₒ Y) : Prop :=
  ∀ a x, q.r a x ↔ p.r (e a) (d x)

variable {q p} {e : A ≅ₒ B} {d : X ≅ₒ Y}

lemma SqIso.hom (h : q.SqIso p e d) : q.Sq p e.hom d.hom :=
  fun _ _ => (h _ _).mp

lemma SqIso.symm (h : q.SqIso p e d) : p.SqIso q e.symm d.symm := by
  intro b y
  rw [h, Iso.apply_symm_apply, Iso.apply_symm_apply]

lemma SqIso.cut_pull (h : q.SqIso p e d) (U) :
    e.cut (q.pull U) = p.pull (d.cut U) := by
  ext b
  obtain ⟨a,rfl⟩ := e.surjective b
  rw [Iso.apply_mem_cut, mem_pull, mem_pull]
  simp only [d.surjective.exists, Iso.apply_mem_cut]
  exact exists_congr fun _ => and_congr_left' (h _ _)

lemma Sq.pull_graph {f : A ⟶ₒ B} {g : X ⟶ₒ Y} (h : q.Sq p f g) :
    (q.prod p).pull g.graph = f.graphOn (q.pull ⊤) ⊔ Cut.prod ⊥ (p.pull ⊥) := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro ⟨a,b⟩
    rw [mem_pull, Cut.mem_sup]
    rintro ⟨⟨x,y⟩,h1,h2⟩
    obtain ⟨ha,hb⟩ := prod_r _ _ |>.mp h1
    change g x = y at h2
    subst y
    have h0 : p.r (b - f a) 0 := by simpa using Corr.sub hb (h ha)
    exact ⟨(a,f a), Hom.mem_graphOn.mpr ⟨q.mem_pull_top.mpr ⟨x,ha⟩,rfl⟩,
      (0,b - f a), Cut.mem_prod.mpr ⟨rfl,p.mem_pull_bot.mpr h0⟩,
      Prod.ext (add_zero _) (add_sub_cancel ..)⟩
  · rintro ⟨a,b⟩
    simp only [Hom.mem_graphOn, mem_pull_top]
    rintro ⟨⟨x,ha⟩,rfl⟩
    exact mem_pull _ |>.mpr ⟨(x,g x), prod_r _ _ |>.mpr ⟨ha,h ha⟩,rfl⟩
  · rintro ⟨a,b⟩
    simp only [Cut.mem_prod, Cut.mem_bot, mem_pull_bot]
    rintro ⟨rfl,hb⟩
    exact mem_pull _ |>.mpr ⟨0, prod_r _ _ |>.mpr ⟨q.r.zeros,hb⟩,g.graph.zero_mem⟩

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot
