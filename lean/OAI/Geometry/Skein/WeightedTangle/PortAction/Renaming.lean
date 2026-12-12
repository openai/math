import OAI.Geometry.Skein.WeightedTangle.PortAction.Insertion

/-!
A change of variables lifts to the grammar for port actions and commutes with substitution.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function OAI.CategoryTheory.DG PortShape OAI.CategoryTheory.DG.SubstitutionSystem
  _root_.CategoryTheory Category

universe u v u' v' u'' v''

/-- Precomposition at a term's source. -/
def substitute {C : Type u} [SubstitutionSystem.{v} C] {x y : TermContext C} {c : C}
    (f : x ⟶ y) (t : Term y c) : Term x c :=
  sub t f.term f.apart

section
variable {C : Type u} [SubstitutionSystem.{v} C] {x y z : TermContext C} {c : C}

theorem bind_bind (f : x ⟶ y) (g : y ⟶ z) (t : Term z c) :
    substitute f (substitute g t) = substitute (f ≫ g) t :=
  sub_sub t _ _ _ _ (f ≫ g).apart

theorem bind_id (t : Term x c) : substitute (𝟙 x) t = t := sub_vars t _

theorem bind_var (f : x ⟶ y) (i : y.Pos) : substitute f (var y i) = f.term i :=
  var_sub i _ _

theorem term_bind {D : Type u'} [SubstitutionSystem.{v'} D] {q : C → D}
    (s : SubstitutionMap q) (f : x ⟶ y) (t : Term y c) :
    s.term (substitute f t) = substitute (s.raw.map f) (s.term t) :=
  s.substitution _ _ _ _

variable [StrandGrammar C]
open StrandGrammar

theorem wiring_bind (f : x ⟶ y) (t : Term y c) :
    wiring (substitute f t) = (wiring t).sub fun i => wiring (f.term i) :=
  wiring_sub t _ _

end

namespace StrandGrammar

variable {C : Type u} [SubstitutionSystem.{v} C] [StrandGrammar C]
variable {x y z : TermContext C} {c : C}

def Sites (x : TermContext C) : Prop := ∀ i, shape (x.color i) ≠ PortShape.strand

theorem Sites.eq_nullaryTerm (h : Sites x) (hc : shape c = PortShape.strand) (t : Term x c) :
    t = nullaryTerm x hc :=
  eq_nulla hc _ (by
    rw [← support]
    exact Set.eq_empty_of_forall_notMem fun i u => h i ((valid t).pure hc u))

theorem Sites.unique_strandTerm (h : Sites x) (hc : shape c = PortShape.strand) (t t' : Term x c) :
    t = t' := by
  rw [h.eq_nullaryTerm hc t, h.eq_nullaryTerm hc t']

structure SiteInjection (x y : TermContext C) where
  read : y.Pos → x.Pos
  injective : Injective read
  color : ∀ i, x.color (read i) = y.color i
  image : ∀ j, j ∈ range read ↔ shape (x.color j) ≠ PortShape.strand

namespace SiteInjection
variable (a : SiteInjection x y)

theorem exists_siteInjection (x : TermContext C) : ∃ y, Nonempty (SiteInjection x y) := by
  let s := {j : x.Pos | shape (x.color j) ≠ PortShape.strand}
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin s
  exact ⟨x.pre (Subtype.val ∘ e.symm),
    ⟨⟨_, Subtype.val_injective.comp e.symm.injective, fun _ => rfl, fun j => by
      rw [e.symm.surjective.range_comp, Subtype.range_val];rfl⟩⟩⟩

include a in
theorem sites : Sites y := by
  intro i
  rw [← a.color]
  exact (a.image _).mp ⟨i, rfl⟩

def skip : x ⟶ y := x.select y a.read a.injective a.color

open Classical in
private def cell (j : x.Pos) : Term y (x.color j) :=
  if h : j ∈ range a.read then
    y.asVar h.choose _ ((a.color h.choose).symm.trans (congrArg x.color h.choose_spec))
  else nullaryTerm y (not_not.mp ((a.image j).not.mp h))

private theorem used_cell (j : x.Pos) (i : y.Pos) :
    i ∈ used (a.cell j) ↔ a.read i = j := by
  unfold cell
  split
  · next h =>
      rw [TermContext.used_asVar, mem_singleton_iff]
      exact ⟨fun k => k.symm ▸ h.choose_spec, fun k => a.injective (k.trans h.choose_spec.symm)⟩
  · next h => rw [used_nulla]; exact iff_of_false (by simp) (fun k => h ⟨i, k⟩)

def fill : y ⟶ x where
  term := a.cell
  apart := by
    simp only [DisjointSupports, used_cell]
    exact fun _ _ _ h k => h.symm.trans k

theorem fill_active : Active a.fill :=
  (TermContext.active_iff _).mpr (fun i => ⟨a.read i, (a.used_cell ..).mpr rfl⟩)

omit [StrandGrammar C] in
private theorem asVar_eq {i k : x.Pos} (e : i = k)
    {h : x.color i = c} {h' : x.color k = c} :
    x.asVar i c h = x.asVar k c h' := by subst k;rfl

theorem fill_read (i : y.Pos) :
    a.fill.term (a.read i) = y.asVar i _ (a.color i).symm := by
  change a.cell _ = _
  have h : a.read i ∈ range a.read := ⟨i, rfl⟩
  rw [cell, dite_eq_left h]
  exact asVar_eq (a.injective h.choose_spec)

theorem fill_unique {f : y ⟶ x}
    (h : ∀ i, f.term (a.read i) = y.asVar i _ (a.color i).symm) :
    f = a.fill := by
  refine TermContext.hom_ext fun j => ?_
  by_cases hc : shape (x.color j) = PortShape.strand
  · exact a.sites.unique_strandTerm hc _ _
  obtain ⟨i, rfl⟩ := (a.image j).mpr hc
  rw [h, a.fill_read]

omit [StrandGrammar C] in
private theorem bind_asVar (f : y ⟶ x) (i : x.Pos) (e : x.color i = c) :
    substitute f (x.asVar i c e) = e ▸ f.term i := by subst c; exact bind_var _ _

omit [StrandGrammar C] in
private theorem cast_var (i : x.Pos) (e : x.color i = c) :
    (e.symm ▸ x.asVar i c e : Term x (x.color i)) = var x i := by subst c;rfl

theorem fill_skip : a.fill ≫ a.skip = 𝟙 y := by
  refine TermContext.hom_ext fun i => ?_
  change substitute a.fill (x.asVar (a.read i) _ (a.color i)) = _
  rw [bind_asVar, fill_read]
  exact cast_var i (a.color i).symm

theorem skip_fill (j) (h : shape (x.color j) ≠ PortShape.strand) :
    (a.skip ≫ a.fill).term j = var x j := by
  obtain ⟨i, rfl⟩ := (a.image j).mpr h
  change substitute a.skip (a.fill.term _) = _
  rw [fill_read, bind_asVar]
  exact cast_var _ _

theorem retract (hz : Sites z) (f : z ⟶ x) :
    (f ≫ a.skip) ≫ a.fill = f := by
  rw [assoc]
  refine TermContext.hom_ext fun j => ?_
  by_cases h : shape (x.color j) = PortShape.strand
  · exact hz.unique_strandTerm h _ _
  · rw [TermContext.term_comp, a.skip_fill j h, var_sub]

theorem recover (t : Term y c)
    (F : Wiring x.Pos) (hF : F.Valid (fun i => shape (x.color i)) (shape c))
    (h : (F.sub fun i => wiring (a.fill.term i)) = wiring t) :
    ∃! t' : Term x c, wiring t' = F ∧ substitute a.fill t' = t :=
  StrandGrammar.recover a.fill a.skip a.fill_skip a.skip_fill t F hF h

theorem detect {t t' : Term x c} (f : wiring t = wiring t')
    (h : substitute a.fill t = substitute a.fill t') : t = t' :=
  (a.recover _ _ (valid t') (wiring_bind _ _).symm).unique ⟨f, h⟩ ⟨rfl, rfl⟩

variable {D : Type u'} [SubstitutionSystem.{v'} D] [StrandGrammar D]

def post (q : C → D) (hq : ∀ c, shape (q c) = PortShape.strand ↔ shape c = PortShape.strand) :
    SiteInjection (x.post q) (y.post q) where
  read := a.read
  injective := a.injective
  color i := congrArg _ (a.color i)
  image j := (a.image j).trans (hq _).not.symm

end SiteInjection

variable {A : Type u'} [SubstitutionSystem.{v'} A] {p : A → C}

/-- The site inclusion. -/
structure PreservesSites (r : SubstitutionMap p) : Prop where
  injective : Injective p
  image : ∀ c, c ∈ range p ↔ shape c ≠ PortShape.strand
  resolvedTangle : ∀ z b, Bijective (fun t : Term z b => r.term t)

namespace PreservesSites
variable {r : SubstitutionMap p} (hr : PreservesSites r)
include hr

theorem site (b : A) : shape (p b) ≠ PortShape.strand := (hr.image _).mp ⟨_, rfl⟩

theorem sites (z : TermContext A) : Sites (z.post p) := fun i => hr.site (z.color i)

theorem exists_liftedContext (x : TermContext C) :
    ∃ z : TermContext A, Nonempty (SiteInjection x (z.post p)) := by
  obtain ⟨y, ⟨a⟩⟩ := SiteInjection.exists_siteInjection x
  choose d e using fun i => (hr.image _).mpr (a.sites i)
  refine ⟨⟨_, d⟩, ?_⟩
  rw [show (TermContext.mk _ d).post p = y from congrArg (TermContext.mk _) (funext e)]
  exact ⟨a⟩

theorem raw_bijective (z z' : TermContext A) :
    Bijective (r.raw.map (X := z) (Y := z')) := by
  constructor
  · exact fun _ _ e => TermContext.hom_ext fun i => (hr.resolvedTangle _ _).1
      (congrArg (fun f => f.term i) e)
  · intro f
    choose t h using fun i => (hr.resolvedTangle z (z'.color i)).2 (f.term i)
    beta_reduce at h
    exact ⟨⟨t, by
      simp only [DisjointSupports, ← r.support, h]
      exact f.apart⟩, TermContext.hom_ext h⟩

theorem represents {z : TermContext A} (a : SiteInjection x (z.post p)) (w : TermContext A) :
    Bijective (fun f : w ⟶ z => r.raw.map f ≫ a.fill) := by
  constructor
  · intro f g e
    apply (hr.raw_bijective _ _).1
    have ee := e =≫ a.skip
    beta_reduce at ee
    erw [assoc, assoc, a.fill_skip, Category.comp_id, Category.comp_id] at ee
    exact ee
  · intro f
    obtain ⟨g, h⟩ := (hr.raw_bijective w z).2 (f ≫ a.skip)
    exact ⟨g, by beta_reduce; rw [h]; exact a.retract (hr.sites w) f⟩

end PreservesSites
end StrandGrammar

end

end OAI.Geometry.Skein.WeightedTangle.PortAction

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function OAI.CategoryTheory.DG PortShape OAI.CategoryTheory.DG.SubstitutionSystem
  _root_.CategoryTheory Category

universe u v u' v' u'' v''

variable {I J : Type} (b : Bool)

def PortShape.reverse (s : PortShape) := if b then s.mirror else s

lemma PortShape.reverse_strand : PortShape.strand.reverse b = PortShape.strand := by cases b <;> rfl

lemma PortShape.reverse_strand_iff (s : PortShape) : s.reverse b = PortShape.strand ↔ s = PortShape.strand :=
  by cases b; exact .rfl; exact mirror_strand_iff

lemma PortShape.reverse_reverse (b') (s : PortShape) :
    (s.reverse b).reverse b' = s.reverse (xor b b') := by
  cases b <;> cases b'
  · rfl
  · rfl
  · rfl
  · exact mirror_mirror s

namespace Wiring

def reverse (F : Wiring I) := if b then F.mirror else F

lemma reverse_used (F : Wiring I) : (F.reverse b).used = F.used := by cases b <;> rfl

lemma reverse_sub (F : Wiring I) (f : I → Wiring J) :
    (F.sub f).reverse b = (F.reverse b).sub fun i => (f i).reverse b :=
  by cases b; rfl; exact mirror_sub F f

lemma reverse_var (x : I → PortShape) (i : I) :
    (var x i).reverse b = var (fun j => (x j).reverse b) i :=
  by cases b; rfl; exact mirror_var x i

lemma reverse_unit : (strands ([] : List I)).reverse b = strands [] := by
  cases b
  · rfl
  · change (strands _).mirror = _
    exact Wiring.ext rfl (funext fun n => by simp [Wiring.mirror, strands]) (image_empty _)

lemma Valid.reverse {x : I → PortShape} {s} {F : Wiring I} (v : Valid x s F) :
    Valid (fun i => (x i).reverse b) (s.reverse b) (F.reverse b) := by
  cases b
  · exact v
  · exact v.mirror

lemma reverse_reverse (b') (F : Wiring I) :
    (F.reverse b).reverse b' = F.reverse (xor b b') := by
  cases b <;> cases b'
  · rfl
  · rfl
  · rfl
  · exact Wiring.mirror_mirror F

end Wiring

namespace StrandGrammar

variable {C : Type u} [SubstitutionSystem.{v} C] [StrandGrammar C]
  {D : Type u'} [SubstitutionSystem.{v'} D] [StrandGrammar D] {q : C → D}

structure Agrees (s : SubstitutionMap q) : Prop where
  size : ∀ c, shape (q c) = (shape c).reverse b
  page : ∀ {x : TermContext C} {c} (t : Term x c), wiring (s.term t) = (wiring t).reverse b

variable {A : Type u''} [SubstitutionSystem.{v''} A] {p : A → C}

structure ExtendRenaming (r : SubstitutionMap p) (q : C → D) (s : SubstitutionMap (q ∘ p)) :
    Prop where
  source : PreservesSites r
  size : ∀ c, shape (q c) = (shape c).reverse b
  page : ∀ {z : TermContext A} {a} (t : Term z a), wiring (s.term t) = (wiring (r.term t)).reverse b

variable {r : SubstitutionMap p} {x x' : TermContext C} {z z' : TermContext A} {c : C} {a : A}

namespace ExtendRenaming
variable {b} {s : SubstitutionMap (q ∘ p)} (h : ExtendRenaming b r q s)
include h

lemma strand_iff (c : C) : shape (q c) = PortShape.strand ↔ shape c = PortShape.strand := by
  rw [h.size, PortShape.reverse_strand_iff]

lemma sites (z : TermContext A) : Sites (z.post (q ∘ p)) :=
  fun i e => h.source.site (z.color i) ((h.strand_iff _).mp e)

def Seed (_ : ExtendRenaming b r q s) (t : Term (z.post p) c) (t' : Term (z.post (q ∘ p)) (q c)) :
    Prop :=
  ∀ a, p a = c → ∀ w : Term z a, HEq t (r.term w) → HEq t' (s.term w)

lemma seed_base (w : Term z a) : h.Seed (r.term w) (s.term w) := by
  intro a' e
  obtain rfl := h.source.injective e
  intro w' f
  obtain rfl := (h.source.resolvedTangle _ _).1 (eq_of_heq f)
  rfl

lemma init (t : Term (z.post p) c) : ∃! t', h.Seed t t' := by
  by_cases hc : shape c = PortShape.strand
  · have hc' := (h.strand_iff _).mpr hc
    exact ⟨nullaryTerm _ hc',
      fun a e => ((h.source.image _).mp ⟨a, e⟩ hc).elim,
      fun t' _ => (h.sites z).eq_nullaryTerm hc' t'⟩
  obtain ⟨a, rfl⟩ := (h.source.image _).mpr hc
  obtain ⟨w, rfl⟩ := (h.source.resolvedTangle _ _).2 t
  exact ⟨_, h.seed_base w, fun _ f => eq_of_heq (f a rfl w HEq.rfl)⟩

def seed (t : Term (z.post p) c) : Term (z.post (q ∘ p)) (q c) :=
  (h.init t).exists.choose

lemma seed_term (w : Term z a) : h.seed (r.term w) = s.term w :=
  (h.init _).unique (h.init _).exists.choose_spec (h.seed_base w)

lemma seed_page (t : Term (z.post p) c) :
    wiring (h.seed t) = (wiring t).reverse b := by
  by_cases hc : shape c = PortShape.strand
  · rw [(h.sites z).eq_nullaryTerm ((h.strand_iff _).mpr hc) (h.seed t),
      (h.source.sites z).eq_nullaryTerm hc t, wiring_nulla, wiring_nulla, Wiring.reverse_unit]
  obtain ⟨a, rfl⟩ := (h.source.image _).mpr hc
  obtain ⟨w, rfl⟩ := (h.source.resolvedTangle _ _).2 t
  beta_reduce
  rw [seed_term, h.page]

lemma seed_used (t : Term (z.post p) c) : used (h.seed t) = used t := by
  rw [← support, h.seed_page, Wiring.reverse_used, support]

lemma seed_var (z : TermContext A) (i : z.Pos) :
    h.seed (var (z.post p) i) = var (z.post (q ∘ p)) i := by
  rw [← r.variable_eq z, h.seed_term, s.variable_eq]

lemma seed_asVar (i : z.Pos) (e : (z.post p).color i = c) :
    h.seed ((z.post p).asVar i c e) =
      (z.post (q ∘ p)).asVar i (q c) (congrArg q e) := by
  subst c
  exact h.seed_var z i

lemma seed_bind (g : z' ⟶ z) (t : Term (z.post p) c) :
    h.seed (substitute (r.raw.map g) t) = substitute (s.raw.map g) (h.seed t) := by
  by_cases hc : shape c = PortShape.strand
  · exact (h.sites z').unique_strandTerm ((h.strand_iff _).mpr hc) _ _
  obtain ⟨a, rfl⟩ := (h.source.image _).mpr hc
  obtain ⟨w, rfl⟩ := (h.source.resolvedTangle _ _).2 t
  beta_reduce
  rw [← PortAction.term_bind, h.seed_term, h.seed_term, PortAction.term_bind]

def extendHom (f : z.post p ⟶ x) : z.post (q ∘ p) ⟶ x.post q where
  term i := h.seed (f.term i)
  apart := by
    simp only [seed_used]
    exact f.apart

lemma extendHom_comp (g : z' ⟶ z) (f : z.post p ⟶ x) :
    h.extendHom (r.raw.map g ≫ f) = s.raw.map g ≫ h.extendHom f :=
  TermContext.hom_ext fun i => h.seed_bind _ (f.term i)

lemma extendHom_id (z : TermContext A) :
    h.extendHom (𝟙 (z.post p)) = 𝟙 _ :=
  TermContext.hom_ext (h.seed_var z)

lemma extendHom_fill (a : SiteInjection x (z.post p)) :
    h.extendHom a.fill = (a.post q h.strand_iff).fill := by
  refine SiteInjection.fill_unique _ fun i => ?_
  change h.seed (a.fill.term (a.read i)) = _
  rw [a.fill_read, h.seed_asVar]
  rfl

structure Read (t : Term x c) (u : Term (x.post q) (q c)) : Prop where
  page : wiring u = (wiring t).reverse b
  compatible_extension : ∀ {z : TermContext A} (f : z.post p ⟶ x), substitute (h.extendHom f) u = h.seed (substitute f t)

lemma read_iff (a : SiteInjection x (z.post p)) (t : Term x c) (u : Term (x.post q) (q c)) :
    h.Read t u ↔ wiring u = (wiring t).reverse b ∧
      substitute (a.post q h.strand_iff).fill u = h.seed (substitute a.fill t) := by
  rw [← h.extendHom_fill]
  refine ⟨fun k => ⟨k.page, k.compatible_extension _⟩, ?_⟩
  rintro ⟨page, eq⟩
  refine ⟨page, fun {w} f => ?_⟩
  obtain ⟨g, rfl⟩ := (h.source.represents a w).2 f
  beta_reduce
  rw [extendHom_comp]
  erw [← bind_bind, ← bind_bind, eq, h.seed_bind]

lemma represents (t : Term x c) : ∃! u, h.Read t u := by
  obtain ⟨z, ⟨a⟩⟩ := h.source.exists_liftedContext x
  simp_rw [h.read_iff a]
  apply (a.post q h.strand_iff).recover
  · simp only [h.size]
    exact (valid t).reverse b
  · rw [h.seed_page, wiring_bind, Wiring.reverse_sub, ← h.extendHom_fill]
    exact congrArg _ (funext fun i => h.seed_page (a.fill.term i))

def term (t : Term x c) : Term (x.post q) (q c) := (h.represents t).exists.choose

lemma validRead (t : Term x c) : h.Read t (h.term t) :=
  (h.represents t).exists.choose_spec

lemma term_page (t : Term x c) :
    wiring (h.term t) = (wiring t).reverse b := (h.validRead t).page

lemma term_bind (t : Term x c) (g : x' ⟶ x) (g' : x'.post q ⟶ x.post q)
    (k : ∀ i, g'.term i = h.term (g.term i)) :
    h.term (substitute g t) = substitute g' (h.term t) := by
  refine (h.represents _).unique (h.validRead _) ⟨?_, fun {z} f => ?_⟩
  · rw [wiring_bind, wiring_bind, Wiring.reverse_sub, h.term_page]
    simp only [k, h.term_page]
  · have e : h.extendHom f ≫ g' = h.extendHom (f ≫ g) :=
      TermContext.hom_ext fun i => by
        rw [TermContext.term_comp, k]
        exact (h.validRead (g.term i)).compatible_extension f
    rw [bind_bind, bind_bind, e]
    exact (h.validRead t).compatible_extension _

def extend : SubstitutionMap q where
  term := h.term
  support t := by rw [← support,h.term_page,Wiring.reverse_used,support]
  variable_eq x i := by
    refine (h.represents _).unique (h.validRead _) ⟨?_, fun {z} f => ?_⟩
    · rw [wiring_var, wiring_var, Wiring.reverse_var]
      simp only [h.size]
    · rw [bind_var, bind_var];rfl
  substitution t g hg k := h.term_bind t ⟨g, hg⟩ ⟨_, k⟩ (fun _ => rfl)

lemma agrees : Agrees b h.extend where
  size := h.size
  page := h.term_page

lemma extend_term (w : Term z a) :
    h.extend.term (r.term w) = s.term w := by
  have e := (h.validRead (r.term w)).compatible_extension (𝟙 _)
  erw [extendHom_id, bind_id, bind_id, h.seed_term] at e
  exact e

end ExtendRenaming

omit [StrandGrammar C] [StrandGrammar D] in
private lemma term_asVar (s : SubstitutionMap q) (i : x.Pos) (e : x.color i = c) :
    s.term (x.asVar i c e) = (x.post q).asVar i (q c) (congrArg q e) := by
  subst c
  exact s.variable_eq _ _

lemma SiteInjection.map_fill (a : SiteInjection x x') (s : SubstitutionMap q)
    (hq : ∀ c, shape (q c) = PortShape.strand ↔ shape c = PortShape.strand) :
    s.raw.map a.fill = (a.post q hq).fill := by
  refine (a.post q hq).fill_unique fun i => ?_
  change s.term (a.fill.term (a.read i)) = _
  rw [a.fill_read, term_asVar]
  rfl

theorem PreservesSites.detect_term {b} (hr : PreservesSites r) {s s' : SubstitutionMap q}
    (hs : Agrees b s) (hs' : Agrees b s')
    (h : ∀ {z : TermContext A} {a} (w : Term z a), s.term (r.term w) = s'.term (r.term w))
    (t : Term x c) : s.term t = s'.term t := by
  have eq {z : TermContext A} {c} (v : Term (z.post p) c) :
      s.term v = s'.term v := by
    by_cases hc : shape c = PortShape.strand
    · apply strand_ext
      · rw [hs.size, hc, reverse_strand]
      · rw [hs.page, hs'.page]
    obtain ⟨a, rfl⟩ := (hr.image _).mpr hc
    obtain ⟨w, rfl⟩ := (hr.resolvedTangle _ _).2 v
    exact h _
  obtain ⟨z, ⟨a⟩⟩ := hr.exists_liftedContext x
  have hq (c : C) : shape (q c) = PortShape.strand ↔ shape c = PortShape.strand := by
    rw [hs.size, reverse_strand_iff]
  apply (a.post q hq).detect (by rw [hs.page, hs'.page])

  have e := eq (substitute a.fill t)
  erw [term_bind, term_bind, a.map_fill s hq, a.map_fill s' hq] at e
  exact e

end StrandGrammar

namespace Raw

variable {C : Type u} [SubstitutionSystem.{v} C] {D : Type u'} [SubstitutionSystem.{v'} D]
  {q q' : C → D} {c : C}

private def one (c : C) : TermContext C := ⟨1, fun _ => c⟩

omit [SubstitutionSystem C] in
private theorem one_inj : Injective (one : C → TermContext C) := by
  intro x y e
  exact congrFun (eq_of_heq (TermContext.ext_iff.mp e).2) (0 : Fin 1)

theorem color {s : SubstitutionMap q} {s' : SubstitutionMap q'} (h : s.raw = s'.raw) (c : C) :
    q c = q' c :=
  one_inj (congrArg (fun F => F.obj (one c)) h)

theorem term {s s' : SubstitutionMap q} (h : s.raw = s'.raw) {x : TermContext C} (t : Term x c) :
    s.term t = s'.term t := by
  let f : x ⟶ one c := ⟨fun _ => t, fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _⟩
  have e : s.raw.map f = s'.raw.map f := by
    have k := CategoryTheory.Functor.congr_hom h f
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at k
    exact k
  exact congrArg (fun a => a.term (0 : Fin 1)) e

end Raw

namespace StrandGrammar

variable {C : Type u} [SubstitutionSystem.{v} C] [StrandGrammar C]
  {D : Type u'} [SubstitutionSystem.{v'} D] [StrandGrammar D]
  {A : Type u''} [SubstitutionSystem.{v''} A]
  {q q' : C → D} {p : A → C} {r : SubstitutionMap p}
variable {b}

theorem Agrees.preservesStrand {s : SubstitutionMap q} (hs : Agrees b s) :
    q StrandGrammar.strand = StrandGrammar.strand :=
  shape_eq_strand_iff.mp <| by rw [hs.size,strand_shape,reverse_strand]

theorem PreservesSites.detect_raw (hr : PreservesSites r)
    {s : SubstitutionMap q} {s' : SubstitutionMap q'} (hs : Agrees b s) (hs' : Agrees b s')
    (h : r.raw ⋙ s.raw = r.raw ⋙ s'.raw) :
    s.raw = s'.raw := by
  change (r.comp s).raw = (r.comp s').raw at h
  obtain rfl : q = q' := funext fun c => by
    by_cases hc : shape c = PortShape.strand
    · rw [shape_eq_strand_iff.mp hc, hs.preservesStrand, hs'.preservesStrand]
    obtain ⟨a, rfl⟩ := (hr.image _).mpr hc
    exact Raw.color h a
  exact SubstitutionMap.raw_eq_of_term (fun _ => rfl) fun _ _ t =>
    heq_of_eq (hr.detect_term hs hs' (fun w => Raw.term h w) t)

theorem Agrees.id : Agrees false (SubstitutionMap.id C) where
  size _ := rfl
  page _ := rfl

theorem Agrees.then [StrandGrammar A] {b'} {s : SubstitutionMap q}
    (hr : Agrees b r) (hs : Agrees b' s) : Agrees (xor b b') (r.comp s) where
  size c := by rw [comp_apply,hs.size,hr.size,reverse_reverse]
  page t := by
    change wiring (s.term (r.term t)) = _
    rw [hs.page, hr.page, Wiring.reverse_reverse]

theorem ExtendRenaming.extend_raw {s : SubstitutionMap (q ∘ p)} (h : ExtendRenaming b r q s) :
    r.raw ⋙ h.extend.raw = s.raw :=
  SubstitutionMap.raw_eq_of_term (r := r.comp h.extend) (fun _ => rfl)
    fun _ _ t => heq_of_eq (h.extend_term t)

end StrandGrammar

namespace StrandGrammar

universe u₁ u₂ v₁ v₂
variable {L : Type u₁} [Category.{v₁} L] {M : Type u₂} [Category.{v₂} M]
variable {C : L → Type u} [∀ i, SubstitutionSystem.{v} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C]
  {D : M → Type u'} [∀ i, SubstitutionSystem.{v'} (D i)] [∀ i, StrandGrammar (D i)]
    [IndexedSubstitution D]
  {F : L ⥤ M}

theorem agrees_lect [FunctorialWiring C] {i j : L} (f : i ⟶ j) :
    Agrees false (IndexedSubstitution.rename (C := C) f) :=
  ⟨FunctorialWiring.shape_carry f, FunctorialWiring.wiring_carry f⟩

theorem preservesWiring_iff (p : IndexedSubstitution.Map C D F) :
    PreservesWiring b p ↔ ∀ i, Agrees b (p.map i) :=
  ⟨fun h _ => ⟨h.shape_send, h.wiring_send⟩, fun h => ⟨fun {_} => (h _).size,
    fun {_} => (h _).page⟩⟩

variable {A : L → Type u''} [∀ i, SubstitutionSystem.{v''} (A i)] [IndexedSubstitution A]

/-- Extension data given color action and site renames. -/
structure LiftedRenaming (r : IndexedSubstitution.Map A C (𝟭 L)) (F : L ⥤ M)
    (q : ∀ i, C i → D (F.obj i)) where
  site (i) : SubstitutionMap (q i ∘ r.send i)
  extendRenaming (i) : ExtendRenaming b (r.map i) (q i) (site i)
  natural {i j} (f : i ⟶ j) :
    (site i).raw ⋙ (IndexedSubstitution.rename (F.map f)).raw =
      (IndexedSubstitution.rename f).raw ⋙ (site j).raw

namespace LiftedRenaming

variable [FunctorialWiring C] [FunctorialWiring D] {b}
  {r : IndexedSubstitution.Map A C (𝟭 L)} {q : ∀ i, C i → D (F.obj i)}
  (k : LiftedRenaming b r F (D := D) q)

def sub : IndexedSubstitution.Map C D F where
  send := q
  map i := (k.extendRenaming i).extend
  nat {i j} f := by
    have hs := ((k.extendRenaming i).agrees.then (agrees_lect (F.map f)))
    have ht := ((agrees_lect f).then (k.extendRenaming j).agrees)
    rw [Bool.xor_false] at hs
    rw [Bool.false_xor] at ht
    apply (k.extendRenaming i).source.detect_raw hs ht
    erw [SubstitutionMap.raw_comp, SubstitutionMap.raw_comp,
      ← CategoryTheory.Functor.assoc, (k.extendRenaming i).extend_raw,
      ← CategoryTheory.Functor.assoc, r.nat, CategoryTheory.Functor.assoc,
      (k.extendRenaming j).extend_raw, k.natural]

theorem preservesWiring : PreservesWiring b k.sub :=
  (preservesWiring_iff ..).mpr fun i => (k.extendRenaming i).agrees

end LiftedRenaming
end StrandGrammar

end

end OAI.Geometry.Skein.WeightedTangle.PortAction
