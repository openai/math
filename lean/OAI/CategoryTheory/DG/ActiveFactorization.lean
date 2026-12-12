import Mathlib.CategoryTheory.Monoidal.Types.Basic
import OAI.CategoryTheory.DG.SplitRestriction

/-!
Every arrow factors through projection onto its support. This extends binary splitting to pairs of
arrows with complementary supports.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Category

set_option backward.isDefEq.respectTransparency false

universe v v' u u'

open MonoidalCategory

universe v'' u''
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {K : Type u'} [Category.{v'} K] [HasProjections K] {F : J ⥤ K}
  {C : Type u''} [Category.{v''} C] [MonoidalCategory C] [SymmetricCategory C]

variable {w x y a b a' b' : J}

def Complementary (f : x ⟶ a) (g : x ⟶ b) : Prop := live g = (live f)ᶜ

variable {f : x ⟶ a} {g : x ⟶ b}

lemma Cuts.complementary (c : Cuts f g) : Complementary f g := c.compl

lemma Complementary.flip (h : Complementary f g) : Complementary g f := by
  unfold Complementary at *
  rw [h, compl_compl]

lemma Complementary.pre (h : Complementary f g) {i : w ⟶ x} (hi : Active i) :
    Complementary (i ≫ f) (i ≫ g) := hi.comp_live_compl h

lemma Complementary.post (h : Complementary f g) {l : a ⟶ a'} {r : b ⟶ b'}
    (hl : Active l) (hr : Active r) :
    Complementary (f ≫ l) (g ≫ r) := by
  simpa [Complementary, hl.live_comp, hr.live_comp] using h

/-- The unique factorisation of an arrow. -/
structure ActiveFactor (f : x ⟶ a) extends ProjectionFrom x where
  tail : obj ⟶ a
  active : Active tail
  w : map ≫ tail = f

attribute [reassoc] ActiveFactor.w

namespace ActiveFactor
variable (p : ActiveFactor f) (q : ActiveFactor g)

lemma live_map : live p.map = live f := by rw [← p.active.live_comp p.map, p.w]

lemma nonempty (f : x ⟶ a) : Nonempty (ActiveFactor f) := by
  obtain ⟨_, _, _, hp, ha, e⟩ := HasProjections.factor f
  exact ⟨⟨⟨_, _, hp⟩, _, ha, e⟩⟩

lemma unique (p r : ActiveFactor f) : p = r := by
  have e : p.toProjectionFrom = r.toProjectionFrom :=
    ProjectionFrom.ext (by rw [p.live_map, r.live_map])
  obtain ⟨p, t, _, w⟩ := p
  obtain ⟨r, s, _, v⟩ := r
  change p = r at e
  subst r
  have := HasProjections.proj_epi p.good
  have : t = s := (cancel_epi p.map).mp (w.trans v.symm)
  subst s
  rfl

instance : Unique (ActiveFactor f) where
  default := Classical.choice (nonempty _)
  uniq _ := unique _ _

lemma cuts (h : Complementary f g) : Cuts p.map q.map :=
  ⟨p.good, q.good, by rw [p.live_map, q.live_map]; exact h⟩

def lift (s : PreservesCuts F) : ActiveFactor (F.map f) where
  obj := F.obj p.obj
  map := F.map p.map
  good := s.projects p.good
  tail := F.map p.tail
  active := s.active p.active
  w := by rw [← F.map_comp, p.w]

def proj (hf : Projects f) : ActiveFactor f where
  obj := a
  map := f
  good := hf
  tail := 𝟙 _
  active := Active.id _
  w := comp_id _

def post {l : a ⟶ a'} (hl : Active l) : ActiveFactor (f ≫ l) where
  toProjectionFrom := p.toProjectionFrom
  tail := p.tail ≫ l
  active := p.active.comp hl
  w := p.w_assoc _

variable {l : a ⟶ b}

private lemma live_mono (e : f ≫ l = g) : live q.map ⊆ live p.map := by
  rw [p.live_map, q.live_map, ← e]
  exact live_comp_le ..

def restrict (e : f ≫ l = g) : ActiveFactor (p.tail ≫ l) where
  obj := q.obj
  map := p.toProjectionFrom.restrict q.toProjectionFrom (p.live_mono q e)
  good := p.restrict_good _ _
  tail := q.tail
  active := q.active
  w := by
    have := HasProjections.proj_epi p.good
    rw [← cancel_epi p.map, p.restrict_comm_assoc, p.w_assoc, q.w, e]

@[reassoc] lemma restrict_comm (e : f ≫ l = g) :
    p.map ≫ (p.restrict q e).map = q.map := p.toProjectionFrom.restrict_comm _ (p.live_mono q e)

end ActiveFactor

lemma PreservesCuts.complementary (s : PreservesCuts F) (h : Complementary f g) :
    Complementary (F.map f) (F.map g) := by
  let p : ActiveFactor f := default
  let q : ActiveFactor g := default
  have t := s.cuts (p.cuts q h)
  unfold Complementary
  rw [← (q.lift s).live_map, ← (p.lift s).live_map]
  exact t.compl

namespace SplitDiagram
variable (X : SplitDiagram J C)

def fork (h : Complementary f g) : X.obj x ⟶ X.obj a ⊗ X.obj b :=
  let p : ActiveFactor f := default
  let q : ActiveFactor g := default
  X.split (p.cuts q h) ≫ (X.map p.active ⊗ₘ X.map q.active)

@[reassoc] lemma fork_eq (h : Complementary f g) (p : ActiveFactor f) (q : ActiveFactor g) :
    X.fork h = X.split (p.cuts q h) ≫ (X.map p.active ⊗ₘ X.map q.active) := by
  rw [p.unique default, q.unique default]
  rfl

@[reassoc] lemma fork_cut (c : Cuts f g) : X.fork c.complementary = X.split c := by
  rw [fork_eq _ _ (.proj c.fst) (.proj c.snd)]
  change X.split c ≫ (X.map (Active.id _) ⊗ₘ X.map (Active.id _)) = _
  simp

lemma fork_congr {f' : x ⟶ a} {g' : x ⟶ b} (h : Complementary f g) (k : Complementary f' g')
    (e₁ : f = f') (e₂ : g = g') : X.fork h = X.fork k := by subst f'; subst g'; rfl

@[reassoc] lemma fork_post (h : Complementary f g) {l : a ⟶ a'} {r : b ⟶ b'}
    (hl : Active l) (hr : Active r) :
    X.fork (h.post hl hr) = X.fork h ≫ (X.map hl ⊗ₘ X.map hr) := by
  let p : ActiveFactor f := default
  let q : ActiveFactor g := default
  rw [fork_eq _ _ (p.post hl) (q.post hr), fork_eq _ _ p q, assoc]
  rw [tensorHom_comp_tensorHom, ← map_comp, ← map_comp]

private def preActiveFactor (p : ActiveFactor f) {i : w ⟶ x} (t : ActiveFactor (i ≫ p.map)) :
    ActiveFactor (i ≫ f) where
  toProjectionFrom := t.toProjectionFrom
  tail := t.tail ≫ p.tail
  active := t.active.comp p.active
  w := by rw [t.w_assoc, assoc, p.w]

@[reassoc] lemma fork_pre (h : Complementary f g) {i : w ⟶ x} (hi : Active i) :
    X.map hi ≫ X.fork h = X.fork (h.pre hi) := by
  let p : ActiveFactor f := default
  let q : ActiveFactor g := default
  let t : ActiveFactor (i ≫ p.map) := default
  let u : ActiveFactor (i ≫ q.map) := default
  have c := t.cuts u ((p.cuts q h).complementary.pre hi)
  rw [fork_eq _ _ p q, fork_eq _ _ (preActiveFactor p t) (preActiveFactor q u),
    X.natural_assoc c _ hi t.active u.active t.w.symm u.w.symm,
    tensorHom_comp_tensorHom, ← map_comp, ← map_comp]

@[reassoc] lemma fork_natural {i : x ⟶ y} {l : a ⟶ a'} {r : b ⟶ b'}
    {f' : y ⟶ a'} {g' : y ⟶ b'}
    (hx : Complementary f g) (hy : Complementary f' g') (hi : Active i) (hl : Active l)
      (hr : Active r)
    (el : i ≫ f' = f ≫ l) (er : i ≫ g' = g ≫ r) :
    X.map hi ≫ X.fork hy = X.fork hx ≫ (X.map hl ⊗ₘ X.map hr) := by
  rw [fork_pre, ← fork_post]
  exact X.fork_congr _ _ el er

@[reassoc] lemma Hom.fork {X Y : SplitDiagram J C} (l : X ⟶ Y) (h : Complementary f g) :
    l.app x ≫ Y.fork h = X.fork h ≫ (l.app a ⊗ₘ l.app b) := by
  let p : ActiveFactor f := default
  let q : ActiveFactor g := default
  rw [Y.fork_eq h p q, X.fork_eq h p q, l.split_assoc, assoc,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, natural, natural]

@[reassoc] lemma fork_flip (h : Complementary f g) :
    X.fork h.flip = X.fork h ≫ (β_ _ _).hom := by
  let p : ActiveFactor f := default
  let q : ActiveFactor g := default
  rw [fork_eq _ _ q p, fork_eq _ _ p q, X.flip (p.cuts q h), assoc, assoc,
    BraidedCategory.braiding_naturality]

@[reassoc] lemma fork_cons {q : x ⟶ x} (h : Complementary f q)
    (eq : q = 𝟙 x) (he : IsEmpty (Slot a)) :
    X.fork h ≫ (X.unit he).hom ▷ X.obj x = (λ_ _).inv := by
  subst q
  let p : ActiveFactor f := default
  have d : Cuts p.map (𝟙 x) := p.cuts (.proj (proj_id _)) h
  rw [fork_eq _ _ p (.proj (proj_id _))]
  change (X.split d ≫ (X.map p.active ⊗ₘ X.map (Active.id x))) ≫ _ = _
  rw [map_id, tensorHom_id, assoc, ← comp_whiskerRight,
    X.unit_natural _ (p.active.isEmpty he), X.cons d rfl]

omit [SymmetricCategory C] in
private lemma comp_tensor_left {B B' D D' E : C} (k : B ⟶ B') (l : B' ⟶ E) (f : D ⟶ D') :
    (k ≫ l) ⊗ₘ f = k ▷ D ≫ (l ⊗ₘ f) := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, id_comp]

omit [SymmetricCategory C] in
private lemma comp_tensor_right {B B' D D' E : C} (k : B ⟶ B') (l : B' ⟶ E) (f : D ⟶ D') :
    f ⊗ₘ (k ≫ l) = D ◁ k ≫ (f ⊗ₘ l) := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, id_comp]

@[reassoc] lemma fork_coassoc {c ab bc : J} {i : x ⟶ ab} {j : x ⟶ bc}
    {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {s : bc ⟶ c}
    {l : x ⟶ a} {h : x ⟶ c} (d : Complementary p q) (e : Complementary r s)
    (f : Complementary i h) (g : Complementary l j) (e₁ : i ≫ p = l)
    (e₂ : i ≫ q = j ≫ r) (e₃ : j ≫ s = h) :
    X.fork f ≫ X.fork d ▷ X.obj c ≫ (α_ _ _ _).hom =
      X.fork g ≫ X.obj a ◁ X.fork e := by
  let I : ActiveFactor i := default
  let J' : ActiveFactor j := default
  let A : ActiveFactor l := default
  let B : ActiveFactor (j ≫ r) := default
  let D : ActiveFactor h := default
  rw [fork_eq _ _ I D, fork_eq _ _ A J',
    ← tensorHom_id, ← id_tensorHom, assoc, assoc,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, comp_id, comp_id,
    fork_pre, fork_pre,
    fork_eq _ _ (I.restrict A e₁) (I.restrict B e₂),
    fork_eq _ _ (J'.restrict (l := r) B rfl) (J'.restrict D e₃),
    comp_tensor_left, comp_tensor_right, assoc, associator_naturality]
  exact X.coassoc_assoc
    ((I.restrict A e₁).cuts (I.restrict B e₂) (d.pre I.active))
    ((J'.restrict (l := r) B rfl).cuts (J'.restrict D e₃) (e.pre J'.active))
    (I.cuts D f) (A.cuts J' g)
    (I.restrict_comm A e₁)
    ((I.restrict_comm B e₂).trans (J'.restrict_comm (l := r) B rfl).symm)
    (J'.restrict_comm D e₃) _

end SplitDiagram

lemma PreservesCuts.pull_fork (s : PreservesCuts F) (X : SplitDiagram K C) (h : Complementary f g) :
    (s.pullObj X).fork h = X.fork (s.complementary h) := by
  let p : ActiveFactor f := default
  let q : ActiveFactor g := default
  rw [SplitDiagram.fork_eq _ _ p q, SplitDiagram.fork_eq _ _ (p.lift s) (q.lift s)]
  rfl

/-- A projection up to canonical isomorphism. -/
def ProjectionUpToIso (f : x ⟶ a) : Prop := ∃ p : ActiveFactor f, IsIso p.tail

lemma Active.fromIso (f : x ⟶ a) [IsIso f] : Active f := by
  have := live_comp_le f (inv f)
  rw [IsIso.hom_inv_id, live_id] at this
  exact fun _ => this trivial

lemma SplitDiagram.map_iso (X : SplitDiagram J C) (hf : Active f) [IsIso f] : IsIso (X.map hf) := by
  refine ⟨X.map (.fromIso (inv f)), ?_, ?_⟩
  · rw [← map_comp]
    simp
  · rw [← map_comp]
    simp

lemma SplitDiagram.Segal.fork [Relative C] {X : SplitDiagram J C}
    (hx : X.Segal) (h : Complementary f g) (hf : ProjectionUpToIso f) (hg : ProjectionUpToIso g) :
    WeakEq (X.fork h) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  have := X.map_iso p.active
  have := X.map_iso q.active
  rw [X.fork_eq _ p q]
  exact WeakEq.comp (hx _) (WeakEq.iso _)

namespace TermContext
open Function SubstitutionSystem
variable {D : Type u} [SubstitutionSystem.{v} D] {x y z : TermContext D}

private lemma select_comp_of_eq {r : y.Pos → x.Pos} {s : z.Pos → y.Pos}
    {t : z.Pos → x.Pos} {ri rc si sc ti tc}
    (h : ∀ i, r (s i) = t i) :
    x.select y r ri rc ≫ y.select z s si sc = x.select z t ti tc := by
  obtain rfl : r ∘ s = t := funext h
  apply hom_ext
  intro i
  have aux (j : y.Pos) {c : D} (e : y.color j = c) :
      sub (y.asVar j c e) (x.select y r ri rc).term (x.select y r ri rc).apart =
        x.asVar (r j) c ((rc j).trans e) := by subst c; exact var_sub ..
  exact aux (s i) (sc i)

lemma isIso_select_equivalence (e : y.Pos ≃ x.Pos) (hc) :
    IsIso (x.select y e e.injective hc) := by
  have hc' : ∀ i, y.color (e.symm i) = x.color i := by
    intro i; rw [← hc, e.apply_symm_apply]
  refine ⟨y.select x e.symm e.symm.injective hc', ?_, ?_⟩
  · change _ = x.select x id injective_id (fun _ => rfl)
    exact select_comp_of_eq e.apply_symm_apply
  · change _ = y.select y id injective_id (fun _ => rfl)
    exact select_comp_of_eq e.symm_apply_apply

lemma projectionUpToIso_select (r : y.Pos → x.Pos) (ri rc) :
    ProjectionUpToIso (x.select y r ri rc) := by
  classical
  obtain ⟨m, s, hs, he⟩ : ∃ m, ∃ s : Fin m → x.Pos, StrictMono s ∧ Set.range s = Set.range r :=
    ⟨_, _, ((Set.range r).toFinset.orderEmbOfFin rfl).strictMono, by simp⟩
  let e₀ := (Equiv.ofInjective r ri).trans (Set.equivOfEq he.symm)
  let e : y.Pos ≃ (x.pre s).Pos := e₀.trans (Equiv.ofInjective s hs.injective).symm
  have h (i) : s (e i) = r i :=
    congrArg Subtype.val ((Equiv.ofInjective s hs.injective).apply_symm_apply (e₀ i))
  have ec (i) : (x.pre s).color (e i) = y.color i :=
    (congrArg x.color (h i)).trans (rc i)
  have := isIso_select_equivalence e ec
  refine ⟨⟨⟨_, _, x.projects_pick s hs⟩, _, .fromIso ((x.pre s).select y e e.injective ec), ?_⟩,
      this⟩
  change x.select (x.pre s) s hs.injective (fun _ => rfl) ≫ _ = _
  exact select_comp_of_eq h

end TermContext

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Category

set_option backward.isDefEq.respectTransparency false

universe v v' u u'

variable {J : Type u} [Category.{v} J] [HasProjections J]
  {K : Type u'} [Category.{v'} K] [HasProjections K] {F : J ⥤ K}

structure LiftsCuts (F : J ⥤ K) : Prop extends PreservesSlots F where
  nullary {y : K} (hy : IsEmpty (Slot y)) : ∃ (x : J) (f : F.obj x ⟶ y), Active f
  combine {y a b : K} {p : y ⟶ a} {q : y ⟶ b} (c : Cuts p q)
    {s t : J} {l : F.obj s ⟶ a} {r : F.obj t ⟶ b}
    (hl : Active l) (hr : Active r) :
    ∃ (x : J) (i : x ⟶ s) (j : x ⟶ t) (f : F.obj x ⟶ y),
      Cuts i j ∧ Active f ∧ f ≫ p = F.map i ≫ l ∧ f ≫ q = F.map j ≫ r

variable {C : Type u} [SubstitutionSystem.{v} C] {D : Type u'} [SubstitutionSystem.{v'} D]
open Function

namespace TermContext
open SubstitutionSystem
variable {a b x w : TermContext C}

omit [SubstitutionSystem C] in
private lemma range_add (m n : ℕ) :
    Set.range (@Fin.natAdd n m) = (Set.range (Fin.castAdd n : Fin m → _))ᶜ := by
  ext i
  constructor
  · rintro ⟨j, rfl⟩ ⟨k, h⟩
    have : k.val = m + j.val := congrArg Fin.val h
    omega
  · cases i using Fin.addCases
    · intro h
      exact (h ⟨_, rfl⟩).elim
    · exact fun _ => ⟨_, rfl⟩

lemma both_outputs (a b : TermContext C) :
    ∃ (x : TermContext C) (i : x ⟶ a) (j : x ⟶ b), Cuts i j := by
  let x : TermContext C := ⟨a.len + b.len, Fin.append a.color b.color⟩
  refine ⟨x, _, _,
    projects_select (x := x) _ (Fin.strictMono_castAdd _) (Fin.append_left a.color b.color),
    projects_select (x := x) _ (Fin.strictMono_natAdd _) (Fin.append_right a.color b.color),
    ?_⟩
  rw [select_live, select_live]
  exact range_add _ _

private lemma glue_terms {I J U : Type} {u : I → U} {v : J → U}
    (hu : Injective u) (hv : Injective v) (d : Set.range v = (Set.range u)ᶜ)
    (P : U → Sort v) (l : ∀ i, P (u i)) (r : ∀ j, P (v j)) :
    ∃ t : ∀ k, P k, (∀ i, t (u i) = l i) ∧ ∀ j, t (v j) = r j := by
  have dis i j : u i ≠ v j := by
    have : v j ∈ (Set.range u)ᶜ := by rw [← d]; exact ⟨_,rfl⟩
    exact fun h => this ⟨i, h⟩
  have h : Bijective (Sum.elim u v) := by
    constructor
    · rintro (i|j) (i'|j') e
      · exact congrArg _ (hu e)
      · exact (dis _ _ e).elim
      · exact (dis _ _ e.symm).elim
      · exact congrArg _ (hv e)
    · intro k
      by_cases hk : k ∈ Set.range u
      · exact ⟨.inl _, hk.choose_spec⟩
      · have : k ∈ Set.range v := by rw [d]; exact hk
        exact ⟨.inr _, this.choose_spec⟩
  let e := Equiv.ofBijective _ h
  let f : ∀ i, P (e i)
    | .inl i => l i
    | .inr j => r j
  exact ⟨e.piCongrLeft P f, fun i => e.piCongrLeft_apply_apply P f (.inl i),
    fun j => e.piCongrLeft_apply_apply P f (.inr j)⟩

lemma glue_cut {p : w ⟶ a} {q : w ⟶ b} (c : Cuts p q)
    {l : x ⟶ a} {r : x ⟶ b} (s : Complementary l r) :
    ∃ f : x ⟶ w, Active f ∧ f ≫ p = l ∧ f ≫ q = r := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, d⟩ := c
  rw [pick_live, pick_live] at d
  obtain ⟨t, tl, tr⟩ := glue_terms hu.injective hv.injective d
    (fun i => Term x (w.color i)) l.term r.term
  have cover i : i ∈ Set.range u ∨ i ∈ Set.range v := by rw [d]; exact em _
  unfold Complementary at s
  have dis (i j k) (hi : k ∈ used (l.term i)) (hj : k ∈ used (r.term j)) : False := by
    have : k ∈ live r := ⟨j, (slotMap_some_iff ..).mpr hj⟩
    rw [s] at this
    exact this ⟨i, (slotMap_some_iff ..).mpr hi⟩
  have ht : DisjointSupports (fun i => used (t i)) := by
    intro i j k
    dsimp only
    rcases cover i with ⟨i,rfl⟩|⟨i,rfl⟩ <;>
      rcases cover j with ⟨j,rfl⟩|⟨j,rfl⟩ <;> simp only [tl,tr] <;> intro hi hj
    · exact congrArg _ (l.apart hi hj)
    · exact (dis _ _ _ hi hj).elim
    · exact (dis _ _ _ hj hi).elim
    · exact congrArg _ (r.apart hi hj)
  refine ⟨⟨t, ht⟩, (active_iff _).mpr ?_, hom_ext ?_, hom_ext ?_⟩
  · intro k
    change ∃ i, k ∈ used (t i)
    have : k ∈ live l ∨ k ∈ live r := by rw [s]; exact em _
    rcases this with ⟨i,h⟩ | ⟨i,h⟩
    · exact ⟨u i, by rw [tl]; exact (slotMap_some_iff ..).mp h⟩
    · exact ⟨v i, by rw [tr]; exact (slotMap_some_iff ..).mp h⟩
  · exact fun i => (var_sub (u i) t ht).trans (tl i)
  · exact fun i => (var_sub (v i) t ht).trans (tr i)

end TermContext

lemma PreservesSlots.liftsCuts {F : TermContext C ⥤ TermContext D} (h : PreservesSlots F) :
    LiftsCuts F where
  toPreservesSlots := h
  nullary {y} hy := by
    have hx := h.blank ctx⟦⟧ ⟨Fin.elim0⟩
    let f : F.obj ctx⟦⟧ ⟶ y :=
      ⟨fun i => (hy.false i).elim, by intro i; exact (hy.false i).elim⟩
    exact ⟨_, f, .of_isEmpty hx⟩
  combine := by
    intro _ _ _ _ _ c s t _ _ hl hr
    obtain ⟨x, i, j, d⟩ := TermContext.both_outputs s t
    obtain ⟨f, hf, el, er⟩ := TermContext.glue_cut c ((h.cuts d).complementary.post hl hr)
    exact ⟨x, i, j, f, d, hf, el, er⟩

lemma SubstitutionMap.liftsCuts {p : C → D} (r : SubstitutionMap p) : LiftsCuts r.functor :=
  r.preservesSlots.liftsCuts

namespace LiftsCuts

variable {x s : J} {a b y z : K}

def WeaklyTerminal (_R : LiftsCuts F) (f : F.obj x ⟶ y) : Prop :=
  ∀ ⦃x' : J⦄ {g : F.obj x' ⟶ y}, Active g →
    ∃ i : x' ⟶ x, F.map i ≫ f = g

lemma weaklyTerminal_id [F.Full] (R : LiftsCuts F) (x : J) :
    R.WeaklyTerminal (𝟙 (F.obj x)) :=
  fun _ g _ => ⟨F.preimage g, by simp⟩

lemma WeaklyTerminal.active {R : LiftsCuts F} {f : F.obj x ⟶ y} (h : R.WeaklyTerminal f)
    {g : F.obj s ⟶ y} (hg : Active g) :
    ∃ i : s ⟶ x, Active i ∧ F.map i ≫ f = g := by
  obtain ⟨i, rfl⟩ := h hg
  refine ⟨i, fun t => ?_, rfl⟩
  exact (R.mem_live_map i t).mp (live_comp_le _ _ (hg _))

open MonoidalCategory

def InActiveImage (_R : LiftsCuts F) (W : SplitDiagram K Type) (y : K) (i : W.obj y) : Prop :=
  ∃ (x : J) (f : F.obj x ⟶ y) (hf : Active f) (j : W.obj (F.obj x)), W.map hf j = i

variable {R : LiftsCuts F} {W : SplitDiagram K Type} {i : W.obj y}

lemma mem_image (R : LiftsCuts F) (W : SplitDiagram K Type) (j : W.obj (F.obj x)) :
    R.InActiveImage W _ j :=
  ⟨x, _, Active.id _, j, by simp⟩

lemma InActiveImage.map (h : R.InActiveImage W y i) {g : y ⟶ z} (hg : Active g) :
    R.InActiveImage W z (W.map hg i) := by
  obtain ⟨x, f, hf, j, rfl⟩ := h
  exact ⟨x, _, hf.comp hg, j, by rw [W.map_comp]; rfl⟩

lemma InActiveImage.split (h : R.InActiveImage W y i) {p : y ⟶ a} {q : y ⟶ b} (c : Cuts p q) :
    R.InActiveImage W a (W.split c i).1 ∧ R.InActiveImage W b (W.split c i).2 := by
  obtain ⟨x, f, hf, j, rfl⟩ := h
  let l : R.LiftedProjection hf c.fst := default
  let r : R.LiftedProjection hf c.snd := default
  let d := R.cuts (l.cuts r c)
  have e := ConcreteCategory.congr_hom
    (W.natural d c hf l.active r.active l.w.symm r.w.symm) j
  simp only [ConcreteCategory.comp_apply] at e
  rw [e]
  exact ⟨⟨_, _, l.active, (W.split d j).1, rfl⟩, ⟨_, _, r.active, (W.split d j).2, rfl⟩⟩

variable (R W)

lemma inActiveImage_blank (hy : IsEmpty (Slot y)) (i : W.obj y) : R.InActiveImage W y i := by
  obtain ⟨x, f, hf⟩ := R.nullary hy
  let hx := hf.isEmpty hy
  let j := (W.unit hx).inv ((W.unit hy).hom i)
  refine ⟨x, f, hf, j, ?_⟩
  have e : (W.unit hy).hom ≫ (W.unit hx).inv ≫ W.map hf = 𝟙 _ := by
    rw [← cancel_mono (W.unit hy).hom, assoc, assoc, W.unit_natural _ hx]
    simp
  exact ConcreteCategory.congr_hom e i

abbrev Image (y : K) := {i // R.InActiveImage W y i}

private lemma pair {a b : K} {x x' : R.Image W a ⊗ R.Image W b}
    (e : (x.1.val, x.2.val) = (x'.1.val, x'.2.val)) : x = x' :=
  Prod.ext (Subtype.ext (Prod.mk.inj e).1) (Subtype.ext (Prod.mk.inj e).2)

def imageDiagram : SplitDiagram K Type where
  obj := R.Image W
  map hf := ↾fun i => ⟨_, i.2.map hf⟩
  map_id y := ConcreteCategory.hom_ext _ _ fun i =>
    Subtype.ext (ConcreteCategory.congr_hom (W.map_id y) i.val)
  map_comp hf hg := ConcreteCategory.hom_ext _ _ fun i =>
    Subtype.ext (ConcreteCategory.congr_hom (W.map_comp hf hg) i.val)
  unit hy := {
    hom := ↾fun i => (W.unit hy).hom i.val
    inv := ↾fun i => ⟨(W.unit hy).inv i, R.inActiveImage_blank W hy _⟩
    hom_inv_id := ConcreteCategory.hom_ext _ _ fun i =>
      Subtype.ext (ConcreteCategory.congr_hom (W.unit hy).hom_inv_id i.val)
    inv_hom_id := ConcreteCategory.hom_ext _ _ fun _ => rfl
  }
  unit_natural _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl
  split c := ↾fun i => (⟨_, (i.2.split c).1⟩, ⟨_, (i.2.split c).2⟩)
  natural c d hf hl hr el er := ConcreteCategory.hom_ext _ _ fun i =>
    pair R W (ConcreteCategory.congr_hom (W.natural c d hf hl hr el er) i.val)
  flip c := ConcreteCategory.hom_ext _ _ fun i =>
    pair R W (ConcreteCategory.congr_hom (W.flip c) i.val)
  cons c e h := ConcreteCategory.hom_ext _ _ fun i => by
    have eq := ConcreteCategory.congr_hom (W.cons c e h) i.val
    exact Prod.ext rfl (Subtype.ext
      (congrArg Prod.snd eq))
  coassoc d e f g l m n := ConcreteCategory.hom_ext _ _ fun i => by
    have eq := ConcreteCategory.congr_hom (W.coassoc d e f g l m n) i.val
    exact Prod.ext (Subtype.ext (congrArg Prod.fst eq))
      (pair R W (congrArg Prod.snd eq))

def inclusion : R.imageDiagram W ⟶ W where
  app _ := ↾Subtype.val
  natural _ := rfl
  unit _ := rfl
  split _ := rfl

end LiftsCuts

end

end OAI.CategoryTheory.DG
