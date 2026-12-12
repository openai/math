import OAI.Geometry.Skein.SeamGrammar.EdgeSchedules

/-!
Substitution and relabeling transport seam schedules. Marked inputs extend the syntax of seam words.
-/

namespace OAI.Geometry.Skein.SeamGrammar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Set Function Filter
open scoped _root_.Topology

open EnhancedSewing OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Collar PhasedTangle
  FramedFamily

universe u v
variable {C : Type u} [WordGrammar C] {r : AnchorSystem C} {c d : C} {x : TermContext C}

/-! `Schedule` identity & substitution. Also transfer under `WordMap`/relabel. -/

def EdgeLayout.id (r : AnchorSystem C) (c : C) : EdgeLayout r c c where
  dest e := e
  profiles _ := 1
  keeps := r.keeps_refl
  fixesEnd e b _ := by rw [div_self (r.scale_pos e).ne']; exact CollarProfile.fixesEnd_one b
  separated ne eq := (ne eq).elim

def EdgeLayout.trans {a : C} (p : EdgeLayout r c d) (q : EdgeLayout r d a) : EdgeLayout r c a where
  dest e := q.dest (p.dest e)
  profiles e := q.profiles (p.dest e) * p.profiles e
  keeps e b h := (p.keeps e b h).trans (q.keeps _ b ((p.keeps _).anchor h))
  fixesEnd e b h := by
    have hh := (q.fixesEnd _ _ ((p.keeps _).anchor h)).mul (p.fixesEnd _ _ h)
    rw [mul_comm (_/_), div_mul_div_cancel₀ (r.scale_pos (p.dest e)).ne'] at hh
    exact hh
  separated {e e'} ne eq := by
    by_cases h : p.dest e = p.dest e'
    · rw [h]
      exact (p.separated ne h).imp (·.stretch _) (·.stretch _)
    exact (q.separated h eq).imp (·.inset _ _) (·.inset _ _)

theorem keyFree_var (x : TermContext C) (i : x.Pos) : KeyFree (Expr.var x i) := by
  intro f L m
  cases List.mem_singleton.mp m
  exact ⟨_, _, rfl⟩

namespace Schedule

private def varLayout (r : AnchorSystem C) (x : TermContext C) (j i : x.Pos)
    (hi : i ∈ (Expr.var x j).support) : EdgeLayout r (x.color i) (x.color j) :=
  (Finset.mem_singleton.mp hi : i = j) ▸ EdgeLayout.id r (x.color i)

private theorem vpass_self (r : AnchorSystem C) (j : x.Pos) (hi) :
    varLayout r x j j hi = .id _ _ := rfl

def var (r : AnchorSystem C) (x : TermContext C) (j : x.Pos) : Schedule r (Expr.var x j) where
  keyFree := keyFree_var _ _
  edgeLayout := varLayout r x j
  routed i hi e f _ m eq := by
    cases List.mem_singleton.mp m
    obtain ⟨h1, h2⟩ := Symbol.var.inj eq
    cases h1; rw [vpass_self]
    exact (eq_of_heq h2).symm
  order f := List.pairwise_singleton _ _

theorem var_edgeLayout (r : AnchorSystem C) (x : TermContext C) (j : x.Pos) (h) :
    (var r x j).edgeLayout j h = .id _ _ := vpass_self r j h

end Schedule

section
variable {t : Expr x c} {y : TermContext C} {f : ∀ i, Expr y (x.color i)}

theorem mem_expandOne {L : Letter x} {i : x.Pos} {e : Edge (x.color i)}
    (eq : L.sym = .var i e) {A : Letter y} (m : A ∈ expandOne (Expr.write f) L) :
    ∃ B ∈ (f i).word e, A.sym = B.sym := by
  rw [expandOne, eq] at m
  obtain ⟨_, mem, rfl⟩ := List.mem_map.mp m
  exact ⟨_, mem, rfl⟩

theorem KeyFree.sub (ht : KeyFree t) (h : ∀ i, KeyFree (f i)) (hf) : KeyFree (t.sub f hf) := by
  intro d A m
  obtain ⟨L, ml, m⟩ := List.mem_flatMap.mp m
  obtain ⟨i, e, eq⟩ := ht d L ml
  obtain ⟨B, mb, k⟩ := mem_expandOne eq m
  rw [k]
  exact h i e B mb

namespace Schedule
variable (a : Schedule r t) (b : ∀ i, Schedule r (f i))

private theorem chooseEdgeLayout (hf) {j : y.Pos} (hj : j ∈ (t.sub f hf).support) :
    ∃ p : EdgeLayout r (y.color j) c, ∀ i hi k, p = ((b i).edgeLayout j k).trans
      (a.edgeLayout i hi) := by
  obtain ⟨i, h, k⟩ := Finset.mem_biUnion.mp hj
  refine ⟨((b i).edgeLayout j k).trans (a.edgeLayout i h), fun i' h' k' => ?_⟩
  cases @hf i i' j k k'
  rfl

private def substLayout (hf) (j : y.Pos) (hj : j ∈ (t.sub f hf).support) :=
  (chooseEdgeLayout a b hf hj).choose

private theorem spass_eq {hf j hj} (i hi k) :
    substLayout a b hf j hj = ((b i).edgeLayout j k).trans (a.edgeLayout i hi) :=
  (chooseEdgeLayout a b hf hj).choose_spec _ _ _

def sub (hf) : Schedule r (t.sub f hf) where
  keyFree := a.keyFree.sub (fun i => (b i).keyFree) hf
  edgeLayout := substLayout a b hf
  routed j hj d g _ m k := by
    obtain ⟨L, ml, m⟩ := List.mem_flatMap.mp m
    obtain ⟨i, e, eq⟩ := a.keyFree g L ml
    obtain ⟨B, mb, eq'⟩ := mem_expandOne eq m
    rw [eq'] at k
    rw [spass_eq a b i (used ml eq) (used mb k)]
    dsimp [EdgeLayout.trans]
    rw [(b i).routed _ _ _ e mb k, a.routed _ _ _ g ml eq]
  order g := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro L ml
      obtain ⟨i, e, eq⟩ := a.keyFree g L ml
      unfold expandOne
      rw [eq]
      apply List.pairwise_map.mpr
      apply ((b i).order e).imp_of_mem
      intro _ _ m m' before j hj d j' hj' d' k k'
      rw [Letter.inside_sym] at k k'
      have hi := used ml eq
      rw [spass_eq a b i hi (used m k), spass_eq a b i hi (used m' k')]
      dsimp [EdgeLayout.trans]
      rw [(b i).routed _ _ _ e m k, (b i).routed _ _ _ e m' k']
      exact (before _ _ _ _ _ _ k k').stretch _
    apply (a.order g).imp_of_mem
    intro L L' ml ml' before A m A' m' j hj d j' hj' d' k k'
    obtain ⟨i, e, eq⟩ := a.keyFree g L ml
    obtain ⟨i', e', eq'⟩ := a.keyFree g L' ml'
    obtain ⟨_, mb, q⟩ := mem_expandOne eq m
    obtain ⟨_, mb', q'⟩ := mem_expandOne eq' m'
    rw [q] at k
    rw [q'] at k'
    rw [spass_eq a b i (used ml eq) (used mb k),
        spass_eq a b i' (used ml' eq') (used mb' k')]
    dsimp [EdgeLayout.trans]
    rw [(b i).routed _ _ _ e mb k, (b i').routed _ _ _ e' mb' k']
    exact (before _ _ _ _ _ _ eq eq').inset _ _

theorem sub_edgeLayout (hf) (j hj i hi k) :
    (a.sub b hf).edgeLayout j hj = ((b i).edgeLayout j k).trans (a.edgeLayout i hi) :=
  spass_eq a b (hf := hf) (hj := hj) i hi k

end Schedule
end

variable {D : Type v} [WordGrammar D] {s : AnchorSystem D} {f : C → D} {t : Expr x c}

theorem KeyFree.map (ht : KeyFree t) (p : WordMap f) : KeyFree (p.expr t) := by
  intro g A m
  obtain ⟨L, mem, rfl⟩ := List.mem_map.mp m
  obtain ⟨i, e, eq⟩ := ht _ L mem
  rw [WordMap.letter_sym, eq]
  exact ⟨_, _, rfl⟩

theorem endAt_map (p : WordMap f) (e : Edge c) (b) :
    endAt (p.edge c e) b = p.vertex (endAt e b) := by
  cases b <;> rw [endAt, p.edge_arc] <;> rfl

/-- Preservation & reflection of root test by relabeling. -/
def PreservesAnchors (r : AnchorSystem C) (s : AnchorSystem D) (p : WordMap f) :=
  ∀ v, s.flag (p.vertex v) = r.flag v

variable {p : WordMap f}

theorem PreservesAnchors.anchor (h : PreservesAnchors r s p) (e : Edge c) (b) :
    s.Anchor (p.edge c e) b ↔ r.Anchor e b := by
  rw [AnchorSystem.Anchor, endAt_map, h]

theorem PreservesAnchors.scale (h : PreservesAnchors r s p) (e : Edge c) :
    s.scale (p.edge c e) = r.scale e := by simp only [AnchorSystem.scale,h.anchor]

namespace EdgeLayout
variable (q : EdgeLayout r c d)

def map (h : PreservesAnchors r s p) : EdgeLayout s (f c) (f d) where
  dest e := p.edge d (q.dest ((p.edge c).symm e))
  profiles e := q.profiles ((p.edge c).symm e)
  keeps e b g := by
    obtain ⟨e, rfl⟩ := (p.edge c).surjective e
    rw [endAt_map, endAt_map, Equiv.symm_apply_apply,
      q.keeps e b ((h.anchor ..).mp g)]
  fixesEnd e b g := by
    obtain ⟨e, rfl⟩ := (p.edge c).surjective e
    rw [Equiv.symm_apply_apply, h.scale, h.scale]
    exact q.fixesEnd _ _ ((h.anchor ..).mp g)
  separated ne eq := q.separated ((p.edge c).symm.injective.ne ne) ((p.edge d).injective eq)

end EdgeLayout

theorem symbol_of_var (p : WordMap f) {L : Letter x}
    (i : x.Pos) (e : Edge (f (x.color i)))
    (h : (p.letter L).sym = .var i e) :
    L.sym = .var i ((p.edge _).symm e) := by
  rw [WordMap.letter_sym] at h
  cases k : L.sym with
  | var j d =>
    rw [k, WordMap.symbol] at h
    obtain ⟨rfl, z⟩ := Symbol.var.inj h
    cases eq_of_heq z
    rw [Equiv.symm_apply_apply]
  | key => rw [k] at h; cases h

def Schedule.map (a : Schedule r t) (h : PreservesAnchors r s p) : Schedule s (p.expr t) where
  keyFree := a.keyFree.map p
  edgeLayout i hi := (a.edgeLayout i hi).map h
  routed i hi e g _ m eq := by
    obtain ⟨_, mem, rfl⟩ := List.mem_map.mp m
    dsimp [EdgeLayout.map]
    rw [a.routed _ _ _ _ mem (symbol_of_var p _ _ eq), Equiv.apply_symm_apply]
  order g := List.pairwise_map.mpr <| (a.order _).imp fun k i hi e i' hi' e' m m' =>
    k i hi _ i' hi' _ (symbol_of_var p _ _ m) (symbol_of_var p _ _ m')

end

end OAI.Geometry.Skein.SeamGrammar

namespace OAI.Geometry.Skein.SeamGrammar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Function _root_.CategoryTheory Category

universe u u' v

namespace Inset

variable {D : Type u'} [SubstitutionSystem.{v} D]
variable {a b z : TermContext D} {c : D}

/-- Apply arrow. -/
abbrev substitute (t : SubstitutionSystem.Term a c) (f : b ⟶ a) :=
  SubstitutionSystem.sub t f.term f.apart

theorem used_substitute (t : SubstitutionSystem.Term a c) (f : b ⟶ a) :
    SubstitutionSystem.used (substitute t f) =
      {j | ∃ i ∈ SubstitutionSystem.used t, j ∈ SubstitutionSystem.used (f.term i)} :=
  SubstitutionSystem.used_sub ..

theorem substitute_var (i : a.Pos) (f : b ⟶ a) :
    substitute (SubstitutionSystem.var _ i) f = f.term i :=
  SubstitutionSystem.var_sub ..

theorem substitute_id (t : SubstitutionSystem.Term a c) : substitute t (𝟙 _) = t :=
  SubstitutionSystem.sub_vars ..

theorem substitute_comp (t : SubstitutionSystem.Term a c) (f : z ⟶ b) (g : b ⟶ a) :
    substitute t (f ≫ g) = substitute (substitute t g) f :=
  (SubstitutionSystem.sub_sub _ _ _ _ _ _).symm

/-- Nullary term in larger context. -/
def weakenClosed (a : TermContext D) (w : SubstitutionSystem.Term TermContext.nil c) :
    SubstitutionSystem.Term a c :=
  substitute w ⟨fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩

theorem weakenClosed_used (w : SubstitutionSystem.Term TermContext.nil c) :
    SubstitutionSystem.used (weakenClosed a w) = ∅ := by
  rw [weakenClosed, used_substitute]
  exact Set.ext fun _ => ⟨fun ⟨i, _⟩ => Fin.elim0 i, fun h => h.elim⟩

theorem weakenClosed_substitute (f : b ⟶ a) (w : SubstitutionSystem.Term TermContext.nil c) :
    substitute (weakenClosed a w) f = weakenClosed b w := by
  rw [weakenClosed, weakenClosed, ←substitute_comp]
  exact congrArg _ (TermContext.hom_ext fun i => Fin.elim0 i)

theorem weakenClosed_nil (w : SubstitutionSystem.Term TermContext.nil c) :
    weakenClosed _ w = w :=
  Eq.trans (congrArg (substitute w) (TermContext.hom_ext fun i => Fin.elim0 i)) (substitute_id w)

variable {C : Type u} (π : C → D) {x y : TermContext C}

def drop (c : C) (x : TermContext C) :
    (x.cons c).post π ⟶ x.post π :=
  TermContext.pick ((x.cons c).post π) (m := x.len) Fin.succ (Fin.succ_injective _)

theorem used_drop (c : C) {c_0} (w : SubstitutionSystem.Term (x.post π) c_0) :
    SubstitutionSystem.used (substitute w (drop π c x)) = Fin.succ '' SubstitutionSystem.used
      w := by
  rw [used_substitute]
  change {j | ∃ i ∈ SubstitutionSystem.used w, j ∈ SubstitutionSystem.used
      (SubstitutionSystem.var ((x.cons c).post π) i.succ)} = _
  simp only [SubstitutionSystem.used_var, Set.mem_singleton_iff]
  exact Set.ext fun j => exists_congr fun _ => and_congr Iff.rfl eq_comm

abbrev first (x : TermContext C) : Fin (x.len+1) := 0

variable (c : C)

def pair (s : SubstitutionSystem.Term a (π c)) (f : a ⟶ x.post π)
    (k : ∀ i, Disjoint (SubstitutionSystem.used s) (SubstitutionSystem.used (f.term i))) :
    a ⟶ (x.cons c).post π where
  term := Fin.cases s f.term
  apart := by
    intro i j l
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun _ _ => rfl
    · exact fun h k' => (Set.disjoint_left.mp (k _) h k').elim
    · exact fun k' h => (Set.disjoint_left.mp (k _) h k').elim
    · exact fun h k' => congrArg _ (f.apart h k')

def lift (f : x.post π ⟶ y.post π) :
    (x.cons c).post π ⟶ (y.cons c).post π :=
  pair π c (SubstitutionSystem.var ((x.cons c).post π) (first x)) (drop π c x ≫ f) <| by
    intro i
    rw [SubstitutionSystem.used_var]
    change Disjoint {(0 : Fin (x.len + 1))} (SubstitutionSystem.used (substitute (f.term i) _))
    rw [used_drop]
    simp

variable (w : SubstitutionSystem.Term TermContext.nil (π c))

/-- Inserts a constant. -/
def plug (x : TermContext C) : x.post π ⟶ (x.cons c).post π :=

  pair π c (weakenClosed (x.post π) w) (𝟙 _) (by simp [weakenClosed_used])

theorem plug_drop (x : TermContext C) :
    plug π c w x ≫ drop π c x = 𝟙 _ :=
  TermContext.hom_ext fun i =>
    substitute_var (a := (x.cons c).post π) i.succ (plug π c w x)

theorem plug_lift (f : x.post π ⟶ y.post π) :
    plug π c w x ≫ lift π c f = f ≫ plug π c w y := by
  apply TermContext.hom_ext
  intro i
  cases i using Fin.cases with
  | zero =>
    change substitute (SubstitutionSystem.var ((x.cons c).post π) (first x)) (plug π c w x) =
      substitute (weakenClosed _ w) f
    rw [substitute_var, weakenClosed_substitute]
    rfl
  | succ i =>
    change substitute (substitute (f.term i) (drop π c x)) (plug π c w x) =
      substitute (SubstitutionSystem.var (y.post π) i) f
    rw [← substitute_comp, plug_drop, substitute_id, substitute_var]

theorem used_plug (x : TermContext C) {e : D} (s : SubstitutionSystem.Term ((x.cons c).post π) e) :
    SubstitutionSystem.used (substitute s (plug π c w x)) = {i | i.succ ∈ SubstitutionSystem.used s} := by
  rw [used_substitute]
  apply Set.ext
  intro i
  have hs (j) : SubstitutionSystem.used ((plug π c w x).term j.succ) = {j} :=
    SubstitutionSystem.used_var _ j
  constructor
  · rintro ⟨j, h, k⟩
    cases j using Fin.cases with
    | zero =>
      change i ∈ SubstitutionSystem.used (weakenClosed _ w) at k
      rw [weakenClosed_used] at k
      exact k.elim
    | succ j =>
      rw [hs, Set.mem_singleton_iff] at k
      subst i; exact h
  · exact fun h => ⟨i.succ, h, by rw [hs]; exact rfl⟩

def switch (d : C) (x : TermContext C) :
    ((x.cons d).cons c).post π ⟶ ((x.cons c).cons d).post π where
  term :=
    let v := SubstitutionSystem.var (((x.cons d).cons c).post π)
    Fin.cases (v (first x).succ)
      (Fin.cases (v (first (x.cons d))) (fun i => v i.succ.succ))
  apart := by
    intro i j k
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact fun _ _ => rfl
      | succ j =>
        cases j using Fin.cases <;>
          simp only [Fin.cases_zero, Fin.cases_succ, SubstitutionSystem.used_var,
              Set.mem_singleton_iff]
        · exact fun e h => (Fin.succ_ne_zero _ (e.symm.trans h)).elim
        · exact fun e h => (Fin.succ_ne_zero _ ((Fin.succ_injective _) (h.symm.trans e))).elim
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        cases i using Fin.cases <;>
          simp only [Fin.cases_zero, Fin.cases_succ, SubstitutionSystem.used_var,
              Set.mem_singleton_iff]
        · exact fun e h => (Fin.succ_ne_zero _ (h.symm.trans e)).elim
        · exact fun e h => (Fin.succ_ne_zero _ ((Fin.succ_injective _) (e.symm.trans h))).elim
      | succ j =>
        cases i using Fin.cases <;> cases j using Fin.cases <;>
          simp only [Fin.cases_zero, Fin.cases_succ, SubstitutionSystem.used_var,
              Set.mem_singleton_iff]
        · exact fun _ _ => trivial
        · exact fun e h => (Fin.succ_ne_zero _ (h.symm.trans e)).elim
        · exact fun e h => (Fin.succ_ne_zero _ (e.symm.trans h)).elim
        · exact fun e h => e.symm.trans h

theorem lift_plug (d : C) (x : TermContext C) :
    lift π d (plug π c w x) =
      plug π c w (x.cons d) ≫ switch π c d x := by
  symm
  apply TermContext.hom_ext
  let b := ((x.cons d).cons c).post π
  let p := plug π c w (x.cons d)
  intro i
  cases i using Fin.cases with
  | zero => exact substitute_var (a := b) (first x).succ p
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      exact (substitute_var (a := b) (first (x.cons d)) p).trans
        (weakenClosed_substitute (drop π d x) w).symm
    | succ i =>
      exact (substitute_var (a := b) i.succ.succ p).trans
        (substitute_var (a := x.post π) i (drop π d x)).symm

end Inset

structure KeyColors (C : Type u) [WordGrammar C] where
  free : charge (C := C) = {0}
  color : Key C → C
  edge (k) : Edge (color k)
  only (k e) : e = edge k
  path (k) (e : Edge (color k)) : arc e = WordGrammar.path k

variable {C : Type u} [WordGrammar C]

namespace KeyColors
open Inset

variable (L : KeyColors C) (k : Key C) {c d : C} {x y : TermContext C}

def key (x : TermContext C) : Expr x (L.color k) where
  support := ∅
  word _ := [.key k]
  spans e := by
    rw [L.path]
    exact Spans.one (.key k)
  linear w h := by
    rw [L.free, Set.mem_singleton_iff] at h
    have h0 : w (.key k) = 0 := congrFun h k
    simp [Letter.key, h0]

abbrev extendContext (x : TermContext C) := x.cons (L.color k)

abbrev plug (x : TermContext C) : x ⟶ L.extendContext k x :=
  Inset.plug id (L.color k) (L.key k _) x

abbrev drop (x : TermContext C) : L.extendContext k x ⟶ x :=
  Inset.drop id (L.color k) x

theorem substitute_key (f : y ⟶ x) :
    substitute (L.key k x) f = L.key k y := by
  apply Expr.ext
  · change (∅ : Finset x.Pos).biUnion _ = ∅
    simp
  · exact funext fun _ => expand_atom _ (.key k)

theorem weakenClosed_key : weakenClosed x (L.key k _) = L.key k x :=
  L.substitute_key k _

theorem plug_term (x : TermContext C) :
    (L.plug k x).term (first x) = L.key k x :=
  L.weakenClosed_key k

def substituteKey : Symbol (L.extendContext k x) → Symbol x
  | .var i e =>
      (Fin.cases (motive := fun j => Edge ((L.extendContext k x).color j) → Symbol x)
        (fun _ => .key k) Symbol.var i) e
  | .key k => .key k

def trim (a : Letter (L.extendContext k x)) : Letter x := ⟨L.substituteKey k a.sym, a.label⟩

theorem plug_word (t : Expr (L.extendContext k x) c) (f) :
    (substitute t (L.plug k x)).word f = (t.word f).map (L.trim k) := by
  apply expand_map (L.substituteKey k)
  rintro (⟨i,e⟩|_)
  · cases i using Fin.cases with
    | zero =>
      change ((L.plug k x).term (first x)).word e = _
      rw [L.plug_term]
      rfl
    | succ _ => rfl
  · rfl

theorem drop_word (t : Expr x c) (f) :
    (substitute t (L.drop k x)).word f =
      (t.word f).map (Letter.weaken (x := L.extendContext k x) Fin.succ) := by
  apply expand_map (Symbol.weaken (x := L.extendContext k x) Fin.succ)
  rintro (_|_) <;> rfl

abbrev top (x : TermContext C) : Symbol (L.extendContext k x) := .var (first x) (L.edge k)

theorem weak_trim (a : Letter (L.extendContext k x)) (ne : a.sym ≠ L.top k x) :
    Letter.weaken Fin.succ (x := L.extendContext k x) (L.trim k a) = a := by
  rcases a with ⟨(⟨i,e⟩|_),_⟩
  · cases i using Fin.cases with
    | zero =>
      cases L.only k e
      exact (ne rfl).elim
    | succ _ => rfl
  · rfl

theorem collarProfile_key (a : Symbol (L.extendContext k x)) (j)
    (h : L.substituteKey k a = .key j) :
    (a = L.top k x ∧ j = k) ∨ a = .key j := by
  cases a with
  | var i e =>
    cases i using Fin.cases with
    | zero => cases L.only k e; cases h; exact .inl ⟨rfl,rfl⟩
    | succ _ => cases h
  | key _ => cases h; exact .inr rfl

theorem plug_used (t : Expr (L.extendContext k x) c) (i : x.Pos) :
    i ∈ (substitute t (L.plug k x)).support ↔ i.succ ∈ t.support :=
  Set.ext_iff.mp (Inset.used_plug id _ _ x t) i

theorem lift_keyFree (t : Expr (L.extendContext k x) c)
    (ht : KeyFree (substitute t (L.plug k x))) :
    substitute (substitute t (L.plug k x)) (L.drop k x) = t := by
  have no_top (f a) (m : a ∈ t.word f) : a.sym ≠ L.top k x := by
    intro h
    obtain ⟨_, _, eq⟩ := ht f (L.trim k a)
      (by rw [L.plug_word]; exact List.mem_map.mpr ⟨a, m, rfl⟩)
    change L.substituteKey k a.sym = _ at eq
    rw [h] at eq
    cases eq
  apply Expr.ext
  · suffices SubstitutionSystem.used (substitute (substitute t (L.plug k x))
          (L.drop k x)) = t.used from
      Finset.coe_injective this
    refine (used_drop (x := x) id (L.color k) (substitute t (L.plug k x))).trans ?_
    apply Set.ext
    intro i
    constructor
    · rintro ⟨j, m, rfl⟩; exact (L.plug_used ..).mp m
    · intro h
      cases i using Fin.cases with
      | zero =>
        obtain ⟨f,b,m⟩ := (t.support_iff (first x) (L.edge k)).mp h
        exact (no_top f _ m rfl).elim
      | succ i => exact ⟨i,(L.plug_used ..).mpr h,rfl⟩
  · funext f
    rw [L.drop_word, L.plug_word, List.map_map]
    refine Eq.trans ?_ (List.map_id _)
    apply List.map_congr_left
    exact fun a m => L.weak_trim k _ (no_top _ a m)

end KeyColors

end

end OAI.Geometry.Skein.SeamGrammar
