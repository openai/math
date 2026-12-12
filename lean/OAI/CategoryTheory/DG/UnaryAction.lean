import OAI.CategoryTheory.DG.DiagramDecomposition
import OAI.CategoryTheory.DG.HasObjectLabels
import OAI.CategoryTheory.DG.IndexedSubstitution
import OAI.CategoryTheory.DG.UnaryTerm

/-!
A family of active unary terms acts simultaneously on the slots of a normalized context.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open SubstitutionSystem OAI.Geometry.Skein.SeamGrammar.Inset

universe u v u' v' w z
variable {C : Type u} [SubstitutionSystem.{v} C]
variable {D : Type u'} [SubstitutionSystem.{v'} D]

private def UnaryTerm.transport {x y s t : TermContext C} (e : x = s) (d : y = t) (f : x ⟶ y) :
    s ⟶ t :=
  e ▸ d ▸ f

private lemma UnaryTerm.transport_eq {x y s t : TermContext C} (e : x = s) (d : y = t) (f : x ⟶ y) :
    transport e d f = eqToHom e.symm ≫ f ≫ eqToHom d := by
  subst s t
  simp [transport]

private structure UnaryTerm.Typed (C : Type u) [SubstitutionSystem.{v} C] where
  src : C
  dst : C
  term : UnaryTerm src dst

variable {n : ℕ} {a b d : Fin n → C}

private def UnaryTerm.packedMapOfEq (r t : Fin n → Typed C) (e : t = r) :
    TermContext.pack n (fun i => (r i).src) ⟶ TermContext.pack n (fun i => (r i).dst) :=
  transport
    (congrArg (fun u => TermContext.pack n (fun i => (u i).src)) e)
    (congrArg (fun u => TermContext.pack n (fun i => (u i).dst)) e)
    (TermContext.normalization.map (componentwise (fun i => (t i).term)))

private lemma UnaryTerm.packedMapOfEq_eq (r t : Fin n → Typed C) (e : t = r) :
    packedMapOfEq r t e = TermContext.normalization.map (componentwise (fun i => (r i).term)) := by subst t; rfl

def UnaryTerm.packedMap (n : ℕ) {a b : Fin n → C} (f : ∀ i, UnaryTerm (a i) (b i)) :
    TermContext.pack n a ⟶ TermContext.pack n b :=
  packedMapOfEq (fun i => ⟨_, _, f i⟩) _ (TermContext.etaFin_eq n _)

lemma UnaryTerm.packedMap_eq (f : ∀ i, UnaryTerm (a i) (b i)) :
    packedMap n f = TermContext.normalization.map (componentwise f) :=
  packedMapOfEq_eq (fun i => ⟨_, _, f i⟩) _ (TermContext.etaFin_eq n _)

lemma UnaryTerm.active_packedMap (f : ∀ i, UnaryTerm (a i) (b i)) : Active (packedMap n f) := by
  rw [packedMap_eq]
  exact TermContext.normalization_preservesSlots.active (active_componentwise f)

lemma UnaryTerm.packedMap_refl (a : Fin n → C) : packedMap n (fun i => refl (a i)) = 𝟙 _ := by
  rw [packedMap_eq, componentwise_refl ⟨n, a⟩]
  exact TermContext.normalization.map_id _

lemma UnaryTerm.packedMap_comp (f : ∀ i, UnaryTerm (a i) (b i)) (g : ∀ i, UnaryTerm (b i) (d i)) :
    packedMap n (fun i => (f i).comp (g i)) = packedMap n f ≫ packedMap n g := by
  rw [packedMap_eq, componentwise_comp, packedMap_eq, packedMap_eq]
  exact TermContext.normalization.map_comp _ _

section
variable {a₁ a₂ b₁ b₂ d₁ d₂ : C}

def UnaryTerm.singletonMap (p : UnaryTerm a₁ b₁) : ctx⟦a₁⟧ ⟶ ctx⟦b₁⟧ :=
  packedMap 1 (fun _ => p)

lemma UnaryTerm.active_singletonMap (p : UnaryTerm a₁ b₁) : Active p.singletonMap :=
  active_packedMap _

lemma UnaryTerm.singletonMap_comp (p : UnaryTerm a₁ b₁) (q : UnaryTerm b₁ d₁) :
    (p.comp q).singletonMap = p.singletonMap ≫ q.singletonMap :=
  packedMap_comp (n := 1) (fun _ => p) (fun _ => q)

lemma UnaryTerm.singletonMap_eq_termArrow (p : UnaryTerm a₁ b₁) :
    p.singletonMap = termArrow (substitute p.term (TermContext.only a₁).fromNormalized) := by
  symm
  unfold singletonMap
  rw [packedMap_eq, TermContext.normalization_map, ← assoc]
  refine (termArrow_eq ..).mpr ?_
  let o := (0 : Fin 1)
  let through := (TermContext.only a₁).fromNormalized ≫ componentwise (fun _ => p)
  change _ = substitute (var (TermContext.only b₁) o) through
  rw [substitute_var]
  have e : p.term = (componentwise (fun _ => p)).term o := by
    let test : TermContext.only a₁ ⟶ TermContext.only a₁ := single (var (TermContext.only a₁) o)
    have h : test = 𝟙 _ := by
      refine TermContext.hom_ext (fun i => ?_)
      obtain rfl : i = o := Subsingleton.elim (α := Fin 1) ..
      rfl
    change _ = substitute p.term test
    rw [h, substitute_id]
  rw [e]
  rfl

lemma UnaryTerm.singletonMap_apply (p : UnaryTerm a₁ b₁) {x : TermContext C} (t : Term x a₁) :
    termArrow t ≫ p.singletonMap = termArrow (p.apply t) := by
  rw [singletonMap_eq_termArrow]
  symm
  refine (termArrow_eq ..).mpr ?_
  change _ = substitute (substitute _ _) _
  have h : termArrow t ≫ (TermContext.only a₁).fromNormalized = single t := by
    refine TermContext.hom_ext (fun i => ?_)
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    exact substitute_var (a := ctx⟦a₁⟧) (0 : Fin 1) (termArrow t)
  rw [← substitute_comp, h]
  rfl

private def UnaryTerm.typedPair (p : UnaryTerm a₁ b₁) (q : UnaryTerm a₂ b₂) : Fin 2 → Typed C :=
  Fin.cases ⟨_, _, p⟩ (fun _ => ⟨_, _, q⟩)

def UnaryTerm.pair (p : UnaryTerm a₁ b₁) (q : UnaryTerm a₂ b₂) :
    ctx⟦a₁, a₂⟧ ⟶ ctx⟦b₁, b₂⟧ :=
  packedMap 2 (fun i => (typedPair p q i).term)

lemma UnaryTerm.active_pair (p : UnaryTerm a₁ b₁) (q : UnaryTerm a₂ b₂) :
    Active (p.pair q) := by
  unfold UnaryTerm.pair
  exact active_packedMap (n := 2) (fun i => (typedPair p q i).term)

private def UnaryTerm.pairComponents (p : UnaryTerm a₁ b₁) (q : UnaryTerm a₂ b₂) (i : Fin 2) :
    UnaryTerm (ctx⟦a₁, a₂⟧.color i) (ctx⟦b₁, b₂⟧.color i) :=
  Fin.cases p (Fin.cases q (fun i => i.elim0)) i

end

def UnaryTerm.packedTerm {x : TermContext C} (u : x ⟶ TermContext.pack n a) (i : Fin n) :
    Term x (a i) :=
  Eq.mp (congrArg (Term x) ((TermContext.mk n a).normalize_color i)) (u.term i)

private lemma UnaryTerm.cast_member {y x : TermContext C} (u : x ⟶ y) (i : y.Pos) {c : C}
    (e : y.color i = c) :
    Eq.mp (congrArg (Term x) e) (u.term i) = substitute (y.asVar i _ e) u := by
  subst c; exact (substitute_var i u).symm

lemma UnaryTerm.packedTerm_eq {x : TermContext C} (u : x ⟶ TermContext.pack n a) (i : Fin n) :
    packedTerm u i = (u ≫ (TermContext.mk n a).fromNormalized).term i := by
  exact cast_member u i _

lemma UnaryTerm.packedMap_term {x : TermContext C} (f : ∀ i, UnaryTerm (a i) (b i))
    (u : x ⟶ TermContext.pack n a) (i : Fin n) :
    packedTerm (u ≫ packedMap n f) i = (f i).apply (packedTerm u i) := by
  simp only [packedTerm_eq]
  rw [packedMap_eq, TermContext.normalization_map]
  simp only [assoc, TermContext.fromNormalized_eq, TermContext.toNormalized_eq, eqToHom_trans,
      eqToHom_refl, comp_id]
  rw [← assoc]
  exact term_componentwise ..

section
variable {a₁ a₂ b₁ b₂ : C} {x : TermContext C}

lemma UnaryTerm.singletonMap_term (p : UnaryTerm a₁ b₁) (u : x ⟶ ctx⟦a₁⟧) :
    (u ≫ p.singletonMap).term (0 : Fin 1) = p.apply (u.term (0 : Fin 1)) :=
  packedMap_term (n := 1) (fun _ => p) u 0

lemma UnaryTerm.pair_term₀ (p : UnaryTerm a₁ b₁) (q : UnaryTerm a₂ b₂) (u : x ⟶ ctx⟦a₁, a₂⟧) :
    (u ≫ p.pair q).term (0 : Fin 2) = p.apply (u.term (0 : Fin 2)) :=
  packedMap_term (pairComponents p q) u 0

lemma UnaryTerm.pair_term₁ (p : UnaryTerm a₁ b₁) (q : UnaryTerm a₂ b₂) (u : x ⟶ ctx⟦a₁, a₂⟧) :
    (u ≫ p.pair q).term (1 : Fin 2) = q.apply (u.term (1 : Fin 2)) :=
  packedMap_term (pairComponents p q) u 1

end

def UnaryTerm.mapOfEq {x y : TermContext C} (f : ∀ i, UnaryTerm (a i) (b i))
    (u : x = TermContext.mk n a) (v : y = TermContext.mk n b) : x ⟶ y :=
  transport ((TermContext.pack_eq ..).trans u.symm)
    ((TermContext.pack_eq ..).trans v.symm) (packedMap n f)

lemma UnaryTerm.mapOfEq_plain (f : ∀ i, UnaryTerm (a i) (b i)) :
    mapOfEq f rfl rfl = componentwise f := by
  rw [mapOfEq, transport_eq, packedMap_eq, TermContext.normalization_map,
      TermContext.fromNormalized_eq, TermContext.toNormalized_eq]
  simp only [assoc, eqToHom_trans_assoc, eqToHom_refl, id_comp, eqToHom_trans, comp_id]

lemma UnaryTerm.mapOfEq_active {x y : TermContext C} (f : ∀ i, UnaryTerm (a i) (b i))
    (u : x = TermContext.mk n a) (v : y = TermContext.mk n b) :
    Active (mapOfEq f u v) := by
  subst x y; rw [mapOfEq_plain]; exact active_componentwise _

section
variable {p : C → D} (r : SubstitutionMap p)
variable {R : TermContext C ⥤ TermContext D}

lemma UnaryTerm.mapOfEq_map {x y : TermContext C} (h : R = r.raw)
    (f : ∀ i, UnaryTerm (a i) (b i))
    (u : x = TermContext.mk n a) (v : y = TermContext.mk n b)
    (u' : R.obj x = TermContext.mk n (fun i => p (a i)))
    (v' : R.obj y = TermContext.mk n (fun i => p (b i))) :
    R.map (mapOfEq f u v) = mapOfEq (fun i => map r (f i)) u' v' := by
  subst x y R
  rw [mapOfEq_plain, mapOfEq_plain]
  exact map_componentwise _ _

end

theorem SubstitutionMap.functor_eq_raw {p : C → D} (r : SubstitutionMap p) :
    r.functor = r.raw := by
  unfold SubstitutionMap.functor
  rw [TermContext.normalization_eq_id]
  rfl

section
variable {a₁ a₂ b₁ b₂ : C}
variable {k : C → D} (r : SubstitutionMap k)

lemma UnaryTerm.singletonMap_map (p : UnaryTerm a₁ b₁) :
    r.functor.map p.singletonMap = (map r p).singletonMap :=
  mapOfEq_map (n := 1) (x := ctx⟦a₁⟧) (y := ctx⟦b₁⟧)
    r r.functor_eq_raw (fun _ => p)
    (TermContext.pack_eq 1 (fun _ => a₁)) (TermContext.pack_eq 1 (fun _ => b₁))
    (TermContext.pack_eq 1 (fun _ => k a₁)) (TermContext.pack_eq 1 (fun _ => k b₁))

end

namespace UnaryTerm.Natural

variable {F G : TermContext C ⥤ TermContext D}
variable {p q : C → D}
variable {r : SubstitutionMap p} {s : SubstitutionMap q} {f : ∀ a, UnaryTerm (p a) (q a)}

def natTrans (h : Natural r s f) (A : F = r.raw) (B : G = s.raw) :
    F ⟶ G where
  app x := mapOfEq (fun i => f (x.color i)) (by rw [A]; rfl) (by rw [B]; rfl)
  naturality x y v := by
    subst F G
    rw [mapOfEq_plain, mapOfEq_plain]
    exact h.trans.naturality v

theorem active_natTrans (h : Natural r s f) (A : F = r.raw) (B : G = s.raw) (x) :
    Active ((h.natTrans A B).app x) :=
  mapOfEq_active _ (by rw [A]; rfl) (by rw [B]; rfl)

theorem natTrans_raw (h : Natural r s f) : h.natTrans rfl rfl = h.trans :=
  NatTrans.ext (by funext x; exact mapOfEq_plain _)

def normalizedNatTrans (h : Natural r s f) : r.functor ⟶ s.functor :=
  h.natTrans r.functor_eq_raw s.functor_eq_raw

theorem active_normalizedNatTrans (h : Natural r s f) (x) :
    Active (h.normalizedNatTrans.app x) :=
  h.active_natTrans r.functor_eq_raw s.functor_eq_raw x

end UnaryTerm.Natural

variable {E : Type w} [SubstitutionSystem.{z} E]
variable {l : C → E} {m : E → D}

lemma SubstitutionMap.comp_eq_raw (t : SubstitutionMap l) (u : SubstitutionMap m) :
    t.functor ⋙ u.functor = (t.comp u).raw := by
  rw [t.functor_eq_raw, u.functor_eq_raw]
  rfl

namespace UnaryTerm.Natural

variable {p : C → D} {r : SubstitutionMap p} {t : SubstitutionMap l} {u : SubstitutionMap m}
variable {f : ∀ a, UnaryTerm (p a) ((m ∘ l) a)}

def natTransComp (h : Natural r (t.comp u) f) :
    r.functor ⟶ t.functor ⋙ u.functor :=
  h.natTrans r.functor_eq_raw (t.comp_eq_raw u)

theorem active_natTransComp (h : Natural r (t.comp u) f) (x) :
    Active (h.natTransComp.app x) :=
  h.active_natTrans r.functor_eq_raw (t.comp_eq_raw u) x

theorem natTransComp_pair (h : Natural r (t.comp u) f) (a b) :
    h.natTransComp.app ctx⟦a, b⟧ = (f a).pair (f b) :=
  rfl

end UnaryTerm.Natural

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

namespace UnaryTerm

universe u v u' v'
variable {C : Type u} [SubstitutionSystem.{v} C] {D : Type u'} [SubstitutionSystem.{v'} D]

def IsIdentity {a b : C} (p : UnaryTerm a b) : Prop :=
  a = b ∧ HEq p (refl a)

theorem IsIdentity.of_refl {a : C} {p : UnaryTerm a a} (h : p = refl a) : IsIdentity p :=
  ⟨rfl, heq_of_eq h⟩

variable {p q : C → D} {f : ∀ c, UnaryTerm (p c) (q c)}
  {r : SubstitutionMap p} {s : SubstitutionMap q}

omit [SubstitutionSystem C] in
theorem isIdentity_row (g : ∀ c, IsIdentity (f c)) (x : TermContext C) :
    IsEqToHom (row f x) := by
  have e : p = q := funext (fun c => (g c).1)
  subst q
  have e : f = fun c => refl (p c) := funext (fun c => eq_of_heq (g c).2)
  subst f
  exact ⟨rfl, componentwise_refl (x.post p)⟩

theorem Natural.isEqToHom_natTrans (h : Natural r s f) (g : ∀ c, IsIdentity (f c))
    {F G} (u : F = r.raw) (v : G = s.raw) (x) :
    IsEqToHom ((h.natTrans u v).app x) := by
  subst u v
  rw [natTrans_raw]
  exact isIdentity_row g x

end UnaryTerm

end

end OAI.CategoryTheory.DG
