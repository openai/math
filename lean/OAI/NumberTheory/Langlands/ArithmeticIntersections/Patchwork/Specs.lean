module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Sensors
public import OAI.NumberTheory.Langlands.UFrame.Germ

/-!
# Raw sensors: germ gates

Objects actual families; arrows germs. Optionally equipped with decorations
mandating restrictions on both, to cover both the plain and drawered cases.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

open Filter

variable {I : Type}

/-- Decorations on raw sensors and restrictions on gates. -/
structure Specs (I : Type) where
  fog : UFrame I
  dec : Sensor I → Type
  unit : dec (.unit I)
  prod {S T} : dec S → dec T → dec (S.prod T)
  allows {S T} : dec S → dec T → ∀ (i : I), S i ≃ T i → Prop
  id {S} (s : dec S) (i : I) : allows s s i (.refl (S i))
  symm {S T} {s : dec S} {t : dec T} {i} {e : S i ≃ T i} :
    allows s t i e → allows t s i e.symm
  trans {S T R} {s : dec S} {t : dec T} {r : dec R} {i} {e : S i ≃ T i} {f} :
    allows s t i e → allows t r i f → allows s r i (e.trans f)
  tensor {S T S' T'} {s : dec S} {t : dec T} {s' : dec S'} {t' : dec T'}
    {i} {e : S i ≃ T i} {f} :
    allows s t i e → allows s' t' i f →
    allows (prod s s') (prod t t') i (e.prodCongr f)
  assoc {S T R} (s : dec S) (t : dec T) (r : dec R) (i) :
    allows (prod (prod s t) r) (prod s (prod t r)) i (Equiv.prodAssoc ..)
  braid {S T} (s : dec S) (t : dec T) (i) :
    allows (prod s t) (prod t s) i (Equiv.prodComm ..)
  lunit {S} (s : dec S) (i) :
    allows (prod unit s) s i (Equiv.punitProd ..)
  runit {S} (s : dec S) (i) :
    allows (prod s unit) s i (Equiv.prodPUnit ..)

namespace Specs

structure Reg (D : Specs I) where
  flat : Sensor I
  dec : D.dec flat

variable {D : Specs I}

@[instance_reducible] def Reg.unit (D : Specs I) : Reg D := ⟨_, D.unit⟩

@[instance_reducible]
def Reg.mul (S T : Reg D) : Reg D := ⟨_, D.prod S.dec T.dec⟩

def Safe (S T : Reg D) (i) (f : S.flat i → T.flat i) : Prop :=
  ∃ e : S.flat i ≃ T.flat i, D.allows S.dec T.dec i e ∧ f = e

structure Gate (S T : Reg D) where
  germ : D.fog.Germ fun i => S.flat i → T.flat i
  ok : D.fog.Pred (Safe S T) germ

variable {S T U V : Reg D}

lemma Gate.inj {g g' : Gate S T} (h : g.germ = g'.germ) : g = g' := by
  cases g; cases g'; congr

namespace Gate

def of (f : ∀ i, S.flat i → T.flat i)
    (h : ∀ᶠ i in D.fog.f, Safe S T i (f i)) : Gate S T :=
  ⟨D.fog.cls f, (D.fog.pred_cls ..).mpr h⟩

def total (e : ∀ i, S.flat i ≃ T.flat i)
    (h : ∀ i, D.allows S.dec T.dec i (e i)) : Gate S T :=
  of (fun i => e i) (Eventually.of_forall fun i => ⟨_, h i, rfl⟩)

def seq (g : Gate S T) (h : Gate T U) : Gate S U where
  germ := D.fog.map₂ (fun _ a b => b ∘ a) g.germ h.germ
  ok := by
    obtain ⟨g, p⟩ := g
    obtain ⟨h, q⟩ := h
    induction g using UFrame.Germ.ind
    induction h using UFrame.Germ.ind
    rw [D.fog.pred_cls] at p q
    simp only [D.fog.map₂_cls, D.fog.pred_cls]
    filter_upwards [p,q] with i ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
    exact ⟨_, D.trans ha hb, by rw [ea, eb]; rfl⟩

def tensor (g : Gate S T) (h : Gate U V) : Gate (S.mul U) (T.mul V) where
  germ := D.fog.map₂ (fun _ a b x => (a x.1, b x.2)) g.germ h.germ
  ok := by
    obtain ⟨g, p⟩ := g
    obtain ⟨h, q⟩ := h
    induction g using UFrame.Germ.ind
    induction h using UFrame.Germ.ind
    rw [D.fog.pred_cls] at p q
    simp only [D.fog.map₂_cls, D.fog.pred_cls]
    filter_upwards [p,q] with i ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
    exact ⟨_, D.tensor ha hb, by rw [ea, eb]; rfl⟩

lemma reverse {α β : Type} [Nonempty α] (e : α ≃ β) :
    Function.invFun e = e.symm := by
  funext b
  obtain ⟨a,rfl⟩ := e.surjective b
  rw [Function.leftInverse_invFun e.injective, e.symm_apply_apply]

def inv (g : Gate S T) : Gate T S where
  germ := D.fog.map (fun _ => Function.invFun) g.germ
  ok := by
    obtain ⟨g,p⟩ := g
    induction g using UFrame.Germ.ind
    rw [D.fog.pred_cls] at p
    simp only [D.fog.map_cls, D.fog.pred_cls]
    filter_upwards [p] with i ⟨a,ha,ea⟩
    exact ⟨_, D.symm ha, by rw [ea, reverse]⟩

lemma cases_of {P : Gate S T → Prop} (g)
    (h : ∀ f ok, P (of f ok)) : P g := by
  obtain ⟨g,ok⟩ := g
  induction g using UFrame.Germ.ind
  exact h _ ((D.fog.pred_cls ..).mp ok)

end Gate

/-- The sensor groupoid at raw level. -/
@[instance_reducible] def sensors (D : Specs I) : SG where
  Carrier := Reg D
  Hom := Gate
  id S := .total _ (D.id S.dec)
  seq := Gate.seq
  inv := Gate.inv
  unit := Reg.unit _
  mul := Reg.mul
  tensor := Gate.tensor
  assoc S T R := .total _ (D.assoc S.dec T.dec R.dec)
  braid S T := .total _ (D.braid S.dec T.dec)
  lUnit S := .total _ (D.lunit S.dec)
  rUnit S := .total _ (D.runit S.dec)
  tensor_id _ _ := by apply Gate.inj; rfl
  pentagon _ _ _ _ := by apply Gate.inj; rfl
  symmetry _ _ := by apply Gate.inj; rfl
  hexagon _ _ _ := by apply Gate.inj; rfl
  triangle _ _ := by apply Gate.inj; rfl
  id_seq f := by
    induction f using Gate.cases_of
    apply Gate.inj
    rfl
  seq_id f := by
    induction f using Gate.cases_of
    apply Gate.inj
    rfl
  seq_assoc f g h := by
    induction f using Gate.cases_of
    induction g using Gate.cases_of
    induction h using Gate.cases_of
    apply Gate.inj
    rfl
  tensor_seq f g h k := by
    induction f using Gate.cases_of
    induction g using Gate.cases_of
    induction h using Gate.cases_of
    induction k using Gate.cases_of
    apply Gate.inj
    rfl
  assoc_nat f g h := by
    induction f using Gate.cases_of
    induction g using Gate.cases_of
    induction h using Gate.cases_of
    apply Gate.inj
    rfl
  braid_nat f g := by
    induction f using Gate.cases_of
    induction g using Gate.cases_of
    apply Gate.inj
    rfl
  lUnit_nat f := by
    induction f using Gate.cases_of
    apply Gate.inj
    rfl
  rUnit_nat f := by
    induction f using Gate.cases_of
    apply Gate.inj
    rfl
  seq_inv g := by
    induction g using Gate.cases_of
    rename_i f hf
    apply Gate.inj
    simp only [Gate.seq, Gate.inv, Gate.total, Gate.of, D.fog.map_cls, D.fog.map₂_cls, D.fog.cls_eq]
    filter_upwards [hf] with i ⟨a, _, ea⟩
    rw [ea, Gate.reverse]
    exact funext a.symm_apply_apply
  inv_seq g := by
    induction g using Gate.cases_of
    rename_i f hf
    apply Gate.inj
    simp only [Gate.seq, Gate.inv, Gate.total, Gate.of, D.fog.map_cls, D.fog.map₂_cls, D.fog.cls_eq]
    filter_upwards [hf] with i ⟨a, _, ea⟩
    rw [ea, Gate.reverse]
    exact funext a.apply_symm_apply

section Representative
variable (F : UFrame I) {A B : Sensor I} (x : F.Germ fun i => A i → B i)

open Classical in
/-- Canonical representative depending only on the flat sensors and germ.
Take the identity everywhere when possible (useful for projection matrices). -/
def select : ∀ i, A i → B i :=
  if h : A = B then
    let id' (i : I) : A i → B i := h ▸ _root_.id
    if x = F.cls id' then id' else x.rep
  else x.rep

lemma cls_select : F.cls (select F x) = x := by
  by_cases h : A = B
  · subst B
    rw [select, dite_eq_left rfl]
    dsimp
    split
    · exact Eq.symm ‹_›
    · exact x.cls_rep
  · rw [select, dite_eq_right h, x.cls_rep]

lemma select_id : select F (A := A) (B := A) (F.cls fun _ x => x) = fun _ x => x := by
  rw [select, dite_eq_left rfl]
  exact ite_eq_left rfl

end Representative

def Gate.rep (g : Gate S T) : ∀ i, S.flat i → T.flat i := select D.fog g.germ

lemma Gate.cls_rep (g : Gate S T) : D.fog.cls g.rep = g.germ := cls_select ..

lemma Gate.allows (g : Gate S T) : ∀ᶠ i in D.fog.f, Safe S T i (g.rep i) := by
  rw [← D.fog.pred_cls, Gate.cls_rep]
  exact g.ok

lemma Gate.ext {g g' : Gate S T} (h : ∀ᶠ i in D.fog.f, ∀ x, g.rep i x = g'.rep i x) :
    g = g' := by
  apply Gate.inj
  rw [← g.cls_rep, ← g'.cls_rep, D.fog.cls_eq]
  exact h.mono fun _ => funext

/-- A family representing a gate. -/
def Gate.Mark (g : Gate S T) (f : ∀ i, S.flat i → T.flat i) : Prop :=
  g.germ = D.fog.cls f

lemma Gate.mark (g : Gate S T) : g.Mark g.rep := g.cls_rep.symm

lemma Gate.Mark.ae {g : Gate S T} {f} (h : g.Mark f) :
    ∀ᶠ i in D.fog.f, ∀ x, g.rep i x = f i x :=
  (D.fog.cls_eq.mp (g.cls_rep.trans h)).mono fun _ => congrFun

lemma Gate.same {g g' : Gate S T} {f f'} (h : g.Mark f) (h' : g'.Mark f')
    (eq : ∀ᶠ i in D.fog.f, ∀ x, f i x = f' i x) : g = g' :=
  Gate.inj (h.trans ((D.fog.cls_eq.mpr (eq.mono fun _ => funext)).trans h'.symm))

open SG

section
-- Force the syntax of `GA`; used throughout the construction.
variable {A B C E : D.sensors}

lemma rep_id (A : D.sensors) (i x) : (GA.id A).rep i x = x :=
  congrFun (congrFun (select_id D.fog (A := A.flat)) i) x

lemma Gate.Mark.seq {g : GA A B} {h : GA B C} {f f'} (p : g.Mark f) (q : h.Mark f') :
    (g ≫₉ h).Mark (fun i x => f' i (f i x)) := by
  change (Gate.seq g h).germ = _
  simp only [Gate.seq]
  rw [p, q, D.fog.map₂_cls]
  rfl

lemma Gate.Mark.tensor {g : GA A B} {h : GA C E} {f f'} (p : g.Mark f) (q : h.Mark f') :
    (g ⊗₉ h).Mark (fun i x => (f i x.1, f' i x.2)) := by
  change (Gate.tensor g h).germ = _
  simp only [Gate.tensor]
  rw [p, q, D.fog.map₂_cls]
  rfl

lemma mark_id (A : D.sensors) : (GA.id A).Mark (fun _ x => x) := rfl

lemma mark_assoc (A B C : D.sensors) :
    (GA.assoc A B C).Mark (fun _ x => (x.1.1, x.1.2, x.2)) := rfl

lemma mark_braid (A B : D.sensors) :
    (GA.braid A B).Mark (fun _ x => (x.2, x.1)) := rfl

lemma mark_lUnit (A : D.sensors) : (GA.lUnit A).Mark (fun _ x => x.2) := rfl

lemma mark_rUnit (A : D.sensors) : (GA.rUnit A).Mark (fun _ x => x.1) := rfl

end
end Specs
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork
