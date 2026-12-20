module

public import OAI.NumberTheory.BSD.Cat.Henkin.Strict

/-!
# Generic terms for an additive doctrine

Build a Henkin term model. `lift f V t` denotes a fresh generic
element of `V` mapping to the element `t`. Terms are meaningful if
*eligible*: before adjoining such a witness require that `t` belongs
to the image predicate. This requirement is tested in all contexts
interpreting the earlier requests in `t`.

An *environment* over a finite scope (of requests) consists of generic
variables constrained to a predicate and evaluations (wires on
those variables) answering the requests. We build universal such
environments. Regularity ensures that adding an eligible request
doesn't change truth on earlier variables: pull back the wire map
and use the relational witness axiom for surjectivity.

This yields *principality*: testing an eligible term against all
environments (over sufficiently large finite scopes), there is a
least predicate it satisfies. Namely push forward the predicate
of a universal environment. No metric completeness is required.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Doctrine

open AddSeed

/-! ## Terms and environments -/

universe u v w

variable {S : AddSeed.{u,v}} (D : Doctrine.{w} S)

inductive Term : S.Obj → Type (max u v w)
  | zero {X} : Term X
  | sub {X} : Term X → Term X → Term X
  | map {X Y : S.Obj} : (X ⟶ₚ Y) → Term X → Term Y
  | lift {X Y : S.Obj} : (X ⟶ₚ Y) → D.Cut X → Term Y → Term X

/-- A variable labeled by a request for an existential witness. -/
structure Req where
  X : S.Obj
  Y : S.Obj
  f : X ⟶ₚ Y
  V : D.Cut X
  t : D.Term Y

structure Env where
  A : S.Obj
  U : D.Cut A
  out (r : D.Req) : A ⟶ₚ r.X

variable {D} {X : S.Obj}

/-- Finite scope of all requests in a term. -/
def Term.supp : {X : S.Obj} → D.Term X → Set D.Req
  | _, .zero => ∅
  | _, .sub t u => t.supp ∪ u.supp
  | _, .map _ t => t.supp
  | X, .lift f V t => insert ⟨X,_,f,V,t⟩ t.supp

def Closed (F : Set D.Req) : Prop :=
  ∀ r ∈ F, r.t.supp ⊆ F

theorem Closed.empty : Closed (∅ : Set D.Req) := fun _ h => h.elim

theorem Closed.union {F G : Set D.Req} (h : Closed F) (k : Closed G) : Closed (F ∪ G) := by
  rintro r (hr|hr)
  · exact (h r hr).trans Set.subset_union_left
  · exact (k r hr).trans Set.subset_union_right

theorem Term.closed_supp (t : D.Term X) : Closed t.supp := by
  induction t with
  | zero => rw [supp]; exact Closed.empty
  | sub _ _ h k => rw [supp]; exact h.union k
  | map _ _ h => rw [supp]; exact h
  | lift f V t h =>
    rw [supp]
    intro r hr
    rcases hr with hr|hr
    · subst r; exact Set.subset_insert _ _
    exact (h r hr).trans (Set.subset_insert _ _)

namespace Env

def eval (e : D.Env) : {X : S.Obj} → D.Term X → (e.A ⟶ₚ X)
  | _, .zero => 0
  | _, .sub t u => e.eval t - e.eval u
  | _, .map f t => f ∘ₚ e.eval t
  | X, .lift f V t => e.out ⟨X,_,f,V,t⟩

def Solves (e : D.Env) (r : D.Req) : Prop :=
  D.push (e.out r) e.U ≤ r.V ∧ D.push (e.eval r.t - r.f ∘ₚ e.out r) e.U ≤ ⊥

def Good (e : D.Env) (F : Set D.Req) : Prop :=
  ∀ r ∈ F, e.Solves r

theorem Good.mono {e : D.Env} {F G : Set D.Req} (h : e.Good G) (k : F ⊆ G) : e.Good F :=
  fun r hr => h r (k hr)

end Env

/-- Every request in t asks something reasonable relative to its dependencies. -/
def Term.Eligible : {X : S.Obj} → D.Term X → Prop
  | _, .zero => True
  | _, .sub t u => t.Eligible ∧ u.Eligible
  | _, .map _ t => t.Eligible
  | _, .lift f V t => t.Eligible ∧
      ∀ e : D.Env, e.Good t.supp → D.push (e.eval t) e.U ≤ D.push f V

/-! ## Universal environments -/

namespace Env

structure Factor (e e' : D.Env) (F : Set D.Req) (g : e.A ⟶ₚ e'.A) : Prop where
  le : D.push g e.U ≤ e'.U
  agree : ∀ r ∈ F, e'.out r ∘ₚ g = e.out r

structure Universal (e : D.Env) (F : Set D.Req) : Prop where
  good : e.Good F
  factor (d : D.Env) : d.Good F → ∃ g, d.Factor e F g

theorem empty : ∃ e : D.Env, e.Universal ∅ :=
  ⟨⟨Classical.ofNonempty, ⊥, fun _ => 0⟩,
    ⟨fun _ h => h.elim, fun _ _ => ⟨0, D.push_zero _ _, fun _ h => h.elim⟩⟩⟩

variable {e d : D.Env} {F : Set D.Req} {g : d.A ⟶ₚ e.A}

theorem eval_of_agree (t : D.Term X)
    (h : ∀ r ∈ t.supp, e.out r ∘ₚ g = d.out r) :
    e.eval t ∘ₚ g = d.eval t := by
  induction t with
  | zero => simp [eval]
  | sub _ _ ht hu =>
    rw [Term.supp] at h
    rw [eval, eval, S.sub_comp,
      ht (fun r k => h r (.inl k)), hu (fun r k => h r (.inr k))]
  | map _ _ ht =>
    rw [Term.supp] at h
    rw [eval, eval, S.assoc, ht h]
  | lift _ _ _ =>
    rw [Term.supp] at h
    rw [eval, eval]
    exact h _ (Set.mem_insert ..)

theorem Factor.eval (h : d.Factor e F g) (t : D.Term X) (ht : t.supp ⊆ F) :
    e.eval t ∘ₚ g = d.eval t :=
  eval_of_agree t (fun r hr => h.agree r (ht hr))

theorem Factor.transfer (h : d.Factor e F g) (hc : Closed F)
    (he : e.Good F) : d.Good F := by
  intro r hr
  have k := he r hr
  constructor
  · rw [← h.agree r hr]
    exact D.fit_comp k.1 h.le
  · rw [← h.eval _ (hc r hr), ← h.agree r hr, ← S.assoc, ← S.sub_comp]
    exact D.fit_comp k.2 h.le

end Env

/-- Every universal environment over F extends to one over G by refinement
that doesn't create predicate inequalities on F. -/
def CanExtend (F G : Set D.Req) : Prop :=
  ∀ (e : D.Env), e.Universal F →
    ∃ d : D.Env, d.Universal G ∧
      ∀ {X} (t : D.Term X), t.supp ⊆ F → D.push (e.eval t) e.U ≤ D.push (d.eval t) d.U

namespace CanExtend

variable {F G H : Set D.Req}

theorem refl : CanExtend F F :=
  fun e he => ⟨e, he, fun _ _ => le_rfl⟩

theorem trans (p : CanExtend F G) (q : CanExtend G H) (h : F ⊆ G) :
    CanExtend F H := by
  intro e he
  obtain ⟨d,hd,h₁⟩ := p e he
  obtain ⟨c,hc,h₂⟩ := q d hd
  exact ⟨c,hc, fun t ht => (h₁ t ht).trans (h₂ t (ht.trans h))⟩

/-- Adjoin one request. Pull back the relation, using Regular to
ensure projection to the old context. -/
theorem insert (reg : D.Regular) (hc : Closed F) (r : D.Req)
    (ht : r.t.supp ⊆ F)
    (hok : ∀ e : D.Env, e.Good r.t.supp → D.push (e.eval r.t) e.U ≤ D.push r.f r.V) :
    CanExtend F (insert r F) := by
  classical
  by_cases hr : r ∈ F
  · rw [Set.insert_eq_of_mem hr]
    exact refl
  intro e he
  let p := S.fst e.A r.X
  let q := S.snd e.A r.X
  let eqn := e.eval r.t ∘ₚ p - r.f ∘ₚ q
  let d : D.Env := {
    A := S.prod e.A r.X
    U := D.rect e.U r.V ⊓ D.pull eqn ⊥
    out := Function.update (fun s => e.out s ∘ₚ p) r q
  }
  have dout : d.out r = q := by simp [d]
  obtain ⟨bl,br⟩ := D.le_rect.mp (show d.U ≤ D.rect e.U r.V from D.inf_le_left)
  have fact : d.Factor e F p :=
    ⟨bl, fun s hs => by simp [d, Function.update_of_ne (show s ≠ r from fun h => hr (h ▸ hs))]⟩

  refine ⟨d, ⟨?_,?_⟩, ?_⟩
  · intro s hs
    rcases Set.mem_insert_iff.mp hs with rfl'|hs
    · subst s
      unfold Env.Solves
      rw [dout, ← fact.eval _ ht]
      exact ⟨br, (D.gc eqn ..).mpr D.inf_le_right⟩
    · exact fact.transfer hc he.good s hs
  · intro c h
    have ⟨g,hg⟩ := he.factor c (h.mono (Set.subset_insert _ _))
    have hr' := h r (Set.mem_insert ..)
    let k := S.pair g (c.out r)
    have k₁ : p ∘ₚ k = g := S.fst_pair ..
    have k₂ : q ∘ₚ k = c.out r := S.snd_pair ..
    refine ⟨k, ⟨?_, ?_⟩⟩
    · apply D.le_inf.mpr
      constructor
      · apply D.le_rect.mpr
        rw [← D.push_comp, ← D.push_comp, k₁, k₂]
        exact ⟨hg.le, hr'.1⟩
      · rw [← D.gc, ← D.push_comp]
        unfold eqn
        rw [S.sub_comp, S.assoc, S.assoc, k₁, k₂, hg.eval _ ht]
        exact hr'.2
    · intro s hs
      rcases Set.mem_insert_iff.mp hs with rfl'|hs
      · subst s; rw [dout, k₂]
      · rw [← fact.agree s hs, S.assoc, k₁, hg.agree s hs]
  · obtain ⟨W,b,b',b'',b'''⟩ :=
      reg _ _ _ _ (hok e (he.good.mono ht))
    have w : W ≤ d.U :=
      D.le_inf.mpr ⟨D.le_rect.mpr ⟨b',b''⟩, (D.gc ..).mp b'''⟩
    have epi : e.U ≤ D.push p d.U := b.trans (D.push_mono _ w)
    intro X t ts
    refine (D.push_mono (e.eval t) epi).trans ?_
    rw [← D.push_comp, fact.eval t ts]

/-- Adjoin all requests of an eligible term. -/
theorem term (reg : D.Regular) (hc : Closed F)
    (t : D.Term X) (ht : t.Eligible) : CanExtend F (F ∪ t.supp) := by
  induction t generalizing F with
  | zero => rw [Term.supp, Set.union_empty]; exact refl
  | sub t u h k =>
    rw [Term.Eligible] at ht
    rw [Term.supp, ← Set.union_assoc]
    exact (h hc ht.1).trans (k (hc.union t.closed_supp) ht.2) Set.subset_union_left
  | map _ _ h =>
    rw [Term.Eligible] at ht
    rw [Term.supp]
    exact h hc ht
  | lift f V t h =>
    rw [Term.Eligible] at ht
    rw [Term.supp, Set.union_insert]
    refine (h hc ht.1).trans ?_ Set.subset_union_left
    exact CanExtend.insert reg (hc.union t.closed_supp) _ Set.subset_union_right ht.2

end CanExtend

/-! ## Eventual validity and principality -/

/-- Scope one can freely adjoin. These include the finite scopes we need. -/
def Usable (G : Set D.Req) : Prop :=
  Closed G ∧ ∀ F, Closed F → CanExtend F (F ∪ G)

theorem Usable.empty : Usable (∅ : Set D.Req) :=
  ⟨Closed.empty, fun _ _ => by rw [Set.union_empty]; exact CanExtend.refl⟩

theorem Usable.union {G H : Set D.Req} (h : Usable G) (k : Usable H) : Usable (G ∪ H) := by
  refine ⟨h.1.union k.1, fun F hc => ?_⟩
  rw [← Set.union_assoc]
  exact (h.2 F hc).trans (k.2 _ (hc.union h.1)) Set.subset_union_left

theorem Term.usable (reg : D.Regular) (t : D.Term X) (ht : t.Eligible) : Usable t.supp :=
  ⟨t.closed_supp, fun _ hc => CanExtend.term reg hc _ ht⟩

def Ev (P : D.Env → Prop) : Prop :=
  ∃ F, Usable F ∧ ∀ e : D.Env, e.Good F → P e

namespace Ev

variable {P Q : D.Env → Prop}

theorem all (h : ∀ e, P e) : Ev P :=
  ⟨_, Usable.empty, fun _ _ => h _⟩

theorem mono (h : Ev P) (i : ∀ e, P e → Q e) : Ev Q :=
  let ⟨F,h,p⟩ := h
  ⟨F,h,fun e he => i e (p e he)⟩

theorem and (h : Ev P) (k : Ev Q) : Ev (fun e => P e ∧ Q e) := by
  obtain ⟨F,h,p⟩ := h
  obtain ⟨G,k,q⟩ := k
  exact ⟨_,h.union k, fun e he =>
    ⟨p e (he.mono Set.subset_union_left), q e (he.mono Set.subset_union_right)⟩⟩

end Ev

namespace Term

/-- Eventual validity iff validity at any universal environment for the term. -/
theorem ev_iff (reg : D.Regular) (t : D.Term X) (ht : t.Eligible)
    (e : D.Env) (he : e.Universal t.supp) (V : D.Cut X) :
    Ev (fun d => D.push (d.eval t) d.U ≤ V) ↔ D.push (e.eval t) e.U ≤ V := by
  constructor
  · rintro ⟨F,h,p⟩
    obtain ⟨d,hd,k⟩ := h.2 _ t.closed_supp e he
    exact (k t le_rfl).trans (p d (hd.good.mono Set.subset_union_right))
  · intro h
    refine ⟨_, t.usable reg ht, fun d hd => ?_⟩
    obtain ⟨g,hg⟩ := he.factor d hd
    rw [← hg.eval t le_rfl]
    exact D.fit_comp h hg.le

theorem universal (reg : D.Regular) (t : D.Term X) (ht : t.Eligible) :
    ∃ e : D.Env, e.Universal t.supp := by
  obtain ⟨d,hd⟩ := Env.empty (D := D)
  have k := CanExtend.term reg Closed.empty t ht
  rw [Set.empty_union] at k
  obtain ⟨e,he,_⟩ := k d hd
  exact ⟨e,he⟩

theorem principal (reg : D.Regular) (t : D.Term X) (ht : t.Eligible) :
    ∃ U : D.Cut X, ∀ V, Ev (fun d => D.push (d.eval t) d.U ≤ V) ↔ U ≤ V := by
  obtain ⟨e,he⟩ := t.universal reg ht
  exact ⟨_, t.ev_iff reg ht e he⟩

/-- Eventual validity already holds over the term's own scope. -/
theorem localize (reg : D.Regular) (t : D.Term X) (ht : t.Eligible) (V : D.Cut X)
    (h : Ev (fun d => D.push (d.eval t) d.U ≤ V))
    (d : D.Env) (hd : d.Good t.supp) :
    D.push (d.eval t) d.U ≤ V := by
  obtain ⟨e,he⟩ := t.universal reg ht
  obtain ⟨g,hg⟩ := he.factor d hd
  rw [← hg.eval t le_rfl]
  exact D.fit_comp ((t.ev_iff reg ht e he V).mp h) hg.le

theorem lift_spec {Y : S.Obj} (reg : D.Regular) (f : X ⟶ₚ Y) (V : D.Cut X)
    (t : D.Term Y) (ht : (lift f V t).Eligible) :
    Ev (fun d => D.push (d.eval (lift f V t)) d.U ≤ V ∧
      D.push (d.eval t - f ∘ₚ d.eval (lift f V t)) d.U ≤ ⊥) := by
  refine ⟨_, usable reg _ ht, fun d hd => ?_⟩
  beta_reduce
  rw [Env.eval]
  exact hd ⟨X,Y,f,V,t⟩ (by rw [supp]; exact Set.mem_insert ..)

/-- Every predicate occurs as the principal predicate of a term.
Ask for a lift of zero through zero. -/
theorem attained (reg : D.Regular) (U : D.Cut X) :
    ∃ t : D.Term X, t.Eligible ∧
      ∀ V, Ev (fun d => D.push (d.eval t) d.U ≤ V) ↔ U ≤ V := by
  classical
  let f : X ⟶ₚ X := 0
  have ht : (lift f U zero).Eligible := by
    rw [Eligible, Eligible]
    exact ⟨trivial, fun e _ => by rw [Env.eval]; exact D.push_zero ..⟩
  refine ⟨_, ht, fun V => ⟨fun h => ?_, fun h =>
    (lift_spec reg _ _ _ ht).mono (fun _ k => k.1.trans h)⟩⟩

  let r : D.Req := ⟨X,X,f,U,zero⟩
  let d : D.Env := {
    A := X, U := U
    out := Function.update (fun _ => 0) r (S.id X)
  }
  have e : d.out r = S.id X := by simp [d]
  have hd : d.Good (lift f U zero).supp := by
    rw [supp, supp]
    intro s hs
    have eq : s = r := by rcases hs with h|h; exact h; exact h.elim
    subst s
    unfold Env.Solves
    rw [e, D.push_id, S.comp_id]
    refine ⟨le_rfl, ?_⟩
    change D.push (d.eval zero - 0) d.U ≤ (⊥ : D.Cut X)
    rw [sub_zero, Env.eval]
    exact D.push_zero ..
  have k := localize reg _ ht V h d hd
  rw [Env.eval, e, D.push_id] at k
  exact k

end ShaFiniteness.Doctrine.Term
