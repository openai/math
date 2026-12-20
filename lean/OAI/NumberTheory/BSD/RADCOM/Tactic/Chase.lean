module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Box
public import OAI.NumberTheory.BSD.RADCOM.Cat.Sub
public import OAI.NumberTheory.BSD.RADCOM.Tactic.Chase.Biproduct
public meta import OAI.NumberTheory.BSD.RADCOM.Chase
public meta import OAI.NumberTheory.BSD.RADCOM.Tactic.WtCore

public section
namespace OAI.NumberTheory.BSD.RADCOM.Chase.Cert
open Sheet

variable (C : Sheet)

/-! ## Basic typing -/

attribute [chase_on Ob.id] Ob.src_id Ob.tgt_id
attribute [chase_on Ob.zero] Ob.src_zero Ob.tgt_zero
attribute [chase_on Arr.comp] Arr.src_comp Arr.tgt_comp

/-! ## Derived cut operations -/

@[chase_on Arr.im]
theorem im (f : C.Arr) : f.im = f.map f.src.full := rfl

@[chase_on Arr.ker]
theorem ker (f : C.Arr) : f.ker = f.comap ⊥ := rfl

@[chase_on Arr.graph]
theorem graph (f : C.Arr) :
    f.graph = ((f ⊚ f.src.fst f.tgt) - f.src.snd f.tgt).ker := by
  ext z
  rw [Arr.mem_graph, Arr.mem_ker, Arr.sub_apply,
    Arr.comp_apply, sub_eq_zero]
  · rfl
  · exact ⟨rfl,rfl⟩

/-! ## Predicates -/

@[chase_iff]
theorem on (f : C.Arr) (X Y : C.Ob) :
    (f :ₒ X ⟶ Y) ↔ f.src = X ∧ f.tgt = Y :=
  ⟨fun h => ⟨h.src,h.tgt⟩, fun h => ⟨h.1,h.2⟩⟩

@[chase_iff]
theorem par (f g : C.Arr) : f.Par g ↔ (f :ₒ g.src ⟶ g.tgt) := Iff.rfl

@[chase_iff]
theorem mono (f : C.Arr) : f.Mono ↔ f.ker = ⊥ := Iff.rfl

@[chase_iff]
theorem epi (f : C.Arr) : f.Epi ↔ f.im = f.tgt.full := Iff.rfl

@[chase_iff]
theorem iso (f : C.Arr) : f.Iso ↔ f.Mono ∧ f.Epi := Iff.rfl

@[chase_iff]
theorem exact_iff (f g : C.Arr) : Exact f g ↔ f.tgt = g.src ∧ f.im = g.ker :=
  ⟨fun h => ⟨h.mid,h.eq⟩, fun h => ⟨h.1,h.2⟩⟩

@[chase_iff]
theorem shortExact (f g : C.Arr) :
    ShortExact f g ↔ Exact f g ∧ f.Mono ∧ g.Epi :=
  ⟨fun h => ⟨h.toExact,h.mono,h.epi⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

@[chase_iff]
theorem disjoint (U V : C.Cut) : Disjoint U V ↔ U ⊓ V = ⊥ := disjoint_iff

/-! ## Biproducts -/

@[chase_on Sheet.zero]
theorem alias_zero : C.zero = 0 := rfl

@[chase_on Sheet.plus]
theorem alias_plus (X Y : C.Ob) : C.plus X Y = X ⊞ Y := rfl

@[chase_on Ob.plus]
theorem alias_ob_plus (X Y : C.Ob) : X.plus Y = X ⊞ Y := rfl

attribute [chase_on Arr.pair] Arr.src_pair Arr.tgt_pair
attribute [chase_on Arr.copair] Arr.src_copair Arr.tgt_copair

@[chase_on Arr.pair]
theorem pair_left (f g : C.Arr) : f.tgt.fst g.tgt ⊚ f.pair g = f :=
  Arr.fst_comp_pair rfl rfl

@[chase_on Arr.pair]
theorem pair_right (f g : C.Arr) : f.tgt.snd g.tgt ⊚ f.pair g = g ⊚ f.src.id := by
  refine Arr.ext rfl rfl fun x => ?_
  simp [Arr.pair_apply']

@[chase_on Arr.copair]
theorem copair_left (f g : C.Arr) : f.copair g ⊚ f.src.inl g.src = f :=
  Arr.copair_inl rfl rfl

@[chase_on Arr.copair]
theorem copair_right (f g : C.Arr) : f.copair g ⊚ f.src.inr g.src = f.tgt.id ⊚ g := by
  refine Arr.ext rfl rfl fun x => ?_
  simp [Arr.copair_apply']

theorem expand_plus (f g : C.Arr) :
    ((f ⊞ g).src = f.src ⊞ g.src ∧ (f ⊞ g).tgt = f.tgt ⊞ g.tgt) ∧
    f.tgt.fst g.tgt ⊚ (f ⊞ g) = f ⊚ f.src.fst g.src ∧
    f.tgt.snd g.tgt ⊚ (f ⊞ g) = g ⊚ f.src.snd g.src :=
  ⟨⟨rfl,rfl⟩, Arr.fst_plus rfl rfl, Arr.snd_plus rfl rfl⟩

attribute [chase_on Ob.box] Ob.box_eq
attribute [chase_on Ob.zip] Ob.zip_mem Ob.fst_zip Ob.snd_zip

attribute [chase_on Ob.fst] Ob.src_fst Ob.tgt_fst
attribute [chase_on Ob.snd] Ob.src_snd Ob.tgt_snd
attribute [chase_on Ob.inl] Ob.src_inl Ob.tgt_inl
attribute [chase_on Ob.inr] Ob.src_inr Ob.tgt_inr

@[chase_iff]
theorem isGraph (X Y : C.Ob) (U : C.Cut) :
    X.IsGraph Y U ↔
    U ≤ (X ⊞ Y).full ∧ (X.fst Y).map U = X.full ∧ (X.inr Y).comap U = ⊥ :=
  ⟨fun h => ⟨h.le_full,h.total,h.single⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

/-! ## Subquotients -/

attribute [chase_on Ob.ofGraph] Ob.src_ofGraph Ob.tgt_ofGraph
attribute [chase_on Arr.into] Arr.src_into Arr.tgt_into
attribute [chase_on Arr.outOf] Arr.src_outOf Arr.tgt_outOf
attribute [chase_on Arr.inv] Arr.src_inv Arr.tgt_inv
attribute [chase_on Arr.subMap] Arr.src_subMap Arr.tgt_subMap
attribute [chase_on Arr.quotMap] Arr.src_quotMap Arr.tgt_quotMap

attribute [chase_on Ob.incl, chase_on Ob.sub] Ob.src_incl
attribute [chase_on Ob.incl] Ob.tgt_incl Ob.mono_incl Ob.im_incl_inf
attribute [chase_on Ob.proj, chase_on Ob.quot] Ob.tgt_proj
attribute [chase_on Ob.proj] Ob.src_proj Ob.epi_proj Ob.ker_proj_inf Ob.map_proj_self

@[chase_on Ob.cell]
theorem ob_cell [C.Ab] (X : C.Ob) (lo hi : C.Cut) :
    X.cell lo hi = (X.sub hi).quot ((X.incl hi).comap lo) := rfl

@[chase_on Ob.cls]
theorem ob_cls [C.Ab] (X : C.Ob) (lo hi : C.Cut) :
    X.cls lo hi = (X.sub hi).proj ((X.incl hi).comap lo) := rfl

end OAI.NumberTheory.BSD.RADCOM.Chase.Cert

meta section
namespace OAI.NumberTheory.BSD.RADCOM.Chase
open Lean Meta Elab Tactic Parser.Tactic

def typingBatch : NormBatch := fun facts xs => do
  let locals ← facts.foldlM (init := {}) fun db f => do
    if ← isProp f.type then Wt.addLocal db f.type f.proof
    else return db
  let changes ← ((xs.mapM (Wt.normalize Wt.search)).run { slow := false, locals }).run' {}
  unless ← processPostponed false do throwError "chase +typing: wt universe constraint"
  changes.mapM fun ch => do
    let y ← instantiateMVars ch.expr
    if ← hasAssignableMVar y then throwError "chase +typing: unresolved metavariable"
    let some pf := ch.proof? | return (y, none)
    let pf ← instantiateMVars pf
    if ← hasAssignableMVar pf then throwError "chase +typing: unresolved metavariable"
    return (y, some pf)

syntax &"chase" optConfig (&"only")? (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| chase $cfg:optConfig $[only%$only]? $[[$args,*]]?) =>
    close typingBatch cfg only.isSome
      (if let some args := args then args.getElems else #[])

end OAI.NumberTheory.BSD.RADCOM.Chase

end -- meta

/-! ## Examples -/

open OAI.NumberTheory.BSD.RADCOM Sheet

variable {C : Sheet} {U V W : C.Cut} {f g h : C.Arr}

-- Modularity
example (a : U ≤ W) : U ⊔ (V ⊓ W) = (U ⊔ V) ⊓ W := by
  chase

-- Reasoning with elements
example (e : Exact f g) {x : C.El} (m : x ∈ f.tgt.full) (z : g x = 0) :
    x ∈ f.im := by
  chase only [e, m, z]

-- Images in quotients
example [C.Ab] (U V : C.Cut) (X : C.Ob)
    (hu : U ≤ X.full) (hv : V ≤ X.full) :
    (X.proj U).comap ((X.proj U).map V) = U ⊔ V := by
  chase

-- Even epimorphisms can be proved
example (s : f.src = g.src) (p : f.Epi) (q : g.Epi)
    (k : f.ker ⊔ g.ker = f.src.full) :
    (f.pair g).Epi := by
  chase

-- Short five lemma (assuming all needed types, commutativity,
-- exactness, and isos at the ends)
example {f' g' a b c : C.Arr}
    (e : ShortExact f g) (e' : ShortExact f' g')
    (ta : a :ₒ f.src ⟶ f'.src)
    (tb : b :ₒ f.tgt ⟶ f'.tgt)
    (tc : c :ₒ g.tgt ⟶ g'.tgt)
    (p : b ⊚ f = f' ⊚ a) (q : c ⊚ g = g' ⊚ b)
    (ia : a.Iso) (ic : c.Iso) : b.Iso := by
  chase

-- Stability under projections
example (X : C.Ob) :
    (U ⊔ V) ⊓ X.full = U ⊓ X.full ⊔ V ⊓ X.full := by
  chase +projections
