module
public import OAI.NumberTheory.BSD.Cat.Ultra.Accompanies

/-!
# Composition

Let `Q` be a family of transports and `P` a transport on their targets.
Fix reindexing functions `ρ`. Consider the composite transport:

1. Given input family `X`, apply `Q i` at each `X ∘ ρ i`;
2. Apply `P` at the resulting family.

* `P.Composes ρ Q R`: data for `R` agreeing with this composition where the
  composition is defined. Specifically `A : P.Composes ρ Q R` gives a link
  operation `A.link l b`, respecting arrow transfer.
* `A.Complete`: the composition is defined everywhere on R's domain.
* `A.IsMonoidal`: if `P`, `Q`, `R` have monoidal structures, the link operation
  respects tensors. `A.monoidal`: construct such a structure on R when complete.
* `P.bind ρ Q`: the actual composite. Precisely `S.bind` allows choosing
  a definitionally convenient presentation `S` of the domain;
  `S.composes` is complete and monoidal.

When using `A.link`, specify `(X := X)` as needed for inference.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport
open Obj

variable {ι : Type*} {κ : Type*} {τ : ι → Type*} {C : κ → Stage} {D : ι → Stage} {E : Stage}
variable (P : Transport D E) (ρ : ∀ i, τ i → κ)
  (Q : ∀ i, Transport (fun j => C (ρ i j)) (D i))
  (R : Transport C E)

/-- Realization of a composite (possibly on a larger domain). -/
structure Composes where
  link {X : ∀ k, (C k).Obj} {Y : ∀ i, (D i).Obj} {x : E.Obj}
    (l : ∀ i, (Q i).Link (fun j => X (ρ i j)) (Y i)) (b : P.Link Y x) :
    R.Link X x
  relHom {X X' : ∀ k, (C k).Obj} {Y Y' : ∀ i, (D i).Obj} {x x'}
    {l : ∀ i, (Q i).Link (fun j => X (ρ i j)) (Y i)}
    {l' : ∀ i, (Q i).Link (fun j => X' (ρ i j)) (Y' i)}
    {b : P.Link Y x} {b' : P.Link Y' x'}
    {f : ∀ k, X k ⟶ₒ X' k} {g : ∀ i, Y i ⟶ₒ Y' i} {a : x ⟶ₒ x'} :
    (∀ i, (l i).relHom (l' i) (fun j => f (ρ i j)) (g i)) → b.relHom b' g a →
      (link l b).relHom (link l' b') f a

variable {P ρ Q R}
variable {X X' : ∀ k, (C k).Obj} {Y Y' : ∀ i, (D i).Obj} {x x' : E.Obj}

namespace Composes

variable (A : P.Composes ρ Q R)
variable {l : ∀ i, (Q i).Link (fun j => X (ρ i j)) (Y i)} {b : P.Link Y x}
variable {l' : ∀ i, (Q i).Link (fun j => X' (ρ i j)) (Y' i)} {b' : P.Link Y' x'}

theorem relIso {f : ∀ k, X k ≅ₒ X' k} {g : ∀ i, Y i ≅ₒ Y' i} {a : x ≅ₒ x'}
    (hl : ∀ i, (l i).relIso (l' i) (fun j => f (ρ i j)) (g i))
    (hb : b.relIso b' g a) :
    (A.link l b).relIso (A.link l' b') f a :=
  A.relHom (fun i => (hl i).hom) hb.hom

theorem relHom_iff {f : ∀ k, X k ⟶ₒ X' k} {g : ∀ i, Y i ⟶ₒ Y' i} {a : x ⟶ₒ x'}
    (hl : ∀ i, (l i).relHom (l' i) (fun j => f (ρ i j)) (g i)) :
    (A.link l b).relHom (A.link l' b') f a ↔ b.relHom b' g a := by
  rw [Link.relHom, Link.relHom, (A.relHom hl (b.rel_map b' g)).eq]

variable (l b l' b')

theorem link_map (f : ∀ k, X k ⟶ₒ X' k) :
    (A.link l b).map (A.link l' b') f =
      b.map b' (fun i => (l i).map (l' i) (fun j => f (ρ i j))) :=
  A.relHom (fun i => (l i).rel_map (l' i) _) (b.rel_map b' _)

theorem link_prod :
    A.link (X := fun k => X k ×ₒ X' k) (fun i => (l i).prod (l' i)) (b.prod b') =
      (A.link (X := X) l b).prod (A.link (X := X') l' b') :=
  Link.eq_prod _ _
    (A.relHom (fun i => (l i).rel_fst (l' i)) (b.rel_fst b'))
    (A.relHom (fun i => (l i).rel_snd (l' i)) (b.rel_snd b'))

theorem link_pi {α : Type} [Finite α]
    {X : α → ∀ k, (C k).Obj} {Y : α → ∀ i, (D i).Obj} {x : α → E.Obj}
    (l : ∀ j i, (Q i).Link (fun t => X j (ρ i t)) (Y j i))
    (b : ∀ j, P.Link (Y j) (x j)) :
    A.link (X := fun k => (C k).pi (fun j => X j k))
      (fun i => .pi fun j => l j i) (.pi b) =
      .pi (fun j => A.link (l j) (b j)) :=
  Link.eq_pi _ fun j =>
    A.relHom (fun i => Link.rel_eval (fun j => l j i) j) (Link.rel_eval b j)

theorem link_relink (e : x ≅ₒ x') :
    A.link (X := X) l (b.relink e) = (A.link (X := X) l b).relink e :=
  Link.eq_of_epi (A.relHom (fun i => (l i).rel_id) (b.rel_relink e).hom)
    ((A.link (X := X) l b).rel_relink e).hom e.surjective

variable {l b}

theorem link_eq_iff
    {m : ∀ i, (Q i).Link (fun j => X (ρ i j)) (Y' i)} {c : P.Link Y' x} :
    A.link (X := X) l b = A.link (X := X) m c ↔
      b.relIso c (fun i => (l i).change (m i)) (.refl x) := by
  rw [Link.relIso, ← A.relHom_iff (f := fun k => (X k).id)
    (fun i => ((l i).rel_change (m i)).hom)]
  exact ⟨fun h => by rw [h]; exact Link.rel_id _, fun h => Link.eq_of_rel_id h⟩

theorem link_inj {c : P.Link Y x} :
    A.link (X := X) l b = A.link (X := X) l c ↔ b = c := by
  constructor
  · intro h
    apply Link.eq_of_rel_id
    rw [← A.relHom_iff (f := fun k => (X k).id) (fun i => (l i).rel_id), h]
    exact Link.rel_id _
  · rintro rfl; rfl

section

variable [P.Exact] [∀ i, (Q i).Exact] [R.Exact]
variable {U : ∀ k, (X k).Cut} {V : ∀ i, (Y i).Cut} {u : x.Cut}

theorem relCut (hl : ∀ i, (l i).relCut (fun j => U (ρ i j)) (V i)) (hb : b.relCut V u) :
    (A.link l b).relCut U u := by
  have h := (A.relHom (f := fun k => (U k).incl)
    (fun i => (l i).rel_incl (hl i)) (b.rel_incl hb)).range
  simpa only [Cut.range_incl] using h

theorem link_sub (hl : ∀ i, (l i).relCut (fun j => U (ρ i j)) (V i)) (hb : b.relCut V u) :
    A.link (X := fun k => (U k).sub) (fun i => (l i).sub (hl i)) (b.sub hb) =
      (A.link (X := X) l b).sub (A.relCut hl hb) :=
  Link.eq_sub _ _ (A.relHom (fun i => (l i).rel_incl (hl i)) (b.rel_incl hb))

theorem link_quot (hl : ∀ i, (l i).relCut (fun j => U (ρ i j)) (V i)) (hb : b.relCut V u) :
    A.link (X := fun k => (U k).quot) (fun i => (l i).quot (hl i)) (b.quot hb) =
      (A.link (X := X) l b).quot (A.relCut hl hb) :=
  Link.eq_quot _ _ (A.relHom (fun i => (l i).rel_proj (hl i)) (b.rel_proj hb))

variable (l b)

theorem link_cut (U : ∀ k, (X k).Cut) :
    (A.link l b).cut U = b.cut (fun i => (l i).cut (fun j => U (ρ i j))) :=
  A.relCut (fun i => (l i).rel_cut _) (b.rel_cut _)

end

/-- Decomposition criterion for the domain. -/
def Complete : Prop :=
  ∀ ⦃X x⦄ (r : R.Link X x), ∃ (Y : ∀ i, (D i).Obj) (l : ∀ i, (Q i).Link (fun j => X (ρ i j)) (Y i))
    (b : P.Link Y x), A.link l b = r

namespace Complete

variable {A}

theorem exists_factor (h : A.Complete) (r : R.Link X x)
    (l : ∀ i, (Q i).Link (fun j => X (ρ i j)) (Y i)) :
    ∃ b : P.Link Y x, A.link l b = r := by
  obtain ⟨Y',m,c,rfl⟩ := h r
  let e i := (l i).change (m i)
  exact ⟨c.pre e, A.link_eq_iff.mpr (c.rel_pre e)⟩

def factor (h : A.Complete) (r : R.Link X x)
    (l : ∀ i, (Q i).Link (fun j => X (ρ i j)) (Y i)) : P.Link Y x :=
  (h.exists_factor r l).choose

@[simp] theorem link_factor (h : A.Complete) (r : R.Link X x)
    (l : ∀ i, (Q i).Link (fun j => X (ρ i j)) (Y i)) :
    A.link l (h.factor r l) = r :=
  (h.exists_factor r l).choose_spec

@[simp] theorem factor_link (h : A.Complete)
    (l : ∀ i, (Q i).Link (fun j => X (ρ i j)) (Y i)) (b : P.Link Y x) :
    h.factor (A.link (X := X) l b) l = b :=
  A.link_inj.mp (h.link_factor _ l)

end Complete

section Monoidal

variable (l b)
variable [∀ k, (C k).Tensor] [∀ i, (D i).Tensor] [E.Tensor]
variable [P.Monoidal] [∀ i, (Q i).Monoidal]

structure IsMonoidal [R.Monoidal] : Prop where
  link_unit : A.link (fun i => (Q i).unitLink) P.unitLink = R.unitLink
  link_tens {X X' : ∀ k, (C k).Obj} {Y Y' : ∀ i, (D i).Obj} {x x'}
    (l : ∀ i, (Q i).Link (fun j => X (ρ i j)) (Y i)) (b : P.Link Y x)
    (l' : ∀ i, (Q i).Link (fun j => X' (ρ i j)) (Y' i)) (b' : P.Link Y' x') :
    A.link (X := fun k => X k ⊗ₒ X' k) (fun i => (l i).tens (l' i)) (b.tens b') =
      (A.link (X := X) l b).tens (A.link (X := X') l' b')

variable {W W' : ∀ k, (C k).Obj} {Z Z' : ∀ i, (D i).Obj} {w w' : E.Obj}

theorem tens_aux
    {l : ∀ i, (Q i).Link (fun j => X (ρ i j)) (Y i)} {b : P.Link Y x}
    {l' : ∀ i, (Q i).Link (fun j => X' (ρ i j)) (Y' i)} {b' : P.Link Y' x'}
    {m : ∀ i, (Q i).Link (fun j => W (ρ i j)) (Z i)} {c : P.Link Z w}
    {m' : ∀ i, (Q i).Link (fun j => W' (ρ i j)) (Z' i)} {c' : P.Link Z' w'}
    {f : ∀ k, X k ⟶ₒ X' k} {g : ∀ k, W k ⟶ₒ W' k} {a : x ⟶ₒ x'} {d : w ⟶ₒ w'}
    (h : (A.link l b).relHom (A.link l' b') f a)
    (k : (A.link m c).relHom (A.link m' c') g d) :
    (A.link (fun i => (l i).tens (m i)) (b.tens c)).relHom
      (A.link (fun i => (l' i).tens (m' i)) (b'.tens c'))
      (fun j => f j ⊗ₕ g j) (a ⊗ₕ d) := by
  have s i := (l i).rel_map (l' i) (fun j => f (ρ i j))
  have t i := (m i).rel_map (m' i) (fun j => g (ρ i j))
  exact A.relHom (fun i => (s i).tens (t i))
    (((A.relHom_iff s).mp h).tens ((A.relHom_iff t).mp k))

variable {A}

theorem Complete.exists_tens (h : A.Complete) (r : R.Link X x) (r' : R.Link X' x') :
    ∃ p : R.Link (fun k => X k ⊗ₒ X' k) (x ⊗ₒ x'),
    ∀ {Y Y' : ∀ i, (D i).Obj}
      (l : ∀ i, (Q i).Link (fun j => X (ρ i j)) (Y i)) (b : P.Link Y x)
      (l' : ∀ i, (Q i).Link (fun j => X' (ρ i j)) (Y' i)) (b' : P.Link Y' x'),
      A.link l b = r → A.link l' b' = r' →
      p = A.link (fun i => (l i).tens (l' i)) (b.tens b') := by
  obtain ⟨_,m,c,rfl⟩ := h r
  obtain ⟨_,m',c',rfl⟩ := h r'
  refine ⟨A.link (fun i => (m i).tens (m' i)) (c.tens c'), ?_⟩
  intro Y Y' l b l' b' e e'
  apply Link.eq_of_rel_id
  have s : (A.link (X := X) m c).relHom (A.link l b) (fun k => (X k).id) x.id := by
    rw [e]; exact Link.rel_id _
  have t : (A.link (X := X') m' c').relHom (A.link l' b') (fun k => (X' k).id) x'.id := by
    rw [e']; exact Link.rel_id _
  simpa only [id_tens_id] using A.tens_aux s t

variable (A)

@[implicit_reducible]
def monoidal (h : A.Complete) : R.Monoidal :=
  let t {X X' : ∀ k, (C k).Obj} {x x'} (r : R.Link X x) (r' : R.Link X' x') :=
    (h.exists_tens r r').choose
  have ht {X X' : ∀ k, (C k).Obj} {Y Y' : ∀ i, (D i).Obj} {x x'}
      (l : ∀ i, (Q i).Link (fun j => X (ρ i j)) (Y i)) (b : P.Link Y x)
      (l' : ∀ i, (Q i).Link (fun j => X' (ρ i j)) (Y' i)) (b' : P.Link Y' x') :
      t (A.link (X := X) l b) (A.link (X := X') l' b') =
        A.link (fun i => (l i).tens (l' i)) (b.tens b') :=
    (h.exists_tens _ _).choose_spec _ _ _ _ rfl rfl
  { tens := t
    unit := A.link (fun i => (Q i).unitLink) P.unitLink
    rel_tens {_ _ _ _ _ _ _ _ r r' s s' _ _ _ _} a b := by
      obtain ⟨_,_,_,rfl⟩ := h r
      obtain ⟨_,_,_,rfl⟩ := h r'
      obtain ⟨_,_,_,rfl⟩ := h s
      obtain ⟨_,_,_,rfl⟩ := h s'
      rw [ht, ht]
      exact A.tens_aux a b
    rel_assoc r s u := by
      obtain ⟨_,l,b,rfl⟩ := h r
      obtain ⟨_,m,c,rfl⟩ := h s
      obtain ⟨_,n,d,rfl⟩ := h u
      rw [ht, ht, ht, ht]
      exact A.relIso (fun i => (l i).rel_assoc (m i) (n i)) (b.rel_assoc c d)
    rel_braid r s := by
      obtain ⟨_,l,b,rfl⟩ := h r
      obtain ⟨_,m,c,rfl⟩ := h s
      rw [ht, ht]
      exact A.relIso (fun i => (l i).rel_braid (m i)) (b.rel_braid c)
    rel_unitLeft r := by
      obtain ⟨_,l,b,rfl⟩ := h r
      rw [ht]
      exact A.relIso (fun i => (l i).rel_unitLeft) b.rel_unitLeft
    rel_unitRight r := by
      obtain ⟨_,l,b,rfl⟩ := h r
      rw [ht]
      exact A.relIso (fun i => (l i).rel_unitRight) b.rel_unitRight }

theorem isMonoidal (h : A.Complete) :
    letI := A.monoidal h
    A.IsMonoidal := by
  let := A.monoidal h
  exact ⟨rfl, fun _ _ _ _ => ((h.exists_tens _ _).choose_spec _ _ _ _ rfl rfl).symm⟩

end Monoidal

section Diagonal

variable {S : Stage} {F : AddFun S E} {G : ∀ i, AddFun S (D i)} {H : ∀ k, AddFun S (C k)}
variable (T : ∀ i, (Q i).Accompanies (G i) (fun j => H (ρ i j))) (B : P.Accompanies F G)

def accompanies : R.Accompanies F H where
  app X := A.link (fun i => (T i).app X) (B.app X)
  rel_map f := A.relHom (fun i => (T i).rel_map f) (B.rel_map f)

variable {T B}

theorem accompanies_compat {X : S.Obj} {W : ∀ k, (C k).Obj}
    {l : ∀ i, (Q i).Link (fun j => W (ρ i j)) (Y i)} {b : P.Link Y x}
    {u : ∀ k, (H k).Link X (W k)} {v : ∀ i, (G i).Link X (Y i)} {w : F.Link X x}
    (ht : ∀ i, (T i).Compat (fun j => u (ρ i j)) (v i) (l i))
    (hb : B.Compat v w b) :
    (A.accompanies T B).Compat u w (A.link l b) :=
  A.relIso (fun i => (ht i).rel) hb.rel

variable [∀ k, (C k).Tensor] [∀ i, (D i).Tensor] [E.Tensor] [S.Tensor]
variable [P.Monoidal] [∀ i, (Q i).Monoidal] [R.Monoidal]
variable [∀ k, (H k).Monoidal] [∀ i, (G i).Monoidal] [F.Monoidal]

variable {A}
theorem IsMonoidal.accompanies (h : A.IsMonoidal)
    (ht : ∀ i, (T i).IsMonoidal) (hb : B.IsMonoidal) :
    (A.accompanies (H := H) T B).IsMonoidal where
  rel_unit := by
    rw [← h.link_unit]
    exact A.relIso (fun i => (ht i).rel_unit) hb.rel_unit
  rel_tens X Y := by
    dsimp only [Composes.accompanies]
    rw [← h.link_tens]
    exact A.relIso (fun i => (ht i).rel_tens X Y) (hb.rel_tens X Y)

end Diagonal

end Composes

section Bind

variable (P ρ Q)

/-- An alternative choice of domain, e.g., for composing with total functors. -/
structure BindDomain where
  adm : (∀ k, (C k).Obj) → Prop
  adm_iff (X : ∀ k, (C k).Obj) : adm X ↔
    ∃ h : ∀ i, (Q i).adm (fun j => X (ρ i j)), P.adm fun i => (Q i).obj (h i)

namespace BindDomain

variable {P ρ Q} (S : P.BindDomain ρ Q)

theorem row (h : S.adm X) (i) : (Q i).adm (fun j => X (ρ i j)) :=
  ((S.adm_iff X).mp h).choose i

theorem outer (h : S.adm X) : P.adm (fun i => (Q i).obj (S.row h i)) :=
  ((S.adm_iff X).mp h).choose_spec

theorem of_links (l : ∀ i, (Q i).Link (fun j => X (ρ i j)) (Y i)) (h : P.adm Y) :
    S.adm X :=
  (S.adm_iff X).mpr ⟨fun i => (l i).adm, P.adm_iso h (fun i => (l i).iso.symm)⟩

/-- The composite. -/
@[implicit_reducible] def bind : Transport C E where
  adm := S.adm
  adm_prod h k :=
    S.of_links (fun i => ((Q i).root (S.row h i)).prod ((Q i).root (S.row k i)))
      (P.adm_prod (S.outer h) (S.outer k))
  adm_zero {X} h := by
    have b i : (Q i).adm (fun j => X (ρ i j)) := (Q i).adm_zero (fun j => h _)
    exact (S.adm_iff X).mpr ⟨b, P.adm_zero (fun i => ((Q i).root (b i)).subsingleton (fun j => h _))⟩
  adm_iso h e :=
    S.of_links (fun i => ((Q i).root (S.row h i)).pre (fun j => (e _).symm)) (S.outer h)
  obj h := P.obj (S.outer h)
  map h k f := P.map (S.outer h) (S.outer k)
    (fun i => (Q i).map (S.row h i) (S.row k i) (fun j => f (ρ i j)))
  map_id h := by simp only [Transport.map_id]
  map_add h k f g := by
    rw [← P.map_add]
    exact congrArg _ (funext fun i => (Q i).map_add _ _ (fun j => f (ρ i j)) _)
  map_comp h k d g f := by
    rw [← P.map_comp]
    exact congrArg _ (funext fun i => (Q i).map_comp _ _ _ _ _)

instance [P.Exact] [∀ i, (Q i).Exact] : S.bind.Exact where
  adm_sub h U :=
    S.of_links (fun i => ((Q i).root (S.row h i)).sub
      ((Q i).root_rel_cut _ (fun j => U (ρ i j)))) (P.adm_sub (S.outer h) _)
  adm_quot h U :=
    S.of_links (fun i => ((Q i).root (S.row h i)).quot
      ((Q i).root_rel_cut _ (fun j => U (ρ i j)))) (P.adm_quot (S.outer h) _)
  map_exact h k d _ _ hfg :=
    P.map_exact (S.outer h) (S.outer k) (S.outer d) _ _
      (fun i => (Q i).map_exact _ _ _ _ _ (fun _ => hfg _))

def composes : P.Composes ρ Q S.bind where
  link {X _ _} l b := ⟨S.of_links l b.adm,
    (P.mapIso (S.outer (S.of_links (X := X) l b.adm)) b.adm (fun i => (l i).iso)).trans b.iso⟩
  relHom {X X' Y Y' x x' l l' b b' f g a} hl hb := by
    have h := S.outer (S.of_links (X := X) l b.adm)
    have h' := S.outer (S.of_links (X := X') l' b'.adm)
    let p i := (Q i).map (l i).adm (l' i).adm (fun j => f (ρ i j))
    apply (Link.relHom_iff ..).mpr
    change b'.iso.hom ∘ₒ P.map h' b'.adm (fun i => (l' i).iso.hom) ∘ₒ P.map h h' p =
      (a ∘ₒ b.iso.hom) ∘ₒ P.map h b.adm (fun i => (l i).iso.hom)
    rw [← hb.comm, Hom.assoc, ← P.map_comp, ← P.map_comp]
    exact congrArg _ (congrArg _ (funext fun i => (hl i).comm))

theorem composes_root (h : S.adm X) :
    S.composes.link (fun i => (Q i).root (S.row h i)) (P.root (S.outer h)) =
      S.bind.root h := by
  apply Link.ext
  apply Iso.ext_hom
  exact P.map_id (S.outer h)

theorem complete : S.composes.Complete := by
  intro X x r
  refine ⟨_, fun i => (Q i).root (S.row r.adm i), (P.root (S.outer r.adm)).relink r.iso, ?_⟩
  rw [S.composes.link_relink, S.composes_root r.adm]
  rfl

variable [∀ k, (C k).Tensor] [∀ i, (D i).Tensor] [E.Tensor]
variable [P.Monoidal] [∀ i, (Q i).Monoidal]

instance : S.bind.Monoidal := S.composes.monoidal S.complete

theorem isMonoidal : S.composes.IsMonoidal :=
  S.composes.isMonoidal S.complete

end BindDomain

/-- Standard choice of domain. -/
@[implicit_reducible]
def bindDomain : P.BindDomain ρ Q where
  adm X := ∃ h : ∀ i, (Q i).adm (fun j => X (ρ i j)), P.adm fun i => (Q i).obj (h i)
  adm_iff _ := Iff.rfl

/-- Standard composition. -/
abbrev bind : Transport C E :=
  (P.bindDomain ρ Q).bind

end Bind

end OAI.NumberTheory.ShaFiniteness.Stage.Transport
