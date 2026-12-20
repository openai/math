module
public import OAI.NumberTheory.BSD.C10.DSL.Sum

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C10.PConfig

variable {p q r : PConfig} {S T : Type}

/-- Anchors in `q` away from `p` and all auxiliary queries. -/
structure Emb.Fresh (e : p.Emb q) (f : S ↪ q.A) : Prop where
  apart : ∀ i j, f i ≠ e.anc j
  aux : ∀ i j k, f i ≠ q.cfg.auxEmb j k

namespace Emb.Fresh

variable {e : p.Emb q} {f : S ↪ q.A}

theorem sub (h : e.Fresh f) (g : T ↪ S) : e.Fresh (g.trans f) where
  apart i := h.apart (g i)
  aux i := h.aux (g i)

theorem pre (h : e.Fresh f) (e' : r.Emb p) : (e'.trans e).Fresh f where
  apart i j := h.apart i (e'.anc j)
  aux := h.aux

theorem post (h : e.Fresh f) (e' : q.Emb r) :
    (e.trans e').Fresh (f.trans e'.anc) where
  apart i j := e'.anc.injective.ne (h.apart i j)
  aux i j k hij := by
    obtain ⟨j, rfl⟩ := e'.sep.aux j (f i) k hij.symm
    rw [e'.hom.aux_apply] at hij
    exact h.aux _ _ _ (e'.anc.injective hij)

theorem of_post {e' : q.Emb r} (h : (e.trans e').Fresh (f.trans e'.anc)) :
    e.Fresh f where
  apart i j hij := h.apart i j (congrArg e'.anc hij)
  aux i j k hij := h.aux i _ _ ((congrArg e'.anc hij).trans (e'.hom.aux_cast j k).symm)

theorem empty (e : p.Emb q) [IsEmpty S] (f : S ↪ q.A) : e.Fresh f where
  apart i := isEmptyElim i
  aux i := isEmptyElim i


theorem of_range_subset (h : e.Fresh f) {g : T ↪ q.A}
    (hg : Set.range g ⊆ Set.range f) : e.Fresh g where
  apart i := (hg (Set.mem_range_self i)).elim fun j hj => hj ▸ h.apart j
  aux i := (hg (Set.mem_range_self i)).elim fun j hj => hj ▸ h.aux j

theorem pair {g : (S ⊕ T) ↪ q.A}
    (hs : e.Fresh (Function.Embedding.inl.trans g))
    (ht : e.Fresh (Function.Embedding.inr.trans g)) : e.Fresh g where
  apart
  | .inl i => hs.apart i
  | .inr i => ht.apart i
  aux
  | .inl i => hs.aux i
  | .inr i => ht.aux i

end Emb.Fresh

theorem fresh_toGrow (p : PConfig) (B : Idx) :
    (p.toGrow B).Fresh (S := B) .inr where
  apart _ _ := Sum.inr_ne_inl
  aux _
  | .inl _, _ => Sum.inr_ne_inl
  | .inr j, _ => Empty.elim j

namespace Emb

variable (e : p.Emb q)

/-- Extend an embedding to add fresh anchors. -/
@[implicit_reducible]
def growEmb (B : Idx) (f : B ↪ q.A) (h : e.Fresh f) :
    (p.grow B).Emb q where
  hom := e.hom.elim (q.cfg.ofBlank B f) {
    aux := fun _ j => Empty.elim j
    ord := fun _ j => Empty.elim j
    anc := fun i j => (h.apart j i).symm
  }
  sep := e.sep.elim
    { aux := fun i j k hij => False.elim (h.aux j i k hij.symm)
      ord := fun i => False.elim (q.pure.false i) } _

variable (B : Idx) (f : B ↪ q.A) (h : e.Fresh f)

@[simp]
theorem toGrow_trans_growEmb : (p.toGrow B).trans (e.growEmb B f h) = e := rfl

theorem growEmb_left : Function.Embedding.inl.trans (e.growEmb B f h).anc = e.anc := rfl
theorem growEmb_right : Function.Embedding.inr.trans (e.growEmb B f h).anc = f := rfl

end Emb
end OAI.NumberTheory.BSD.C10.PConfig
