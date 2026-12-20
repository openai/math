module

public import OAI.NumberTheory.BSD.C10.DSL.Config

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10
open Function

variable {P : Palette} {c d e : Config P} {p q r : Pack P}

/-- A disjoint union of packs. -/
structure Pack.Partitioned (i : p.Hom r) (j : q.Hom r) : Prop where
  aux : Partition i.aux.emb j.aux.emb
  ord : Partition i.ord.emb j.ord.emb

/-- Bijective map of packs. -/
structure Pack.Hom.Bij (i : p.Hom q) : Prop where
  aux : Surjective i.aux.emb
  ord : Surjective i.ord.emb

/-- A composite of two face maps deleting `p`, `q`, where the pack
deleted by the composite is indexed separately. -/
structure Face.Composite (f : Face c d p) (g : Face d e q)
    (h : Face c e r) (i : p.Hom r) (j : q.Hom r) : Prop where
  comm : f.toHom.trans g.toHom = h.toHom
  left : f.rest.trans g.pack = i.trans h.rest
  right : g.rest = j.trans h.rest

theorem Face.partitioned (f : Face c d p) : Pack.Partitioned f.pack f.rest :=
  ⟨f.auxPartition, f.ordPartition⟩

theorem Block.partitioned (b : Block c d e) : Pack.Partitioned b.pack b.rest.pack :=
  ⟨b.auxPartition, b.ordPartition⟩

theorem Config.Iso.pack_bij (f : c.Iso d) : f.pack.Bij :=
  ⟨f.aux_surj, f.ord_surj⟩

private theorem cancel_partition {α β γ δ ε ζ : Type}
    {f : α ↪ β} {g : β ↪ γ} {u : δ ↪ β} {v : ε ↪ γ}
    {w : ζ ↪ γ} {i : δ ↪ ζ} {j : ε ↪ ζ}
    (p : Partition f u) (q : Partition g v) (r : Partition (f.trans g) w)
    (hi : u.trans g = i.trans w) (hj : v = j.trans w) : Partition i j := by
  subst v
  have hm (x) : g (u x) = w (i x) := DFunLike.congr_fun hi x
  constructor
  · exact fun x y h => q.disjoint (u x) y ((hm x).trans (congrArg w h))
  · intro z
    rcases q.cover (w z) with ⟨x,hx⟩ | ⟨y,hy⟩
    · rcases p.cover x with ⟨t,rfl⟩ | ⟨t,rfl⟩
      · exact False.elim (r.disjoint t z hx)
      · exact .inl ⟨t,w.injective ((hm t).symm.trans hx)⟩
    · exact .inr ⟨y,w.injective hy⟩

theorem Face.Composite.partitioned
    {f : Face c d p} {g : Face d e q}
    {h : Face c e r} {i : p.Hom r} {j : q.Hom r}
    (z : f.Composite g h i j) : Pack.Partitioned i j := by
  have ph : Pack.Partitioned (f.toHom.trans g.toHom).pack h.rest :=
    z.comm.symm ▸ h.partitioned
  exact ⟨cancel_partition f.auxPartition g.auxPartition ph.aux
    (congrArg (fun l => l.aux.emb) z.left) (congrArg (fun l => l.aux.emb) z.right),
    cancel_partition f.ordPartition g.ordPartition ph.ord
    (congrArg (fun l => l.ord.emb) z.left) (congrArg (fun l => l.ord.emb) z.right)⟩

end OAI.NumberTheory.BSD.C10
