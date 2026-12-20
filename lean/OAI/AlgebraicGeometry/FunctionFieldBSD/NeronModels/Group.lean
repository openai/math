module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Definition
import OAI.NumberTheory.Transcendence.Geo.Spread.UnifAGp
import OAI.NumberTheory.Transcendence.MixedTate.AV.Twist

/-!
# Extending the group law

`NeronMapping.liftGp`, `isoGp` for lifting homomorphisms,
isomorphisms.
`NeronMapping.build` for getting a Néron model with
given underlying scheme from the mapping property.
-/

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.NeronMapping

open SFT

variable {S B : Scheme.{0}} {i : S ⟶ B}

section

variable {U V : SFT S} {X Y : SFT B} [Smooth X.π]

public lemma liftCart (h : NeronMapping i Y.π)
    (a : Cart i U X) (b : Cart i V Y) (u : U ⟶ V) :
    ∃! f : X ⟶ Y, a.Comm b u f := by
  -- cf. Height.Mapping.bijective
  let j := a.pb.isoPullback.inv
  have e : j ≫ a.hom = _ := a.pb.isoPullback_inv_fst
  obtain ⟨f,⟨o,k⟩,uniq⟩ := h X.π (j ≫ u.hom ≫ b.hom) (by
    rw [← e]
    simp [b.pb.w,a.pb.w])
  refine ⟨⟨f,o⟩, ?_,fun g hg => Hom.ext (uniq g.hom ⟨g.over,?_⟩)⟩
  · change _ = a.hom ≫ f
    rw [← cancel_epi j, ← Category.assoc j a.hom, e,k]
  · rw [hg.eq, ← Category.assoc,e]

public lemma uniqueCart (h : NeronMapping i Y.π)
    {a : Cart i U X} {b : Cart i V Y} {u v : U ⟶ V}
    {f g : X ⟶ Y} (hf : a.Comm b u f) (hg : a.Comm b v g)
    (e : u = v) : f = g :=
  (h.liftCart a b u).unique hf (e.symm ▸ hg)

end

local instance (X Y : SFT B) [Smooth X.π] [Smooth Y.π] :
    Smooth (X.prod Y).π :=
  inferInstanceAs (Smooth ((pullback.fst X.π Y.π) ≫ X.π))

section

variable {A D : AGp S} {G H : AGp B} [Smooth G.alg.π]

public lemma uniqueGp (h : NeronMapping i H.alg.π)
    {a : AGp.Cart i A G} {b : AGp.Cart i D H}
    {u v : A ⟶ D} {f g : G ⟶ H} (hf : a.Comm b u f) (hg : a.Comm b v g)
    (e : u = v) : f = g :=
  AGp.alg_injective (h.uniqueCart hf.alg hg.alg (by rw [e]))

public lemma liftGp (h : NeronMapping i H.alg.π)
    (a : AGp.Cart i A G) (b : AGp.Cart i D H) (u : A ⟶ D) :
    ∃! f : G ⟶ H, a.Comm b u f := by
  obtain ⟨f,hf⟩ := (h.liftCart a.alg b.alg u.alg).exists
  -- cf. AGp.Cart.desc_isAdditive
  let g := AGp.ofAlg G H f ((AGp.isAdditive_iff ..).mpr
    (h.uniqueCart (a.comm_addHom.comp hf)
      ((hf.prodMap hf).comp b.comm_addHom) (AGp.comm_alg_addHom u)))
  have hg : a.Comm b u g := by
    have hgf : g.alg = f := AGp.ofAlg_alg f _
    simpa only [AGp.Cart.Comm, hgf] using hf
  exact ⟨g,hg,fun _ k => h.uniqueGp k hg rfl⟩

public lemma isoGp [Smooth H.alg.π]
    (h : NeronMapping i G.alg.π) (k : NeronMapping i H.alg.π)
    (a : AGp.Cart i A G) (b : AGp.Cart i D H) (e : A ≅ D) :
    ∃ f : G ≅ H, a.Comm b e.hom f.hom ∧ b.Comm a e.inv f.inv := by
  obtain ⟨f,hf⟩ := (k.liftGp a b e.hom).exists
  obtain ⟨g,hg⟩ := (h.liftGp b a e.inv).exists
  exact ⟨⟨f,g,h.uniqueGp (hf.comp hg) a.comm_id e.hom_inv_id,
    k.uniqueGp (hg.comp hf) b.comm_id e.inv_hom_id⟩,hf,hg⟩

end

/-- Extend the group law by the mapping property. -/
public lemma build {A : AGp S} {Y : SFT B} [Smooth Y.π] (h : NeronMapping i Y.π)
    (c : Cart i A.alg Y) : ∃ N : NeronModel i A, N.G.alg = Y := by
  obtain ⟨e,he⟩ := (h.liftCart (Cart.base i) c A.zeroHom).exists
  obtain ⟨a,ha⟩ := (h.liftCart (c.prod c) c A.addHom).exists
  obtain ⟨n,hn⟩ := (h.liftCart c c A.negHom).exists
  have l : AGp.Laws e a n := by
    have z := c.comm_toBase.comp he
    have p := c.comm_fst c
    have q := c.comm_snd c
    have r := (c.prod c).comm_fst c
    have s := (c.prod c).comm_snd c
    exact ⟨h.uniqueCart ((z.pair c.comm_id).comp ha) c.comm_id A.laws.unit,
      h.uniqueCart ((hn.pair c.comm_id).comp ha) z A.laws.neg,
      h.uniqueCart ((p.pair q).comp ha) ((q.pair p).comp ha) A.laws.comm,
      h.uniqueCart (((r.comp ha).pair s).comp ha)
        (((r.comp p).pair (((r.comp q).pair s).comp ha)).comp ha) A.laws.assoc⟩
  exact ⟨⟨l.obj, ⟨c, AGp.cartAdditive_of_add (by rw [l.addHom]; exact ha)⟩,
    ‹Smooth Y.π›, h⟩, rfl⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.NeronMapping
