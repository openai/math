module

public import OAI.GroupTheory.Langlands.GC.ArithBase
public import OAI.GroupTheory.Langlands.GC.Multiplicity

/-!
# Computing deck modules over a Kummer base
-/

@[expose] public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

variable {K L : Type} [Field K] [Field L] {p : ℕ}
  {G J : Type} [Group G] [Group J] [TopologicalSpace G] [TopologicalSpace J]
  {a : AbsGal K →ₜ* G} {b : AbsGal L →ₜ* J} {M : GMod G}

structure Grid (f : Layer K L) (c : Cover G f.Δ) (j : Incl J G)
    (a : AbsGal K →ₜ* G) (b : AbsGal L →ₜ* J) : Prop where
  q (g) : c.q (a g) = f.q g
  sq (g) : j.r (b g) = a (f.r.galMap g)
  o : Incl.Over c ⊥ j

namespace Layer

variable (f : Layer K L)

theorem push_elem (x : Additive Lˣ) :
    (GM.push f.r).f (f.elem x.toMul) = GM.base x :=
  GM.ext (by rw [GM.val_push,val_elem,f.r.bar_emb,GM.val_base])

theorem elem_eq (g) (x y) (h : (y.val : L) = f.q g x.val) :
    f.elem y = (gm K).ρ g (f.elem x) :=
  GM.ext (by rw [GM.val_act,val_elem,val_elem,h,f.emb_q])

theorem conj (g : AbsGal K) (x) :
    ∃ y, g * f.r.galMap y = f.r.galMap x * g := by
  have hx : f.r.galMap x ∈ f.kernel := ⟨x,rfl⟩
  have : g⁻¹ * f.r.galMap x * g ∈ f.kernel :=
    f.mem.mpr (by rw [map_mul,map_mul,f.mem.mp hx,mul_one,map_inv,inv_mul_cancel])
  obtain ⟨y,hy⟩ := this
  exact ⟨y,by rw [show f.r.galMap y = _ from hy,← mul_assoc,mul_inv_cancel_left]⟩

end Layer

namespace Grid

variable [CharZero K] [CharZero L] {U : Type} [AddCommGroup U]
  {f : Layer K L} {c : Cover G f.Δ} {j : Incl J G}
  (w : Grid f c j a b) (s : c.Split M)

variable [Fact p.Prime] {k : KSeq p (M.res a)}

abbrev seq (k : KSeq p (M.res a)) : KSeq p ((M.res j.r).res b) :=
  k.restrict f.r j.r w.sq

variable {u : U →+ Additive Lˣ} (h : KBase (w.seq k) u)
  {σ : f.Δ → U → U} (hs : ∀ g x, ((u (σ g x)).toMul : L) = g (u x).toMul)

theorem elem_ι (x) : f.elem (u (h.ι (w.o.triv s) x)).toMul = k.i.f x :=
  GM.push_inj f.r ((f.push_elem _).trans (h.base_ι _ _))

include hs in
theorem equiv_ι (g x) :
    h.ι (w.o.triv s) (c.act M g x) = σ g (h.ι (w.o.triv s) x) := by
  obtain ⟨g,rfl⟩ := f.surj g
  apply h.inj
  apply Additive.toMul.injective
  apply f.elem_inj
  rw [elem_ι w s, f.elem_eq _ _ _ (hs _ _),elem_ι w s,
    ← k.i.comm, GMod.res_act,← w.q,s.act_q]

variable [IsTopologicalGroup J]

omit [CharZero L] in
theorem eval_π {x y} (hy : p • y = f.elem (u x).toMul) (g) :
    k.i.f ((w.o.triv s).ev (b g) (h.π x)) = (gm K).ρ (f.r.galMap g) y - y := by
  have e := h.eval_π (x := x) (y := (GM.push f.r).f y)
    (by rw [← map_nsmul,hy,f.push_elem]) g ((w.o.triv s) _)
  apply GM.push_inj f.r
  rw [map_sub,← GMod.res_act,(GM.push f.r).comm]
  exact e

variable [IsTopologicalGroup G]

omit [CharZero L] in
include hs in
theorem equiv_π (g x) :
    h.π (σ g x) = w.o.deck s g (h.π x) := by
  obtain ⟨g,rfl⟩ := f.surj g
  obtain ⟨y,hy⟩ := GM.pow_surj (n := p) (f.elem (u x).toMul)
  rw [GMod.times_apply] at hy
  have hy' : p • (gm K).ρ g y = f.elem (u (σ (f.q g) x)).toMul := by
    rw [← map_nsmul,hy,f.elem_eq _ _ _ (hs _ _)]
  apply (w.o.triv s).ext
  intro z
  obtain ⟨z,rfl⟩ := h.cover z
  obtain ⟨v,hv⟩ := f.conj g z
  have e : a g * j.r (b v) = j.r (b z) * a g := by rw [w.sq,w.sq,← map_mul,hv,map_mul]
  apply k.inj
  rw [eval_π w s h hy',← w.q,w.o.deck_q s,w.o.shift_ev s _ _ _ _ e,
    GMod.Hom.comm (g := g) (self := k.i),eval_π w s h hy,map_sub,← GMod.act_mul,
    ← GMod.act_mul,hv]

abbrev modSeq [Finite M] [Finite ((M.res j.r).H 1)] (kM : Kills p M)
    (h : KBase (w.seq k) u)
    (hs : ∀ g x, ((u (σ g x)).toMul : L) = g (u x).toMul) :
    Duality.ModSeq p σ where
  tor := R0 s kM
  red := R1 w.o s kM
  ι := h.ι (w.o.triv s)
  π := h.π
  inj := h.ι_inj _
  exactTor := h.exact_ι _
  exactRed := h.exact_π
  surj := h.π_surj
  tor_eqv := equiv_ι w s h hs
  red_eqv := equiv_π w s h hs

end Grid

end OAI.GroupTheory.Langlands.GC
