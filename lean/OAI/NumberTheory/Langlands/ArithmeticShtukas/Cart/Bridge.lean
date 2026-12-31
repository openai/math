module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Enamel.Cove
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Enamel.Polish

/-!
# A bridge between two machines
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT
open scoped Ac

variable {I J D ι : Type} {M : Machine I} {N : Machine J}

/-- A family of enamels/coves relating machine years.

A typical shape is that the right machine uses years `J = I × K` where `K` is some
fixed expansion type, and we use `Ω = I`, `l = id`, `col _ = K`, `r = Prod.mk`.

Another shape is matching along a reindexing `J → I`; then `Ω = J`, `col _ = Unit`. -/
structure Bridge (M : Machine I) (N : Machine J) where
  Ω : Type
  f : Filter Ω
  l : Ω → I
  col : Ω → Type
  r (x : Ω) : col x → J
  maskL (x) : M.Mask (l x)
  maskR (x k) : N.Mask (r x k)
  enamel (x) : Enamel (M.R (l x)) (fun k => N.R (r x k))
  cove (x) : (enamel x).Cove := Enamel.Cove.void (enamel x)

namespace Bridge

open Filter

variable (B : Bridge M N)
variable {p q r₁ s t : Batch M.N} {p' q' r' s' t' : Batch N.N}

def Wrapped (p : Batch M.N) (p' : Batch N.N) : Prop :=
  ∀ᶠ x in B.f, (B.enamel x).Wrapped (p (B.l x)) (fun k => p' (B.r x k))

def Matched (g : MX M p q) (g' : MX N p' q') : Prop :=
  ∀ᶠ x in B.f, (B.enamel x).Matched (g.val (B.l x) (B.maskL x))
    (fun k => g'.val (B.r x k) (B.maskR x k))

def Cleared (g : MX M p q) (h : MX N q' s') (j : MX N p' r') (a : MX M r₁ s) : Prop :=
  ∀ᶠ x in B.f, (B.cove x).Cleared
    (g.val (B.l x) (B.maskL x)) (fun k => h.val (B.r x k) (B.maskR x k))
    (fun k => j.val (B.r x k) (B.maskR x k)) (a.val (B.l x) (B.maskL x))

/-- We also require agreement on the labels relevant to receipts (we always match
systems with the same yaw space). -/
structure Pair (p : Sheet M.N D) (p' : Sheet N.N D) : Prop where
  wrapped : B.Wrapped p.box p'.box
  width : p.tag.width = p'.tag.width
  yaw : p.tag.yaw = p'.tag.yaw

variable {B}

lemma Wrapped.mul (hp : B.Wrapped p p') (hq : B.Wrapped q q') :
    B.Wrapped (p.mul q) (p'.mul q') := by
  filter_upwards [hp, hq] using fun _ hx hy => hx.mul hy

lemma Pair.mul [AddCommGroup D]
    {p q : Sheet M.N D} {p' q' : Sheet N.N D} (hp : B.Pair p p') (hq : B.Pair q q') :
    B.Pair (p * q) (p' * q') where
  wrapped := hp.wrapped.mul hq.wrapped
  width := congrArg₂ (· + ·) hp.width hq.width
  yaw := congrArg₂ (· + ·) hp.yaw hq.yaw

variable {g : MX M p q} {g' : MX N p' q'}
variable {h : MX N q' s'} {j : MX N p' r'} {a : MX M r₁ s}

lemma Matched.wl (hg : B.Matched g g') (ht : B.Wrapped t t') :
    B.Matched (g.wl t) (g'.wl t') := by
  filter_upwards [hg, ht] using fun _ hx hy => hx.wl hy

lemma Matched.wr (hg : B.Matched g g') (ht : B.Wrapped t t') :
    B.Matched (g.wr t) (g'.wr t') := by
  filter_upwards [hg, ht] using fun _ hx hy => hx.wr hy

lemma Cleared.wl (e : B.Cleared g h j a) (ht : B.Wrapped t t') :
    B.Cleared (g.wl t) (h.wl t') (j.wl t') (a.wl t) := by
  filter_upwards [e, ht] using fun _ hx hy => hx.wl hy

lemma Cleared.wr (e : B.Cleared g h j a) (ht : B.Wrapped t t') :
    B.Cleared (g.wr t) (h.wr t') (j.wr t') (a.wr t) := by
  filter_upwards [e, ht] using fun _ hx hy => hx.wr hy

end Bridge

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
