module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Prior
public import OAI.NumberTheory.Langlands.BlochKato.TP.Link
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rates
public import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Common deletion

If one decreases tape width by the width of a common part of the
priors and simultaneously removes this part everywhere it appears,
the length of any (positive) lattice term in seam-plus-prior boxes
is unchanged.

Interface without lattice syntax, via links.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open ArithmeticIntersections FundamentalCurve
open scoped Ac

variable {B : Base} [B.Valid] {T : Tower B}

namespace Deck
variable {qx qy : LieQuotient T.K} (X : Deck qx) (Y : Deck qy)

/-- Pay two priors. -/
def box (x y : Pole T.K) : Sb (X.space ⊗ₒ Y.space) :=
  (X.prior x).tensor (Y.prior y)

/-- Residual width. -/
def free (x : Pole T.K) := X.w - Pole.width x

omit [B.Valid] in
@[simp] lemma free_zero : X.free 0 = X.w := by simp [free]

omit [B.Valid] in
@[simp] lemma free_resize (w : ℝ) (p : Pole T.K) :
    (X.resize w).free p = w - Pole.width p := rfl
end Deck

/-- Rank-preserving passage through common priors. -/
def Tunnel {q : LieQuotient T.K} (X Y X' Y' : Deck q) (a b a' b' : Pole T.K) : Prop :=
  ∃ L : Link _ _, ∀ {f : Profile T.K} {x y : Pole T.K}, GentleAt q f →
    Pole.Valid q x → Pole.Valid q y →
    L.rel (X.Z Y f (a + x) (b + y)) (X'.Z Y' f (a' + x) (b' + y))


variable (T) in
/-- One-axis deletion. Also for rectangles alone when the levels differ.
No sign assumption on residual width. -/
structure TransitLaw : Prop where
  right {q : LieQuotient T.K} (X Y Y' : Deck q) :
    0 ≤ X.w → 0 ≤ Y.w → 0 ≤ Y'.w →
    ∀ {b b' : Pole T.K}, Pole.Valid q b → Pole.Valid q b' →
    Y.free b = Y'.free b' → Tunnel X Y X Y' 0 b 0 b'
  remote {qx q : LieQuotient T.K} (X : Deck qx) (Y Y' : Deck q) :
    0 ≤ X.w → 0 ≤ Y.w → 0 ≤ Y'.w →
    ∀ {b b' : Pole T.K}, Pole.Valid q b → Pole.Valid q b' →
    Y.free b = Y'.free b' →
    ∃ L : Link _ _, ∀ {x y : Pole T.K}, Pole.Valid qx x → Pole.Valid q y →
      L.rel (X.box Y x (b + y)) (X.box Y' x (b' + y))

variable {q : LieQuotient T.K} {X Y X' Y' : Deck q}
  {a b a' b' : Pole T.K}

lemma Tunnel.trans {X'' Y'' : Deck q} {a'' b'' : Pole T.K}
    (h : Tunnel X Y X' Y' a b a' b') (h' : Tunnel X' Y' X'' Y'' a' b' a'' b'') :
    Tunnel X Y X'' Y'' a b a'' b'' := by
  obtain ⟨L, hl⟩ := h
  obtain ⟨M, hm⟩ := h'
  exact ⟨L.trans M, fun hf hx hy ↦ (hl hf hx hy).trans (hm hf hx hy)⟩

lemma TransitLaw.also (h : TransitLaw T)
    (hx : 0 ≤ X.w) (hy : 0 ≤ Y.w) (hy' : 0 ≤ Y'.w)
    (ha : Pole.Valid q a) (hb : Pole.Valid q b) (hb' : Pole.Valid q b')
    (hv : Y.free b = Y'.free b') : Tunnel X Y X Y' a b a b' := by
  obtain ⟨L, hl⟩ := h.right _ _ _ hx hy hy' hb hb' hv
  exact ⟨L, fun hf hx hy ↦ by simpa using hl hf (ha.add hx) hy⟩

variable [T.Valid] [SecondCountableTopology T.K]

lemma Tunnel.flip [MasterAPI] (h : Tunnel X Y X' Y' a b a' b')
    (hx : 0 ≤ X.w) (hy : 0 ≤ Y.w) (hx' : 0 ≤ X'.w) (hy' : 0 ≤ Y'.w) :
    Tunnel Y X Y' X' b a b' a' := by
  obtain ⟨L, hl⟩ := h
  refine ⟨(L.into (tBraid _ _)).rev.into (tBraid _ _) |>.rev, ?_⟩
  intro f x y hf ix iy
  change L.rel ((tBraid _ _).sub _) ((tBraid _ _).sub _)
  rw [Y.Z_dual X hy hx hf.onLevel hf.continuous, Y'.Z_dual X' hy' hx' hf.onLevel hf.continuous]
  exact hl hf.dual iy ix


lemma TransitLaw.both [MasterAPI] (h : TransitLaw T)
    (X Y X' Y' : Deck q)
    (hx : 0 ≤ X.w) (hy : 0 ≤ Y.w) (hx' : 0 ≤ X'.w) (hy' : 0 ≤ Y'.w)
    (ha : Pole.Valid q a) (hb : Pole.Valid q b)
    (ha' : Pole.Valid q a') (hb' : Pole.Valid q b')
    (hu : X.free a = X'.free a') (hv : Y.free b = Y'.free b') :
    Tunnel X Y X' Y' a b a' b' :=
  (h.also hx hy hy' ha hb hb' hv).trans
    ((h.also hy' hx hx' hb' ha ha' hu).flip hy' hx hy' hx')

/-- Deletion witness. -/
structure Shuttle (X Y X' Y' : Deck q) (a b : Pole T.K) where
  L : Link (Sb (X.space ⊗ₒ Y.space)) (Sb (X'.space ⊗ₒ Y'.space))
  z {f : Profile T.K} {x y : Pole T.K} :
    GentleAt q f → Pole.Valid q x → Pole.Valid q y →
    L.rel (X.Z Y f (a + x) (b + y)) (X'.Z Y' f x y)
  box {x y : Pole T.K} : Pole.Valid q x → Pole.Valid q y →
    L.rel (X.box Y (a + x) (b + y)) (X'.box Y' x y)
  only {f : Profile T.K} : GentleAt q f → L.rel (X.Z Y f a b) (X'.J Y' f)
  whole : L.rel (X.box Y a b) ⊤


variable [B.R.NeutralTensor] [PriorAPI]

lemma TransitLaw.delete (h : TransitLaw T) (X Y X' Y' : Deck q)
    (ha : Pole.Valid q a) (hb : Pole.Valid q b)
    (hu : X.free a = X'.w) (hv : Y.free b = Y'.w)
    (hx' : 0 ≤ X'.w) (hy' : 0 ≤ Y'.w) :
    Nonempty (Shuttle X Y X' Y' a b) := by
  have hx : 0 ≤ X.w := ha.width_nonneg.trans (sub_nonneg.mp (hx'.trans hu.ge))
  have hy : 0 ≤ Y.w := hb.width_nonneg.trans (sub_nonneg.mp (hy'.trans hv.ge))
  obtain ⟨L, hl⟩ := h.both X Y X' Y' hx hy hx' hy' ha hb .zero .zero
    (by simpa using hu) (by simpa using hv)
  simp only [zero_add] at hl
  exact ⟨{
    L := L
    z := hl
    box i j := by
      simpa only [X.Z_zero Y hx hy, X'.Z_zero Y' hx' hy'] using! hl (.zero q) i j
    only hf := by simpa [X'.Z_master Y' hx' hy'] using hl hf .zero .zero
    whole := by
      simpa [X'.Z_master Y' hx' hy', X'.J_zero Y' hx' hy', X.Z_zero Y hx hy]
        using! hl (.zero q) .zero .zero
  }⟩

lemma TransitLaw.remove (h : TransitLaw T) (X Y : Deck q)
    (ha : Pole.Valid q a) (hb : Pole.Valid q b)
    (hu : 0 ≤ X.free a) (hv : 0 ≤ Y.free b) :
    Nonempty (Shuttle X Y (X.resize (X.free a)) (Y.resize (Y.free b)) a b) :=
  h.delete X Y _ _ ha hb rfl rfl hu hv

lemma Deck.box_bot (X Y : Deck q) (hx : 0 ≤ X.w) (hy : 0 ≤ Y.w)
    (ha : Pole.Valid q a) (hb : Pole.Valid q b)
    (h : X.free a ≤ 0 ∨ Y.free b ≤ 0) : X.box Y a b = ⊥ := by
  rcases h with h | h
  · rw [box, X.prior_bot hx ha (sub_nonpos.mp h)]
    simp
  · rw [box, Y.prior_bot hy hb (sub_nonpos.mp h)]
    simp

omit [B.R.NeutralTensor] [PriorAPI] [T.Valid] [SecondCountableTopology T.K] in
lemma Deck.Z_eq (X Y : Deck q) (f a b) :
    X.Z Y f a b = X.box Y a b ⊓ X.J Y f := rfl

lemma Deck.Z_bot (X Y : Deck q) (hx : 0 ≤ X.w) (hy : 0 ≤ Y.w)
    (ha : Pole.Valid q a) (hb : Pole.Valid q b)
    (h : X.free a ≤ 0 ∨ Y.free b ≤ 0) (f) : X.Z Y f a b = ⊥ := by
  rw [Z_eq, X.box_bot Y hx hy ha hb h, bot_inf_eq]

end OAI.NumberTheory.Langlands.BlochKato.TP
