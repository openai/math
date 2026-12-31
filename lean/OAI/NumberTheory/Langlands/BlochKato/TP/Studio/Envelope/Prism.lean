module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Input
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# High charge inheritance

An ambient submodule compatible with the required contact meets determines
sub- and quotient data for the packet extension, with no new kill or pad
verification.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envelope

open Bar Filter

variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V]

abbrev carrier (p q : Submodule R V) := q ⧸ p.submoduleOf q

abbrev project (p q : Submodule R V) : q →ₗ[R] carrier p q :=
  (p.submoduleOf q).mkQ

theorem project_zero (p q : Submodule R V) (x : q) : project p q x = 0 ↔ x.1 ∈ p :=
  Submodule.Quotient.mk_eq_zero _

def onInterval (p q : Submodule R V) :
    Submodule R V →o Submodule R (carrier p q) where
  toFun A := (A.submoduleOf q).map (project p q)
  monotone' _ _ h _ := by rintro ⟨x,hx,e⟩; exact ⟨x,h hx,e⟩

variable {p q : Submodule R V}

theorem onInterval_inf_le (pq : p ≤ q) {A B C : Submodule R V}
    (h : (A ⊔ p) ⊓ (B ⊔ p) ≤ C ⊔ p) :
    onInterval p q A ⊓ onInterval p q B ≤ onInterval p q C := by
  rintro _ ⟨⟨x,hx,rfl⟩, y, hy, ey⟩
  have he : x.1 - y.1 ∈ p :=
    (project_zero p q (x - y)).mp (by rw [map_sub, ey, sub_self])
  have huy : x.1 ∈ B ⊔ p :=
    Submodule.mem_sup.mpr ⟨y.1,hy,_,he,add_sub_cancel ..⟩
  obtain ⟨z,hz,z',hz',e⟩ := Submodule.mem_sup.mp
    (h ⟨Submodule.mem_sup_left hx,huy⟩)
  have eq : x.1 - z' = z := sub_eq_of_eq_add e.symm
  refine ⟨x - ⟨z',pq hz'⟩, ?_, ?_⟩
  · change x.1 - z' ∈ C
    rwa [eq]
  · rw [map_sub, sub_eq_self, project_zero]
    exact hz'

theorem onInterval_le_sup {A B C E : Submodule R V} (cover : E ≤ A ⊔ B)
    (h : (A ⊔ q) ⊓ (B ⊔ q) ≤ C ⊔ q) (ha : C ≤ A) (hb : C ≤ B) :
    onInterval p q E ≤ onInterval p q A ⊔ onInterval p q B := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a, ha', b, hb', e⟩ := Submodule.mem_sup.mp (cover hx)
  have hy : a ∈ B ⊔ q := by
    refine Submodule.mem_sup.mpr ⟨_,B.neg_mem hb',x.1,x.2,?_⟩
    change a + b = x.1 at e
    rw [← e, ← add_assoc, add_comm (-b), add_assoc, neg_add_cancel, add_zero]
  obtain ⟨c,hc,y,hy,e'⟩ := Submodule.mem_sup.mp (h ⟨Submodule.mem_sup_left ha',hy⟩)
  let z : q := ⟨y,hy⟩
  apply Submodule.mem_sup.mpr
  refine ⟨project p q z, ⟨z,?_,rfl⟩,project p q (x-z), ⟨x-z,?_,rfl⟩, ?_⟩
  · change y ∈ A
    apply (A.add_mem_iff_right (ha hc)).mp
    rwa [e']
  · change q.subtype x - y ∈ B
    rw [← e, ← e', add_right_comm, add_sub_cancel_right]
    exact B.add_mem (hb hc) hb'
  · rw [← map_add, add_sub_cancel]

theorem onInterval_bot : onInterval p q ⊥ = ⊥ := by
  apply le_bot_iff.mp
  rintro _ ⟨x,hx,rfl⟩
  have : x = 0 := Subtype.ext hx
  rw [this,map_zero]
  trivial

variable {P S B : Type}
  [AddCommGroup P] [AddCommGroup S] [AddCommGroup B]
  [Lattice P] [PartialOrder S] [Turn S] [Lattice B]
local notation "D" => Twist P S

variable (t : Bar P S B) (X : Twist P S → Submodule R V)

/-- New high data on an interval. -/
def high (p q : Submodule R V) (d : D) : Submodule R (carrier p q) :=
  onInterval p q (X d)

/-- Diamond with respect to an ambient submodule. -/
def Diamond (p : Submodule R V) (a b : D) : Prop :=
  ∀ d, t.High d → (X (d+a) ⊔ p) ⊓ (X (d+b) ⊔ p) ≤ X d ⊔ p

section
variable {t X}
omit [Lattice P]

theorem Diamond.touch {a b : D} (h : Diamond t X p a b) (pq : p ≤ q) :
    t.Touch (high X p q) a b :=
  fun d hd ↦ onInterval_inf_le pq (h d hd)

end

/-- Compatibility required for high data on intervals. -/
structure Prism (p : Submodule R V) : Prop where
  unary (i : ℕ) {a b : P} : 0 ≤ a → 0 ≤ b → a ⊓ b = 0 →
    Diamond t X p (mark i a) (mark i b)
  arms (r : Pair) {a b} : t.Arms a b →
    Diamond t X p (stitch r a) (stitch r b)
  cross (r : Pair) {a : P} {b : S} : 0 ≤ a → 0 ≤ b → b ∈ t.null →
    Diamond t X p (mark r.i a) (stitch r b)

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [IsOrderedAddMonoid B] {t X}

theorem Diamond.cover {a b d : D} (h : Diamond t X q a b) (s : t.Source X)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (na : t.Null a) (nb : t.Null b)
    (hd : t.High d) {e : D} (cover : X e ≤ X (d+a) ⊔ X (d+b)) :
    high X p q e ≤ high X p q (d+a) ⊔ high X p q (d+b) :=
  onInterval_le_sup cover (h d hd)
    (s.mono hd (hd.add s.ok ha na) (le_add_of_nonneg_right ha))
    (s.mono hd (hd.add s.ok hb nb) (le_add_of_nonneg_right hb))

theorem high_fueled (hp : Prism t X p) (hq : Prism t X q) (pq : p ≤ q)
    {g : t.Wind} (s : t.Fueled X g) :
    t.Fueled (high X p q) g where
  ok := s.ok
  mono _ hd _ he le := (onInterval p q).monotone (s.mono hd he le)
  unary i _ _ ha hb hab := (hp.unary i ha hb hab).touch pq
  arms r _ _ hab := (hp.arms r hab).touch pq
  cross r _ _ ha hb nb := (hp.cross r ha hb nb).touch pq
  crt i _ _ ha hb hab d hd :=
    (hq.unary i ha hb hab).cover s.toSource (mark_nonneg.mpr ha) (mark_nonneg.mpr hb)
      (t.null_mark _ _) (t.null_mark _ _) hd (s.crt i ha hb hab d hd)
  zero i d hd h := by rw [high, s.zero i d hd h, onInterval_bot]
  kill r a b hab d hd hi hj i he := by
    obtain ⟨m, pin, cover⟩ := s.kill r hab d hd hi hj i he
    refine ⟨m,pin,?_⟩
    rw [add_right_comm _ _ (mark i m), add_right_comm _ (stitch r b) (mark i m)] at cover ⊢
    exact (hq.arms r hab).cover s.toSource
      (stitch_nonneg.mpr hab.lp) (stitch_nonneg.mpr hab.lq)
      ((t.null_stitch ..).mpr hab.np) ((t.null_stitch ..).mpr hab.nq)
      (hd.mark s.ok (g.positive pin)) cover
  pad r a pin d hd := (s.pad r pin d hd).mono fun _ h e he hde b hb nb cut ↦
    (hq.cross r (g.positive pin) hb nb).cover s.toSource
      (mark_nonneg.mpr (g.positive pin)) (stitch_nonneg.mpr hb)
      (t.null_mark _ _) ((t.null_stitch ..).mpr nb) he
      (h e he hde b hb nb cut)
  steady i d hd := (s.steady i d hd).mono fun _ h a ha cut ↦
    let ha := h a ha cut
    ⟨congrArg (onInterval p q) ha.1, fun hw ↦ congrArg (onInterval p q) (ha.2 hw)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envelope
