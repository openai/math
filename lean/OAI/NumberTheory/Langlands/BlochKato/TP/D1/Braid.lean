module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Tiny
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Forge
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.CorkPass

/-!
# Synchronization by generation and matched detection
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio Function Filter
open scoped ENNReal Tower

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    {E : Point}

open scoped _root_.Topology

variable {T : Zoom E} {L : Fabric T.target.R (Paint K)}
  {D : Day K E} {M : Mallet T L D.scalar}
  {q : Floor K} {S : Finset (Place ℚ)} {k r C : ℝ}
  {x y : ℕ} {d : Paint K} {c : ℝ}

variable {D' : Day K E} {M' : Mallet T L D'.scalar}
  {b : Boom K} {r' : ℝ}

/-- Consolidate the three main hypotheses (generation, detection, resonance). -/
structure Pairing (M : Mallet T L D.scalar) (M' : Mallet T L D'.scalar) (q : Floor K)
    (S : Finset (Place ℚ)) (k C : ℝ) : Prop where
  left : ∃ r, Forge M q S k r C
  right : ∃ r, Forge M' q S k r C
  tiny : Tiny M q S k
  tiny' : Tiny M' q S k
  resonance : Resonance M M' S k

lemma Forge.kindled (h : Forge M q S k r C) (p : Pier b q C x y d c)
    (pos : 0 < c) (reg : D.Regular T x d c) :
    Kindled M S k x y c (b.cuts x) d := by
  have earth := h.toDawn.stone T (h.down p)
  refine ⟨earth,h.toDawn.length T (h.down p),?_⟩
  have base : Earth T.target (D.room T x c ∅ d 1) :=
    Eq.mpr
      (congrArg (fun j => Earth T.target (D.room T x c j d 1))
        (Boom.cuts_nil x).symm)
      (h.toDawn.stone T (h.down p.nil))
  refine (h.fills p.nil pos reg).image base
    earth _ (h.toDawn.inlay_surj T (h.down p)) ?_
  rintro _ ⟨s,rfl⟩
  exact ⟨s,rfl⟩

structure Braid (M : Mallet T L D.scalar) (M' : Mallet T L D'.scalar)
    (S : Finset (Place ℚ)) (k : ℝ) (g : Clove K r)
    (x y : ℕ) (c : ℝ) (J : Set (Paint K)) (d : Paint K) where
  lace : Lace M M' S k x y c J (d - g.total y)
  wax (i) : Cork (D.lit x c i) J (mark y g.a) (mark y g.b) d (d - g.total y)
  wax' (i) : Cork (D'.lit x c i) J (mark y g.a) (mark y g.b) d (d - g.total y)
  ne : x ≠ y
  good : M.Aligned ∧ M'.Aligned ∧ Scorch D S k ∧ Scorch D' S k

lemma Forge.wax (h : Forge M q S k r' C) (g : Clove K r) (pos : 0 < c)
    (p : Space b q x y (hem x (C*c)) d) (w : q.w d y = r) (i) :
    Cork (D.lit x c i) (b.cuts x) (mark y g.a) (mark y g.b) d (d - g.total y) :=
  g.cork (p.mono fun i _ => hem_mono x (mul_le_mul_of_nonneg_right h.wide pos.le) i)
    ((h.bulb x pos.le).woven _) (hem_away p.ne.symm _) w

lemma Pairing.braid (h : Pairing M M' q S k C) (g : Clove K r)
    (pos : 0 < r) (x y d) :
    ∃ exc : Set ℝ, exc.Countable ∧ ∀ ⦃c⦄, 0 < c → c ∉ exc → q.w d y = r →
      ∀ ⦃b⦄, Space b q x y (hem x (C*c)) d →
        Nonempty (Braid M M' S k g x y c (b.cuts x) d) := by
  obtain ⟨_,l⟩ := h.left
  obtain ⟨_,r⟩ := h.right
  let e := d - g.total y
  refine ⟨_,(l.toDawn.regular T x y e).union (r.toDawn.regular T x y e),?_⟩
  intro c pc ex w b p
  have j : Pier b q C x y e c := ⟨p.slide_sub _,pc.le,by
    have we := g.total_w (q:=q) (d:=e) (y:=y)
    rw [show e + _ = d from sub_add_cancel ..,w] at we
    linarith⟩
  have ne := (l.down j).nil
  obtain ⟨u⟩ := h.resonance.lace h.tiny h.tiny' (l.down j)
    (l.kindled j pc (not_not.mp (fun f => ex (.inl ⟨pc,ne,f⟩))))
    (r.kindled j pc (not_not.mp (fun f => ex (.inr ⟨pc,ne,f⟩))))
  exact ⟨⟨u,l.wax g pc p w,r.wax g pc p w,p.ne,
    l.ready.toAligned,r.ready.toAligned,l.scorch,r.scorch⟩⟩

namespace Braid
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

variable {g : Clove K r} {I J : Set (Paint K)} {z : ℕ} {a : ℝ} {e : Paint K}
    (l : Braid M M' S k g x y c J d)

@[no_expose]
def iso : D.room T x c J d 0 ≃ₗ[T.target.R] D'.room T x c J d 0 :=
  (cork T l.wax).trans (l.lace.iso.trans (cork T l.wax').symm)

lemma equation (v) : cork T l.wax' (l.iso v) = l.lace.iso (cork T l.wax v) := by simp [iso]

lemma grow_eq (r : Braid M M' S k g x y c J e) (le : e ≤ d) (v) :
    l.iso (grow T (D.lit x c) J le 0 v) = grow T (D'.lit x c) J le 0 (r.iso v) := by
  apply (cork T l.wax').injective
  rw [l.equation,cork_grow T r.wax l.wax le (sub_le_sub le le_rfl),
    cork_grow T r.wax' l.wax' le (sub_le_sub le le_rfl),r.equation,
    l.lace.grow_eq r.lace l.good.1 l.good.2.1]

lemma inlay_eq (r : Braid M M' S k g x y c I d) (sub : I ⊆ J) (v) :
    l.iso (inlay T (D.lit x c) sub d 0 v) = inlay T (D'.lit x c) sub d 0 (r.iso v) := by
  apply (cork T l.wax').injective
  rw [l.equation,cork_inlay T r.wax,cork_inlay T r.wax',r.equation,l.lace.inlay_eq r.lace]

lemma raise (r : Braid M M' S k g x y a J d) (le : a ≤ c) (v) :
    l.iso (D.raise T x a c J d 0 v) = D'.raise T x a c J d 0 (r.iso v) := by
  apply (cork T l.wax').injective
  unfold Day.raise
  rw [l.equation,cork_run T r.wax l.wax _ _ (add_zero _).le,
    cork_run T r.wax' l.wax' _ _ (add_zero _).le,r.equation]
  exact l.lace.raise r.lace l.good.2.2.1 l.good.2.2.2 l.ne le _

lemma move (r : Braid M M' S k g z y a J e)
    (f : Flint K) (short : f.short) (h : Hop f a c) (n : x ≠ z)
    (sub : {f.mark x z} ⊆ J) (pay : e + f.fee S k x ≤ d) (v) :
    l.iso (D.move T x z f.e c a _ sub pay 0 v) = D'.move T x z f.e c a _ sub pay 0 (r.iso v) := by
  have p : (e - g.total y) + f.fee S k x ≤ d - g.total y := by
    rw [sub_add_eq_add_sub]
    exact sub_le_sub pay le_rfl
  apply (cork T l.wax').injective
  unfold Day.move
  rw [l.equation,cork_run T r.wax l.wax _ _ p,cork_run T r.wax' l.wax' _ _ p,r.equation]
  have t := l.lace.move r.lace f short h n r.ne sub (Set.Subset.refl J) p (cork T r.wax v)
  rw [pass_self,pass_self] at t
  exact t

end Braid

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
