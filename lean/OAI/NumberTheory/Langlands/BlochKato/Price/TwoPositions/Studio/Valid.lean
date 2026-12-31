module

public import OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.Install
import OAI.NumberTheory.Langlands.BlochKato.Price.Base.FinitePre
import OAI.NumberTheory.Langlands.BlochKato.Price.Charge.Criterion

/-! # Validity and charge on the regular bimodule -/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.Studio

open MulOpposite

variable {O I : Type} [CommRing O] {i j : I} {D : Site O} {u : D.Frame}

section

lemma insert_coherence {T A : Type} [Mul T] [Mul A] {F G f g : T → A}
    (h : Between F G f g) (a b x : T)
    (e : b * x * a = x) :
    f b * F x * g a = G x := by
  rw [h.fr, h.fg, e]

variable {a b : Station D} (ha : a = src u) (hb : b = dst u)
include ha hb

lemma left (c d x) (h : a.act c (b.act d x) = x) :
    a.act (a.S.L c) (b.act (b.S.L d) (D.t D.e x)) = x := by
  subst a b
  exact insert_coherence D.left (unop c) d x h

lemma right (c d x) (h : a.act c (b.act d x) = x) :
    a.act (a.S.Rho c) (b.act (b.S.Rho d) (D.t x D.e)) = x := by
  subst a b
  exact insert_coherence D.right (unop c) d x h

lemma braid (c c' d d' x y)
    (h : a.act c (b.act d x) = x)
    (k : a.act c' (b.act d' y) = y) :
    a.act (a.S.B c c') (b.act (b.S.B d d') (D.t x y)) = D.t y x := by
  subst a b
  exact insert_coherence D.braid (unop c, unop c') (d, d') (x, y) (Prod.ext h k)

lemma assoc (c c' c'' d d' d'' x y z)
    (h : a.act c (b.act d x) = x)
    (k : a.act c' (b.act d' y) = y)
    (l : a.act c'' (b.act d'' z) = z) :
    a.act (a.S.A c c' c'') (b.act (b.S.A d d' d'') (D.t (D.t x y) z)) =
    D.t x (D.t y z) := by
  subst a b
  exact insert_coherence D.assoc (unop c, unop c', unop c'')
    (d, d', d'') (x, y, z) (Prod.ext h (Prod.ext k l))

end

namespace Plan

variable (p : Plan u i j)

lemma represent (x : D.R) :
    ∃ a : p.base.Maps, p.base.Fits x a ∧
      (p.atSite (input i j)).act (a _) ((p.atSite (output i j)).act (a _) x) = x := by
  choose a h using fun l => (p.atSite l).support x
  exact ⟨a, h, by rw [(h _).2, (h _).2]⟩

section
variable [Fintype ({i, j} : Set I)]

lemma op_all (a : p.base.Maps) (x : p.base.V) :
    p.base.op Finset.univ a x =
      (p.atSite (input i j)).act (a _) ((p.atSite (output i j)).act (a _) x) := by
  classical
  have e : Finset.univ = {input i j, output i j} := by
    ext l
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact either l
  have h : input i j ∉ ({output i j} : Finset _) :=
    fun r => p.d (congrArg Subtype.val (Finset.mem_singleton.mp r))
  rw [e, Base.op_insert _ h, Base.op_singleton]
  rfl

lemma test : p.base.Test where
  eu l := (p.atSite l).e
  nat l := (p.atSite l).nat
  left x := by
    obtain ⟨a, ha, h⟩ := p.represent x
    refine ⟨a, ha, ?_⟩
    rw [op_all]
    exact left p.src_eq p.dst_eq _ _ x h
  right x := by
    obtain ⟨a, ha, h⟩ := p.represent x
    refine ⟨a, ha, ?_⟩
    rw [op_all]
    exact right p.src_eq p.dst_eq _ _ x h
  braid x y := by
    obtain ⟨a, ha, h⟩ := p.represent x
    obtain ⟨b, hb, k⟩ := p.represent y
    refine ⟨a, b, ha, hb, ?_⟩
    rw [op_all]
    exact braid p.src_eq p.dst_eq _ _ _ _ x y h k
  assoc x y z := by
    obtain ⟨a, ha, h⟩ := p.represent x
    obtain ⟨b, hb, k⟩ := p.represent y
    obtain ⟨c, hc, l⟩ := p.represent z
    refine ⟨a, b, c, ha, hb, hc, ?_⟩
    rw [op_all]
    exact assoc p.src_eq p.dst_eq _ _ _ _ _ _ x y z h k l

end

lemma valid : p.base.Valid := by
  classical
  exact p.test.valid

lemma charge (t : D.Rate) :
    ∃ q : Charge (p.pre p.valid), ∀ x, q.h x = t.val x := by
  classical
  refine ⟨Charge.ofPair _ (fun x => t.val x) (fun _ => NNReal.coe_nonneg _)
    (congrArg NNReal.toReal t.zero) (congrArg NNReal.toReal t.unit)
    (fun x y => congrArg NNReal.toReal (t.mul x y))
    (fun l a x => (p.atSite l).price t a x)
    {i, j} 2 ?_, fun _ => rfl⟩
  intro x y
  erw [p.full, NNReal.coe_add, two_mul]
  exact add_le_add (le_max_left ..) (le_max_right ..)

end Plan

public theorem site_room {k : Type} [NormedField k] [IsUltrametricDist k]
    {D : Site (o k)} (u : D.Frame) (t : D.Rate)
    (ne : i ≠ j) {w : ℝ} (hw : 0 < w) (pay : (t.rank u).Pays w) :
    Nonempty (ThermalRoom (t.rank u) i j w) := by
  obtain ⟨p⟩ := plan u ne
  obtain ⟨q, h⟩ := p.charge t
  exact p.realize p.valid t q h hw pay

end OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.Studio
