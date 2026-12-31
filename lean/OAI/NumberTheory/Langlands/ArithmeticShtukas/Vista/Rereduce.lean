module

public import OAI.NumberTheory.Langlands.Broaden
public import OAI.NumberTheory.Langlands.LatticeModifications.PalisadeDiamond
public import OAI.NumberTheory.Langlands.Cloud.Widen

/-!
# Washed reduction and the diamond argument

A washed narrow cut lifts to wide wash of its lift. Washing
also preserves certain *intersections* with lifted cuts. The
criterion is: join with reduction kernel survives. That can
be checked with less-specialized washes, via contrast.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista

open LatticeModifications Depths Filter Cloud
open scoped Ac

variable [Wires.ExtensionKit.{0,0}]

section

variable {A B : Cloud} [QLinear A.C] [QLinear B.C]
variable {d e : Width} (h : d ≤ e)

theorem spread_reach (X : A.bench.N) (p) :
    A.spread e X ((A.reduce h X).pull ((A.broaden h).sub p)) =
      (A.W.down h X).pull (A.spread d X p) := by
  have ex := (A.broaden_exact h).seq_sub Depths.Aperture.incl p
  refine ((Aperture.exact A.C e).sub_pull _ _).trans ?_
  exact congrArg (A.W.down h X).pull ex.symm

variable {F : AF A.N B.N} (s : A.Spree B F)

theorem tint_reach (X : A.bench.N) (p) :
    s.tintWash e X ((A.reduce h X).pull ((A.broaden h).sub p)) =
      (B.reduce h (F X)).pull ((B.broaden h).sub (s.tintWash d X p)) := by
  apply (B.spread e (F X)).injective
  erw [s.spread_tintWash, spread_reach, spread_reach, s.sp_pull_down, s.spread_tintWash]


omit [QLinear A.C] in
theorem tint_reduce {X Y : A.N} (f : A.W.Mat X Y)
    (g : Mor (B.W.aperture d (F X)) (B.W.aperture d (F Y)))
    (g' : Mor (B.W.aperture e (F X)) (B.W.aperture e (F Y)))
    (r : s.Rel d (A.W.coeff f d) (long g))
    (r' : s.Rel e (A.W.coeff f e) (long g')) :
    g' ≫ₐ B.reduce h (F Y) = B.reduce h (F X) ≫ₐ (B.broaden h).map g := by
  have k := r'.res h
  rw [Wires.res_coeff] at k
  exact (B.W.res_eq_iff ..).mp (k.unique r)

end


open High

variable [Serre.Available.{0}]
variable {I : Type} {U : UFrame I}
  {A B : I → Cloud} [∀ i, QLinear (A i).C] [∀ i, QLinear (B i).C]
  {W w : I → Width}
  {m : Sky A U W} {n : Sky A U w}
  {m' : Sky B U W} {n' : Sky B U w}
  (h : High m n) (h' : High m' n')
  {F : ∀ i, AF (A i).N (B i).N}
  (s : ∀ i, (A i).Spree (B i) (F i))
  (b : m.Rises m' (fun i => (s i).scale))
  (a : n.Rises n' (fun i => (s i).scale))
  (X : Stems A)

omit [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] in
abbrev forward (F : ∀ i, AF (A i).N (B i).N) (X : Stems A) : Stems B :=
  fun i => F i (X i)

abbrev flush : m.Rinse m' where
  X := air X m
  Y := air (forward F X) m'
  w i := (s i).tintWash (W i) (X i)
  bound := b


theorem flush_reach (p) :
    (flush s b X).down (h.reach X p) =
      h'.reach _ ((flush s a X).down p) := by
  obtain ⟨p, rfl⟩ := n.plan.sub_surjective (air X n) p
  erw [reach_sub, Bulk.Rinse.down_sub, Bulk.Rinse.down_sub, reach_sub]
  exact m'.plan.sub_congr _ fun i => tint_reach _ _ _ _

include h' a in
theorem flush_kernel :
    (flush s b X).down (h.reduction X).ker = (h'.reduction (forward F X)).ker := by
  erw [← h.reach_bot, flush_reach h h' s b a, Bulk.Rinse.down_bot, reach_bot]


/-- A wide cut that reduces onto a narrow cut. -/
def High.Compress (p : Sb (air X m)) (q : Sb (air X n)) :=
  p ⊔ (h.reduction X).ker = h.reach X q

theorem compress_iff (p q) :
    h.Compress X p q ↔ (h.reduction X).push p = h.travels.ride.sub q := by
  rw [← (h.epic X).pull_injective.eq_iff, Mor.pull_push]
  rfl

theorem compress_flush_iff {p q} (g : h.Compress X p q) :
    h'.Compress (forward F X) ((flush s b X).down p) ((flush s a X).down q) ↔
      (flush s b X).Diamond p (h.reduction X).ker := by
  unfold High.Compress at *
  rw [Bulk.Rinse.Diamond]
  rw [flush_kernel h h' s b a, g, flush_reach h h' s b a]
  exact eq_comm

theorem flush_packet {p q} (g : h.Compress X p q)
    (k : (flush s b X).Diamond p (h.reduction X).ker)
    (t : Sb (air X n)) (ht : t ≤ q) :
    (flush s b X).down (p ⊓ h.reach X t) =
      (flush s b X).down p ⊓ h'.reach _ ((flush s a X).down t) := by
  refine Eq.trans ?_ (congrArg (_ ⊓ ·) (flush_reach h h' s b a X t))
  apply Bulk.Rinse.Diamond.down_inf
  apply k.fill
  · exact Mor.ker_le_pull ..
  · rw [show p ⊔ (h.reduction X).ker = h.reach X q from g]
    exact (h.reach_le X _ _).mpr ht


/-- Naturality for washed representatives. -/
theorem flush_natural (Y : Stems A) (f : ∀ i, (A i).bench.Arr (X i) (Y i))
    (g : ∀ i,
      Mor ((Lamps B W i).eval (F i (X i))) ((Lamps B W i).eval (F i (Y i))))
    (t : ∀ i,
      Mor ((Lamps B w i).eval (F i (X i))) ((Lamps B w i).eval (F i (Y i))))
    (hg : ∀ᶠ i in U.f, (s i).Rel (W i) ((A i).W.coeff (f i) (W i)) (long (g i)))
    (ht : ∀ᶠ i in U.f, (s i).Rel (w i) ((A i).W.coeff (f i) (w i)) (long (t i))) :
    m'.plan.map (air (forward F X) m') (air (forward F Y) m') g ≫ₐ
        h'.reduction (forward F Y) =
      h'.reduction (forward F X) ≫ₐ h'.travels.ride.map
        (n'.plan.map (air (forward F X) n') (air (forward F Y) n') t) := by
  rw [h'.travels.map, reduction, reduction, ← ULPlan.map_seq, ← ULPlan.map_seq]
  apply ULPlan.map_congr_ae
  filter_upwards [hg, ht] with i e e'
  exact tint_reduce (h'.wide i) (s i) _ _ _ e' e

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista

