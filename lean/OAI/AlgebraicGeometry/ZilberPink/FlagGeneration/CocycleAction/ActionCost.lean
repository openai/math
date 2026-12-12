module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CocycleAction.IntegralComplement

/-!
# Bounds for cocycle action matrices
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CocycleAction

open OAI.NumberTheory.Transcendence Set Filter _root_.Topology
open PeriodBounds MarkedSystems Matrix
open GrowthBounds
open Groups (FI)

/-- A common cost bound for a sequence. -/
def UniformBounds {Y : ℕ → Type} [∀ m, HeightBound (Y m)] (v : ∀ m, Y m) :=
  BoundExists fun t => ∀ m, WithinBound ⟨m,.two⟩ (v m) t

namespace UniformBounds

variable {n k l : ℕ → Type} [∀ m, Fintype (n m)] [∀ m, Fintype (k m)] [∀ m, Fintype (l m)]
  {f g : ∀ m, Matrix (n m) (k m) ℚ}

lemma zero : UniformBounds (fun m => (0 : Matrix (n m) (k m) ℚ)) := by
  start_ticket
  intro m
  exact WithinBound.mat (fun _ _ => WithinBound.fixed (x := (0 : ℚ)))

lemma add (hf : UniformBounds f) (hg : UniformBounds g) : UniformBounds (fun m => f m + g m) := by
  obtain ⟨s,F⟩ := hf
  obtain ⟨t,G⟩ := hg
  start_ticket
  intro m
  apply WithinBound.mat; intro i j
  exact ((F m).entry i j).add ((G m).entry i j)

lemma neg (hf : UniformBounds f) : UniformBounds (fun m => -f m) := by
  obtain ⟨s,F⟩ := hf
  start_ticket
  intro m
  apply WithinBound.mat; intro i j
  exact ((F m).entry i j).neg

lemma sub (hf : UniformBounds f) (hg : UniformBounds g) : UniformBounds (fun m => f m - g m) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma one [∀ m, DecidableEq (n m)] : UniformBounds (fun m => (1 : Matrix (n m) (n m) ℚ)) := by
  start_ticket
  intro m
  apply WithinBound.mat; intro i j
  dsimp only
  rw [one_apply]
  exact .ite _ .fixed .fixed

lemma slice {A : Type} [DecidableEq A] [Fintype A] [∀ m, DecidableEq (n m)] (a : A) :
    UniformBounds (fun m => proj (n m) ℚ a) := by
  obtain ⟨t,h⟩ := one (n := fun m => A × n m)
  exact ⟨t,fun m => WithinBound.mat fun i j => (h m).entry (a,i) j⟩

lemma pile {A : Type} [Fintype A] {M : ∀ m, A → Matrix (n m) (k m) ℚ}
    (h : ∀ a, UniformBounds (fun m => M m a)) :
    UniformBounds (fun m => stack (M m)) := by
  classical
  have finite (s : Finset A) : ∃ t, ∀ a ∈ s, ∀ m, WithinBound ⟨m,.two⟩ (M m a) t := by
    induction s using Finset.induction_on with
    | empty => exact ⟨.base, by simp⟩
    | insert a s _ ih =>
      obtain ⟨t,F⟩ := ih
      obtain ⟨u,G⟩ := h a
      refine ⟨t.join u, fun b hb m => ?_⟩
      rcases Finset.mem_insert.mp hb with e | hs
      · exact e ▸ (G m).of_right
      · exact (F b hs m).of_left
  obtain ⟨t,F⟩ := finite Finset.univ
  exact ⟨t,fun m => WithinBound.mat fun i j => (F i.1 (Finset.mem_univ _) m).entry i.2 j⟩

lemma mul {h : ∀ m, Matrix (k m) (l m) ℚ} (hf : UniformBounds f) (hh : UniformBounds h)
    (c : UniformBounds (fun m => Fintype.card (k m))) : UniformBounds (fun m => f m * h m) := by
  obtain ⟨s,F⟩ := hf
  obtain ⟨t,H⟩ := hh
  obtain ⟨u,C⟩ := c
  start_ticket
  intro m
  exact WithinBound.matMul (C m) (F m) (H m)

lemma cong (hf : UniformBounds f) (eq : ∀ m, f m = g m) : UniformBounds g := funext eq ▸ hf

end UniformBounds

variable {T H : Hall} {x : T.Mark} {f : Pass T H} {n k : ℕ → FI}
  {V : ∀ m, Pair x (n m)}
  {A : Type} [DecidableEq A] [Fintype A]
  (e : Kb f x ≃* FreeGroup A)
  (hv : MonodromyCost x n V)
  (c : UniformBounds (fun m => Fintype.card (n m)))

include hv

omit [DecidableEq A] in
lemma coboundaryCost : UniformBounds (fun m => cob (gen e) (V m).b) := by
  unfold cob
  apply UniformBounds.pile; intro a
  exact UniformBounds.sub (hv (gen e a).val) UniformBounds.one

include c

lemma actionCost (B : ∀ m, IntegralActions e (V m)) (g) :
    UniformBounds (fun m => (B m).d.rep g) := by
  have h (g) : UniformBounds (fun m => (V m).b g) := hv g
  have z (k) : UniformBounds (fun m => (B m).d.z k) := by
    induction k using gen_ind e with
    | one => simp_rw [CrossedCocycle.one]; exact UniformBounds.zero
    | base a => simp_rw [CocycleRepresentation.base]; exact UniformBounds.slice a
    | inv _ hk => simp_rw [CrossedCocycle.inv]; exact ((h _).mul hk c).neg
    | mul _ _ hk hl => simp_rw [CrossedCocycle.rule]; exact hk.add ((h _).mul hl c)
  simp_rw [CocycleRepresentation.rep_apply]
  apply UniformBounds.pile; intro a
  exact (h g).mul (z _) c

lemma boundedExtension (S : Sound f x A)
    (good : ∀ m, (V m).IntegralPair ∧ NoFixedVector f (V m))
    (dim : ∀ m, Fintype.card (A × n m) = Fintype.card (n m) + Fintype.card (k m)) :
    ∃ (X : ∀ m, Pair (f.lift x) (k m))
      (L : ∀ m, Pair x (n m ⊕ k m)),
      (∀ m, BlockExtension f (V m) (X m) (L m)) ∧
      MonodromyCost (f.lift x) k X ∧ MonodromyCost x (fun m => .of (n m ⊕ k m)) L := by
  obtain ⟨e⟩ := S.free
  have c' : UniformBounds (fun m => Fintype.card (A × n m)) := by
    obtain ⟨t,h⟩ := c
    start_ticket
    intro m
    dsimp only
    rw [Fintype.card_prod]
    exact WithinBound.natMul .fixed (h m)
  obtain ⟨s,N⟩ := show UniformBounds _ from c'
  obtain ⟨t,Hc⟩ := coboundaryCost e hv
  obtain ⟨u,locker⟩ := boundedComplement s t
  choose F q r up down using fun m => locker (A × n m) (n m) (k m) _ _ (dim m)
    (cob_regular e (V m) (good m).2) (CocycleRepresentation.cob_whole _ _ (good m).1.1) (N m) (Hc m)
  let B (m) := (IntegralActions.make e _ S (good m).1 _ (F m).lc).some
  choose X L cr hx hl using fun m =>
    deliver e _ S (B m) (good m).2 (F m) (q m) (r m)
  have UP : UniformBounds (fun m => (F m).unpack) := ⟨u,up⟩
  have DOWN : UniformBounds (fun m => (F m).pack) := ⟨u,down⟩
  have d := actionCost e hv c B
  refine ⟨X,L,cr, fun j => ?_, fun j => ?_⟩
  · obtain ⟨g,rfl⟩ := S.ontoB j
    have Q : UniformBounds (fun m => (F m).q) :=
      ⟨u,fun m => WithinBound.mat fun i j => (down m).entry (.inr i) j⟩
    have R : UniformBounds (fun m => (F m).r) :=
      ⟨u,fun m => WithinBound.mat fun i j => (up m).entry i (.inr j)⟩
    exact ((Q.mul (d g) c').mul R c').cong (fun m => (hx m g).symm)
  · exact ((DOWN.mul (d j) c').mul UP c').cong (fun m => (hl m j).symm)

omit hv c in
theorem carry (S : Sound f x A)
    (dim : ∀ m, Fintype.card (A × n m) = Fintype.card (n m) + Fintype.card (k m))
    (V : ∀ m, ArithmeticSystem 2 T (n m))
    (good : ∀ m, (V m).Integral ∧ (V m).BettiIntegral ∧ NoVerticalInvariants f.toHom (V m))
    (c : UniformBounds (fun m => Fintype.card (n m)))
    (p : Tariff n V) :
    ∃ (X : ∀ m, ArithmeticSystem 2 H (k m))
      (L : ∀ m, ArithmeticSystem 2 T (n m ⊕ k m)),
      (∀ m, Payload f (V m) (X m) (L m)) ∧
      Tariff k X ∧ Tariff (fun m => .of (n m ⊕ k m)) L := by
  obtain ⟨X,L,r,b,d⟩ := boundedExtension ((prices_pair x n V).mpr p) c S
    (fun m => ⟨(Pair.integralPair_of_integral _).mpr ⟨(good m).1,(good m).2.1⟩,
      (rough_pair f S.exactLoop _).mpr (good m).2.2⟩) dim
  choose X' h using fun m => (X m).realize
  choose L' g using fun m => (L m).realize
  rw [← funext h] at b
  rw [← funext g] at d
  exact ⟨X',L',fun m => payload (x := x) f S.exactLoop _ _ _ (by rw [h,g]; exact r m),
    (prices_pair ..).mp b, (prices_pair ..).mp d⟩
