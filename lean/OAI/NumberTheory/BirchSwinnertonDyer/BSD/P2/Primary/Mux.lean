module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Register
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Jet

/-!
# The loom of adapted matrices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical

namespace BSD.P2.Primary

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count Pencil SharedCat Adapt

variable {ι : Type} [Fintype ι]

abbrev Problem.coords [DecidableEq ι] (p : Problem ι) (F : Level) : Coords (p.scale F) :=
  (p.canvas F).coords p.P p.a

structure Mux (p : Problem ι) (C : ι → ℝ) (F : Level) (S : Finset Nat.Primes) where
  d (i : ι) : Drum (p.P i) (p.a i) (C i) F (p.scale F) S

lemma muxed (p : Problem ι) (hp : ∀ i, (p.P i).IsFull) :
    ∃ C : ι → ℝ, (∀ i, 0 < C i) ∧ ∀ᶠ F in atTop,
      ∀ S, Nonempty (Mux p C F S) := by
  choose C pos h using fun i ↦ ready (hp i) (p.a_pos i)
  refine ⟨C,pos,?_⟩
  filter_upwards [eventually_all.mpr h] with F hf S
  exact ⟨⟨fun i ↦ (hf i _ S).some⟩⟩

lemma van_taylor_iff (P : Pencil) (x : P.Point) (n r) (c : Row P n) :
    (P.taylor x n r).mulVec c = 0 ↔ van x r c := by
  rw [P.taylor_mulVec_eq_zero_iff,van,P.order_unit,P.uExpansion_apply,Grid.uni_assemble]

variable [DecidableEq ι] {p : Problem ι} {C : ι → ℝ} {F : Level}
  {S : Finset Nat.Primes}

namespace Mux

variable (μ : Mux p C F S)

def loom : Loom ι (p.coords F) where
  reel i := (μ.d i).reel
  e _ := Equiv.refl _

lemma good : μ.loom.Good F := fun i ↦ (μ.d i).good

variable (i : ι)

private lemma solo_zero (M : (μ.loom.reel i).EndMat) (n) (c) :
    (μ.loom.solo i M n).mulVec c = 0 ↔ ∀ m, (M n).mulVec (fun b ↦ c (μ.loom.insert i m b)) = 0 := by
  constructor
  · intro h m
    funext v
    have e := congrFun h (μ.loom.insert i m v)
    rw [Loom.solo_mulVec] at e
    simpa using e
  · intro h
    funext m
    rw [Loom.solo_mulVec,h m]
    rfl

variable (x : Adapt.Label (p.P i) F)

def head (y : ℝ) : (μ.loom.reel i).EndMat :=
  (μ.loom.reel i).head (p.scale F) x y

def solo (y : ℝ) : Mat (p.coords F) (p.coords F) :=
  μ.loom.solo i (μ.head i x y)

variable {y : ℝ}

lemma detect (hy : y < 1) :
    ∀ᶠ n in p.u.f, ∀ z, Canvas.Vanish p.P (Canvas.degrees p.P p.a n) i x.val
      (Canvas.rows (p.a i * y) n) z ↔ (μ.solo i x y n).mulVec z = 0 := by
  have ht := mul_lt_of_lt_one_right (show (0:ℝ) < p.a i by exact_mod_cast p.a_pos i) hy
  filter_upwards [Drum.safe (P := p.P i) (σ := p.scale F) ht] with n safe z
  have hn := (μ.d i).data x n
  rw [solo,solo_zero]
  refine forall_congr' fun m ↦ ?_
  rw [van_taylor_iff]
  let c := fun b ↦ z (μ.loom.insert i m b)
  change van x.val _ c ↔ (μ.head i x y n).mulVec c = 0
  let k := Canvas.rows (p.a i * y) n
  have pick (j) : (μ.loom.reel i).Pick (p.scale F) y (n := n) j ↔ index j < k :=
    or_iff_right hy.not_ge
  refine (hn.toFlag.van_iff_rows (μ.d i).full (r := k) safe c).trans (Iff.trans ?_ funext_iff.symm)
  refine forall_congr' fun j ↦ ?_
  change (index j < k → _) ↔ μ.head i x y n j ⬝ᵥ c = 0
  by_cases hj : index j < k
  · have e : μ.head i x y n j = (μ.d i).J x n j :=
      funext fun _ ↦ _root_.ite_eq_left ((pick _).mpr hj)
    rw [e,imp_iff_right hj]
    rfl
  · have e : μ.head i x y n j = 0 :=
      funext fun _ ↦ _root_.ite_eq_right (mt (pick _).mp hj)
    simp [hj,e]

lemma inj_one : Inj (p.scale F) (μ.solo i x 1) := by
  refine .of_forall fun n ↦ ?_
  have hn := (μ.d i).data x n
  intro a b he
  have h : (μ.solo i x 1 n).mulVec (a-b) = 0 := by rw [Matrix.mulVec_sub, he, sub_self]
  rw [solo,solo_zero] at h
  apply sub_eq_zero.mp
  funext m
  have eq : μ.head i x 1 n = (μ.d i).J x n := by ext; exact _root_.ite_eq_left (Or.inl le_rfl)
  have ne : (μ.head i x 1 n).det ≠ 0 := by rw [eq]; exact hn.ne
  have z : (fun b' ↦ (a-b) (μ.loom.insert i m b')) = 0 :=
    by_contra fun g ↦ ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_,g,h m⟩)
  simpa only [Loom.insert_get,Pi.zero_apply] using congrFun z (μ.loom.e n m i)

lemma widest (y : ℝ) :
    (μ.loom.reel i).Costs (p.scale F) F x y (rate x.val (p.a i) (C i) 1) :=
  (μ.d i).costs_all x y

end Mux

lemma Register.jet_eq (r : Register p) (μ : Mux p C r.F S) (i) [(p.P i).IsArith]
    (x : Adapt.Label (p.P i) r.F) (hx : (p.P i).GoodPoint x r.F)
    {y : ℝ} (hy : y ≤ 1)
    {V} (cost : (μ.loom.reel i).Costs (p.scale r.F) r.F x y (V - p.W)) :
    (r.jet i x).level (p.a i * y) =
      kernelSubobject (r.world.through p.W V (μ.solo i x y)) := by
  have g : Allowed _ r.F (V - p.W) (μ.solo i x y) := μ.loom.solo_allowed i cost
  rcases hy.eq_or_lt with rfl|lt
  · rw [mul_one,r.jet_end hx]
    exact (Subobject.kernel_eq_bot_iff.mpr
      (r.world.mono_through g (μ.inj_one i x))).symm
  rw [r.jet_level, Canvas.jetScore_level (valH _) hx, World.through, ← fmap_kernel]
  exact congrArg (fmap r.world.inc) ((Canvas.jetTest_kernel
    (valH _) (valH _) g.mb (μ.detect i x lt)).jetCut (valH _))

lemma World.flood {σ : Scale} (w : World σ F) [w.Good] (c : Coords σ)
    {u} (hu : 0 ≤ u) {J : Type} [Fintype J] (B : J → FreqBox)
    (hd : Pairwise (fun i j ↦ Disjoint (B i).band (B j).band))
    (sum : u ≤ ∑ i, (B i).μ) :
    (⨅ i, ⨅ g, w.box c u (B i) g) = ⊥ := by
  have h := World.Good.size_joint (w := w) c hu (Finset.univ (α := J × F.G))
    (fun i ↦ B i.1) (fun i ↦ i.2)
    (fun _ _ _ _ ne e ↦ hd (fun f ↦ ne (Prod.ext f e)))
  rw [Fintype.sum_prod_type] at h
  have : (F.degree:ℝ) ≠ 0 := by exact_mod_cast F.degree_pos.ne'
  have card : Fintype.card F.G = F.degree := by rw [← Nat.card_eq_fintype_card,F.card_G]
  have cancel (t : ℝ) : (F.degree:ℝ)*(t/F.degree) = t := by field_simp
  simp [iInf_prod,card,cancel,posPart_eq_zero.mpr (sub_nonpos.mpr sum)] at h
  exact h

namespace Loom.Thread

variable (r : Register p) {μ : Mux p C r.F S}
  {rateLocal : Option Level → ℝ} {k : ℕ}
  {e : Effects r.Lᵒᵈ (FPlace r.F)} {g : Layout (μ.loom.ink r.F) r.Lᵒᵈ}
  (h : μ.loom.Thread rateLocal k r.world p.W e g)
  (i : ι) [(p.P i).IsArith] (x : Adapt.Label (p.P i) r.F)
  (hx : (p.P i).GoodPoint x r.F)
include h hx

lemma jet_le {y : ι → ℝ} (hy : Cube y) (full : ∀ j, j ≠ i → y j = 1)
    {b : (μ.loom.ink r.F).Labels} (hb : b i = x)
    (c : r.F.G) {B : FreqBox} (hB : B.μ ≤ p.W) :
    (r.jet i x).level (p.a i * y i) ≤ (g.rect c B b y).ofDual := by
  subst x
  let z : Adapt.Label (p.P i) r.F := b i
  let V := p.W + rate z.val (p.a i) (C i) 1
  have ge : p.W ≤ V := le_add_of_nonneg_right
    (rate_nonneg (p.a_pos i).le (μ.d i).Cpos.le zero_le_one)
  have cost : (μ.loom.reel i).Costs r.scale r.F (b i) (y i) (V-p.W) := by
    rw [show V = _ from rfl,add_sub_cancel_left]
    exact μ.widest ..

  rw [h.single c hB b i hy full ge cost,r.jet_eq μ i _ hx (hy.2 i) cost]
  exact kernel_le_pull _ _

lemma le_jet {J : Type} [Fintype J]
    (B : J → FreqBox) (hB : ∀ j, (B j).μ ≤ p.W)
    (hd : Pairwise (fun i j ↦ Disjoint (B i).band (B j).band))
    (sum : p.W + rate x.val (p.a i) (C i) 1 ≤ ∑ j, (B j).μ)
    {y : ι → ℝ} (hy : Cube y) (full : ∀ j, j ≠ i → y j = 1)
    {U : r.L}
    (le : ∀ j c, ∃ b : (μ.loom.ink r.F).Labels, b i = x ∧ U ≤ (g.rect c (B j) b y).ofDual) :
    U ≤ (r.jet i x).level (p.a i * y i) := by
  let V := p.W + rate x.val (p.a i) (C i) 1
  have ge : p.W ≤ V := le_add_of_nonneg_right
    (rate_nonneg (p.a_pos i).le (μ.d i).Cpos.le zero_le_one)
  have cost : (μ.loom.reel i).Costs r.scale r.F x (y i) (V-p.W) := by
    rw [show V = _ from rfl,add_sub_cancel_left]
    exact μ.widest ..
  rw [r.jet_eq μ i x hx (hy.2 i) cost, ← pull_bot, ← push_le_iff_le_pull,
    ← r.world.flood r.coords (p.W_pos.le.trans ge) B hd sum]
  refine le_iInf₂ fun j c ↦ ?_
  obtain ⟨b,hb,hU⟩ := le j c
  subst x
  rw [push_le_iff_le_pull]
  rwa [h.single c (hB _) b i hy full ge cost] at hU

end Loom.Thread
end BSD.P2.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
