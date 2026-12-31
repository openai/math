module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsNeutral
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Classes
public import OAI.NumberTheory.Langlands.AG.CycleAPI
import OAI.NumberTheory.Langlands.AG.Rep
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect
import OAI.NumberTheory.Langlands.LatticeModifications.LatCoset
import OAI.NumberTheory.Langlands.Ghost
import OAI.NumberTheory.Langlands.LatticeModifications.Degree

/-!
# No marked chains in a nonneutral word

Each edge pays determinant valuation opposite its charge;
a path between Frobenius-related endpoints then forces neutrality.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
open LatticeModifications AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type}
  {w : List (Step n E)} {σ : Equiv.Perm E}

variable {k : Type} [Field k]

def see : Ghost p k →+* Laurent p k :=
  (RingEquiv.ofBijective _ (Ghost.field_bijective k)).symm.toRingHom

lemma see_laurent (x : Laurent p k) :
    see (algebraMap _ _ x) = x :=
  (RingEquiv.ofBijective _ (Ghost.field_bijective k)).symm_apply_apply x

lemma see_witt (x : WittVector p k) :
    see (algebraMap _ _ x) = Laurent.of x := by
  rw [IsScalarTower.algebraMap_apply _ (Laurent p k), see_laurent]

lemma see_map (f : k →+* k) (x : Ghost p k) :
    see (Ghost.map f x) = Laurent.map f (see x) := by
  obtain ⟨x, rfl⟩ := (Ghost.field_bijective k).surjective x
  rw [Ghost.map_laurent, see_laurent, see_laurent]

variable [CharP k p] [PerfectRing k p]

def cost (g : MatUnit n (Ghost p k)) :=
  Residual.degree (MatUnit.map see g)

lemma cost_mul (g h : MatUnit n (Ghost p k)) :
    cost (g * h) = cost g + cost h := by
  rw [cost, map_mul, Residual.degree_mul]
  rfl

lemma pay (g : MatUnit n (Ghost p k)) :
    (see g.val.det).ord = ↑(cost g) := by
  rw [RingHom.map_det]
  exact Residual.ord_det (MatUnit.map see g)

def depth (L : Lat p n k) : ℤ := cost (Lat.ofFrame_surjective L).choose

lemma frame (g : MatUnit n (Ghost p k)) :
    depth (Lat.ofFrame g) = cost g := by
  obtain ⟨h, e⟩ := (Lat.ofFrame_eq_iff ..).mp
    (Lat.ofFrame_surjective (Lat.ofFrame g)).choose_spec.symm
  rw [depth, ←e, cost_mul]
  have u : MatUnit.map see (MatUnit.map (algebraMap _ _) h) =
      MatUnit.map (Laurent.of (R := k)) h := Units.ext (Matrix.ext fun _ _ => see_witt _)
  unfold cost
  rw [u]
  exact (congrArg (_ + ·) (Residual.degree_of h)).trans (add_zero _)

lemma depth_map (f : k →+* k) (L : Lat p n k) :
    depth (L.map f) = depth L := by
  obtain ⟨g, rfl⟩ := Lat.ofFrame_surjective L
  rw [Lat.map_ofFrame, frame, frame]
  apply WithTop.coe_injective
  rw [← pay, ← pay]
  change (see ((Ghost.map f).mapMatrix _).det).ord = _
  rw [← RingHom.map_det, see_map, Laurent.ord_map f.injective]

lemma cost_down (s : Step n E) (hs : s.down) :
    cost (s.diag (Lat.power p k 1) s.factor) = s.rank := by
  classical
  apply WithTop.coe_injective
  rw [← pay]
  change (see (Gauge.matrix _ s.factor).det).ord = _
  rw [s.matrix_diag, Matrix.det_diagonal]
  simp only [hs, true_and, ↓reduceIte, Lat.power_one]
  let r : Fin n := ⟨s.rank-1, by have := s.rank_le; have := s.rank_pos; omega⟩
  have h : (Finset.univ.filter fun i : Fin n => i.val < s.rank) = Finset.Iic r := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def, r]
    have := s.rank_pos
    omega
  rw [← Finset.prod_filter, h, Finset.prod_const, Fin.card_Iic, map_pow, map_natCast,
    show r.val+1 = s.rank by have := s.rank_pos; dsimp [r]; omega,
    ← Laurent.pz_natCast, Laurent.ord_pz]

variable [Fintype E] (a : E → ℤ)

def toll (x : Lats p n E k) : ℤ := ∑ e, a e * depth (x e)

lemma down {x y : Lats p n E k} {s : Step n E}
    (h : Lats.Edge s x y) (hs : s.down) :
    toll a x - toll a y = a s.factor * s.charge := by
  unfold toll
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single s.factor]
  · obtain ⟨g, rfl, rfl⟩ := (Lats.edge_iff_exists_frame ..).mp h
    unfold Lats.ofFrame
    rw [Pi.mul_apply, frame, frame, cost_mul, cost_down _ hs, Step.charge, ite_eq_left hs]
    ring
  · intro e _ he
    rw [h.inactive _ he, sub_self]
  · simp

lemma edge {x y : Lats p n E k} {s : Step n E}
    (h : Lats.Edge s x y) :
    toll a x - toll a y = a s.factor * s.charge := by
  by_cases hs : s.down
  · exact down a h hs
  rw [← neg_sub, down a h.rev (by simp [hs])]
  simp

lemma path (x : Chain p w k) :
    Step.chargeSum w a = toll a x.src - toll a x.tgt := by
  induction w with
  | nil => rw [x.tgt_nil, sub_self]; rfl
  | cons s w ih =>
    change Chain p ([s] ++ w) k at x
    change a s.factor * s.charge + Step.chargeSum w a = _
    rw [ih x.right, ← edge a x.left.edge_single]
    simp only [Path.right_src, Path.left_src, Path.right_tgt, Path.left_tgt]
    omega

lemma neutral_of_marked {K : Type} [Field K] [Algebra k K] [CharP K p]
    [PerfectRing K p] (x : marked p k σ w (CommAlgCat.of k K)) :
    Neutral σ w := by
  intro a ha
  obtain ⟨y, ey⟩ := Chain.pt_bijective.surjective x.val
  rw [path a y]
  refine sub_eq_zero.mpr ?_
  have e := (marked.isMarked x).equation
  rw [← ey, Chain.pt_src, Chain.pt_tgt] at e
  unfold toll
  rw [← Equiv.sum_comp σ]
  apply Finset.sum_congr rfl
  intro i _
  have f := congrFun e (σ i)
  rw [latSpace.F_app_apply, σ.symm_apply_apply] at f
  change Lat.pt _ = (lat.frob p k n 1).app (Lat.pt _) at f
  rw [lat.frob_pt] at f
  rw [ha, Lat.pt_bijective.injective f, depth_map]

open _root_.CategoryTheory AG.Space

public lemma neutral_of_pt (x : (marked p k σ w).Pt) : Neutral σ w := by
  induction x using Pt.inductionField with
  | point K x =>
    have : CharP (AlgebraicClosure K) p := charP_of_injective_algebraMap
      (algebraMap k (AlgebraicClosure K)).injective p
    let φ : CommAlgCat.of k K ⟶ CommAlgCat.of k (AlgebraicClosure K) :=
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k K (AlgebraicClosure K))
    exact neutral_of_marked ((marked ..).map φ x)

public lemma vacuous_mark [ChowBM k] [BMLaws (Space k)] [Good (pt k)] [CycleAPI k]
    {W : Type*} [AddCommGroup W] [Module ℂ W] (ρ : J p k n σ →* Module.End ℂ W)
    (h : ¬ Neutral σ w) : Subsingleton (MarkCH ρ w) := by
  have e : LinearMap.id (R := ℂ) (M := MarkCH ρ w) = 0 := by
    apply MarkCH.ext
    intro T ht f x m
    have := ht.rep.source
    obtain ⟨z, rfl⟩ := Cy.classMap_surjective T x
    have ez : z = 0 := by
      ext i
      exact (h (neutral_of_pt (ptMap f i))).elim
    simp [ez]
  exact ⟨fun x y => (LinearMap.congr_fun e x).trans (LinearMap.congr_fun e y).symm⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
