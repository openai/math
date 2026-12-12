module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.WeightEdges
import OAI.AlgebraicGeometry.ZilberPink.Availability.ClassClosure

/-!
# The palette probe
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid ValuedLattice Band

variable [M : World] [Arith M] [BandRules M]
variable {k β : ★ℝ} {b : ValuedLattice (sLog k)}
  {r : ★ℕ} {B c T v : ℕ} {N : ℕ → ℕ}
local notation "O" => ★ℤ_[2]
local notation "U" => Unit

variable {I : Type} [DecidableEq I] [Fintype I] [FrameIx I]
variable {L : Type} [Finite L] [FrameIx L]
variable {X : Case I}
variable {P : I → Matrix L I O} {q : Matrix L U O}

def cradle {J : Band} (P : I → Matrix L I O) (x : b.Obj (J.line I)) : b.Obj (J.line L) :=
  Finset.univ.sup (fun i => push (J.pMap (P i)) x)

def Test (W : ProbeInterval k r c T v) (P : I → Matrix L I O) (q : Matrix L U O)
    (x : b.Obj (W.J.line I)) : Prop :=
  Arr ((W.J.pMap q).comp (rise (ixOf U) W.H W.J)) ⊤ (cradle P x)

omit [DecidableEq I] in
lemma sync_test {S : Type} (A : SynchronizedLattices (sLog k) S)
    (hk : Huge k) (W : ProbeInterval k r c T v) (P : I → Matrix L I O) (q : Matrix L U O)
    {x : ObjectFamily A.board (W.J.line I)} (h : A.Sync x) :
    ∀ᶠ t in A.wind, ∀ i j, Test W P q (x (t,i)) ↔ Test W P q (x (t,j)) := by
  have s := W.valid.line L
  have y : A.Sync (fun t => cradle P (x t)) :=
    SynchronizedClass.Sync.fold s (fun i => h.push (W.J.pMap (P i)) s) _
  exact A.arr (A.traffic.top (Valid.line (W.valid.mono hk.log.nonneg W.high) U)) y _

def mobile (d : BandSelector k β v N b) (J : Band) (g : GL I O) (X : Case I) :
    b.Obj (J.line I) := pull (J.pMap g.val) (d.run J X)

abbrev oil := algebraMap (★ℤ) (★ℤ_[2])

lemma launch (W : ProbeInterval k r c T (N B)) (d : BandSelector k β v N b) (g : GL I O)
    (cost : X.Costs k B) (x : I → Matrix I U (★ℤ))
    (bound : ∀ i, MaxEntry (Subpower k) ((twoRaised W.shift).val • (x i).map zReal))
    (eq : ((W.J.pMap q).comp (rise (ixOf U) W.H W.J)).comp (fall (ixOf U) W.J W.H) =
      W.J.pMap (∑ i, P i * g⁻¹.val * (x i).map oil)) :
    Test W P q (mobile d W.J g X) := by
  have := d.giant
  unfold Test
  rw [← kickoff W d, push_arr, eq]
  let f : Matrix L U O →+ Grid.Hom (W.J.line U) (W.J.line L) :=
    ⟨⟨W.J.pMap, W.J.pMap_zero⟩,W.J.pMap_add⟩
  change Arr (f _) _ _
  rw [map_sum]
  refine Arr.sum _ _ (fun i _ => ?_)
  change Arr (W.J.pMap _) _ _
  rw [Matrix.mul_assoc,pMap_mul]
  refine (push_le.mp (Finset.le_sup (f:=fun i => push (W.J.pMap (P i)) (mobile d W.J g X))
    (Finset.mem_univ i))).comp ?_
  rw [mobile, arr_pull, ← pMap_mul, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, pMap_int]
  exact d.arr W.valid (mound_costs.good.shift ((level_lg ..).symm ▸ W.lim))
    cost.good (send_carries cost (bound i))

omit [Finite L] in
lemma block [Fintype L] (W : ProbeInterval k r c T (N B)) (d : BandSelector k β v N b) (g : GL I O)
    (cost : X.Costs k B) (y : Matrix U L O) (u : IsUnit (y * q))
    (eq : ∀ i, y * (P i * g⁻¹.val) = eye O i) : ¬ Test W P q (mobile d W.J g X) := by
  intro test
  have := d.giant
  apply wall W d _ u
  rw [pMap_mul, Grid.Hom.comp_assoc]
  refine Arr.comp ?_ test
  rw [← le_pull, cradle]
  refine Finset.sup_le fun i _ => ?_
  rw [le_pull, push_arr, ← pMap_mul]
  have e : y * P i = (eye (★ℤ) i).map oil * g.val := by
    rw [map_eye, ← eq, Matrix.mul_assoc, Matrix.mul_assoc (P i), Units.inv_mul, Matrix.mul_one]
  rw [e,pMap_mul,pMap_int]
  refine Arr.comp (d.arr W.valid cost.good canopy_costs.good (catch_carries cost ?_)) (pull_arr ..)
  rw [map_eye,eye]
  exact (max_basisMap _).transpose

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
