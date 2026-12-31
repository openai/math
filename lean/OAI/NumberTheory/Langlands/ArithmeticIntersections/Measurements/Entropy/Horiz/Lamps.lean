module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Horiz.Sampling
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts.Regular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts.TestNet
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Grid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic
import OAI.NumberTheory.Langlands.Tensor.Format.Local

/-!
Visibility of sampled prices in the presence of branch tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Horiz

open Filter _root_.NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

open PF PF.Wide PF.Charts _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Arith
open scoped Ac PrimeCentral

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
  {N : Type} {X : Roster B N}
  (S : Station X) (p : Nat.Primes)
  {L : Type} [Finite L]

private abbrev Reg (x : S.samples.Pack L) :=
  Regular (X := X) (L := L) (p := p) (x p)

private lemma against {ι : Type} (t : Finset ι)
    (x : ι → S.samples.Pack L)
    (h : ∀ i, Reg S p (x i)) :
    Reg S p (∏ i ∈ t, x i) := by
  unfold Reg
  rw [show (∏ i ∈ t, x i) p = (fun j => ∏ i : t, x i p j) by
    ext1; rw [Finset.prod_apply, Finset.prod_apply, ← Finset.prod_attach]
    simp]
  exact regular_prod _ (fun i => h i)


set_option backward.isDefEq.respectTransparency.types false in
private lemma lawful (x : Play B N L) {t : ℝ} (ht : 0 ≤ t) :
    Reg S p (S.play x t) :=
  regular_render S ⟨x.A.mapTime (t * ·), x.B.mapTime (t * ·),
    x.F.map (Book.dilate t), (fun i => t * x.s i), x.f,
    { x.legal with scores := (x.legal.scores.mul t).map _
                   runs := fun _ _ => (x.legal.runs ..).mapTime
                     fun _ _ h => mul_le_mul_of_nonneg_left h ht }⟩


variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval]

lemma palette_constant (P : Palette) (i : X.world p) :
    ∀ᶠ j in 𝓝 i, P.emb S.samples p j = P.emb S.samples p i := by
  let b := Module.finBasis ℚ P.F
  filter_upwards [eventually_all.mpr fun k => locally_constant S (P.F.emb (P.color (b k))) i]
    with j hj
  let f q := (P.emb S.samples p q).toRatAlgHom.toLinearMap
  suffices f j = f i from RingHom.ext (LinearMap.congr_fun this)
  exact b.ext fun k => congrArg (algebraMap (QpBar p) (Cp p)) (hj k)


variable [Nontrivial N] [VerticalSystem] [SaveAPI] [TestNet]
    {E : Finset Nat.Primes}

private lemma mesh (a : Apt N) {r : Request} (h : r.Valid E)
    (x : Signal r L) (t : ℝ) :
    Net (X := X) (p := p) (L := L) (x.test S.samples a t p) := by
  refine net_of_local fun i => ?_
  let R := Reading.arith (r.P.emb S.samples p i) r.q x.y
  have hr : R.Valid := Reading.valid_branch ..
  refine ⟨_, (TestNet.test S a 0 hr (h.cheap t).depth).pull x.π,?_⟩
  filter_upwards [palette_constant S p r.P i] with j hj
  unfold Signal.test
  rw [hj]
  rfl


variable (M : PF.Market S.samples) [M.Law]
    (tripod : Nonempty (Fin 3 ↪ N))

include M tripod

private lemma sound (a : Apt N) {r : Request} (h : r.Valid E)
    (x : Signal r L) (t : ℝ) :
    Reg S p (x.wall S.samples a t * x.test S.samples a t) := by
  let V := venue S M a tripod ∅
  have w : Reg S p (x.wall S.samples a t) :=
    against S p _ _ fun _ => regular_score S _ _ 0
  have y : Reg S p (x.record S.samples a t) := regular_score S _ _ 0
  refine w.mul ⟨mesh S p a h x t, ?_⟩
  obtain ⟨u,r,k⟩ := (w.mul y).bounded
  refine ⟨u,r,fun i => le_trans ?_ (k i)⟩
  have q := Pad.pack_mono (x.branch_le (V := V) h t)
  rw [Pad.pack_sup,x.wall_pack,x.aux_pack,x.branch_pack] at q
  exact q p i

variable [Mask.API] {I : Type} [Finite I]
    {r : I → Request} (hr : ∀ i, (r i).Valid E)

include hr

private lemma full (a : Apt N) (x : Play B N L) (b : Batch N L)
    (hb : b.Valid) (y : ∀ i, Signal (r i) L) {t : ℝ} (ht : 0 < t) :
    Visible (fun i => (read S.samples a y (b.grow S.samples (S.play x)) t p i).price) := by
  have s : Reg S p (b.grow S.samples (S.play x) t) :=
    (lawful S p x ht.le).mul (against S p _ _ fun i =>
      regular_readAt S _ (hb i) ht.le _ _)
  suffices Reg S p (read S.samples a y (b.grow S.samples (S.play x)) t) from
    ⟨this.lsc.measurable, this.bound⟩
  let := Fintype.ofFinite I
  rw [Thin.read,finprod_eq_prod_of_fintype]
  exact s.mul (against S p _ _ fun i => sound S p M tripod a (hr i) (y i) _)


theorem visibility (a : Apt N) : Visibility S a E r where
  left d h p _ ht := full S p M tripod hr a d.x d.b h.sensors d.requests ht
  right d h p := full S p M tripod hr a d.y d.b h.sensors d.requests one_pos



end Horiz

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
