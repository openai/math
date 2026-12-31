module

public import OAI.NumberTheory.Langlands.BlochKato.World.Pasture
public import OAI.NumberTheory.Langlands.BlochKato.Descent.Cube
public import OAI.NumberTheory.Langlands.BlochKato.TableConvex
public import OAI.NumberTheory.Langlands.BlochKato.World.Spec

/-!
# Graph passage from labeled cubes

To build a pasture it suffices to visit two elementary kinds of negative
strips. Witnesses need only satisfy binary inf, sup stability exactly,
and rank equality of labels. Their graph is automatically a similarity
after saturating the scalar shift.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open Analysis.Langlands

open Descent Section Fam _root_.Filter ArithmeticIntersections Packet Mark

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}
  [LMS.CompletionTheory.{0}]
  (b : W.Booth T) (i : Bool) (p : T.Bad)

local notation "R" => b.F.farScope i p
local notation "φ" => logPrime p.val
local notation "Y" => W.Sea p.val

variable (V : b.F.Model → W.Sea p.val → Prop)

/-- Labeling data at all depths of a cut. -/
def Samples (x : b.F) (a : W.mega.space.pred Mat.one) : Prop :=
  ∀ t, 0 ≤ t →
    V (negativeStrip i (T.far i p) x t) (W.mega.sun (W.spec p.val) a (t*φ))

structure Trellis : Prop where
  cube {M y} (h : V M y) : ∃ t, Cube i p t M
  label {M y} (h : V M y) : rk y = -M.charges i
  inf {M N y z} : V M y → V N z → V (M ⊓ N) (y ⊔ z)
  sup {M N y z} : V M y → V N z → V (M ⊔ N) (y ⊓ z)
  ext (u : W.fresh.space.pred Mat.one) :
    b.Samples i p V (b.viewer.bar u) (W.fresh.emb u)
  test (P : Pack) {f} (u) :
    0 ≤ f → T.score.Null f → Age.H f < P.size → Apart P u →
    b.Samples i p V (b.viewer.triangle i P f ⊔ b.viewer.bar u)
      ((⨆ n : ℕ, W.stage.slot P (.single 0 (f.trunc n).toProfile)) ⊓ W.fresh.emb u)

def stake (x : b.Room i p) (y : Y) : Prop := ∃ M, V M y ∧ (R).pt M = x

def buds := tableHull φ (b.stake i p V)

def grow := relClose (b.buds i p V)

namespace Trellis

variable [b.F.Sound] [BasicAPI] [AxisAPI] [OrdinaryAPI] [Scope.RoomAPI]
  {b i p V}
  (L : b.Trellis i p V)
  (s' : (b.F.farScope i p).Valid)
include L

omit [AxisAPI] [OrdinaryAPI] [Scope.RoomAPI] in
theorem sees {M y} (h : V M y) : (R).Sees M := by
  obtain ⟨_,k⟩ := L.cube h
  exact Cube.sees k

include s'
theorem opp : OppTable φ (b.stake i p V) where
  pos := logPrime_pos _
  mass := by
    exact s'.fm.mass.trans Mega.Cell.mass.symm
  length := by
    rintro _ y ⟨M,h,rfl⟩
    obtain ⟨_,k⟩ := L.cube h
    rw [Cube.rank k, T.deg_far, L.label h]
    simp [mul_div_cancel₀ _ (logPrime_pos p.val).ne']
  inf := by
    rintro _ _ _ _ ⟨M,h,rfl⟩ ⟨N,k,rfl⟩
    exact ⟨_, L.inf h k, s'.fm.pt_inf (L.sees h) (L.sees k)⟩
  sup := by
    rintro _ _ _ _ ⟨M,h,rfl⟩ ⟨N,k,rfl⟩
    exact ⟨_, L.sup h k, s'.fm.pt_sup (L.sees h) (L.sees k)⟩

theorem dual : DualTable φ (b.buds i p V) := (L.opp s').hull


omit L s' [HaveMarker] [LMS.CompletionTheory] [BasicAPI] [AxisAPI] [OrdinaryAPI] [Scope.RoomAPI] in
private lemma approxAux {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {r : X → Z → Prop} {S : Set X} (k : ∀ x y, r x y → x ∈ S) :
    ∀ {x y}, relClose r x y → x ∈ closure S := by
  have sub : {p : X × Z | r p.1 p.2} ⊆ Prod.fst ⁻¹' closure S :=
    fun _ h => subset_closure (k _ _ h)
  exact fun {x y} h => closure_minimal sub (isClosed_closure.preimage continuous_fst) h

omit [OrdinaryAPI] in
theorem approx (A : b.F.Affine)
    {x y} (h : b.grow i p V x y) :
    x ∈ closure ((R).pt '' {M | M.Far i p}) := by
  refine approxAux (r:=b.buds i p V) ?_ h
  intro x y k
  unfold buds tableHull at k
  obtain ⟨t,⟨M,h,e⟩,ht⟩ := (k.and (eventually_ge_atTop 0)).exists
  obtain ⟨_,g⟩ := L.cube h
  refine ⟨_, Cube.far_slide g A t, ?_⟩
  change (R).pt ((R).slide M t) = x
  rw [s'.fm.pt_slide (L.sees h) ht, e]
  simp

end Trellis
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
