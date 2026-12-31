module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Charge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Screen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Hall
import OAI.NumberTheory.Langlands.BLine.PSHBasic
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Audition fees

A reading tests a single charged family against a fixed target
lattice, here a reserve. Its rent plus the bill is subharmonic.
On the collar where the reading can be made cheap by adding it
to the reserve we need no extra budget, so at the center we pay
at most the excess of mean bill over central bill.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Theater

open CategoryTheory.Langlands

open BLine Jensen MeasureTheory Set Filter

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
section
variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}
  {A B : Row C} {T : Theater K S}

@[expose] def onStage (T : Theater K S) (V : Set (BLine K)) : Theater K S :=
  ⟨T.study, V, T.gens⟩

variable {V : Set (BLine K)}

lemma Valid.onStage (tv : T.Valid) (o : IsOpen V) (s : V ⊆ T.U) :
    (T.onStage V).Valid :=
  ⟨tv.conv, tv.adm, o, s.trans tv.sub, tv.anti, fun _ u v => tv.joint _ u (v.trans s)⟩

lemma Tender.onStage {u : K → S A} {m} (h : T.Tender u m)
    (tv : T.Valid) (o : IsOpen V) (s : V ⊆ T.U) :
    (T.onStage V).Tender u m := by
  intro y hy
  obtain ⟨_, v, hv, _, ob⟩ := h y (s hy)
  refine ⟨_, v.inter o, ⟨hv, hy⟩, inter_subset_right, fun ε he => ?_⟩
  obtain ⟨_, _, b, k⟩ := ob ε he
  exact ⟨_, _, b.restrict inter_subset_left (tv.anti inter_subset_left), fun z hz => k z hz.1⟩

end

open BL BF
open scoped Ac

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
variable {A B D : Row (FB C)} {ι : Type}

variable {T : Theater K (FB.system C)}
  {u : K → FB.system C A} {m : K → ℝ}
  [IsAlgClosed K] [CompleteSpace K] [Rack.NatTransferWorks.{0,0}]

/-- A reading has a continuous fee whose sum with the bill is WPSH.
(Continuity here on the classical locus only.) -/
lemma audition (tv : T.Valid) (h : T.Tender u m) {f : K → Wire A B}
    (play : T.Plays f) (G : BL B.obj) :
    ∃ g, (∀ z, pt z ∈ T.U → ContinuousAt g z) ∧
      WPSHOn T.U (fun z => m z + g z) ∧
      ∀ z X, A.point X = u z → rent (f z) X G = g z := by
  have k := play.charged tv h (.const (B.point G))
  let q z := rk (bring (f z) (u z) (B.point G)) + A.dim / B.dim * m z
  let w := B.dim / A.dim
  let c := -(w * rk (B.point G))
  refine ⟨fun z => w * q z + c - m z,
    fun z hz => ((continuousAt_const.mul (k.1.cont z hz)).add continuousAt_const).sub
      ((h.receipt tv).1.cont z hz), ?_, ?_⟩
  · simpa only [add_sub_cancel] using
      (k.2.const_mul (div_pos B.dim_pos A.dim_pos).le).add (wpshOn_const c)
  · intro z X e
    dsimp only [q, c, w]
    rw [rent_eq, ← e, bring_point]
    field_simp [A.dim_pos.ne', B.dim_pos.ne']
    ring

/-- Places on which the readings are compared; exterior spots on a collar. -/
structure Casting (b : Box K) (x : K) (spots exterior : Set K) : Prop where
  inside : spots ⊆ pt ⁻¹' interior b.set
  dense : pt ⁻¹' interior b.set ⊆ closure spots
  center : x ∈ spots
  exterior_subset : exterior ⊆ spots
  collar : ∃ V, IsOpen V ∧ (↑b.bd : Set _) ⊆ V ∧ spots ∩ pt ⁻¹' V ⊆ exterior

variable {X : K → BL A.obj} {H : BL A.obj} {b : Box K} {x : K} {spots exterior : Set K}

/-- Get cheap central test with finite exterior corrections. -/
lemma audition_center (tv : T.Valid) (sub : b.set ⊆ T.U) (cast : Casting b x spots exterior)
    (h : T.Tender u m) (ux : ∀ z ∈ spots, A.point (X z) = u z)
    (hx : ∀ z ∈ spots, X z ≤ H) (f : K → Wire A B)
    {J R : BL B.obj} (j : J ≤ R) (fr : ∀ z ∈ spots, Sends (f z) H R)
    (localize : ∀ y ∈ interior b.set, ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ interior b.set ∧
      ∃ g, (T.onStage V).Plays g ∧ ∀ z ∈ spots, pt z ∈ V → Sends (f z - g z) (X z) J)
    {ε : ℝ} (he : 0 < ε) :
    ∃ l : List exterior, rent (f x) (X x) (reserve J H (fun z => f z.1) l) ≤
      b.avg (extend m) (pt x) - m x + ε := by
  obtain ⟨l, k⟩ := cheap_reserve J H (fun z : exterior => f z) R j
    (fun z => fr _ (cast.exterior_subset z.2)) he
  let G := reserve J H (fun z : exterior => f z) l
  obtain ⟨_, o, bd, e⟩ := cast.collar
  use l
  rw [sub_add_eq_add_sub, le_sub_iff_add_le']
  apply collar ((h.receipt tv).2.mono sub) cast.dense (fun z => rent (f z) (X z) G) _ o bd
    (fun z hz zv => k ⟨z, e ⟨hz, zv⟩⟩ _ (hx z hz)) x cast.center (cast.inside cast.center)
  intro y hy
  obtain ⟨V, op, yv, vb, _, p, s⟩ := localize y hy
  have vu : V ⊆ T.U := vb.trans (interior_subset.trans sub)
  obtain ⟨_, ct, wp, eq⟩ := audition (tv.onStage op vu) (h.onStage tv op vu) p G
  exact ⟨_, op, yv, vb, _, ct, wp, fun z hz zv =>
    (rent_congr ((s z hz zv).mono le_rfl (le_reserve ..))).trans (eq z _ (ux z hz))⟩

end Theater

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
