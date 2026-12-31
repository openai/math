module

public import OAI.NumberTheory.Langlands.ProofProjection
public import OAI.NumberTheory.Langlands.Jensen.PrimitiveWorks.Primitive
public import OAI.NumberTheory.Langlands.MarkLimits
import OAI.NumberTheory.Langlands.Jensen.TameCriteria
import OAI.NumberTheory.Langlands.LMS.Centered

/-!
# A standalone choice of joint inputs

The :join and :charged arguments use a valid theater in which the wires play;
this doesn't require an all-literals ticket. If only joint testing with the
specific shear primitive families is assumed (possibly with extra primitives),
here is the direct specialization. Use a flat Theater on that generator list;
for the relevant wires use the two-shift tests (indeed only (+n,−n)).
This is for **evaluated** tests, like :join itself.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open Jensen Rack Filter BLine Topology

namespace Theater

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {A : Row C}
  {U : Set (BLine K)} {g : Gens S K}

lemma Lit.fixed {x : S A} {r : ℝ} (h : Between x r) (T : Theater K S) :
    T.Lit (fun _ => x) where
  reg := .const _
  bounds _ _ := ⟨_, .of_forall fun _ => h⟩

lemma valid_flat [IsAlgClosed K] [CompleteSpace K] [PrimitiveWorks.{0,0}]
    {e : Study K} (ae : e.Admissible) (su : U ⊆ e.region) (c : S.Convolution)
    (o : IsOpen U) (t : ∀ {A x}, x ∈ g A → TameOn U x)
    (r : ∀ {A x}, x ∈ g A → HarmOn U (fun z => rk (x z))) {i : Side}
    (j : SampleTestOn S U g i) : Valid ⟨e, U, fun _ => g⟩ where
  conv := c
  adm := ae
  isOpen := o
  sub := su
  anti _ _ _ := le_refl _
  joint _ _ v := (PrimitiveWorks.on c o t r j).mono v

lemma tame_lc {x : K → S A} (l : ∀ z, pt z ∈ U → ∀ᶠ y in 𝓝 z, x y = x z)
    (t : ∀ p ∈ U, ∃ c > 0, ∃ M, ∀ᶠ z in p.cn, ExpBound (displacement 0 (x z)) c M) :
    TameOn U x where
  tail := t
  small z hz _ hc _ hM := by
    filter_upwards [l z hz] with y hy
    rw [hy]
    refine (ExpBound.of_bounded (M := 0) hc.le ?_).mono (by simpa using hM.le)
    simp

/-- A primitive, possibly after padding (e.g. to rank one). -/
@[expose] def Shows (T : Theater K S) (x : K → S A) : Prop :=
  x ∈ T.gens T.U A ∨ ∃ B, (fun z => S.mul (x z) (0 : S B)) ∈ T.gens T.U _

theorem Shows.mark [DeleteAPI.{0,0}] {T : Theater K S} {x : K → S A} (h : T.Shows x)
    (tv : T.Valid) : MarkOn S T.U (T.gens T.U) x := by
  have j := tv.joint _ tv.isOpen Set.Subset.rfl
  rcases h with h | ⟨_, h⟩
  · exact j.markOn h
  · exact (j.markOn h).delete tv.isOpen fun _ _ => S.centered_zero _

structure Mild (U : Set (BLine K)) (x : K → S A) : Prop where
  continuous (z) : pt z ∈ U → ContinuousAt x z
  bounded (p) : p ∈ U → ∃ r, ∀ᶠ z in p.cn, Between (x z) r

lemma Mild.tame {x : K → S A} (h : Mild U x) : TameOn U x :=
  .of_bounded h.continuous h.bounded

lemma Mild.pad {x : K → S A} (h : Mild U x) (B : Row C) :
    Mild U (fun z => S.mul (x z) (0 : S B)) where
  continuous z hz := ((S.isometry_mul_left _ _).continuous.tendsto _).comp (h.continuous z hz)
  bounded p hp := by
    obtain ⟨r, k⟩ := h.bounded p hp
    use r
    filter_upwards [k] with z hz
    have e t := S.shift_mul_shift (0 : S A) (0 : S B) t 0
    simp only [shift_zero, LMS.mul_zero_zero, add_zero] at e
    constructor
    · rw [← e]
      exact S.mul_mono hz.1 le_rfl
    · rw [← e]
      exact S.mul_mono hz.2 le_rfl

end Theater

namespace Shelf.Ready

open CategoryTheory.Langlands

open BF

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
  {p : ℕ} [Fact p.Prime]
  {d : Shelf p (BF C)} (h : d.Ready)

lemma mild [LengthComplete C] {S : StudyOf p} {U : Region p} {r : Request p}
    (g : r.Good S U) (v : FB.Active (d.carrier r)) (o : IsOpen U) :
    Theater.Mild U (h.moving v) where
  continuous z hz := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, k⟩ := h.point_uniform v g.info.toClean hε
    filter_upwards [g.info.continuous hz δ hδ,
      (continuous_pt.tendsto z).eventually (o.eventually_mem hz)] with y dy hy
    exact k _ (g.info.valid hy) _ (g.info.valid hz) dy
  bounded z hz := by
    use r.fee
    filter_upwards [(tendsto_pt_cn z).eventually (o.eventually_mem hz)] with y hy
    have m := h.wet_mem g.info.toClean (g.info.valid hy)
    constructor <;>
      rw [moving, ← Row.point_base, ← Row.point_shift, Row.point_le_point]
    · exact m.1
    · exact m.2

/-- Use the project continuation, which agrees with the given literal action at good points
(`project_blue`). This asks to have each continuing shear (possibly origin-padded)
in the joint generator list; no other requests are needed. -/
theorem plays [Subsingleton (Eval C)] [DeleteAPI.{0,0}]
    {X Y : Block} {F : Fountain p X Y} {T : Theater (Ground p) (FB.system C)}
    (tv : T.Valid) (g : F.Good T.study T.U) (a : PosReal)
    (hx : FB.Active (d.obj a X)) (hy : FB.Active (d.obj a Y))
    (shear : ∀ t s,
      let r : Request p := ⟨X, Y, F, a, t, s⟩
      r.Good T.study T.U → ∀ v : FB.Active (d.carrier r), T.Shows (h.moving v)) :
    T.Plays (A := hx.row) (B := hy.row) (fun z => d.project a F (F.obs z)) := by
  refine Player.plume ⟨_, fun z _ => d.project_bound ..⟩ (fun n => ?_)
  obtain ⟨u, v, e, eq⟩ := h.plume_project g a hx hy n
  rw [funext eq]
  exact ((shear _ _ u v).mark tv).act e

end Shelf.Ready

theorem Block.length_rank (r : PosReal) : (Block.length r).rank = (r : ℝ) := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
