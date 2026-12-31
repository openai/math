module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.Fees
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.Offer
import OAI.NumberTheory.Langlands.JensenMarks

/-!
# Matched readings give sections

Abstraction of the evaluation-pole argument, after tensoring
the arrows. We require exact matches on finite terminals and
a uniform gap modulus sufficient to reach from those terminals
to each point of the prescribed compactum. This permits short
jet readings instead of long ones.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Theater

open CategoryTheory.Langlands

open BLine Jensen Set Filter

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
open BL BF
open scoped Ac

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
variable {A B D : Row (FB C)} {ι : Type}

/-- Uniform ceiling on a row. -/
@[expose] def top (A : Row (FB C)) (d : ℝ) : BL A.obj :=
  (base _).move d

lemma point_top (A : Row (FB C)) (d : ℝ) : A.point (top A d) = shift 0 d := by
  rw [← A.point_base, ← A.point_shift]
  rfl

omit [LMS.CompletionTheory] in
lemma sends_top (f : Wire A B) {t} (h : Bound f t) (d : ℝ) :
    Sends f (top A d) (top B (d + t)) := by
  rw [add_comm, top, top, ← move_move]
  exact ((bound_iff ..).mp h).move d

lemma le_top {X : BL A.obj} {d} (h : A.point X ≤ shift 0 d) : X ≤ top A d :=
  A.point_le_point.mp (by rwa [point_top])

variable {T : Theater K (FB.system C)} {u : K → FB.system C A} {m : K → ℝ}
  {b : Box K} {V : Set (BLine K)} {x : K} {spots exterior H : Set K}
  {d ε : ℝ} {X : K → BL A.obj}

/-- Reading kit. Terminals `w i`; pole readings `f`; projections `p`;
input family `X`. The `targets` for terminal tests may have slack. -/
structure Kit (T : Theater K (FB.system C)) (b : Box K) (V : Set (BLine K)) (x : K)
    (spots exterior H : Set K) (X : K → BL A.obj)
    (w : ι → K) (p : ι → Wire B A) (targets : ι → BL A.obj)
    (f : K → Wire A B) (d ε : ℝ) : Prop where
  terminal_spots : ∀ i, w i ∈ spots
  slack_lo : ∀ i, X (w i) ≤ targets i
  slack_hi : ∀ i, gap (A.point (targets i)) (A.point (X (w i))) ≤ ε
  bound : ∀ z ∈ spots, Bound (f z) 1
  /-- Local auditions can differ within targets. -/
  charts : ∀ y ∈ interior b.set, ∃ W, IsOpen W ∧ y ∈ W ∧ W ⊆ interior b.set ∧
    ∃ g, (T.onStage W).Plays g ∧ (∀ z, Bound (g z) 1) ∧
      ∀ z ∈ spots, pt z ∈ W → ∀ i, Sends ((f z - g z) ≫ₐ p i) (X z) (targets i)
  /-- Evaluate center and finitely many exterior corrections. -/
  performance (l : List exterior) :
    ∃ (D : Row (FB C)) (v : K → Wire D A),
      (T.onStage V).Plays v ∧ (∀ z, Bound (v z) 1) ∧
      (∃ i : Wire A D, Bound i 0 ∧ i ≫ₐ v x = aid _ ∧
        ∀ t, i ≫ₐ v (w t) = f x ≫ₐ p t) ∧
      (∀ a ∈ l, ∃ i : Wire A D, Bound i 0 ∧ i ≫ₐ v x = 0 ∧
        ∀ t, i ≫ₐ v (w t) = f a ≫ₐ p t) ∧
      ∀ z ∈ H, ∃ t, X z = X (w t) ∧ ∀ Z ≤ top D d,
        gap (bring (v z) (D.point Z) (shift 0 (-d)))
          (bring (v (w t)) (D.point Z) (shift 0 (-d))) ≤ ε

omit [LMS.CompletionTheory] in
lemma top_of_integral (f : Wire A B) (h : Bound f 0) (d : ℝ) :
    Sends f (top A d) (top B d) := by
  simpa only [add_zero] using sends_top f h d

private lemma between_push (d0 : 0 ≤ d) {Z} (hu : Z ≤ top D d)
    (v : Wire D A) (gv : Bound v 1) :
    Between (bring v (D.point Z) (shift 0 (-d))) (d + 1) := by
  refine ⟨(shift_mono_right _ (by linarith : -(d + 1) ≤ -d)).trans (le_bring ..), ?_⟩
  rw [← point_top, ← point_top, bring_point, Row.point_le_point, push_le]
  exact ⟨(sends_top v gv d).mono hu le_rfl,
    move_mono le_rfl (show -d ≤ d + 1 by linarith)⟩

private lemma le_target (v : Wire D A) {Z M} (h : Sends v Z M)
    (lo : shift 0 (-d) ≤ A.point M) :
    bring v (D.point Z) (shift 0 (-d)) ≤ A.point M := by
  rw [← point_top, Row.point_le_point] at lo
  rw [← point_top, bring_point, Row.point_le_point, push_le]
  exact ⟨h, lo⟩

variable [IsAlgClosed K] [CompleteSpace K] [Rack.NatTransferWorks.{0,0}] [Finite ι]

/-- A positive surrogate on the inner stage. Trap gap pays
the slack and the sampling precision; center pays only the excess bill
plus an arbitrary small fee for using finitely many exterior poles. -/
lemma Kit.showing {w} {p : ι → Wire B A} {targets f}
    (kit : Kit T b V x spots exterior H X w p targets f d ε)
    (tv : T.Valid) (sub : b.set ⊆ T.U) (cast : Casting b x spots exterior)
    (o : IsOpen V) (vb : V ⊆ b.set) (hv : pt '' H ⊆ V)
    (h : T.Tender u m) (d0 : 0 ≤ d) (he : 0 < ε)
    (bd : ∀ z, pt z ∈ b.set → Between (u z) d)
    (xu : ∀ z, pt z ∈ b.set → A.point (X z) = u z) :
    ∃ s, (T.onStage V).Pos s ∧ (∀ z, Between (s z) (d + 1)) ∧
      (∀ z ∈ H, gap (s z) (u z) ≤ ε + ε) ∧
      gap (u x) (s x) ≤ b.avg (extend m) (pt x) - m x + ε := by
  have sb : spots ⊆ pt ⁻¹' b.set := fun _ hz => interior_subset (s := b.set) (cast.inside hz)
  have hx z (hz : z ∈ spots) : X z ≤ top A d :=
    le_top ((xu _ (sb hz)).trans_le (bd _ (sb hz)).2)
  let R := top B (d + 1)
  obtain ⟨J, hj⟩ := screen R p targets
  have fr z (hz : z ∈ spots) : Sends (f z) (top A d) R := sends_top _ (kit.bound z hz) d
  obtain ⟨l, cheap⟩ := audition_center tv sub cast h (fun _ hz => xu _ (sb hz)) hx f
    (show J ≤ R from fun _ h => ((hj _).mp h).1) fr (by
      intro y hy
      obtain ⟨_, op, yin, s, g, play, b, ok⟩ := kit.charts y hy
      refine ⟨_, op, yin, s, _, play, fun z hz zw a ha => (hj _).mpr ⟨?_, fun i => ?_⟩⟩
      · exact ((fr z hz).sub (sends_top _ (b z) d)) _ (hx z hz ha)
      rw [← run_seq]
      exact ok z hz zw i a ha) he
  obtain ⟨D, v, play, gv, ⟨ι, hι, eι, kι⟩, lift, close⟩ := kit.performance l
  obtain ⟨Z, zu, passes, focus⟩ := correct (v := fun t => v (w t))
    (J := J) (T := targets) (p := p) (fun i _ h => ((hj _).mp h).2 i) l
    (f := fun a : exterior => f a) (H := top A d)
    (by intro a ha; obtain ⟨_, b, k⟩ := lift a ha; exact ⟨_, top_of_integral _ b d, k⟩)
    ⟨ι, (top_of_integral _ hι d).mono (hx _ cast.center) le_rfl, eι, kι⟩ (top A (-d))
  rw [point_top, xu _ (sb cast.center)] at focus
  refine ⟨_, play.positive (tv.onStage o (vb.trans sub)) (.const (D.point Z))
    (.const (shift 0 (-d))), fun z => between_push d0 zu _ (gv z), fun z hz => ?_,
    focus.trans cheap⟩
  obtain ⟨t, xt, near⟩ := close z hz
  rw [← xu _ (vb (hv ⟨z, hz, rfl⟩)), xt]
  refine (gap_triangle ..).trans (add_le_add (near Z zu)
    ((gap_mono_left (le_target _ (passes t) ?_) _).trans (kit.slack_hi t)))
  have wt := sb (kit.terminal_spots t)
  exact (bd _ wt).1.trans ((xu _ wt).symm.trans_le (A.point_le_point.mpr (kit.slack_lo t)))

end Theater

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
