module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Image
public import OAI.NumberTheory.Langlands.Jensen.WeakOn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.Tender
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Charge
import OAI.NumberTheory.Langlands.BF.JensenBring
import OAI.NumberTheory.Langlands.BLine.PSH
import OAI.NumberTheory.Langlands.BLine.BoxBasic
import OAI.NumberTheory.Langlands.Rack.TransferClosure

/-!
# Joins of images and single bills

Total length comparisons with continuity on classical points. Even
allow d₁ limits on inputs, not necessarily d₂ continuous.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open CategoryTheory.Langlands


open Jensen BLine Filter BF

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
  {T : Theater K (FB.system C)} {A B : Row (FB C)}

/-- An image to be joined. -/
structure Summand (K : Type) (B : Row (FB C)) where
  source : Row (FB C)
  input : K → FB.system C source
  arrow : K → Wire source B

namespace Theater

abbrev SoftPos (T : Theater K (FB.system C)) (v : K → FB.system C A) :=
  WeakOn _ T.U (T.gens T.U) .pos v

variable {f : K → Wire A B} {u : K → FB.system C A} {v : K → FB.system C B}

lemma Plays.softPos [IsAlgClosed K] (h : T.Plays f) (tv : T.Valid) (p : T.SoftPos u) (q : T.SoftPos v) :
    T.SoftPos (fun z => bring (f z) (u z) (v z)) := by
  constructor
  intro b hb ε he
  obtain ⟨c, hc, s⟩ := b.exists_larger (fun _ hx => tv.isOpen.mem_nhds (hb hx))
  have hs := interior_subset.trans s
  let d := A.dim / B.dim
  have nd : 0 < d := div_pos A.dim_pos B.dim_pos
  obtain ⟨x, px, ax⟩ := p.approx c s _ (div_pos (half_pos he) nd)
  obtain ⟨y, qy, ay⟩ := q.approx c s _ (half_pos he)
  have r : Player (pt ⁻¹' interior c.set)
      (fun _ => {z | MarkOn _ (interior c.set) (T.gens T.U) z}) f :=
    h.pull id (fun _ hz => hs hz) (fun _ _ hx => MarkOn.mono hx hs)
  refine ⟨_, (r.signedOn isOpen_interior
    (px.mono interior_subset) (qy.mono interior_subset)).mono hc, fun z hz => ?_⟩
  have hz := interior_subset (hc hz)
  unfold rdist
  refine (add_le_add (gap_bring ..) (gap_bring ..)).trans ?_
  rw [add_add_add_comm, ← mul_add]
  exact (add_le_add ((le_div_iff₀' nd).mp (ax z hz)) (ay z hz)).trans_eq (add_halves _)

end Theater

/-- The conclusion on the cost function in a joined-image comparison. -/
structure ShCost (U : Set (BLine K)) (w : K → ℝ) : Prop where
  cont (z) : pt z ∈ U → ContinuousAt w z
  wpsh : WPSHOn U w

attribute [local instance] Rack.natTransferWorks

namespace Summand

def image (G : K → FB.system C B) : List (Summand K B) → K → FB.system C B
  | [] => G
  | f :: l => fun z => bring (f.arrow z) (f.input z) (image G l z)

variable {G : K → FB.system C B}

lemma softPos [IsAlgClosed K] (tv : T.Valid) (g : T.SoftPos G)
    (l : List (Summand K B)) (h : ∀ f ∈ l, T.Plays f.arrow ∧ T.SoftPos f.input) :
    T.SoftPos (image G l) := by
  induction l with
  | nil => exact g
  | cons f l ih =>
    obtain ⟨pf, qf⟩ := h f List.mem_cons_self
    exact pf.softPos tv qf (ih (fun _ hf => h _ (List.mem_cons_of_mem _ hf)))

omit [NontriviallyNormedField K] [IsUltrametricDist K] in
lemma le_image (G : K → FB.system C B) (l) (z) : G z ≤ image G l z := by
  induction l with
  | nil => exact le_rfl
  | cons _ _ ih => exact ih.trans (le_bring ..)

variable [IsAlgClosed K]

private lemma cont_rk (tv : T.Valid) (p : T.SoftPos G) (z) (hz : pt z ∈ T.U) :
    ContinuousAt (fun y => rk (G y)) z :=
  tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun _ => (Real.dist_eq ..).trans_le (abs_rk_sub_le_rdist ..)) (p.cont_rdist tv.isOpen z hz))

theorem join [CompleteSpace K] (tv : T.Valid)
    (g : T.SoftPos G) (hr : HarmOn T.U (fun z => rk (G z)))
    (l : List (Summand K B)) (h : ∀ f ∈ l, T.Plays f.arrow ∧ T.SoftPos f.input) :
    ShCost T.U (fun z => B.dim * gap (image G l z) (G z)) := by
  have p := softPos tv g l h
  have eq (z) : gap (image G l z) (G z) = rk (image G l z) + -rk (G z) := by
    rw [gap_eq, sup_eq_left.mpr (le_image ..), sub_eq_add_neg]
  simp only [eq]
  exact
    { cont := fun z hz => continuousAt_const.mul
        ((cont_rk tv p z hz).add (cont_rk tv g z hz).neg)
      wpsh := ((p.rank tv.isOpen (tv.joint _ tv.isOpen Set.Subset.rfl)).add
        hr.neg.wpshOn).const_mul B.dim_pos.le }

end Summand

variable [IsAlgClosed K] [CompleteSpace K]

theorem Theater.Plays.charged_total {u : K → FB.system C A} {m : K → ℝ} {f : K → Wire A B}
    (h : T.Plays f) (tv : T.Valid) (q : T.Tender u m)
    (G : FB.system C B) :
    ShCost T.U (fun z => B.dim * gap (bring (f z) (u z) G) G + A.dim * m z) := by
  have r := h.charged tv q (SignedOn.const G)
  have eq (z) : B.dim * gap (bring (f z) (u z) G) G + A.dim * m z =
      B.dim * ((rk (bring (f z) (u z) G) + A.dim / B.dim * m z) + -rk G) := by
    rw [gap_eq, sup_eq_left.mpr (le_bring ..)]
    have hp := B.dim_pos
    field_simp
    ring
  rw [funext eq]
  exact
    { cont := fun z hz => continuousAt_const.mul ((r.1.cont z hz).add continuousAt_const)
      wpsh := (r.2.add (wpshOn_const _)).const_mul B.dim_pos.le }


end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
