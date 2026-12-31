module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Image
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.Tender
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.BTEnergy
import OAI.NumberTheory.Langlands.HasBound.Bounded
import OAI.NumberTheory.Langlands.Rack.TransferAPI
import OAI.NumberTheory.Langlands.BF.JensenBring
import OAI.NumberTheory.Langlands.BF.BringClosure

/-!
# Single charged estimates

A transfer at the center covers the floored crop up to the excess of
the mean bill. Laxity then compares with the image after flooring by
a positive expression. Taking limits only needs gaps for charged inputs,
so allows local-uniform d₁ closure.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open CategoryTheory.Langlands

open BLine Filter Rack Jensen

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [IsAlgClosed K] [CompleteSpace K] {U V : Set (BLine K)}

@[expose] def Receipt (U : Set (BLine K)) (f : K → ℝ) : Prop :=
  RegOn U f ∧ WPSHOn U f

lemma Receipt.of_approx {f : K → ℝ} (o : IsOpen U)
    (h : ∀ ε > 0, ∃ g, Receipt U g ∧ ∀ z, pt z ∈ U → |f z - g z| ≤ ε) :
    Receipt U f := by
  have reg : RegOn U f := by
    apply RegOn.of_approx
    intro p hp ε hε
    obtain ⟨g, hg, d⟩ := h ε hε
    refine ⟨g, hg.1.mono (Set.singleton_subset_iff.mpr hp), ?_⟩
    filter_upwards [(tendsto_pt_cn p).eventually (o.eventually_mem hp)] with z hz
    exact d z hz
  refine ⟨reg, reg.wpsh o (fun b hb t => ?_)⟩
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  obtain ⟨g, hg, d⟩ := h _ (half_pos hε)
  have a := (abs_le.mp (d _ (hb t.center.2))).2
  have m : |t.source (fun z => f z) - t.source (fun z => g z)| ≤ ε / 2 :=
    t.source.abs_sub_le (fun z => d _ (hb z.2))
  linarith [(abs_le.mp m).1, t.good (f := g) (fun x hx => hg.2 x (hb hx))]

omit [IsAlgClosed K] [CompleteSpace K] in
lemma Receipt.of_cover {f : K → ℝ} (h : ∀ x ∈ U, ∃ V, x ∈ V ∧ Receipt V f) :
    Receipt U f := by
  refine ⟨RegOn.of_cover ?_, ?_⟩
  · intro x hx
    obtain ⟨_, hx, h⟩ := h x hx
    exact ⟨_, hx, h.1⟩
  · intro x hx
    obtain ⟨_, hV, h⟩ := h x hx
    exact h.2 x hV

variable [NatTransferWorks.{0,0}]

section

variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}
  {A B : Row C} {T : Theater K S} {u : K → S A} {m : K → ℝ}

lemma Theater.Earnings.receipt {g : Gens S K} (h : Theater.Earnings V g u m)
    (o : IsOpen V) (j : On S V g) :
    Receipt V m := by
  refine ⟨h.fee, h.fee.wpsh o fun _ hb J => ?_⟩
  obtain ⟨P,k⟩ := (j.joint hb J).panel
  exact sub_nonneg.mp ((gap_nonneg ..).trans (h.earns hb J P k).2)

lemma Theater.Tender.receipt (h : T.Tender u m) (tv : T.Valid) : Receipt T.U m := by
  apply Receipt.of_cover
  intro x hx
  obtain ⟨V, o, xV, s, ob⟩ := h x hx
  refine ⟨V, xV, Receipt.of_approx o (fun ε hε => ?_)⟩
  obtain ⟨_, _, k, d⟩ := ob ε hε
  exact ⟨_, k.receipt o (tv.joint V o s), fun z hz => (d z hz).2.2⟩

omit [NatTransferWorks] [IsAlgClosed K] [CompleteSpace K] in
lemma Theater.Charge.passive (h : T.Charge u m) (b : S B) :
    T.Charge (fun z => S.mul (u z) b) m := by
  intro x hx
  obtain ⟨_, o, xv, s, ob⟩ := h x hx
  refine ⟨_, o, xv, s, fun ε hε => ?_⟩
  obtain ⟨_, _, _, p, n, f, d⟩ := ob ε hε
  exact ⟨_, _, _, p.mul (.const b), n.mul (.const b), f.mul (.const b), fun z hz => by
    simp only [← S.mul_inf_left, ← S.mul_sup_left, S.gap_mul_left]
    exact d z hz⟩

end

open BF

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
  {A B : Row (FB C)}

omit [NatTransferWorks] in
private lemma delta (f : Wire A B) (x x' : FB.system C A) {y y' : FB.system C B}
    (hy : y ≤ y') :
    rk (bring f x y) - rk (bring f x' y') ≤ A.dim / B.dim * gap x x' := by
  have g := gap_bring f x x' y y'
  rw [gap_eq_zero.mpr hy, add_zero] at g
  refine le_trans ?_ g
  rw [gap_eq]
  exact sub_le_sub (rk_strictMono.monotone le_sup_left) le_rfl

private lemma crop_test {Ω : Type} {J : JensenTest Ω}
    {g : Gens (FB.system C) Ω} (j : Joint J _ g)
    {a : Ω → Wire A B} (cast : CastMember J g a)
    {u : Ω → FB.system C A} {v : Ω → FB.system C B}
    {m : Ω → ℝ} (p : Theater.Earns J g u m)
    (pv : Signed J _ g .pos v) :
    let cost := fun t => rk (bring (a t) (u t) (v t)) + A.dim / B.dim * m t
    cost J.center ≤ J.source cost := by
  obtain ⟨P, h⟩ := j.panel
  obtain ⟨bu,L⟩ := p P h
  obtain ⟨_, b⟩ := cast.bounded
  have k := hasBound_bring _ (fun t => b t trivial) bu (pv.bounded j)
  have v1 := cast.laxTransfer h P.full P.sends bu (pv.bounded j)
  dsimp only
  rw [Mean.add, Mean.const_mul, ← (P.T.map B).rank k]
  refine le_trans ?_ (add_le_add (rk_strictMono.monotone v1) le_rfl)
  rw [← le_sub_iff_add_le, add_sub_assoc, ← sub_le_iff_le_add']
  refine (delta _ _ _ (pv.performs h).pos).trans ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left L (div_pos A.dim_pos B.dim_pos).le

private lemma crop_receipt {g : Gens (FB.system C) K}
    (o : IsOpen V) (j : On _ V g)
    {a : K → Wire A B} (cast : Player (pt ⁻¹' V) (fun _ => {z | MarkOn _ V g z}) a)
    {u : K → FB.system C A} {v : K → FB.system C B} {m}
    (p : Theater.Earnings V g u m) (pv : SignedOn _ V g .pos v) :
    Receipt V (fun t => rk (bring (a t) (u t) (v t)) + A.dim / B.dim * m t) := by
  have reg := (cast.regOn o (fun _ _ h => MarkOn.reg h) p.reg pv.reg).rank.add
    ((RegOn.const (A.dim / B.dim)).mul_real p.fee)
  exact ⟨reg, reg.wpsh o fun _ hb T => crop_test (j.joint hb T) (cast.castMember hb T)
    (p.earns hb T) (pv.signed hb T)⟩

namespace Theater

variable {T : Theater K (FB.system C)} {a : K → Wire A B}
  {u : K → FB.system C A} {m : K → ℝ} {v : K → FB.system C B}

omit [NatTransferWorks] [IsAlgClosed K] [CompleteSpace K] in
lemma Plays.padded_right (h : T.Plays a) (D : Row (FB C)) :
    T.Plays (fun z => pad (a z) D) :=
  Player.padded h D fun {_ _} i {_} hx =>
    MarkOn.act (MarkOn.mul hx (.const 0)) i

omit [NatTransferWorks] [IsAlgClosed K] [CompleteSpace K] in
lemma Plays.positive (h : T.Plays a) (tv : T.Valid)
    (p : T.Pos u) (q : T.Pos v) :
    T.Pos (fun z => bring (a z) (u z) (v z)) :=
  h.signedOn tv.isOpen p q

omit [NatTransferWorks] [IsAlgClosed K] [CompleteSpace K] in
lemma Plays.restrictTo (h : T.Plays a) (tv : T.Valid) (s : V ⊆ T.U) :
    Player (pt ⁻¹' V) (fun _ => {z | MarkOn _ V (T.gens V) z}) a :=
  h.pull id (fun _ hz => s hz)
    (fun _ _ hx => (MarkOn.mono hx s).of_le (tv.anti s))

lemma Plays.charged (h : T.Plays a) (tv : T.Valid)
    (p : T.Tender u m) (q : T.Pos v) :
    Receipt T.U (fun z => rk (bring (a z) (u z) (v z)) + A.dim / B.dim * m z) := by
  apply Receipt.of_cover
  intro x hx
  obtain ⟨V, o, xv, s, ob⟩ := p x hx
  have q' := (q.mono s).of_le (tv.anti s)
  refine ⟨V, xv, Receipt.of_approx o (fun ε hε => ?_)⟩
  let r := A.dim / B.dim
  have r0 : 0 < r := div_pos A.dim_pos B.dim_pos
  obtain ⟨_, _, p, d⟩ := ob (ε / 2 / r) (by positivity)
  refine ⟨_, crop_receipt o (tv.joint _ o s) (h.restrictTo tv s) p q',
    fun z hz => ?_⟩
  obtain ⟨d₁, d₂, d₃⟩ := d z hz
  rw [add_sub_add_comm, ← mul_sub]
  refine (abs_add_le ..).trans ?_
  have k : ∀ {a}, a ≤ ε / 2 / r → r * a ≤ ε / 2 := fun {_} => (le_div_iff₀' r0).mp
  nth_rw 1 [show ε = ε / 2 + ε / 2 by ring]
  rw [abs_mul, abs_of_pos r0]
  exact add_le_add (abs_sub_le_iff.mpr
    ⟨(delta _ _ _ le_rfl).trans (k d₂), (delta _ _ _ le_rfl).trans (k d₁)⟩) (k d₃)

end Theater

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
