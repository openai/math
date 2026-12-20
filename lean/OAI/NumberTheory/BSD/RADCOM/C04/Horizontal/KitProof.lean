module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Kit
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Fields
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Deck
import OAI.NumberTheory.BSD.RADCOM.LitMult.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Principal
import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Basic

/-!
# Geometric budget bounds for horizontal matrices
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.HFrame

open Filter Topology Budget AG Space CategoryTheory

variable {E : Curve} {A B : HMat ℕ} {s t : Finset ℕ}
variable {c d : ℝ} {X : Mold}

/-! ## Cost envelope -/

private def envelope (n : ℕ) (c : ℝ) (D : ℕ) (r : RP) :=
  kCost r n ^ D * archLoss r (Real.exp (c * D ^ 2))

private theorem envelope_mul (n m : ℕ) (c d : ℝ) (D : ℕ) (r : RP) :
    envelope (n*m) (c+d) D r = envelope n c D r * envelope m d D r := by
  rw [envelope, envelope, envelope, add_mul, Real.exp_add, archLoss_mul,
    kCost_mul, mul_pow, mul_mul_mul_comm]

private theorem pays {S : ℕ → Set KB} {n : ℕ} (hn : 0 < n)
    (h : ∀ᶠ D in divFilter, ∀ x ∈ S D, ∀ ⦃r⦄ (v : Abs r), v.abs x ≤ envelope n c D r) :
    Pays (c • Bill.atRP none) S := by
  let b : Bill :=
    { fn := fun r _ => Real.log (kCost r n)
      cofinite := RP.cofinite_iff.mpr ((kCost_cofinite hn).mono fun _ h _ => by rw [h, Real.log_one])
      field := ⟨⊥, fun _ _ _ _ => rfl⟩ }
  have hb : 0 ≤ b := fun _ _ => Real.log_nonneg (one_le_kCost _ hn)
  have tend : Tendsto (fun D : ℕ => b.deg / D) divFilter (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _ |>.mono_left divFilter.le_atTop
  intro ε he
  filter_upwards [divFilter.eventually_pos, tend.eventually (ge_mem_nhds he), h] with D hd he' h
  have hd' : (D : ℝ) ≠ 0 := by positivity
  refine ⟨(D : ℝ)⁻¹ • b, smul_nonneg (by positivity) hb, ?_, fun x hx r v => (h x hx v).trans ?_⟩
  · rw [Bill.deg_smul, ← div_eq_inv_mul]
    exact he'
  change _ ≤ Real.exp ((D : ℝ)^2 * (c * Bill.atRP none v + (D : ℝ)⁻¹ * Real.log (kCost r n)))
  rw [mul_add, Real.exp_add, mul_comm (Real.exp _), ← mul_assoc _ _ (Real.log _),
    show (D : ℝ)^2 * (D : ℝ)⁻¹ = D by field_simp, Real.exp_nat_mul,
    Real.exp_log (kCost_pos _ hn)]
  unfold envelope
  cases r <;> simp [Bill.atRP_apply, mul_comm c]

private theorem loss [FrameAPI] (E : Curve) (ha : A.PD s) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ D in divFilter, ∀ ⦃r⦄ (v : Abs r),
      (fr E A D).Loss v (E.dLine D A) (envelope n 0 D r) := by
  obtain ⟨C, _, H⟩ := frame_loss E ha
  obtain ⟨n, hn, hc⟩ := E.clip_le_kCost (Real.exp C)
  refine ⟨n, hn, H.mono fun D h r v => (h v).mono ?_⟩
  rw [envelope, zero_mul, Real.exp_zero, archLoss_one, mul_one,
    mul_comm C, Real.exp_nat_mul, Curve.clip_pow]
  exact pow_le_pow_left₀ (E.clip_pos r (Real.exp_pos _)).le (hc r) D

/-! ## Column estimates -/

private structure Clear (A : HMat ℕ) {ι : ℕ → Type} (x : ∀ D, ι D → E.world.Fn)
    (c : ℝ) : Prop where
  mem : ∀ᶠ D in divFilter, ∀ i, x D i ∈ (E.dLine D A).sects
  «over» : ∃ F : NF, ∀ᶠ D in divFilter, ∀ i, (x D i).Over F
  bound : ∃ n : ℕ, 0 < n ∧ ∀ᶠ D in divFilter, ∀ ⦃r⦄ (v : Abs r) i,
    (E.dLine D A).LE v (x D i) (envelope n c D r)

variable {ι κ : ℕ → Type} {x y : ∀ D, ι D → E.world.Fn}

private theorem Clear.reindex (hx : Clear A x c) (f : ∀ D, κ D → ι D) :
    Clear A (fun D i => x D (f D i)) c where
  mem := hx.mem.mono fun _ h _ => h _
  «over» := hx.over.imp fun _ h => h.mono fun _ h _ => h _
  bound := hx.bound.imp fun _ h => ⟨h.1, h.2.mono fun _ h _ v _ => h v _⟩

private theorem Clear.mul (hx : Clear A x c) (hy : Clear B y d) (hb : B.Allowed) :
    Clear (A+B) (fun D i => x D i * y D i) (c+d) where
  mem := by
    filter_upwards [hx.mem, hy.mem, E.eventually_dLine_add (A := A) hb] with D h h' e i
    rw [e]
    exact Line.mul_mem (h i) (h' i)
  «over» := by
    obtain ⟨F, h⟩ := hx.over
    obtain ⟨G, h'⟩ := hy.over
    exact ⟨F ⊔ G, (h.and h').mono fun _ h i =>
      ((h.1 i).mono le_sup_left).mul ((h.2 i).mono le_sup_right)⟩
  bound := by
    obtain ⟨n, hn, h⟩ := hx.bound
    obtain ⟨m, hm, h'⟩ := hy.bound
    refine ⟨n*m, mul_pos hn hm, ?_⟩
    filter_upwards [h, h', E.eventually_dLine_add (A := A) hb] with D h h' e r v i
    rw [e, envelope_mul]
    exact (h v i).mul (h' v i)

private theorem clear_mult (ι : ℕ → Type) {m : LitMult E} (hm : LitMult.Good A m c) :
    Clear A (fun D (_ : ι D) => m D) c where
  mem := hm.mem.mono fun _ h _ => h
  «over» := hm.over.imp fun _ h => h.mono fun _ h _ => h
  bound := by
    obtain ⟨n, hn, h⟩ := hm.bound
    refine ⟨n, hn, ?_⟩
    filter_upwards [h, divFilter.eventually_pos] with D h hd r v _
    apply (h v).mono
    exact mul_le_mul_of_nonneg_right
      (le_self_pow₀ (one_le_kCost _ hn) hd.ne') (archLoss_nonneg _ (Real.exp_nonneg _))

private theorem clear_sec [FrameAPI] (E : Curve) (ha : A.PD s) :
    Clear A (fun D => (fr E A D).sec) 0 where
  mem := (frame_for E ha).mono fun _ h => h.sec_mem
  «over» := ⟨iField, (frame_over E ha).mono fun _ h => h.sec_over⟩
  bound := (loss E ha).imp fun _ h => ⟨h.1, h.2.mono fun _ h _ v i => (h v).sec i⟩

private theorem cost_coord [FrameAPI] {x : (D : ℕ) → X.ix D → E.world.Fn}
    (ha : A.PD s) (hx : Clear A x c) :
    Cost (Y := sh E A) (X := X) (fun D => Matrix.of fun i j => (fr E A D).coord (x D j) i) c where
  based := by
    obtain ⟨F, h⟩ := hx.over
    refine ⟨iField ⊔ F, le_top, ?_⟩
    filter_upwards [hx.mem, h, frame_over E ha, frame_for E ha] with D xm xo fo hf
    rintro _ ⟨i, j, rfl⟩
    exact (fo.mono le_sup_left).coord_mem hf (xm j) ((xo j).mono le_sup_right) i
  pays := by
    obtain ⟨n, hn, h⟩ := loss E ha
    obtain ⟨m, hm, h'⟩ := hx.bound
    apply pays (mul_pos hn hm)
    filter_upwards [h, h', hx.mem] with D h h' xm
    rintro _ ⟨i, j, rfl⟩ r v
    simpa only [← envelope_mul, zero_add] using! (h v).coord (xm j) (h' v j) i

private theorem cost_mat [FrameAPI] {g : Op E} (hb : B.PD t)
    (hx : Clear B (fun D i => g D ((fr E A D).sec i)) c) :
    Cost (mat E A B g) c :=
  cost_coord hb hx

private theorem isometry [FrameAPI] {g : Op E} (ha : A.PD s) (hb : B.PD t)
    (run : Runs E A B g)
    (F : NF) (hi : iField ≤ F)
    (field : ∀ D, ∀ x : E.world.Fn, x.Over F → (g D x).Over F)
    (metric : ∀ᶠ D in divFilter, ∀ ⦃r⦄ (v : Abs r) x K,
      (E.dLine D A).LE v x K → (E.dLine D B).LE v (g D x) K) :
    Runs E A B g ∧ Cost (mat E A B g) 0 := by
  refine ⟨run, cost_mat hb ?_⟩
  have hs := clear_sec E ha
  refine ⟨?_, ⟨F, ?_⟩, ?_⟩
  · filter_upwards [run, hs.mem] with D h hm i
    exact h _ (hm i)
  · filter_upwards [frame_over E ha] with D h i
    exact field D _ ((h.sec_over i).mono hi)
  · obtain ⟨n, hn, h⟩ := hs.bound
    refine ⟨n, hn, ?_⟩
    filter_upwards [metric, h] with D hm h r v i
    exact hm v _ _ (h v i)

open Curve

public theorem kit [FrameAPI] [CubeLaw] : Kit where
  unit E := cost_coord (HMat.pd_empty.mpr rfl)
    (clear_mult _ (LitMult.Good.one (E := E)))
  proj E {s A} ha := by
    rw [← mat_id]
    exact cost_mat ha (clear_sec E ha)
  join E {s t A B} ha hb := by
    let ι := (sh E A * sh E B).ix
    have h := ((clear_sec E ha).reindex (κ := ι) fun _ ij => ij.1).mul
      ((clear_sec E hb).reindex fun _ ij => ij.2) hb.allowed
    rw [zero_add] at h
    exact cost_coord (ha.add_union hb) h
  mul {E s A B x c} ha hb hx := by
    constructor
    · filter_upwards [hx.mem, E.eventually_dLine_add (A := B-A) ha.allowed] with D xm h y hy
      rw [sub_add_cancel] at h
      rw [h]
      exact Line.mul_mem xm hy
    · have h := (clear_mult _ hx).mul (clear_sec E ha) ha.allowed
      rw [sub_add_cancel, add_zero] at h
      exact cost_mat hb h
  pull E {s t A P} ha hb hp := by
    have hd := ha.allowed.eventually_doubled_sq
    refine isometry ha hb ?_ iField le_rfl
      (fun _ _ => E.over_widthPull _ _ _ (fun _ => le_rfl) _ _) ?_
    · filter_upwards [hd] with D h _ hx
      rw [dLine, ← width_nsmul_pull]
      exact E.widthPull_mem kbI h hp hx
    · filter_upwards [hd] with D h r v x _ hx y
      rw [pull, dLine, ← width_nsmul_pull, wLine, E.size_widthPull kbI h hp]
      exact hx _
  deck E {s A u} ha hu := by
    obtain ⟨F, hF⟩ := E.exists_over_tuple_tors color hu
    obtain ⟨n, hn, hu⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hu
    have hd := HMat.eventually_lower_doubled ha.allowed.eventually_doubled_sq hn
    refine isometry ha ha ?_ (iField ⊔ F) le_sup_left
      (fun _ _ => E.over_deck _ _ (fun _ => le_sup_left) _ (hF.mono le_sup_right)) ?_
    · filter_upwards [hd] with D h _ hx
      exact E.deck_mem kbI hn h.standard hu hx
    · filter_upwards [hd] with D h r v x _ hx y
      rw [HFrame.deck, dLine, wLine, E.size_deck kbI hn h.standard hu]
      exact hx _

end OAI.NumberTheory.BSD.RADCOM.HFrame
