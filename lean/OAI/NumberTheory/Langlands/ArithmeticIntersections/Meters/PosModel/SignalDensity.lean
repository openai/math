module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PosModel.MotionSignal
public import OAI.NumberTheory.Langlands.Digit.RowAPI
import OAI.NumberTheory.Langlands.Digit.MovesBound
import OAI.NumberTheory.Langlands.Study.StudyWittModule

/-! # Positive twists approximated by sensors -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PosModel

open Digit Jensen BLine Set
variable {p : Nat.Primes} {D : ALab finiteKit} [PPower p D]
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
variable {C : Ac.{0}} [Tensor C] [Rows C] {T : LMS C}
variable {M : PosModel p T} {w : ℝ} {g : Rack.Gens T (Tilt p (Cp p))}
local notation "Gr" => Tilt p (Cp p)

variable {e : ℝ → Tilt p (Cp p) → DA p D ≃ₗ[AinfC p] DA p D}

omit [PPower p D] in
lemma signal_twist (he : IsoOn S V e) :
    ∃ c : Set ℝ, c.Finite ∧ ∀ B (rs : List (Digit.Row p D)),
      (∀ r ∈ rs, Profile (-logP p) 0 B c r.depth) →
      ∃ ts : List (SensorRow D S V), ∀ z,
        twist (fun u => e u z) (rows rs) = signal ts z := by
  obtain ⟨c,hc,heq⟩ := he.step
  refine ⟨c,hc,?_⟩
  intro B rs hrs
  have : ∀ r : Digit.Row p D, ∃ v ∈ slit p, r ∈ rs → ∀ u,
      0 < r.depth u → e v = e u := by
    intro r
    have h0 : (0 : ℝ) ∈ slit p := ⟨neg_lt_zero.mpr (logP_pos p), le_rfl⟩
    by_cases hr : r ∈ rs
    · obtain ⟨_, _, hs1,hs2⟩ := (hrs r hr).support
      have hs : Function.support r.depth ⊆ slit p :=
        hs2.trans (hs1.trans Ioo_subset_Ioc_self)
      by_cases hn : (Function.support r.depth).Nonempty
      · obtain ⟨v,hv⟩ := hn
        exact ⟨v,hs hv,fun _ u hu =>
          heq (hs hv) (hs hu.ne') ((hrs r hr).localized v hv u hu.ne')⟩
      · exact ⟨0,h0,fun _ u hu => (hn ⟨u,hu.ne'⟩).elim⟩
    · exact ⟨0,h0,fun h => (hr h).elim⟩
  choose v hv hve using this
  let ts := rs.attach.map fun r => show SensorRow D S V from
    { k := r.val.k
      f := fun z => r.val.f ∘ₗ (e (v r.val) z).toLinearMap
      reg := fun x => (he.reg _ (hv r.val) x).map _
      depth := r.val.depth
      nonneg := (hrs _ r.property).nonneg
      lip := (hrs _ r.property).lip
      support := (hrs _ r.property).support }
  refine ⟨ts, fun z => ?_⟩
  have hm : ts.map (·.atPoint z) = rs.map (fun r => r.comp (e (v r) z).toLinearMap) := by
    rw [List.map_map]
    symm
    exact List.attach_map_val.symm
  rw [signal, hm]
  funext u
  exact twist_rows _ _ (fun r hr h => by rw [hve _ hr u h])

variable [RowAPI] {X Y : DShell p D}

lemma dSq_twist (e : ℝ → DA p D ≃ₗ[AinfC p] DA p D)
    (hX : IsShell X) (hY : IsShell Y) :
    (physical p D).dSq (twist e X) (twist e Y) = (physical p D).dSq X Y := by
  unfold Geometry.dSq
  congr 2
  funext t
  change gapOn (delta t _) _ _ _ + gapOn (delta t _) _ _ _ = _
  rw [← twist_delta, ← twist_delta, gapOn_twist _ (hX.delta _) hY, gapOn_twist _ (hY.delta _) hX]
  rfl

lemma Positive.twist (hX : Positive X) {e : ℝ → DA p D ≃ₗ[AinfC p] DA p D}
    (he : StepOn e (slit p)) : Positive (Digit.twist e X) := by
  refine ⟨hX.1.twist he, fun u hu => ?_⟩
  exact (Submodule.comap_mono (hX.2 u hu)).trans_eq (comap_std_equiv (e u))

omit [RowAPI] [PPower p D] in
lemma Positive.depth (hX : Positive X) :
    ∃ q : ℚ, 0 < q ∧ BDepth 0 (q * logP p) X (-logP p) 0 := by
  obtain ⟨_,k,h⟩ := bounded_iff_bDepth.mp hX.1.bounded
  obtain ⟨q,hq⟩ := exists_lt_depth p (max k 0)
  have hp := lt_of_le_of_lt (le_max_right ..) hq
  have : (0 : ℝ) < q := pos_of_mul_pos_left hp (logP_pos _).le
  exact ⟨q, by exact_mod_cast this, fun _ hu => between_std_iff.mpr
    ⟨(shift_anti ((le_max_left ..).trans hq.le)).trans (h hu).1, hX.2 _ hu⟩⟩

lemma Renders.approx_twist (hr : M.Renders S V g) (hM : M.Valid w)
    (hX : Positive X) (he : IsoOn S V e) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, MarkOn T V g x ∧ ∀ z, dist (x z) (M.read D (twist (fun u => e u z) X)) < ε := by
  obtain ⟨q,hq,hb⟩ := hX.depth
  obtain ⟨c,hc,hct⟩ := signal_twist he
  let k : ℝ := q * logP p
  have hk : 0 < k := mul_pos (by exact_mod_cast hq) (logP_pos _)
  have hw := hM.nonneg
  obtain ⟨n,hn⟩ := PPower.exists_kill (p := p) (D := D)
  obtain ⟨rs,hrs,ha⟩ := RowFacts.dense hn hq.le hX.1 hb hc
    (show 0 < ε^2 / ((w+1) * (2*k)) by positivity)
  obtain ⟨ts,ht⟩ := hct k rs (fun _ h => (hrs _ h).2)
  have hy : IsShell (rows rs) := rows_shell (fun _ h => (hrs _ h).2.row_shell)
  have hyb : BDepth 0 k (rows rs) (-logP p) 0 :=
    fun _ _ => rows_between hk.le (fun _ h => (hrs _ h).2.bound _)
  let σ := physical p D
  have hxw : σ.Window 0 k X := by
    simpa using (hb.betweenOn le_rfl hk.le).window hX.1
  have hyw : σ.Window 0 k (rows rs) := by
    simpa using (hyb.betweenOn le_rfl hk.le).window hy
  refine ⟨_,hr D ts ⟨σ.cost (rows rs), ?_⟩ ⟨σ.dSq (rows rs) σ.std, ?_⟩, ?_⟩
  · intro z
    rw [← ht]
    exact cost_twist _ hy
  · intro z
    rw [← ht]
    simpa only [twist_std] using! dSq_twist (fun u => e u z) hy isShellOn_std
  intro z
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  rw [hM.dist_sq D (signal_positive ..) (hX.twist (he.step_at z)), ← ht, dSq_twist _ hy hX.1]
  calc
    _ ≤ (w+1) * (2 * (k-0) * σ.rank (rows rs) X) :=
      mul_le_mul (by linarith) (hyw.dSq_upper hxw hk.le) (σ.dSq_nonneg hy hX.1) (by positivity)
    _ < ε ^ 2 := by
      rw [sub_zero, ← mul_assoc, mul_comm]
      exact (lt_div_iff₀ (by positivity : 0 < (w+1) * (2*k))).mp ha

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PosModel
