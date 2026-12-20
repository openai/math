module
public import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Loss
public import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Service
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Functor
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Sheet OAI.NumberTheory.HeckeWeil.AR Function

namespace Kernel

open scoped Classical
open C09 Filter

variable (s : Kit) [s.OfSky]
variable {I K : Type} [Fintype I] [Fintype K]

lemma bareVol_one : s.bareVol ((s.a : ℝ)⁻¹ • (1 : HMat K)) = 1 := by
  obtain ⟨_, S, _, h⟩ := Kit.OfSky.sky (s := s)
  have he : (s.a : ℝ)⁻¹ • (1 : HMat K) = wdiag s.a (fun _ => 1) := by
    ext i j : 2
    simp [wdiag, QMat.one_apply, QMat.diag_apply, ← Quaternion.coe_mul_eq_smul]
  rw [he, h.bareVol_eq]
  simpa using S.center_wdiag_zero (fun _ : K => 1)

lemma bareVol_cut_one {L : Type} [Fintype L] (e : L ↪ K) (l : L) :
    s.bareVol (((s.a : ℝ)⁻¹ • (1 : HMat K)).select e -
      (1 / (s.a : ℝ)) • HMat.diagId {l}) = 0 := by
  obtain ⟨_, S, _, h⟩ := Kit.OfSky.sky (s := s)
  rw [h.bareVol_eq]
  apply S.center_eq_zero (i := l)
  unfold widths
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  simp [HMat.diagonal, QMat.select_apply, QMat.diagId_apply]

variable [s.AtomLaw] [s.Calib]

omit [s.OfSky] [s.Calib] in
lemma trayArr_ker_le (d : Desk) (B : Solo I K) {l z : K → ℝ} (h : z ≤ l)
    (hw : ∀ k, l k ≤ (B.ind k).h) :
    (trayArr s d B l).ker ≤ (trayArr s d B z).ker := by
  let g := (d.board s).id * s.trayBetween B.atom 0 l 0 z
  have he : g ⊚ trayArr s d B l = trayArr s d B z := by
    unfold g trayArr
    rw [← Arr.comp_mul_comp (by simp) (by simp), s.trayProject_comp]
    · simp
    · exact fun k => Set.Ico_subset_Ico le_rfl (hw k)
    · exact fun k => Set.Ico_subset_Ico le_rfl (h k)
  rw [← he]
  exact Arr.ker_le_ker_comp ..

/-- Retain all slots not yet exited. -/
def rest (S : Finset K) : {k // k ∉ S} ↪ K := ⟨Subtype.val, Subtype.val_injective⟩

lemma tray_ker_sum
    {d : Desk} (f : I ↪ d.I) (B : Solo I K) (hd : d.P.base.PosDef)
    (v : K → ℕ) (r : K → ℝ) (hr : 0 ≤ r) {z : K → ℝ} (hz : r ≤ z)
    (hw : ∀ k, z k ≤ (B.ind k).h) (δ : ℝ)
    (hstep : ∀ (S : Finset K) (j : K), Step v S j →
      ∀ {L : Type} [Fintype L] (e : L ↪ K) (l : L),
      e l = j → (∀ k, k ∈ Set.range e ↔ k ∉ S) →
      s.bareVol ((B.res s.a (d.seen f)).select e -
        (r j / s.a) • HMat.diagId {l}) * ∏ k ∈ S, r k ≤ δ) :
    len (d.sectionCut s f B.atom ⊓ (trayArr s d B z).ker) ≤
      (Fintype.card K * δ) * len (d.core s) := by
  apply (len_mono (inf_le_inf le_rfl (trayArr_ker_le s d B hz hw))).trans
  refine (ker_sum s v (fun k => (B.ind k).h) r _ _ (fun _ => len (d.core s) * δ)
    (tray_typed s f B _) (by rw [trayArr_self, src_trayArr]) ?_).trans ?_
  · intro S j h
    let l : {k // k ∉ S} := ⟨j, h.fresh⟩
    have hk : Keep S j (rest S) l := ⟨rfl, fun k => k.2⟩
    apply (tray_loss_le s f B hd hk r (hr j) ((hz j).trans (hw j))).trans
    have he (k) : k ∈ Set.range (rest S) ↔ k ∉ S := by simp [rest]
    have hprod : ∏ k ∈ offRange (rest S), max (stage (fun i => (B.ind i).h) r S k) 0 =
        ∏ k ∈ S, r k := by
      apply Finset.prod_congr
      · ext k; simp [offRange, he]
      · intro k hk; rw [stage, ite_eq_left hk]; exact max_eq_left (hr k)
    rw [hprod, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hstep S j h _ l rfl he) (Cut.len_nonneg _)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc, mul_comm δ]

variable [s.PPLaw]

lemma unit_tray (B : Solo I K)
    {P : Pins I} {c : Ctx P} {X : HMat I}
    (w : c.Weighs X)
    (h : B.res s.a X = (s.a : ℝ)⁻¹ • 1)
    (hw : ∀ k, 1 ≤ (B.ind k).b) :
    let g := (c.board s).id * s.trayProject B.atom 0 1
    let U := (B.section s P).eval c
    U ⊓ g.ker = ⊥ ∧ g.map U = c.core s * (s.trayWindows B.atom 0 1).full := by
  rw [← s.tgt_trayProject]
  apply saturate_cylinder s _ (c.core_le s)
  · rw [B.eval_section, s.src_trayProject]
    exact tray_cyl s c.incl.anc B
  · rw [B.eval_section]
    refine (tray_ker_sum s c.incl.anc B w.pos (fun _ => 0) 1 (fun _ => zero_le_one)
      le_rfl (fun k => (hw k).trans (B.ind k).fits) 0 ?_).trans (by simp)
    intro S j _ L _ e l _ _
    rw [seen_eq w, h, Pi.one_apply, bareVol_cut_one, zero_mul]
  · rw [s.tgt_trayProject, B.len_section s w, h, bareVol_one,
      s.rk_trayWindows B.atom 0 1 (fun _ => zero_le_one)]
    · simp
    · exact fun k => by rw [Pi.zero_apply, sub_zero]; exact hw k

lemma prod_lengths {D : Type} [Fintype D] {n : ℕ} (hn : 0 < n)
    (a : ℕ) {p : ℝ} (hp : 0 < p) (S : Finset (D × Fin n)) :
    ∏ k ∈ S, Sweep.length a p k.2 ≤ (max 1 p ^ a) ^ Fintype.card D := by
  calc
    _ ≤ ∏ k ∈ S, Sweep.length a (max 1 p) k.2 :=
      Finset.prod_le_prod₀ (fun _ _ => (Sweep.length_pos ..).le)
        (fun _ _ => Sweep.length_mono a hp (le_max_right ..) _)
    _ ≤ ∏ k : D × Fin n, Sweep.length a (max 1 p) k.2 :=
      Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
        (fun _ _ => (Sweep.length_pos ..).le) (fun _ _ _ => Sweep.one_le_length a (le_max_left ..) _)
    _ = _ := by
      rw [Fintype.prod_prod_type]
      simp [Sweep.prod_length a hn (hp.trans_le (le_max_right 1 p))]

variable [Sweep.Service]

lemma eventually_len_tray {D : Type} [Fintype D] {C : HMat D} (hC : C.PosDef)
    {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in atTop, ∀ {I : Type} [Fintype I] (B : Solo I (D × Fin n))
    {P : Pins I} {c : Ctx P} {X : HMat I},
  c.Weighs X →
  B.res s.a X = repDiag s.a n C →
  |len ((B.section s P).eval c) - len (c.core s) * C.det ^ s.a| ≤
    ε * len (c.core s) := by
  filter_upwards [(Metric.tendsto_nhds.mp (s.sweepLaw.volume_rep hC)) ε hε] with n hn
  intro I _ B P c X w h
  rw [B.len_section s w, h, ← mul_sub, abs_mul, abs_of_nonneg (Cut.len_nonneg _), mul_comm ε]
  rw [Real.dist_eq] at hn
  exact mul_le_mul_of_nonneg_left hn.le (Cut.len_nonneg _)

lemma eventually_ker_tray {D : Type} [Fintype D] {C : HMat D} (hC : C.PosDef)
    {p : ℝ} (hp : 0 < p) (hd : ∀ i, C.diagonal i ≤ p)
    {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in atTop, ∀ {I : Type} [Fintype I] (B : Solo I (D × Fin n))
    {P : Pins I} {c : Ctx P} {X : HMat I} {l : D × Fin n → ℝ},
  c.Weighs X →
  B.res s.a X = repDiag s.a n C →
  (∀ k, Sweep.length s.a p k.2 ≤ l k) →
  (∀ k, l k ≤ (B.ind k).h) →
  len ((B.section s P).eval c ⊓
        ((c.board s).id * s.trayProject B.atom 0 l).ker) ≤
    ε * len (c.core s) := by
  let R := (max 1 p ^ s.a) ^ Fintype.card D
  let δ := ε / ((Fintype.card D + 1) * R)
  have hR : 0 < R := by unfold R; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_gt_atTop 0, s.sweepLaw.eventually_rep hC hp hd hδ] with n hn hb
  intro I _ B P c X l w h hl hw
  rw [B.eval_section]
  let v (j : D × Fin n) := j.2.val
  let r (j : D × Fin n) := Sweep.length s.a p j.2
  have hr : ∀ j, 0 ≤ r j := fun _ => (Sweep.length_pos ..).le
  refine (tray_ker_sum s c.incl.anc B w.pos v r hr hl hw ((δ / n) * R) ?_).trans ?_
  · rintro S ⟨q,i⟩ hs L _ e k hk he
    rw [seen_eq w, h]
    apply mul_le_mul _ (prod_lengths hn _ hp S) (Finset.prod_nonneg (fun _ _ => hr _)) (by positivity)
    apply hb q i e k hk
    intro j
    rw [he]
    constructor
    · exact hs.after (q,j)
    · intro hji hs'
      have : i ≤ j := hs.before _ hs'
      cases this.antisymm hji
      exact hs.fresh hs'
  · apply mul_le_mul_of_nonneg_right _ (Cut.len_nonneg _)
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    calc
      _ = (Fintype.card D * R) * δ := by field_simp
      _ ≤ ((Fintype.card D + 1) * R) * δ := by gcongr; linarith
      _ = ε := mul_div_cancel₀ _ (by positivity)

end Kernel

end OAI.NumberTheory.BSD.RADCOM.C10
