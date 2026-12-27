module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.JImpl.Fourier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.JImpl.Wheel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Soft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ProductCost


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

noncomputable section

namespace BSD.P3.Jensen.JImpl

open Vol

open Vol.Ban Filter
open scoped ENNReal Topology

set_option autoImplicit false

variable {P : Probe}

variable [P.Saturated] {m n t : ℕ}

section shift
variable (X Y : Ban ℂ P)

/-- Right shift by k, truncated. -/
def slide (m k : ℕ) : copies X (Fin m) ⟶ copies X (Fin m) :=
  liftPi fun j ↦ if h : k ≤ j.val then π _ ⟨j.val - k, by omega⟩ else 0

lemma ocost_slide (m k : ℕ) : ocost (slide X m k) 0 = 0 := by
  rw [slide, ocost_liftPi_eq_zero]
  intro i
  split <;> simp

omit [P.Saturated] in
@[reassoc]
lemma slide_entry (k : ℕ) (i j : Fin m) :
    ι _ i ≫ slide X _ k ≫ π _ j = if i.val + k = j.val then 𝟙 X else 0 := by
  rw [slide, liftPi_π]
  split
  · rw [ι_π]
    split
    · subst i; rw [_root_.ite_eq_left, eqToHom_refl]; simp; omega
    · rw [_root_.ite_eq_right]; intro hi; rename_i hne; apply hne; ext; simp; omega
  · rw [_root_.ite_eq_right (by omega), Limits.comp_zero]

namespace Grid
variable (S : Grid m n t)

/-- Cyclic shift by k via diagonalization. -/
def cyc (k : ℕ) : copies X (Fin m) ⟶ copies X (Fin m) :=
  (S.U X).hom ≫ mapPi (fun j ↦ sample S.u j.2 ^ k • 𝟙 X) ≫ (S.U X).inv

/-- In fact the cyclic shift has no log loss: each output row
is a single coordinate, with the phase factor from wrapping around. -/
lemma ocost_cyc (k : ℕ) : ocost (S.cyc X k) 0 = 0 := by
  rw [← liftPi_eta (S.cyc X k), ocost_liftPi_eq_zero]
  intro p
  obtain ⟨⟨b,j⟩,rfl⟩ := S.e.surjective p
  have : NeZero n := ⟨S.pos.ne'⟩
  let i : Fin n := j - (Fin.ofNat n k)
  let q := (i.val + k) / n
  have hj : j.val = (i.val + k) % n := by
    simpa [Fin.val_add, Nat.add_mod] using
      congrArg Fin.val (show j = i + (Fin.ofNat n k) by exact (sub_add_cancel j (Fin.ofNat n k)).symm)
  have eq : i.val + k = j.val + n * q := by rw [hj]; exact (Nat.mod_add_div ..).symm
  let c := (S.u ^ n) ^ q
  have mul (v : Fin n) :
      (sample S.u v ^ j.val)⁻¹ * sample S.u v ^ k =
        c * (sample S.u v ^ i.val)⁻¹ := by
    field_simp [S.sample_ne]
    rw [mul_comm, ← pow_add, eq, pow_add, pow_mul, S.sample_pow]
  have e : S.cyc X k ≫ π _ (S.e (b,j)) = c • π _ (S.e (b,i)) := by
    rw [← cancel_epi (S.U X).inv]
    simp only [cyc,Category.assoc,Iso.inv_hom_id_assoc,Linear.comp_smul]
    refine pi_ext' fun v ↦ ?_
    simp [U, act_entry, back]
    split
    · simp [smul_smul]
      congr 1
      linear_combination mul v.2 / n
    · simp
  rw [e]
  exact nonpos_iff_eq_zero.mp ((ocost_smul _ _ (s := 0) (by simp [c,S.norm_u])).trans
    (ocost_π ..).le)

omit [P.Saturated] in
lemma agree (k : ℕ) (i : Fin m) (h : (S.e.symm i).2.val + k < n) :
    ι _ i ≫ S.cyc X k = ι _ i ≫ slide X _ k := by
  obtain ⟨⟨b,v⟩,rfl⟩ := S.e.surjective i
  rw [Equiv.symm_apply_apply] at h
  let w : Fin n := ⟨v.val + k, h⟩
  have val : (S.e (b,v)).val + k = (S.e (b,w)).val := by simp [w, S.val_e]; omega
  trans ι (fun _ ↦ X) (S.e (b,w))
  · rw [← cancel_mono (S.U X).hom]
    apply pi_ext
    intro j
    simp [cyc, S.U_entry]
    simp [mat, w, pow_add, smul_smul, mul_comm]
  · refine pi_ext fun j ↦ ?_
    rw [Category.assoc, slide_entry, val]
    by_cases hj : S.e (b,w) = j
    · subst j; simp
    · rw [_root_.ite_eq_right (by omega), ι_π_ne _ hj]

private lemma last_sum (k : ℕ) (a : ℝ≥0∞) :
    (∑ j : Fin n, if j.val + k < n then 0 else a) ≤ k * a := by
  simp_rw [show ∀ j, (if j + k < n then 0 else a) =
      (if n-k ≤ j then a else 0) from fun j ↦ by split_ifs <;> first | rfl | omega]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if n-k ≤ j then a else 0), ← Finset.sum_filter]
  rw [show (Finset.range n).filter (n-k ≤ ·) = Finset.Ico (n-k) n from by ext; simp [and_comm]]
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  gcongr
  omega

lemma edge_cost (k : ℕ) (f : X ⟶ Y) (a : ℝ)
    (s : copies Y (Fin m) ⟶ copies Y (Fin m)) (hs : ocost s 0 = 0)
    (hag : ∀ i, (S.e.symm i).2.val + k < n → ι _ i ≫ s = ι _ i ≫ slide Y m k) :
    ocost (mapPi (fun _ ↦ f) ≫ (s - slide Y m k)) a ≤
      t * (k * ocost f (a - 1)) := by
  let g (i : Fin m) := if (S.e.symm i).2.val + k < n then 0 else f
  let D := s - slide Y m k
  have e : mapPi (fun _ ↦ f) ≫ D = mapPi g ≫ D := by
    refine pi_ext' fun i ↦ ?_
    rw [ι_mapPi_assoc, ι_mapPi_assoc]
    dsimp [g, D]
    split
    · rw [Preadditive.comp_sub, hag i (by assumption), sub_self]
      simp
    · rfl
  have hd : ocost D 1 = 0 := by
    unfold D
    rw [← nonpos_iff_eq_zero, sub_eq_add_neg]
    refine (ocost_add' ..).trans ?_
    rw [sub_self, ocost_neg, hs, ocost_slide, zero_add]
  rw [e]
  generalize hb : a - 1 = b
  rw [show a = b + 1 by linarith]
  refine (ocost_comp ..).trans ?_
  rw [hd, add_zero, ocost_mapPi, ← S.e.sum_comp, Fintype.sum_prod_type]
  simp [g]
  gcongr
  apply le_trans _ (last_sum (n := n) k _)
  exact Finset.sum_le_sum fun i _ ↦ by split <;> simp

end Grid
end shift

variable {X Y : Ban ℂ P}

lemma ocost_hasSum_rec {f : ℕ → (X ⟶ Y)} {s} (h : HasSum f s) (a : ℝ) :
    ocost s a ≤ ∑' k, ocost (f k) (a - 2 - 2*Real.log (k+1)) :=
  ocost_le_of_tendsto h (show a-2+1 < a by linarith)
    (.of_forall fun t => (ocost_sum _ _ _ (ArcCat.recurrence_budget _ _)).trans
      (ENNReal.sum_le_tsum t))

/-- The cost series on the disk, with two multiplicities: all coefficients,
and boundary crossings. -/
def bill (f : Wheel X Y) (a : ℝ) := ∑' k, ocost (f.series k) (-a - 2*Real.log (k+1) - 4)

def edge (f : Wheel X Y) (a : ℝ) := ∑' k : ℕ, (k : ℝ≥0∞) * ocost (f.series k) (-a - 2*Real.log (k+1) - 4)

abbrev cut (f : Wheel X Y) (m : ℕ) : copies X (Fin m) ⟶ copies Y (Fin m) :=
  (jet m).map f.series

lemma sum_entry {I J : Type} [Fintype I] [Fintype J] {A B : Ban ℂ P}
    {f : ℕ → (copies A I ⟶ copies B J)} {g : copies A I ⟶ copies B J}
    (h : ∀ i j, HasSum (fun k ↦ ι _ i ≫ f k ≫ π _ j) (ι (fun _ ↦ A) i ≫ g ≫ π (fun _ ↦ B) j)) :
    HasSum f g := by
  have e (a : copies A I ⟶ copies B J) :
      a = ∑ i, π (fun _ ↦ A) i ≫ ∑ j, (ι (fun _ ↦ A) i ≫ a ≫ π (fun _ ↦ B) j) ≫ ι (fun _ ↦ B) j := by
    simp [← Preadditive.comp_sum, pi_total]
    rw [← Category.id_comp a]
    conv_lhs => rw [← pi_total]
    simp [Preadditive.sum_comp]
  unfold HasSum
  rw [e g]
  simp_rw [show (fun s : Finset ℕ ↦ ∑ k ∈ s, f k) = _ from
    funext fun s ↦ e (∑ k ∈ s, f k)]
  refine tendsto_finsetSum _ fun i _ ↦ tendsto_cost_comp tendsto_const_nhds
    (tendsto_finsetSum _ fun j _ ↦ tendsto_cost_comp ?_ tendsto_const_nhds)
  simp_rw [Preadditive.sum_comp, Preadditive.comp_sum]
  exact h i j

lemma sum_cut (f : Wheel X Y) (m : ℕ) :
    HasSum (fun k ↦ mapPi (fun _ ↦ f.series k) ≫ slide Y m k)
      (cut f m) := by
  refine sum_entry fun i j ↦ ?_
  simp only [Category.assoc, ι_mapPi_assoc, slide_entry]
  erw [ι_jet_π]
  convert hasSum_single (j.val - i.val) ?_
  · unfold toe
    split_ifs <;> first | omega | simp
  · intro k hk
    rw [_root_.ite_eq_right (by omega), Limits.comp_zero]

lemma ocost_cut (f : Wheel X Y) (m : ℕ) (a : ℝ) :
    ocost (cut f m) (-a) ≤ m * bill f a := by
  refine (ocost_hasSum_rec (sum_cut f m) _).trans ?_
  rw [bill, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k ↦ ?_
  rw [← add_zero (-a - 2 - 2*Real.log (k+1))]
  refine (ocost_comp ..).trans ?_
  rw [ocost_slide, add_zero, ocost_mapPi, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul' le_rfl (ocost_mono _ (by linarith))

namespace Grid
variable (S : Grid m n t)

def diag (f : Wheel X Y) : copies X (Fin t × Fin n) ⟶ copies Y (Fin t × Fin n) :=
  mapPi (fun j ↦ val f (sample S.u j.2))

/-- Cyclic blocks differential in monomial coordinates. -/
def loop (f : Wheel X Y) : copies X (Fin m) ⟶ copies Y (Fin m) :=
  (S.U _).hom ≫ S.diag f ≫ (S.U _).inv

lemma sum_loop (f : Wheel X Y) :
    HasSum (fun k ↦ mapPi (fun _ ↦ f.series k) ≫ S.cyc Y k) (S.loop f) := by
  simp_rw [cyc, U_natural_assoc, ← Category.assoc (mapPi _) (mapPi _) _,
    ← mapPi_comp, Linear.comp_smul, Category.comp_id]
  simp_rw [loop, HasSum, ← Preadditive.comp_sum, ← Preadditive.sum_comp]
  refine tendsto_cost_comp tendsto_const_nhds (tendsto_cost_comp ?_ tendsto_const_nhds)
  exact sum_entry fun i j ↦ by
    by_cases h : i = j
    · subst j
      simpa only [diag, mapPi_π, ι_π_self_assoc] using! f.agrees (sample S.u i.2) (by simp)
    · simp [diag, h]

lemma compare_shift
    (s : ℕ → (copies Y (Fin m) ⟶ copies Y (Fin m)))
    (hs : ∀ k, ocost (s k) 0 = 0)
    (hag : ∀ k i, (S.e.symm i).2.val + k < n → ι _ i ≫ s k = ι _ i ≫ slide Y m k)
    (f : Wheel X Y) (g : copies X (Fin m) ⟶ copies Y (Fin m))
    (hg : HasSum (fun k ↦ mapPi (fun _ ↦ f.series k) ≫ s k) g)
    (a : ℝ) :
    ocost (g - cut f m) (-a) ≤ t * edge f a := by
  refine (ocost_hasSum_rec (hg.sub (sum_cut f m)) _).trans ?_
  rw [edge, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k ↦ ?_
  rw [← Preadditive.comp_sub]
  exact (edge_cost X Y S k _ _ _ (hs k) (hag k)).trans
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl (ocost_mono _ (by linarith))))

lemma compare (f : Wheel X Y) (a : ℝ) :
    ocost (S.loop f - cut f m) (-a) ≤ t * edge f a :=
  S.compare_shift _ (S.ocost_cyc Y) (S.agree Y) _ _ (S.sum_loop f) _

end Grid

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

lemma bill_bound {f : Wheel X Y} (hf : PV.Marked f.series) :
    ∃ q : Growth, ∀ a : ℝ, 0 ≤ a → bill f a ≤ ENNReal.ofReal (q a) := by
  obtain ⟨p,hp⟩ := hf.recurs
  refine ⟨p.comp (Growth.id+Growth.const 4), fun a ha => ?_⟩
  simp [ha]
  convert hp (a+4) (by positivity) using 1
  unfold bill; ring_nf

def Edge (f : Wheel X Y) (p : Growth) : Prop :=
  ∀ a : ℝ, 0 ≤ a → edge f a ≤ ENNReal.ofReal (p a)

lemma edge_le {f : Wheel X Y} {b : Series X Y} (h : ∀ k, k ≠ 0 → b k = f.series k)
    (t : ℝ) :
    edge f t ≤ ∑' k : ℕ, (k+1:ℝ≥0∞) * ocost (b k) (-(t+4) - 2*Real.log (k+1)) := by
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases hk : k = 0
  · simp [hk]
  · rw [h k hk]
    exact mul_le_mul' le_self_add (ocost_mono _ (by linarith))

lemma edge_of {f : Wheel X Y} {b : Series X Y} (hb : PV.Marked b)
    (h : ∀ k, k ≠ 0 → b k = f.series k) : ∃ p, Edge f p := by
  obtain ⟨p,hp⟩ := hb
  refine ⟨p.comp (Growth.id+Growth.const 4), fun a ha => ?_⟩
  simp [ha]
  exact (edge_le h _).trans (hp _ (by positivity))

variable {f : Wheel X Y} {p : Growth}

lemma scale_smaller (r : ℝ) (k : ℕ) (a : ℝ) :
    ocost ((scale f r).series k) a ≤ ocost (f.series k) a := by
  rw [scale_series]
  refine ocost_smul _ _ ?_
  simp
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) (clip_le r))

lemma Edge.scale (h : Edge f p) (r : ℝ) : Edge (scale f r) p :=
  fun _ ha ↦ (ENNReal.tsum_le_tsum fun k ↦ mul_le_mul' le_rfl (scale_smaller r k _)).trans
    (h _ ha)

lemma edge_small (h : Edge f p) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun r ↦ edge (scale f r) a) (𝓝 0) (𝓝 0) := by
  refine tendsto_tsum_zero ?_ ((h a ha).trans_lt ENNReal.ofReal_lt_top).ne ?_
  · intro i
    by_cases hi : i = 0
    · simp [hi]
    have hlim : Tendsto (fun r ↦ (scale f r).series i) (𝓝 0) (𝓝 0) := by
      simp_rw [scale_series]
      have ht : Tendsto clip (𝓝 0) (𝓝 0) := by
        refine tendsto_id.congr' ?_
        filter_upwards [show ∀ᶠ r in 𝓝 (0:ℝ), |r| ≤ 1 from
          continuous_abs.continuousAt (ge_mem_nhds (by simp))] with r hr
        simp [clip,hr]
      simpa [hi, Function.comp_def] using (((Complex.continuous_ofReal.tendsto 0).comp ht).pow i).smul
        (tendsto_const_nhds (x := f.series i))
    simpa using ENNReal.Tendsto.const_mul (a := i)
      (tendsto_iff_ocost.mp hlim (-a-2*Real.log (i+1)-4)) (.inr (by simp))
  · exact .of_forall fun r i => mul_le_mul' le_rfl (scale_smaller r i _)

end BSD.P3.Jensen.JImpl

end
end OAI.NumberTheory.BirchSwinnertonDyer
