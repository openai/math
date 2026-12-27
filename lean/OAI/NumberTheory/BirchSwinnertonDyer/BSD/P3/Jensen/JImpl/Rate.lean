module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.JImpl.Envelope

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.JImpl

open Vol Ban Det _root_.CategoryTheory CategoryTheory Filter
open scoped ENNReal Topology

variable {P : Probe} [P.Saturated] {X Y : Ban ℂ P}

/-! ## Superadditivity -/

namespace Slots

open Probe Probe.RAb in
theorem lower {U V : Ban ℂ P}
    (f : X.prod Y ⟶ U) (p : U ⟶ V) (g : X ⟶ V)
    (he : Ban.fst _ _ ≫ g = f ≫ p) (hp : ocost p 0 = 0) (t : ℝ) :
    ocost g t + ocost (inr _ _ ≫ f) t ≤ ocost f t := by
  rw [ocost_preimage, ocost_preimage, ocost_preimage]
  refine le_trans (add_le_add (h_anti_right _ ?_) le_rfl)
    (h_lower (X.ball 1) (Y.ball 1) ((U.ball (Real.exp t)).preimage f.hom))
  rw [Part.image_le_iff_le_preimage, ← Part.preimage_comp]
  change _ ≤ Part.preimage _ (Ban.fst X Y ≫ g).hom
  rw [he, Ban.comp_hom, Part.preimage_comp]
  apply Part.preimage_mono
  rw [← Part.image_le_iff_le_preimage]
  simpa using (ocost_scaled_eq_zero_iff (Real.exp_pos t)).mp hp

variable (X) (m n : ℕ)

def front : copies X (Fin (m+n)) ⟶ copies X (Fin m) := liftPi fun i ↦ π _ (i.castAdd n)

def rear : copies X (Fin (m+n)) ⟶ copies X (Fin n) := liftPi fun i ↦ π _ (i.natAdd m)

def paste : (copies X (Fin m)).prod (copies X (Fin n)) ⟶ copies X (Fin (m+n)) :=
  liftPi (Fin.append (fun i ↦ fst _ _ ≫ π _ i) (fun i ↦ snd _ _ ≫ π _ i))

def embed : copies X (Fin n) ⟶ copies X (Fin (m+n)) := inr _ _ ≫ paste _ _ _

omit [P.Saturated] in
lemma pf : paste X m n ≫ front X m n = fst _ _ :=
  pi_ext fun i ↦ by simp [front,paste]

omit [P.Saturated] in
lemma er : embed X m n ≫ rear X m n = 𝟙 _ :=
  pi_ext fun i ↦ by simp [rear,paste,embed]

lemma front_cost : ocost (front X m n) 0 = 0 :=
  ocost_liftPi_eq_zero.mpr fun _ ↦ ocost_π _ _

lemma rear_cost : ocost (rear X m n) 0 = 0 :=
  ocost_liftPi_eq_zero.mpr fun _ ↦ ocost_π _ _

lemma paste_cost : ocost (paste X m n) 0 = 0 :=
  ocost_liftPi_eq_zero.mpr (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))

omit [P.Saturated] in
lemma ι_front (i : Fin m) :
    ι _ (i.castAdd n) ≫ front X m n = ι (fun _ ↦ X) i :=
  pi_ext fun j ↦ by
    by_cases h : i = j
    · subst j; simp [front]
    · simp [front,h]

omit [P.Saturated] in
lemma ι_front' (i : Fin n) :
    ι _ (i.natAdd m) ≫ front X m n = 0 :=
  pi_ext fun j ↦ by simp [front,show i.natAdd m ≠ j.castAdd n by simp [Fin.ext_iff]; omega]

omit [P.Saturated] in
lemma ι_embed (i : Fin n) :
    ι _ i ≫ embed X m n = ι (fun _ ↦ X) (i.natAdd m) := by
  refine pi_ext (Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_))
  · simp [embed,paste, show i.natAdd m ≠ j.castAdd n by simp [Fin.ext_iff]; omega]
  · by_cases h : i = j
    · subst j; simp [embed,paste]
    · simp [embed,paste,h]

variable {X} (f : Wheel X Y)

lemma cut_front : cut f (m+n) ≫ front Y m n = front X m n ≫ cut f m := by
  refine pi_ext' (Fin.addCases (fun i ↦ pi_ext fun j ↦ ?_) (fun i ↦ pi_ext fun j ↦ ?_))
  · rw [← Category.assoc _ (front X ..), ι_front]
    simp only [Category.assoc,front,liftPi_π]
    erw [ι_jet_π, ι_jet_π]; rfl
  · rw [← Category.assoc _ (front X ..), ι_front']
    simp only [Category.assoc,front,liftPi_π]
    erw [ι_jet_π]
    simp [toe,show ¬ i.natAdd m ≤ j.castAdd n by change ¬ m + i.val ≤ j.val; omega]

lemma embed_cut : embed X m n ≫ cut f (m+n) = cut f n ≫ embed Y m n := by
  refine pi_ext' fun i ↦ ?_
  rw [← Category.assoc, ι_embed]
  refine pi_ext (Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_))
  · simp only [Category.assoc,embed,paste,liftPi_π]
    erw [ι_jet_π]
    simp [toe,show ¬ i.natAdd m ≤ j.castAdd n by change ¬ m + i.val ≤ j.val; omega]
  · simp only [Category.assoc,embed,paste,liftPi_π]
    simp
    erw [ι_jet_π, ι_jet_π]; simp [toe,Nat.add_sub_add_left]

/-- Project to the front block; over zero, test on the second block. -/
theorem superadditive (hi : ∀ n, IsIso (cut f n)) (t : ℝ) :
    liftCost (cut f m) t + liftCost (cut f n) t ≤ liftCost (cut f (m+n)) t := by
  let g := paste Y m n ≫ inv (cut f (m+n))
  have gf : fst _ _ ≫ inv (cut f m) = g ≫ front X m n := by
    rw [← cancel_mono (cut f m), Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      Category.assoc, ← cut_front]
    simp [g,pf]
  have rg : inr _ _ ≫ g = inv (cut f n) ≫ embed X m n := by
    rw [← cancel_mono (cut f (m+n)), Category.assoc _ (embed ..), embed_cut]
    simp [g,embed]
  rw [liftCost_iso, liftCost_iso, liftCost_iso]
  refine le_trans ?_ ((lower _ _ _ gf (front_cost ..) t).trans ?_)
  · refine add_le_add le_rfl ?_
    have h := ocost_comp (inr _ _ ≫ g) (rear X m n) t 0
    rwa [rear_cost,add_zero,add_zero,rg,Category.assoc,er,Category.comp_id, ← rg] at h
  · simpa [g,paste_cost] using ocost_comp (paste Y m n) (inv (cut f (m+n))) 0 t

end Slots

/-- Fekete in `ℝ≥0∞`. -/
lemma per_slot {a : ℕ → ℝ≥0∞} (add : ∀ m n, a m + a n ≤ a (m+n)) :
    Tendsto (fun n ↦ a n / n) atTop (𝓝 (⨆ n, ⨆ _ : 0 < n, a n / n)) := by
  refine tendsto_order.mpr ⟨fun x h ↦ ?_, fun x h ↦ ?_⟩
  · obtain ⟨k,h⟩ := lt_iSup_iff.mp h
    obtain ⟨hk,h⟩ := lt_iSup_iff.mp h
    have hk' : 0 < (k:ℝ) := by positivity
    have hm : Monotone a := monotone_nat_of_le_succ fun i ↦ le_self_add.trans (add i 1)
    have hl := ENNReal.tendsto_ofReal ((tendsto_nat_floor_mul_div_atTop
      (inv_nonneg.mpr hk'.le)).comp tendsto_natCast_atTop_atTop)
    rw [ENNReal.ofReal_inv_of_pos hk', ENNReal.ofReal_natCast] at hl
    have hl' := ENNReal.Tendsto.mul (tendsto_const_nhds (x := a k)) (by simp [hk.ne']) hl
      (.inl (by simp))
    filter_upwards [hl'.eventually (lt_mem_nhds h), eventually_gt_atTop 0] with n hn hn'
    refine hn.trans_le ?_
    rw [Function.comp_apply, ENNReal.ofReal_div_of_pos (by positivity)]
    let r := ⌊(k:ℝ)⁻¹ * n⌋₊
    simp only [ENNReal.ofReal_natCast, div_eq_mul_inv, ← mul_assoc]
    gcongr
    have hr : k * r ≤ n := by
      have := Nat.floor_le (by positivity : 0 ≤ (k:ℝ)⁻¹ * n)
      exact_mod_cast (le_inv_mul_iff₀ hk').mp this
    have copies (m : ℕ) : a k * m ≤ a (k * m) := by
      induction m with
      | zero => simp
      | succ m ih => simpa [mul_add] using (add_le_add ih le_rfl).trans (add (k*m) k)
    exact (copies r).trans (hm hr)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact lt_of_le_of_lt (le_iSup₂_of_le n hn le_rfl) h

abbrev Jets (X Y : Ban ℂ P) := (n : ℕ) → (copies X (Fin n) ⟶ copies Y (Fin n))

variable (f : Wheel X Y) (F : Jets X Y)

def price (n : ℕ) (t : ℝ) := liftCost (F n) t / n

def curveQ (t : ℝ) := ⨆ n, ⨆ _ : 0 < n, price F n t

omit [P.Saturated] in
lemma price_le_curveQ {n : ℕ} (hn : 0 < n) (t : ℝ) : price F n t ≤ curveQ F t :=
  le_iSup₂_of_le n hn le_rfl

lemma fixed_rate (hi : ∀ n, IsIso (cut f n)) (t : ℝ) :
    Tendsto (fun n ↦ price (cut f) n t) atTop (𝓝 (curveQ (cut f) t)) :=
  per_slot fun m n ↦ Slots.superadditive m n _ hi _

omit [P.Saturated] in
lemma curveQ_mono : Antitone (curveQ F) := by
  intro t s h
  unfold curveQ price
  gcongr; exact liftCost_mono _ h

/-! ## Comparison to repeated jets -/

variable {f} {m n t : ℕ}

namespace Grid

variable (S : Grid m n t) (X)

/-- Regroup slots. -/
def wrap : copies X (Fin m) ≅ copies (copies X (Fin n)) (Fin t) where
  hom := liftPi fun b => liftPi fun j => π _ (S.e (b,j))
  inv := liftPi fun i => π _ (S.e.symm i).1 ≫ π _ (S.e.symm i).2
  hom_inv_id := pi_ext fun i => by simp
  inv_hom_id := pi_ext fun b => pi_ext fun j => by simp

lemma wrap_cost : ocost (S.wrap X).hom 0 = 0 :=
  ocost_liftPi_eq_zero.mpr fun _ => ocost_liftPi_eq_zero.mpr fun _ => ocost_π _ _

lemma wrap_inv_cost : ocost (S.wrap X).inv 0 = 0 :=
  ocost_liftPi_eq_zero.mpr fun _ => by simp

variable {X}

def tiled (f : copies X (Fin n) ⟶ copies Y (Fin n)) :
    copies X (Fin m) ⟶ copies Y (Fin m) :=
  (S.wrap X).hom ≫ mapPi (fun _ => f) ≫ (S.wrap Y).inv

omit [P.Saturated] in
lemma tiled_π (f : copies X (Fin n) ⟶ copies Y (Fin n)) (a b : Fin t) (i j : Fin n) :
    ι _ (S.e (a,i)) ≫ S.tiled f ≫ π _ (S.e (b,j)) =
    if a = b then ι _ i ≫ f ≫ π _ j else 0 := by
  have e : ι (fun _ ↦ X) (S.e (a,i)) ≫ (S.wrap X).hom =
      ι (fun _ ↦ X) i ≫ ι (fun _ : Fin t ↦ copies X (Fin n)) a := by
    refine pi_ext fun a' ↦ pi_ext fun i' ↦ ?_
    by_cases ha : a = a'
    · subst a'
      by_cases hi : i = i'
      · subst i'; simp [wrap]
      · simp [wrap,hi]
    · simp [wrap,ha]
  rw [tiled,Category.assoc, ← Category.assoc (ι ..), e]
  by_cases ha : a = b
  · subst b; simp [wrap]
  · simp [wrap,ha]

lemma tiled_slide_cost (k : ℕ) : ocost (S.tiled (slide X n k)) 0 = 0 := by
  unfold tiled
  rw [← nonpos_iff_eq_zero, ← zero_add (0:ℝ)]
  refine (ocost_comp ..).trans ?_
  rw [wrap_cost, zero_add, ← zero_add (0:ℝ)]
  refine (ocost_comp ..).trans ?_
  rw [wrap_inv_cost, add_zero, nonpos_iff_eq_zero, ocost_mapPi_eq_zero]
  exact fun _ ↦ ocost_slide ..

omit [P.Saturated] in
lemma tiled_slide_agree (k : ℕ) (i : Fin m) (hi : (S.e.symm i).2.val + k < n) :
    ι _ i ≫ S.tiled (slide X n k) = ι _ i ≫ slide X m k := by
  refine pi_ext fun j ↦ ?_
  obtain ⟨⟨a,i⟩,rfl⟩ := S.e.surjective i
  obtain ⟨⟨b,j⟩,rfl⟩ := S.e.surjective j
  rw [Category.assoc, tiled_π, Category.assoc, slide_entry, slide_entry]
  rw [Equiv.symm_apply_apply] at hi
  let w : Fin n := ⟨i.val + k,hi⟩
  rw [show (S.e (a,i)).val + k = (S.e (a,w)).val by simp [val_e,w]; omega]
  change (if a = b then (if w.val = j.val then 𝟙 X else 0) else 0) = _
  simp [Fin.val_inj,ite_and]

lemma compare_cut (f : Wheel X Y) (b : ℝ) :
    ocost (S.tiled (cut f n) - cut f m) (-b) ≤ t * edge f b := by
  refine S.compare_shift _ (S.tiled_slide_cost) (S.tiled_slide_agree) _ _ ?_ _
  refine sum_entry fun i j ↦ ?_
  obtain ⟨⟨a,i⟩,rfl⟩ := S.e.surjective i
  obtain ⟨⟨a',j⟩,rfl⟩ := S.e.surjective j
  simp only [Category.assoc, ι_mapPi_assoc,tiled_π]
  split
  · simp only [slide_entry]
    erw [ι_jet_π]
    convert hasSum_single (j.val - i.val) ?_
    · unfold toe
      split_ifs <;> first | omega | simp
    · intro k hk
      rw [_root_.ite_eq_right (by omega), Limits.comp_zero]
  · simp

end Grid

/-! ## Interval drops -/

open Probe Probe.RAb in
lemma lift_drop (g : X ⟶ Y) [IsIso g] (a b : ℝ) :
    liftCost g a ≤ liftCost g b + alpha (0 : X ⟶ X) g a b := by
  rw [liftCost_iso, liftCost_iso, ocost_scaled _ _ (Real.exp_pos (-b)),
    ocost_scaled _ _ (Real.exp_pos (-b)), ← Real.exp_add, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, ← sub_eq_add_neg]
  refine (h_triangle_inf ..).trans (add_le_add le_rfl ?_)
  unfold alpha
  have h0 : (X.ball (Real.exp a)).image (0 : X ⟶ X).hom = 0 :=
    le_antisymm (Part.image_le_iff_le_preimage.mpr (fun _ _ _ ↦ by simp)) bot_le
  rw [h0, zero_add]
  refine h_mono_left (le_inf inf_le_right (inf_le_left.trans ?_)) _
  rw [Part.image_le_iff_le_preimage, ← Part.preimage_comp, ← Ban.comp_hom,
    IsIso.inv_hom_id]
  exact fun _ _ hx ↦ hx

omit [P.Saturated] in
lemma drop_upper (g : X ⟶ Y) [IsIso g] (a b : ℝ) (hab : a ≤ b) :
    alpha (0 : X ⟶ X) g a b + liftCost g (b + 5) ≤ liftCost g (a - 5) := by
  have h := alpha_le_fill_diff (f := (0 : X ⟶ X)) (g := g) (i := (0 : Y ⟶ Y))
    (by simp) (by simp) hab
  rwa [fill_of_mono, fill_of_mono _ g, add_zero, zero_add] at h

lemma Grid.tiled_lower (S : Grid m n t) (f : Wheel X Y) (a b : ℝ) :
    t * alpha (0 : copies X (Fin n) ⟶ copies X (Fin n)) (cut f n) a b ≤
      alpha (0 : copies X (Fin m) ⟶ copies X (Fin m)) (cut f m) (a - 2) b + t * edge f b := by
  have h := alpha_change (0 : copies X (Fin m) ⟶ _) 0 (S.tiled (cut f n)) (cut f m) (a - 2) b
  rw [sub_add_cancel, sub_self, ocost_zero, add_zero] at h
  refine le_trans ?_ (h.trans (add_le_add le_rfl (S.compare_cut f b)))
  have hr := alpha_retract
    (f := mapPi (fun _ : Fin t ↦ (0 : copies X (Fin n) ⟶ copies X (Fin n))))
    (g := mapPi (fun _ : Fin t ↦ cut f n))
    (f' := 0) (g' := S.tiled (cut f n))
    (by simp [tiled]) (by simp) (by simp)
    (S.wrap_inv_cost _) (S.wrap_inv_cost _) (S.wrap_cost _) (S.wrap_cost _) a b
  rwa [alpha_mapPi, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hr

/-- The whole drop from a fixed scale a to an arbitrary larger b
is bounded via interval costs and comparison to much longer jets. -/
lemma drops (f : Wheel X Y) (hi : ∀ n, IsIso (cut f n)) (hn : 0 < n)
    (a b : ℝ) (hab : a ≤ b) :
    price (cut f) n a + curveQ (cut f) (b + 5) ≤ price (cut f) n b + curveQ (cut f) (a - 7) + edge f b / n := by
  let hd := fixed_rate f hi
  have ht : Tendsto (fun t : ℕ ↦ t * n) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ Nat.le_mul_of_pos_right _ hn) tendsto_id
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.add ((hd _).comp ht))
    ((tendsto_const_nhds.add ((hd _).comp ht)).add tendsto_const_nhds) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht'
  have e (x : ℝ≥0∞) : x / n = (t * x) / ((t*n : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_mul, ENNReal.mul_div_mul_left _ _ (by positivity) (by simp)]
  simp only [Function.comp_apply,price,e,← ENNReal.add_div]
  gcongr ?_ / _
  let S : Grid (t*n) n t := ⟨rfl,hn,1,norm_one⟩
  refine (add_le_add (mul_le_mul' le_rfl (lift_drop (cut f n) a b)) le_rfl).trans ?_
  rw [mul_add]
  refine (add_le_add (add_le_add le_rfl (S.tiled_lower ..)) le_rfl).trans ?_
  rw [← add_assoc, add_right_comm, add_assoc _ (alpha ..), show a-7 = a-2-5 by ring]
  exact add_le_add (add_le_add le_rfl (drop_upper _ _ _ (by linarith))) le_rfl

/-- One-shot comparison of the whole drop on `[a,b]`.
In place of summing dyadic comparisons here we use additive slack in
the α perturbation (`Grid.tiled_lower` above). -/
theorem moving_rate (hi : ∀ n, IsIso (cut f n))
    {L : ℝ≥0∞} (hL : Tendsto (curveQ (cut f)) atTop (𝓝 L)) (hfin : L ≠ ∞)
    {b : ℕ → ℝ} (hb : Tendsto b atTop atTop)
    (he : Tendsto (fun n ↦ edge f (b n) / n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ price (cut f) n (b n)) atTop (𝓝 L) := by
  refine tendsto_order.mpr ⟨fun x h ↦ ?_, fun x h ↦ ?_⟩
  · have slow : ∀ᶠ a in atTop, x + curveQ (cut f) (a - 7) < curveQ (cut f) a + L :=
      (tendsto_const_nhds.add (hL.comp (tendsto_atTop_add_const_right _ (-7) tendsto_id))).eventually_lt
        (hL.add tendsto_const_nhds) (ENNReal.add_lt_add_right hfin h)
    obtain ⟨a,ha⟩ := slow.exists
    have fast : ∀ᶠ n in atTop,
        x + curveQ (cut f) (a - 7) + edge f (b n) / n < price (cut f) n a + curveQ (cut f) (b n + 5) :=
      (tendsto_const_nhds.add he).eventually_lt ((fixed_rate f hi a).add
        (hL.comp (tendsto_atTop_add_const_right _ 5 hb))) (by simpa)
    filter_upwards [fast, hb.eventually (eventually_ge_atTop a), eventually_gt_atTop 0]
      with n hlt hn hn'
    exact lt_of_add_lt_add_right (lt_of_add_lt_add_right
      (hlt.trans_le (drops f hi hn' a _ hn)))
  · filter_upwards [(hL.comp hb).eventually (gt_mem_nhds h), eventually_gt_atTop 0] with n hx hn
    exact (price_le_curveQ _ hn _).trans_lt hx

/-! ## The rate law and change of source -/

variable {r : ℕ} {Z : Ban ℂ P}

def floorQ := ⨅ t, curveQ F t

omit [P.Saturated] in
lemma curveQ_tendsto : Tendsto (curveQ F) atTop (𝓝 (floorQ F)) :=
  tendsto_atTop_iInf (curveQ_mono _)

omit [P.Saturated] in
lemma curveQ_le {t : ℝ} {d : ℝ≥0∞} (h : ∀ n, liftCost (F n) t ≤ n * d) :
    curveQ F t ≤ d :=
  iSup_le fun n ↦ iSup_le fun _ ↦ (ENNReal.div_le_iff (by positivity) (by simp)).mpr
    ((h n).trans_eq (mul_comm ..))

structure Law (r : ℕ) (F : Jets X Y) (L : ℝ≥0∞) : Prop where
  iso (n : ℕ) : IsIso (F n)
  fixed (t : ℝ) : Tendsto (fun n ↦ price F n t) atTop (𝓝 (curveQ F t))
  iterated : Tendsto (curveQ F) atTop (𝓝 L)
  moving (b : ℕ → ℝ) (hb : Tendsto b atTop atTop)
      (slow : Tendsto (fun n ↦ b n ^ r / n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ price F n (b n)) atTop (𝓝 L)

variable {F} {L : ℝ≥0∞}

theorem Law.bounds (h : Law r F L) :
    (∀ B, L < B → ∃ t, ∀ n, liftCost (F n) t ≤ n * B) ∧
    ∀ t, L ≤ liminf (fun n ↦ price F n t) atTop := by
  constructor
  · intro B hB
    obtain ⟨t,ht⟩ := (h.iterated.eventually (gt_mem_nhds hB)).exists
    refine ⟨t, fun n ↦ ?_⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · have := h.iso 0
      rw [liftCost_iso, show inv (F 0) = 0 from pi_ext fun i ↦ i.elim0, ocost_zero]
      exact zero_le
    rw [mul_comm]
    exact (ENNReal.div_le_iff (by positivity) (by simp)).mp
      ((price_le_curveQ F hn t).trans ht.le)
  intro t
  rw [(h.fixed t).liminf_eq, tendsto_nhds_unique h.iterated (curveQ_tendsto F)]
  exact iInf_le _ _

omit [P.Saturated] in
theorem Law.log (h : Law r F L) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n ↦ price F n (c * Real.log n)) atTop (𝓝 L) := by
  apply h.moving _ (Tendsto.const_mul_atTop hc
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  simpa only [mul_pow,mul_div_assoc,mul_zero,Function.comp_apply,id_eq] using
    Tendsto.const_mul (c^r) ((Real.isLittleO_pow_log_id_atTop (n := r)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))

/-- Transfer across an isomorphism of sources. -/
structure Across (F : Jets X Y) (e : Z ⟶ X) (G : Jets Z Y) : Prop where
  iso (n : ℕ) : IsIso (F n)
  rel (n : ℕ) : G n = mapPi (fun _ ↦ e) ≫ F n

namespace Across

variable {e : Z ⟶ X} [IsIso e] {G : Jets Z Y} (a : Across F e G)
include a

omit [P.Saturated] in
lemma symm : Across G (inv e) F where
  iso n := by have := a.iso n; rw [a.rel]; infer_instance
  rel n := by rw [a.rel, ← inv_mapPi, IsIso.inv_hom_id_assoc]

lemma price_le (t : ℝ) (hn : 0 < n) :
    price G n (2*t) ≤ price F n t + ocost (inv e) t := by
  have := a.iso n
  rw [price,price,a.rel,liftCost_iso,liftCost_iso,IsIso.inv_comp,two_mul]
  refine (ENNReal.div_le_div_right (ocost_comp ..) _).trans ?_
  rw [inv_mapPi, ocost_mapPi, ENNReal.add_div]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm,
    ENNReal.mul_div_cancel_right (by positivity) (by simp)]

lemma floor_le : floorQ G ≤ floorQ F := by
  have h := (curveQ_tendsto F).add (ocost_tendsto (inv e))
  rw [add_zero] at h
  refine ge_of_tendsto h (.of_forall fun t ↦ (iInf_le _ (2*t)).trans ?_)
  exact iSup_le fun _ ↦ iSup_le fun hn ↦ (a.price_le t hn).trans
    (add_le_add (price_le_curveQ _ hn _) le_rfl)

end Across

theorem Law.change_source (h : Law r F L) (g : Wheel Z Y) (e : Z ⟶ X) [IsIso e]
    (he : ∀ n, cut g n = mapPi (fun _ ↦ e) ≫ F n) :
    Law r (cut g) L := by
  let a : Across F e (cut g) := ⟨h.iso,he⟩
  have s := a.symm
  have ht := curveQ_tendsto (cut g)
  rw [le_antisymm a.floor_le s.floor_le,
    tendsto_nhds_unique (curveQ_tendsto F) h.iterated] at ht
  refine ⟨s.iso,fixed_rate _ s.iso,ht, fun b hb slow ↦ tendsto_order.mpr ⟨fun x hx ↦ ?_, ?_⟩⟩
  · have hf := h.moving (fun n ↦ 2*b n) (hb.const_mul_atTop (by norm_num)) (by
      simpa [mul_pow,mul_div_assoc] using slow.const_mul (2^r))
    have hl := tendsto_const_nhds (x := x) |>.add ((ocost_tendsto (inv (inv e))).comp hb)
    filter_upwards [hl.eventually_lt hf (by simpa), eventually_gt_atTop 0] with n hlt hn
    exact lt_of_add_lt_add_right (hlt.trans_le (s.price_le _ hn))
  · intro x hx
    filter_upwards [(ht.comp hb).eventually (gt_mem_nhds hx), eventually_gt_atTop 0] with n hlt hn
    exact (price_le_curveQ _ hn _).trans_lt hlt

/-! ## The explicit degree -/

def Mark (r : ℕ) (a : Series X Y) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
    (∑' k : ℕ, (k+1:ℝ≥0∞) * ocost (a k) (-t - 2*Real.log (k+1))) ≤
      ENNReal.ofReal (C * (1+t)^r)

variable {a : Series X Y}

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

lemma Mark.marked (h : Mark r a) : PV.Marked a := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨Growth.const C * (1+Growth.id)^r, fun t ht ↦ by simpa [abs_of_nonneg hC, ht] using h t ht⟩

lemma exists_mark (h : PV.Marked a) : ∃ r, Mark r a := by
  obtain ⟨p,h⟩ := h
  obtain ⟨r,hr⟩ := p.power
  refine ⟨r,2^r,by positivity, fun t ht ↦ (h t ht).trans (ENNReal.ofReal_le_ofReal
    ((hr t ht).trans ?_))⟩
  rw [← mul_pow]
  gcongr; linarith

theorem Mark.law (h : Mark r a) (agree : ∀ k, k ≠ 0 → a k = f.series k)
    (hi : ∀ n, IsIso (cut f n)) (hf : floorQ (cut f) ≠ ∞) :
    Law r (cut f) (floorQ (cut f)) := by
  have hl := curveQ_tendsto (cut f)
  refine ⟨hi,fixed_rate _ hi,hl, fun b hb slow ↦ moving_rate hi hl hf hb ?_⟩
  obtain ⟨C,hC,h⟩ := h
  have hu := ENNReal.tendsto_ofReal (slow.const_mul (C * 2^r))
  rw [mul_zero,ENNReal.ofReal_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hb.eventually (eventually_ge_atTop 5), eventually_gt_atTop 0] with n hn hn'
  rw [← mul_div_assoc, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast]
  refine ENNReal.div_le_div_right ((edge_le agree _).trans
    ((h _ (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_))) _
  rw [mul_assoc,← mul_pow]
  gcongr; linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.JImpl
