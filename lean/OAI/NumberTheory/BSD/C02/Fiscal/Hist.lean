module
public import OAI.NumberTheory.BSD.C02.Fiscal.Glow
import OAI.NumberTheory.BSD.C02.Rot.PF
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.RankCircuits.Place.Basic
public import OAI.NumberTheory.RankCircuits.ScoreSector.Mono

/-!
# Histogram witnesses

We will use the *same* elementary witnesses for scored finite tensors in
the archimedean and nonarchimedean theories. A witness is a word in the
tensor support. It indexes a histogram slice (local masking of a tensor
power) where total score is constant.

We prove scored price product formula at fixed temperature.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Mill.Sun

open Transcendence.Tensor RankCircuits.ScoreSector Slice ExtendedRiemannHypothesis
open scoped Classical

variable {S X K : Type} {L : Layout S X}

structure Hist (X : Type) where
  n : ℕ
  pos : 0 < n
  x : Fin n → X

namespace Hist
variable (h : Hist X)

lemma npos : 0 < (h.n : ℝ) := by exact_mod_cast h.pos

def score (w : X → ℝ) := ∑ i, w (h.x i)

def Good [Zero K] (T : X → K) : Prop := ∀ i, T (h.x i) ≠ 0

def mask (L : Layout S X) : Set (Fin h.n → X) := countsFiber (counts L h.x)

lemma self_mem (L : Layout S X) : h.x ∈ h.mask L := rfl

lemma sameHist {y} (hy : y ∈ h.mask L) : L.SameHist y h.x :=
  sameHist_of_counts hy

lemma sum_eq {y} (hy : y ∈ h.mask L) {w : X → ℝ} (hw : L.IsScore w) :
    ∑ i, w (y i) = h.score w := hw (h.sameHist hy)

variable [Field K] {T : X → K}

def slice (L : Layout S X) (T : X → K) : (Fin h.n → X) → K :=
  (h.mask L).indicator (tpow T h.n)

lemma slice_on (T : X → K) {y} (hy : y ∈ h.mask L) :
    h.slice L T y = ∏ i, T (y i) :=
  Set.indicator_of_mem hy (tpow T h.n)

lemma slice_not (T : X → K) {y} (hy : y ∉ h.mask L) :
    h.slice L T y = 0 :=
  Set.indicator_of_notMem hy _

variable {K' : Type} [Field K']

lemma slice_comp (L : Layout S X) (σ : K →+* K') (T : X → K) :
    h.slice L (σ ∘ T) = σ ∘ h.slice L T := by
  funext y
  by_cases hy : y ∈ h.mask L
  · rw [Function.comp_apply, slice_on _ _ hy, slice_on _ _ hy, map_prod]; rfl
  · rw [Function.comp_apply, slice_not _ _ hy, slice_not _ _ hy, map_zero]

variable {h}

lemma good_comp_iff (σ : K →+* K') : h.Good (σ ∘ T) ↔ h.Good T := by simp [Good]

lemma Good.comp (hg : h.Good T) (σ : K →+* K') : h.Good (σ ∘ T) :=
  (good_comp_iff σ).mpr hg

lemma Good.slice (hg : h.Good T) (L : Layout S X) : h.slice L T ≠ 0 :=
  Function.ne_iff.mpr ⟨h.x, by
    rw [Pi.zero_apply, h.slice_on T (h.self_mem L), Finset.prod_ne_zero_iff]
    exact fun i _ => hg i⟩

lemma Good.ne_zero (hg : h.Good T) : T ≠ 0 :=
  Function.ne_iff.mpr ⟨_, hg ⟨0, h.pos⟩⟩

variable [Finite X] (h)

set_option backward.isDefEq.respectTransparency false in
lemma mask_pure (L : Layout S X) :
    (L.pow h.n).Pure (fun y => if y ∈ h.mask L then (1 : K) else 0) := by
  have : Finite ↥L.supp := L.finite_supp
  let := Fintype.ofFinite (Bins L)
  let f (b : Bins L) (y) : K := if counts L y b = counts L h.x b then 1 else 0
  have hf (b : Bins L) : (L.pow h.n).At b.1 (f b) := by
    intro y z e
    unfold f
    have he : counts L y b = counts L z b :=
      congrFun (congrArg wordType (show (fun i => L.coord b.1 (y i)) = fun i => L.coord b.1 (z i)
        from funext fun i => L.at_coord _ _ _ (e i))) _
    simp only [he]
  apply (Layout.pure_prod (s := Finset.univ) fun b _ => (hf b).pure).congr
  intro y
  simp [f, mask, countsFiber, Fintype.prod_boole, ← funext_iff]

variable {v : AbsoluteValue K ℝ} {W : Finset S → ℝ} (P : Price W v)
variable {w : X → ℝ}

lemma na_le (hg : h.Good T) (hw : L.IsScore w) :
    P.real (L.pow h.n) (h.slice L T) + h.score w ≤
      h.n * (P.sector L w T).toReal := by
  let : NeZero h.n := ⟨h.pos.ne'⟩
  let b := counts L h.x
  let a : (trial b).A := ⟨h.x, rfl⟩
  have hbound := P.payoff_le_sector ((hist_trial b).flat hw)
    (T := T) (a := a) (Trial.read_ne_zero_iff.mpr hg)

  rw [← EReal.coe_toReal (P.sector_ne_top L w T) (P.sector_eq_bot.not.mpr hg.ne_zero),
    EReal.coe_le_coe_iff, Trial.payoff, show (trial b).len = h.n from Fintype.card_fin _,
    div_le_iff₀ h.npos, mul_comm] at hbound
  rw [slice, show h.mask L = countsFiber b from rfl,
    ← P.real_rectangle (rectangle_part b)]
  exact hbound

lemma na_bound (hne : T ≠ 0) {c : ℝ}
    (hh : ∀ h : Hist X, h.Good T →
      P.real (L.pow h.n) (h.slice L T) + h.score w ≤ h.n * c) :
    (P.sector L w T).toReal ≤ c := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (P.sector_ne_top L w T)
    (P.sector_eq_bot.not.mpr hne)]
  refine P.sector_le_of_hist fun t ht a ha => EReal.coe_le_coe_iff.mpr ?_
  let e : Fin t.len ≃ t.I := (Fintype.equivFin t.I).symm
  let f (b : t.A) (i) := t.word b (e i)
  let h : Hist X := ⟨t.len, t.len_pos, f a⟩
  have hg : h.Good T := fun i => Trial.read_ne_zero_iff.mp ha (e i)
  have hl : t.M.Local (L.pow h.n) f := fun _ _ _ hb i => t.loc (e i) _ hb
  have hm (b) : f b ∈ h.mask L := by
    change counts L (f b) = counts L (f a)
    funext ⟨s,j⟩
    obtain ⟨p,hp⟩ := ht b a s
    let q := e.trans (p.trans e.symm)
    apply Fin.ext
    exact Nat.card_congr (q.subtypeEquiv fun i => show
      L.coord s (t.word b (e i)) = j ↔ L.coord s (t.word a (e (q i))) = j from by
        rw [L.at_coord _ _ _ (hp _)]
        simp [q])
  rw [Trial.payoff, div_le_iff₀ t.cast_len_pos, mul_comm]

  apply le_trans _ (hh h hg)
  apply add_le_add
  · rw [← WithBot.coe_le_coe, ← P.val_eq_real _ (hg.slice L),
      ← P.val_eq_real _ (show t.read T ≠ 0 from fun he => ha (congrFun he _))]
    apply P.val_le_of_pull hl
    intro b
    rw [h.slice_on T (hm b)]
    exact (e.prod_comp (fun i => T (t.word b i))).symm
  · exact (e.sum_comp (fun i => w (t.word a i))).ge

end Hist

section
open RankCircuits

variable {F : NF} (R : Rot.PF F) {L : Layout Site X} {T : X → F} {w : X → ℝ}

/-- Cold value (finite tensor). -/
def coldQuote (L : Layout Site X) (w : X → ℝ) (T : X → F) : ℝ :=
  (R.cold.price.sector L w T).toReal

/-- Finite place value (finite tensor, inverse temperature t). -/
def finQuote (t : ℕ+) (v : F.Pl) (L : Layout Site X) (w : X → ℝ) (T : X → F) : ℝ :=
  (R.fin t v).avg fun i => ((R.hot t v i).price.sector L w (v.2 ∘ T)).toReal

lemma comp_ne_zero {K K' : Type} [Field K] [Field K'] (σ : K →+* K') {T : X → K} (h : T ≠ 0) :
    σ ∘ T ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  exact Function.ne_iff.mpr ⟨x, (map_ne_zero σ).mpr hx⟩

lemma Hist.slice_integral (h : Hist X) (hint : ∀ x, IsIntegral ℤ (T x)) :
    ∀ y, IsIntegral ℤ (h.slice L T y) := by
  intro y
  by_cases hy : y ∈ h.mask L
  · rw [h.slice_on T hy]
    exact IsIntegral.prod _ (fun _ _ => hint _)
  · rw [h.slice_not T hy]
    exact isIntegral_zero

variable [Finite X] (t : ℕ+) (v : F.Pl)

private lemma hot_le_cold (i : R.ζ t v) (hne : T ≠ 0) (hint : ∀ x, IsIntegral ℤ (T x))
    (hw : L.IsScore w) :
    ((R.hot t v i).price.sector L w (v.2 ∘ T)).toReal ≤ coldQuote R L w T := by
  refine Hist.na_bound _ (comp_ne_zero _ hne) fun h hg => ?_
  rw [Hist.good_comp_iff] at hg
  rw [h.slice_comp]
  refine le_trans ?_ (h.na_le _ hg hw)
  apply add_le_add _ le_rfl
  rw [← WithBot.coe_le_coe, ← (R.hot t v i).price.val_eq_real _ (comp_ne_zero _ (hg.slice L)),
    ← R.cold.price.val_eq_real _ (hg.slice L)]
  exact R.hot_dom _ _ _ _ _ (fun y => finEmb_norm_le_one _ ⟨_, h.slice_integral hint y⟩)

private lemma hot_bounded (hne : T ≠ 0) (hint : ∀ x, IsIntegral ℤ (T x)) (hw : L.IsScore w) :
    Mean.Bounded (fun i => ((R.hot t v i).price.sector L w (v.2 ∘ T)).toReal) := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp (comp_ne_zero v.2 hne)
  refine Mean.Bounded.sandwich (.const (Real.log (Rot.cpAV v.1 t (v.2 (T x))) + w x))
    (.const _) (fun i => ?_)
    (fun i => hot_le_cold R t v i hne hint hw)
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal ((R.hot t v i).price.sector_ne_top _ _ _)
    ((R.hot t v i).price.sector_eq_bot.not.mpr (comp_ne_zero _ hne))]
  exact (R.hot t v i).price.entry_le_sector L w hx

lemma finQuote_le (hne : T ≠ 0) (hint : ∀ x, IsIntegral ℤ (T x)) (hw : L.IsScore w) :
    finQuote R t v L w T ≤ coldQuote R L w T :=
  (R.fin t v).le_const (hot_bounded R t v hne hint hw)
    (fun i => hot_le_cold R t v i hne hint hw)

lemma Hist.fin_le (h : Hist X) (hg : h.Good T) (hint : ∀ x, IsIntegral ℤ (T x))
    (hw : L.IsScore w) :
    (R.fin t v).avg (fun i => (R.hot t v i).price.real (L.pow h.n) (v.2 ∘ h.slice L T)) + h.score w
    ≤ h.n * finQuote R t v L w T := by
  have hb := R.bounded_hot t v (L.pow h.n) (v.2 ∘ h.slice L T)
  have he (i) := h.na_le (R.hot t v i).price (hg.comp v.2) hw
  simp only [slice_comp] at he
  simpa only [finQuote, Mean.add, Mean.const, Mean.const_mul] using
    (R.fin t v).mono (hb.add (.const _))
      ((hot_bounded R t v hg.ne_zero hint hw).const_mul _) he

end

section Warm
open Rot RankCircuits Filter

namespace Hist

variable [Finite X] {T : X → ℂ} {w : X → ℝ} {t : ℕ+} (P : Warm t) (h : Hist X)

private lemma warm_pow (M : Layout Site X) (hne : T ≠ 0) (n : ℕ) :
    P.val (M.pow n) (tpow T n) = (↑(n * P.real M T) : WithBot ℝ) := by
  rw [P.general.val_tpow, ← P.general.coe_real _ hne, ← nsmul_eq_mul, WithBot.coe_nsmul]

private lemma val_slice (M : Layout Site X) (hw : L.IsScore w) (hg : h.Good T) :
    P.val (M.pow h.n) (h.slice L (light t w T)) =
    (↑(P.real (M.pow h.n) (h.slice L T) + h.score w) : WithBot ℝ) := by
  have e : h.slice L (light t w T) = glow t (h.score w) • h.slice L T := by
    funext y
    by_cases hy : y ∈ h.mask L
    · rw [Pi.smul_apply, h.slice_on _ hy, h.slice_on _ hy]
      simp only [light, Finset.prod_mul_distrib, ← glow_sum, h.sum_eq hy hw, smul_eq_mul]
    · rw [Pi.smul_apply, h.slice_not _ hy, h.slice_not _ hy, smul_zero]
  rw [e, P.general.val_smul, scalar_glow, WithBot.coe_add, P.general.coe_real _ (hg.slice L),
    add_comm]

lemma warm_le_map (f : S → Site) (hw : L.IsScore w) (hg : h.Good T) :
    P.real ((L.map f).pow h.n) (h.slice L T) + h.score w ≤
      h.n * P.real (L.map f) (light t w T) := by
  rw [← WithBot.coe_le_coe, ← val_slice P h _ hw hg,
    ← warm_pow P _ ((light_eq_zero t).not.mpr hg.ne_zero)]
  have hp := (h.mask_pure (K := ℂ) L).map f
  rw [Layout.pow, Layout.map_pi] at hp
  have hb := P.general.val_mul hp (c := 0) (fun y => by split <;> simp)
    (tpow (light t w T) h.n)
  simpa [slice] using! hb

lemma warm_le {L : Layout Site X} (hw : L.IsScore w) (hg : h.Good T) :
    P.real (L.pow h.n) (h.slice L T) + h.score w ≤ h.n * P.real L (light t w T) := by
  simpa only [Layout.map_id] using warm_le_map P h id hw hg

set_option backward.isDefEq.respectTransparency false in
lemma warm_bound {M : Layout Site X} (hne : T ≠ 0) (hw : L.IsScore w) {c : ℝ}
    (hb : ∀ h : Hist X, h.Good T →
      P.real (M.pow h.n) (h.slice L T) + h.score w ≤ h.n * c) :
    P.real M (light t w T) ≤ c := by
  -- Slice in high powers, with sublinear logarithmic loss.
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have : Finite ↥L.supp := L.finite_supp
  let := Fintype.ofFinite (Bins L)
  let s := insert (0 : Site) M.finite_supp.toFinset
  have hs : M.supp ⊆ s := by simp [s]

  have crude := P.perfect.crude (show s.Nonempty from Finset.insert_nonempty ..)
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop 0).and
    (eventually_log_types (Bins L) crude.nonneg hε)).exists
  let D (b : Bins L → Fin (n+1)) := (countsFiber b).indicator (tpow (light t w T) n)
  have hd : ∑ b, D b = tpow (light t w T) n := by
    funext x
    simp [D, Set.indicator, countsFiber]
  have hp (b) : P.val (M.pow n) (D b) ≤ (↑(n*c) : WithBot ℝ) := by
    by_cases hz : D b = 0
    · exact (P.general.val_eq_bot.mpr hz).trans_le bot_le
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hz
    have hm : counts L x = b := by
      by_contra h
      exact hx (Set.indicator_of_notMem (show x ∉ countsFiber b from h) _)
    subst b
    let h : Hist X := ⟨n,hn,x⟩
    change h.slice L (light t w T) h.x ≠ 0 at hx
    rw [h.slice_on _ (h.self_mem L), Finset.prod_ne_zero_iff] at hx
    have hg : h.Good T := fun i => (light_apply_eq_zero t).not.mp (hx i (Finset.mem_univ _))
    exact (val_slice P h M hw hg).trans_le (WithBot.coe_le_coe.mpr (hb h hg))
  have H := crude.bound ((M.supp_pow n).trans hs) D hp
  rw [hd, warm_pow P _ ((light_eq_zero t).not.mpr hne), ← WithBot.coe_add, WithBot.coe_le_coe] at H
  cash

end Hist

variable {F : NF} (R : Rot.PF F) (t : ℕ+) [Finite X] {L : Layout Site X} {T : X → F}

/-- Archimedean value at fixed temperature. -/
def archQuote (σ : Arch F) (L : Layout Site X) (w : X → ℝ) (T : X → F) : ℝ :=
  (R.arch t σ).avg fun i => (R.warm t σ i).real L (light t w (σ ∘ T))

lemma Hist.arch_le (σ : Arch F) (h : Hist X) (hg : h.Good T) {w : X → ℝ}
    (hw : L.IsScore w) :
    (R.arch t σ).avg (fun i => (R.warm t σ i).real (L.pow h.n) (σ ∘ h.slice L T)) + h.score w
    ≤ h.n * archQuote R t σ L w T := by
  have he (i) := h.warm_le (R.warm t σ i) hw (hg.comp σ)
  simp only [slice_comp] at he
  simpa only [archQuote, Mean.add, Mean.const, Mean.const_mul] using
    (R.arch t σ).mono ((R.bounded_warm t σ _ _).add (.const _))
      ((R.bounded_warm t σ _ _).const_mul _) he

lemma archQuote_le (σ : Arch F) (hne : T ≠ 0) {w u : X → ℝ}
    (hw : L.IsScore w) (hu : L.IsScore u) {fee : ℝ}
    (hc : ∀ x, Spot t (σ (T x)) (w x - u x + fee)) :
    archQuote R t σ L u T ≤ coldQuote R L w T + fee + vol t X := by
  refine (R.arch t σ).le_const (R.bounded_warm t σ _ _) (fun i => ?_)
  refine Hist.warm_bound _ (comp_ne_zero _ hne) hu fun h hg => ?_
  let a := h.score w - h.score u + h.n * fee
  have he (y) : Spot t (h.slice L (σ ∘ T) y) a := by
    by_cases hy : y ∈ h.mask L
    · rw [h.slice_on _ hy]
      simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        h.sum_eq hy hw, h.sum_eq hy hu, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] using! spot_prod (fun i => hc (y i))
    · rw [h.slice_not _ hy]
      exact spot_zero ..
  have hg' := (Hist.good_comp_iff _).mp hg
  have d := R.warm_dom (L.pow h.n) (h.slice L T) t σ i
  rw [← Hist.slice_comp, ← HeckeWeil.T.Tariff.mass] at d
  have d' := d.trans (add_le_add le_rfl (mass_le he))
  rw [vol_pow, ← (R.warm t σ i).general.coe_real _ (hg.slice L),
    R.cold.price.val_eq_real _ (hg'.slice L), ← WithBot.coe_add, WithBot.coe_le_coe] at d'
  unfold coldQuote
  dsimp only [a] at d'
  cash only [d', h.na_le R.cold.price hg' hw]

/-- Counted embeddings, finite ones restricted to s. -/
def units (s : Finset F.Pl) : ℝ := s.card + Fintype.card (Arch F)

lemma units_pos (s : Finset F.Pl) : 0 < units s := by
  have : Nonempty (Arch F) := ⟨F.field.val.toRingHom⟩
  unfold units
  positivity

/-- Score conservation equation: cold score x is the average of
finite score y (same at each finite place) and arch scores z. -/
def Balance (s : Finset F.Pl) (x y : ℝ) (z : Arch F → ℝ) : Prop :=
  units s * x = s.card * y + ∑ σ, z σ

namespace Balance

variable {s : Finset F.Pl} {x x' y y' : ℝ} {z z' : Arch F → ℝ}

lemma refl (s : Finset F.Pl) (x : ℝ) : Balance s x x (fun _ => x) := by
  simp [Balance, units, add_mul]

lemma add (h : Balance s x y z) (g : Balance s x' y' z') :
    Balance s (x+x') (y+y') (fun σ => z σ + z' σ) := by
  rw [Balance, mul_add, h, g, add_add_add_comm, mul_add, Finset.sum_add_distrib]

lemma mul_const (h : Balance s x y z) (c : ℝ) :
    Balance s (x*c) (y*c) (fun σ => z σ * c) := by
  rw [Balance, ← mul_assoc, h, add_mul, mul_assoc, Finset.sum_mul]

lemma arch (z : Arch F → ℝ) :
    Balance s ((∑ σ, z σ) / units s) 0 z := by
  rw [Balance, mul_div_cancel₀ _ (units_pos s).ne', mul_zero, zero_add]

lemma sum {I : Type} [Fintype I] {x y : I → ℝ} {z : Arch F → I → ℝ}
    (h : ∀ i, Balance s (x i) (y i) (fun σ => z σ i)) :
    Balance s (∑ i, x i) (∑ i, y i) (fun σ => ∑ i, z σ i) := by
  rw [Balance, Finset.mul_sum, Finset.mul_sum, Finset.sum_comm (f := z),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => h _

end Balance

lemma to_pf (s : Finset F.Pl) (c : ℝ) (f : F.Pl → ℝ) (a : Arch F → ℝ) :
    units s * c ≤ ∑ v ∈ s, f v + ∑ σ, a σ ↔
    ∑ v ∈ s, (c - f v) ≤ ∑ σ, (a σ - c) := by
  simp only [units, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  constructor <;> intro h <;> cash

lemma quote_pf (s : Finset F.Pl) (hne : T ≠ 0) (hint : ∀ x, IsIntegral ℤ (T x))
    {w u : X → ℝ} {z : Arch F → X → ℝ}
    (hu : L.IsScore u) (hz : ∀ σ, L.IsScore (z σ))
    (hb : ∀ x, Balance s (w x) (u x) (fun σ => z σ x)) :
    units s * coldQuote R L w T ≤
      ∑ v ∈ s, finQuote R t v L u T + ∑ σ, archQuote R t σ L (z σ) T := by
  rw [mul_comm, ← le_div_iff₀ (units_pos s)]
  refine Hist.na_bound _ hne fun h hg => ?_
  rw [← mul_div_assoc, le_div_iff₀ (units_pos s), mul_comm]
  have bal : Balance s (h.score w) (h.score u) (fun σ => h.score (z σ)) :=
    Balance.sum (fun i => hb (h.x i))
  rw [mul_add, bal]
  have pf := (to_pf s _ _ _).mpr
    (R.pf (L.pow h.n) (h.slice L T) (h.slice_integral hint) t s)
  apply (add_le_add pf le_rfl).trans
  rw [add_add_add_comm, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum fun v _ => h.fin_le R t v hg hint hu)
    (Finset.sum_le_sum fun σ _ => h.arch_le R t σ hg (hz σ))

end Warm
end OAI.NumberTheory.BSD.C02.Mill.Sun
