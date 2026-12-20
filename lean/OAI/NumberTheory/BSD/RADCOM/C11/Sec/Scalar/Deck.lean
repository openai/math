module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Scalar.Basic

/-!
# Cover transform and scalar homogeneity

Deck character transform gives a comparison which is

* injective (any twist),
* bijective (rich twist, by ranks),
* reflects test conditions pulled back to full fibers.

Consequences: amplifying the through-test loss; upper bounds at
amplified probes in terms of downstairs scores; exact homogeneity
by passage to high twists.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet SectCode OAI.NumberTheory.HeckeWeil.AR C11EC Ob Hom

variable {C : Sheet} [C.Linear KB] {V : C.Ob}

section matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ] {X : C.Ob} {A B : C.Cut}

lemma combo_le (f : ι → X.Hom V) (a : ι → KB)
    (h : ∀ i, (f i).arr.map A ≤ B) :
    (∑ i, a i • f i).arr.map A ≤ B := by
  apply Arr.map_le_iff.mpr
  intro x hx
  rw [arr_sumAll, sumAll_apply (fun i ↦ (a i • f i).on)]
  exact B.sum_mem (fun i _ ↦ Arr.map_le_iff.mp
    ((smul_arr_map_le (a i) (f i) A).trans (h i)) x hx)

private lemma combo_inv [DecidableEq ι] (m : Matrix κ ι KB) (n : Matrix ι κ KB) (h : n*m = 1)
    {E : Type*} [AddCommGroup E] [Module KB E]
    (f : ι → E) (g : κ → E) (eq : ∀ j, g j = ∑ i, m j i • f i) (i) :
    (∑ j, n i j • g j) = f i := by
  simp only [eq, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, h, Matrix.one_apply]
  simp [ite_smul]

lemma combo_le_iff [DecidableEq ι] (m : Matrix κ ι KB) (n : Matrix ι κ KB) (h : n*m = 1)
    (f : ι → X.Hom V) (g : κ → X.Hom V) (eq : ∀ j, g j = ∑ i, m j i • f i) :
    (∀ j, (g j).arr.map A ≤ B) ↔ ∀ i, (f i).arr.map A ≤ B := by
  refine ⟨fun hg i ↦ ?_, fun hf j ↦ by rw [eq]; exact combo_le _ _ hf⟩
  rw [← combo_inv m n h f g eq i]
  exact combo_le _ _ hg

end matrix

namespace SectCode

variable {ι T T' : Type} [Fintype ι] [C.Length] [C.Complete]
  (s : ι → SectCode V T) (u : SectCode V T')

/-- Rank consequences of a fiberwise transform from a family of codes
`s` to a code `u`. -/
structure Cover (e : T' → T) : Prop where
  le_loss (J A B) :
    ∑ i, (s i).loss J A B ≤ u.loss (e ⁻¹' J) A B
  via (hr : u.obj.rk ≤ ∑ i, (s i).obj.rk) (J Y) :
    len (u.via (e ⁻¹' J) Y) = ∑ i, len ((s i).via J Y)
  loss (hr : u.obj.rk ≤ ∑ i, (s i).obj.rk) (J A B) :
    u.loss (e ⁻¹' J) A B = ∑ i, (s i).loss J A B

local notation "b" => stack (fun i ↦ obj (s i))

omit [C.Linear KB] in
private lemma cover_of_comap (e : T' → T) (f : C.Arr) (hf : f :ₒ (b).total ⟶ u.obj)
    (h : ∀ J Y, f.comap (u.via (e ⁻¹' J) Y) = (b).box (fun i ↦ (s i).via J Y))
    (hd : ∀ i, (s i).Detects Set.univ) :
    Cover s u e := by
  have hm : f.Mono := by
    apply bot_unique
    rw [← Arr.comap_bot]
    refine (f.comap_mono (bot_le (a := u.via (e ⁻¹' Set.univ) ⊥))).trans ?_
    rw [h]
    simp only [(hd _).via_bot, Stack.box_bot, le_refl]
  have he (hr : u.obj.rk ≤ ∑ i, (s i).obj.rk) : f.Epi :=
    (hm.iso_of_le (by rw [hf.tgt, hf.src, Stack.rk_total]; exact hr)).epi
  have ht Y : f.comap (u.through Y) = (b).box (fun i ↦ (s i).through Y) :=
    h Set.univ Y
  have hp J A B :
      f.comap (u.pass (e ⁻¹' J) A B) = (b).box (fun i ↦ (s i).pass J A B) := by
    rw [pass, Arr.comap_inf, ht, h, ← Stack.box_inf]; rfl
  have hg J A B :
      gap (f.im ⊓ u.pass (e ⁻¹' J) A B) (u.through A) = ∑ i, (s i).loss J A B := by
    rw [← Arr.map_comap, Arr.gap_map _ (by wt), hp, ht]
    exact (b).gap_box (fun _ ↦ pass_le_full ..) _
  constructor
  · intro J A B; rw [← hg]; exact gap_mono inf_le_right le_rfl
  · intro hr J Y
    rw [← (he hr).map_comap (by wt : u.via (e ⁻¹' J) Y ≤ f.tgt.full),
      hm.len_map (by wt), h]
    exact (b).len_box (fun _ ↦ via_le_full ..)
  · intro hr J A B
    rw [← hg, he hr, hf.tgt, inf_eq_right.mpr (u.pass_le_full ..)]
    rfl

lemma cover_of_transform [DecidableEq ι] (e : T' → T)
    (hd : ∀ i, (s i).Detects Set.univ)
    (a : ι → T' → KB)
    (lift : ∀ i, ∃ f, ∀ t, u.eval t ⊚ₜ f = a i t • (s i).eval (e t))
    (fib : T → Finset T') (mem : ∀ y t, t ∈ fib y ↔ e t = y)
    (inv : ∀ y, ∃ n : Matrix ι (fib y) KB, n * Matrix.of (fun (t : fib y) i ↦ a i t.val) = 1) :
    Cover s u e := by
  choose g hg using lift
  let p (i) : (b).total.Hom (s i).obj := ⟨_, (b).pr_on i⟩
  let f := ∑ i, g i ⊚ₜ p i
  refine cover_of_comap s u e _ f.on ?_ hd
  intro J Y
  refine comap_eq_of_forall f.on.src ((b).box_le_full _) fun W hW ↦ ?_
  have fiber (y) :
      (∀ t : fib y, u.valAt (f.arr.map W) t ≤ Y) ↔
        ∀ i, (s i).valAt (((b).pr i).map W) y ≤ Y := by
    obtain ⟨n,hn⟩ := inv y
    simp only [valAt, ← Arr.map_comp]
    refine combo_le_iff _ n hn (fun i ↦ (s i).eval y ⊚ₜ p i) (fun t ↦ u.eval t ⊚ₜ f) ?_
    intro t
    unfold f
    rw [comp_finset_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← comp_assoc, hg, hom_smul_comp, (mem y t).mp t.property, Matrix.of_apply]
  have hw i : ((b).pr i).map W ≤ (s i).obj.full := by
    rw [← (p i).on.tgt]
    exact Arr.map_le_full ..
  rw [via_iff (by wt), Stack.le_box_iff _ hW]
  simp only [via_iff (hw _)]
  constructor
  · intro h i y hy
    refine (fiber y).mp (fun t ↦ h t ?_) i
    exact Set.mem_preimage.mpr (((mem y t).mp t.property).symm ▸ hy)
  · intro h t ht
    exact (fiber (e t)).mpr (fun i ↦ h i (e t) ht) ⟨t, (mem _ _).mpr rfl⟩

end SectCode

namespace Grid

open Filter Topology

variable [C.Reg] [C.Length] [C.Complete]
  {I Λ : Type} [Fintype I] [Fintype Λ] [CodeFacts]
  (g : Grid V I Λ) (A : Atlas I Λ) (x : I → ℤ) (n : ℕ) [NeZero n]

local notation "S" => g.sec A x
local notation "U" => g.sec A (n • x)
local notation "Ix" => Γ.grid n

private lemma deck_cover (H : Twist) :
    ∃ K : Ix → Twist, (∀ i, (K i).deg = H.deg) ∧
      Cover (fun i ↦ S (K i)) (U (H.up n)) (n • ·) := by
  classical
  obtain ⟨J,u,hJ,inv,lift⟩ := CodeFacts.code_deck n
  let K i := H + (⟨J i,0,hJ i⟩ : Twist)
  refine ⟨K, by simp [K], ?_⟩
  refine cover_of_transform _ _ _ (fun _ ↦ (g.sec_model A x _).detects)
    u ?_ (Γ.zfiber n) (fun y t ↦ ?_) (fun y ↦ (inv y).imp (fun _ h ↦ h.1))
  · intro i
    refine lift_smul (g.sec_model A x (K i)) (g.sec_model A _ (H.up n)) _ (u i) ?_ ?_
    · intro t
      rw [curveReturn, curveReturn]
      simpa using congrArg g.σ (pathT_step 0 x 0 n t)
    intro w v hv
    have el : A.curveLine x 0 (K i).L w = A.curveLine x 0 H.L w + J i :=
      add_right_comm ..
    rw [Atlas.curveCode, el] at hv
    have eu : (A.curveLine x 0 H.L w).pull (stepM 0 n) = A.curveLine (n • x) 0 (H.up n).L w := by
      simpa using! curveLine_step A x H 0 n w
    rw [Atlas.curveCode, ← eu]
    exact lift i _ v hv
  · rw [Γ.mem_zfiber (by exact_mod_cast NeZero.ne n), natCast_zsmul]

variable {H G : Twist}

private lemma deck_rk (hp : A.Rich x H.deg) {K : Ix → Twist} (e : ∀ i, (K i).deg = H.deg) :
    (U (H.up n)).obj.rk ≤ ∑ i, (S (K i)).obj.rk := by
  apply le_of_eq
  simp_rw [g.sec_rk A _ (show A.Rich _ (H.up n).deg from hp.nsmul n),
    fun i ↦ g.sec_rk A x (H := K i) (by rwa [e]), e,
    Atlas.width_nsmul, Twist.deg_up]
  rw [Finset.sum_const, Finset.card_univ, Γ.card_grid, nsmul_eq_mul]
  push_cast
  rw [mul_add, Finset.mul_sum]
  exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)

omit [CodeFacts] in
private lemma sumIx (a : ℝ) : ∑ _ : Ix, a = (n : ℝ)^2 * a := by
  simp [Γ.card_grid]

private lemma pay_up (hp : A.Rich x H.deg) (J Y) :
    ∃ K : Ix → Twist, (∀ i, (K i).deg = H.deg) ∧
      g.pay A (n • x) (H.up n) ((n • ·) ⁻¹' J) Y = ∑ i, g.pay A x (K i) J Y := by
  obtain ⟨K,e,h⟩ := g.deck_cover A x n H
  refine ⟨K,e,?_⟩
  have hv := h.via (g.deck_rk A x n hp e) J Y
  simp only [pay, hv, Twist.deg_up, e, Finset.sum_sub_distrib, sumIx]
  push_cast
  ring

private lemma rate_up (hp : A.Rich x H.deg) (Y) :
    ∃ K : Ix → Twist, (∀ i, (K i).deg = H.deg) ∧
      g.rate A (n • x) (H.up n) Y = ∑ i, g.rate A x (K i) Y :=
  g.pay_up A x n hp Set.univ Y

/-- Loss amplification. No richness required. -/
lemma le_loss_up (h : H.deg + 2 ≤ G.deg) (J A₀ B) :
    (n : ℝ)^2 * (S H).loss J A₀ B ≤ (U (G.up n)).loss ((n • ·) ⁻¹' J) A₀ B := by
  obtain ⟨K,e,hc⟩ := g.deck_cover A x n G
  rw [← sumIx]
  refine le_trans ?_ (hc.le_loss ..)
  exact Finset.sum_le_sum fun _ _ ↦ g.boost_loss A x (by rwa [e]) _ _ _

lemma loss_up_le (hp : A.Rich x H.deg) (h : H.deg + 2 ≤ G.deg) (J A₀ B) :
    (U (H.up n)).loss ((n • ·) ⁻¹' J) A₀ B ≤ (n : ℝ)^2 * (S G).loss J A₀ B := by
  obtain ⟨K,e,hc⟩ := g.deck_cover A x n H
  rw [hc.loss (g.deck_rk A x n hp e), ← sumIx]
  exact Finset.sum_le_sum fun _ _ ↦ g.boost_loss A x (by rwa [e]) _ _ _

lemma pay_up_le (hp : A.Rich x H.deg) {J Y c}
    (h : ∀ K : Twist, K.deg = H.deg → g.pay A x K J Y ≤ c) :
    g.pay A (n • x) (H.up n) ((n • ·) ⁻¹' J) Y ≤ (n : ℝ)^2 * c := by
  obtain ⟨K,e,eq⟩ := g.pay_up A x n hp J Y
  rw [eq, ← sumIx]
  exact Finset.sum_le_sum fun _ _ ↦ h _ (e _)

lemma rate_up_le (hp : A.Rich x G.deg) (h : H.deg + 2 ≤ G.deg) (Y) :
    g.rate A (n • x) (G.up n) Y ≤ (n : ℝ)^2 * g.rate A x H Y := by
  obtain ⟨K,e,eq⟩ := g.rate_up A x n hp Y
  rw [eq, ← sumIx]
  exact Finset.sum_le_sum fun _ _ ↦ g.rate_anti A x (by rwa [e]) _

lemma lower_nsmul (Y c) :
    g.Lower A (n • x) Y ((n : ℝ)^2 * c) ↔ g.Lower A x Y c := by
  constructor
  · intro h
    apply lower_iff_rate.mpr
    intro H
    obtain ⟨G,hp,hG⟩ := ((A.high_rich x).and (Twist.high_ge (H.deg + 2))).exists
    exact le_of_mul_le_mul_left
      ((h.rate _).trans (g.rate_up_le A x n hp hG Y)) (sq_pos_of_ne_zero (by exact_mod_cast NeZero.ne n))
  · intro h
    apply lower_of_frequently
    apply (Twist.tendsto_up n).frequently
    apply Eventually.frequently
    filter_upwards [A.high_rich x] with H hp
    obtain ⟨K,-,eq⟩ := g.rate_up A x n hp Y
    rw [eq, ← sumIx]
    exact Finset.sum_le_sum fun _ _ ↦ h.rate _

lemma lower_zsmul {z : ℤ} (hz : z ≠ 0) (Y c) :
    g.Lower A (z • x) Y ((z : ℝ)^2 * c) ↔ g.Lower A x Y c := by
  have : NeZero z.natAbs := ⟨by simpa⟩
  have h := g.lower_nsmul A x z.natAbs Y c
  rw [← Int.cast_natCast, ← natCast_zsmul, Int.natCast_natAbs, Int.cast_abs, sq_abs] at h
  rcases abs_choice z with h'|h'
  · rwa [h'] at h
  · rw [h', neg_smul, lower_neg] at h; exact h

lemma reg_zsmul {z : ℤ} (hz : z ≠ 0) (Y) :
    (g.delta A (z • x)).Reg Y ↔ (g.delta A x).Reg Y := by
  have hp : 0 < (z : ℝ)^2 := by positivity
  constructor
  · intro h
    refine Lower.reg ((g.lower_zsmul A x hz Y ((g.delta A (z • x)).deg Y / (z : ℝ)^2)).mp ?_) h.1
    rw [mul_div_cancel₀ _ hp.ne']
    exact deg_lower h
  · exact fun h ↦ ((g.lower_zsmul A x hz ..).mpr (deg_lower h)).reg h.1

lemma deg_zsmul_ne {z : ℤ} (hz : z ≠ 0) {Y} (hy : (g.delta A x).Reg Y) :
    (g.delta A (z • x)).deg Y = (z : ℝ)^2 * (g.delta A x).deg Y := by
  have hy' := (g.reg_zsmul A x hz Y).mpr hy
  have hp : 0 < (z : ℝ)^2 := by positivity
  refine le_antisymm ?_ ((g.lower_zsmul A x hz Y _).mpr (deg_lower hy)).le
  rw [← div_le_iff₀' hp]
  refine Lower.le ((g.lower_zsmul A x hz Y _).mp ?_)
  rw [mul_div_cancel₀ _ hp.ne']
  exact deg_lower hy'

lemma reg_nsmul (Y) : (g.delta A (n • x)).Reg Y ↔ (g.delta A x).Reg Y := by
  simpa only [natCast_zsmul] using g.reg_zsmul A x (z := n) (by exact_mod_cast NeZero.ne n) Y

lemma deg_nsmul {Y} (hy : (g.delta A x).Reg Y) :
    (g.delta A (n • x)).deg Y = (n : ℝ)^2 * (g.delta A x).deg Y := by
  simpa only [natCast_zsmul, Int.cast_natCast] using
    g.deg_zsmul_ne A x (z := n) (by exact_mod_cast NeZero.ne n) hy

end Grid
end OAI.NumberTheory.BSD.RADCOM.C11
