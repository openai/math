module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Burst
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Pascal.Factory
public import OAI.NumberTheory.Langlands.PlacesAction
import OAI.NumberTheory.Langlands.PlacesBasic

/-!
# Selecting parameters for one matrix

Sharp Pascal blocks paired to marker debt. Rate k is Taylor width;
l is base denominator rate. We take k small compared with the margin
in l<1/2, then any sufficiently small marker head width 1/q.

Variant at any displaced test centre: compact transport acts on
colours by a Galois automorphism σ, duration by positive rate r.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open _root_.NumberField Real Filter Pascal
open scoped Topology

variable {B : Base} {F : GField} {v : InfinitePlace F}
variable {k l s r η : ℝ} {D : F}

private lemma dark {x : F} (ne : x ≠ 0) :
    {z : FinPlace F | z.toPlace.abv x < 1}.Finite :=
  ((Place.eventually_abv_eq_one ne).preimage
    (f := (FinPlace.toPlace : FinPlace F → _)) (fun _ _ _ _ h => Place.finite.inj h)).subset
    (fun _ h => ne_of_lt h)

private def tab (k l : ℝ) (x : F) (ne : x ≠ 0) : PriceList F where
  set := (dark ne).toFinset
  fee z := (l+2*k)* -log (z.toPlace.abv x)

private abbrev del (D : F) (i j : ℕ) := 1 + D * ((i : F)-j)
private abbrev point (D : F) (σ : F.G) (i : ℕ) := σ (D*i)

private lemma del_eq (D : F) (σ : F.G) (i j : ℕ) :
    1 + (point D σ i - point D σ j) = σ (del D i j) := by
  simp [point,del,mul_sub]

private lemma sep (z : InfinitePlace F) {i j : ℕ} (ne : j ≠ i) :
    1 ≤ z ((i : F)-j) := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · rw [← Nat.cast_sub lt.le,z.map_natCast]; exact_mod_cast (show 1 ≤ i-j by omega)
  · rw [← neg_sub, (show z (-_) = z _ from z.1.map_neg _), ← Nat.cast_sub gt.le,z.map_natCast]
    exact_mod_cast (show 1 ≤ j-i by omega)

private lemma big_bound (z : InfinitePlace F)
    (big : 100 ≤ log (z D)) {i j : ℕ} (ne : j ≠ i) :
    exp (log (z D)-1) ≤ z (del D i j) := by
  have dz : 0 < z D := by
    rcases lt_or_eq_of_le (show 0 ≤ z D from z.1.nonneg _) with h|h
    · exact h
    · rw [←h,log_zero] at big; norm_num at big
  have tri := z.1.add_le (-1) (del D i j)
  change z _ ≤ z _ + z _ at tri
  rw [del,neg_add_cancel_left,(show z (-1) = z 1 from z.1.map_neg _),map_one,map_mul] at tri
  rw [exp_sub,exp_log dz]
  have large : exp 100 ≤ z D := (le_log_iff_exp_le dz).mp big
  calc _ ≤ z D / 2 := by gcongr; linarith [add_one_le_exp 1]
       _ ≤ _ := by
         unfold del
         nlinarith [add_one_le_exp 100, mul_le_mul_of_nonneg_left (sep z ne) dz.le]

private lemma acted (σ : F.G) (w : Place F) (x : F) :
    w.abv (σ x) = (σ⁻¹ • w).abv x := (Place.abv_smul σ⁻¹ w x).symm

private lemma finDiff (D : F) (σ : F.G) (w : FinPlace F) (i j : ℕ) :
    w.toPlace.abv (point D σ i - point D σ j) ≤
      (σ⁻¹ • w).toPlace.abv D := by
  unfold point
  rw [←map_sub,acted,Place.smul_finite,← mul_sub,map_mul]
  refine mul_le_of_le_one_right (AbsoluteValue.nonneg ..) ?_
  rw [sub_eq_add_neg]
  let z := σ⁻¹ • w
  apply (z.isNonarchimedean _ _).trans
  rw [AbsoluteValue.map_neg]
  exact max_le (z.isNonarchimedean.apply_natCast_le_one (by simp) (by simp)) (z.isNonarchimedean.apply_natCast_le_one (by simp) (by simp))
/-- A list can be discharged, with strict margin, at each finite pole by
the debt clause of Burn. -/
def Credit (σ : F.G) (r : ℝ) (q : ℕ) (η : ℝ) (D : F) (i j : ℕ) (p : PriceList F) : Prop :=
  ∀ z ∈ p.set,
    0 < debt η D i j (σ⁻¹ • z) ∧ 0 < p.fee z ∧
    p.fee z < r*((1/2-2/q)*debt η D i j (σ⁻¹ • z))

private lemma pair {q : ℕ} (hk : 0 < k) (hl : k ≤ l) (hr : 0 < r) (he : 0 < η)
    (margin : l + 2*k < 1/2-2/q) (large : ∀ z : InfinitePlace F, 100 ≤ log (z D))
    (hard : l*η*(9-log (v D)) ≤ -s)
    (σ : F.G) (i j : ℕ) :
    ∃ p : PriceList F, j ≠ i →
      Sharp (σ • v) (r*s) (r*η*k) (r*η*l) (point D σ i - point D σ j) p ∧
      Credit σ r q η D i j p := by
  classical
  by_cases eq : j = i
  · exact ⟨⟨∅,0⟩,fun n => (n eq).elim⟩
  let x := 1+(point D σ i - point D σ j)
  have arch (z : InfinitePlace F) :
      exp (log ((σ⁻¹ • z) D)-1) ≤ z x := by
    rw [show x = _ from del_eq ..]
    change _ ≤ (Place.infinite z).abv _
    rw [acted, Place.smul_infinite]
    exact big_bound _ (large _) eq
  have nz : x ≠ 0 := by
    intro e
    have h := arch v
    rw [e,map_zero] at h
    exact not_lt_of_ge h (exp_pos _)
  let p := tab (r*η*k) (r*η*l) x nz
  have mem (z : FinPlace F) : z ∈ p.set ↔ z.toPlace.abv x < 1 := Set.Finite.mem_toFinset _
  have pos (z : FinPlace F) : 0 < z.toPlace.abv x := (AbsoluteValue.pos_iff _).mpr nz
  have hl' := hk.trans_le hl
  refine ⟨p,fun _ => ⟨⟨?_,?_,?_⟩,?_⟩⟩
  · intro z
    have big := large (σ⁻¹ • z)
    refine ⟨-(log ((σ⁻¹ • z) D)-1),by linarith,?_,?_⟩
    · rw [map_inv₀,exp_neg]
      simpa only [one_div] using one_div_le_one_div_of_le (exp_pos _) (arch z)
    have core : 6*(r*η*k) ≤ 6*(r*η*l) := by gcongr
    rw [PriceList.charge]
    split
    · subst z; rw [inv_smul_smul]
      linarith [mul_le_mul_of_nonneg_left hard hr.le]
    · linarith [mul_le_mul_of_nonneg_left (show 9 ≤ log ((σ⁻¹ • z) D) by linarith)
        (show 0 ≤ r*η*l by positivity)]
  · intro z m
    exact ⟨-log (z.toPlace.abv x),
      (neg_pos.mpr (log_neg (pos z) ((mem z).mp m))).le,
      by rw [exp_neg,exp_log (pos z),map_inv₀],le_rfl⟩
  · intro z m
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (not_lt.mp (mt (mem z).mpr m))
  · intro z m
    have debt_eq : debt η D i j (σ⁻¹ • z) = η * -log (z.toPlace.abv x) := by
      rw [show x = _ from del_eq .., acted, Place.smul_finite]; rfl
    have pos := neg_pos.mpr (log_neg (pos z) ((mem z).mp m))
    rw [debt_eq]
    refine ⟨mul_pos he pos,mul_pos (by positivity) pos,?_⟩
    calc p.fee z = r*((l+2*k)*(η * -log (z.toPlace.abv x))) := by unfold p tab; dsimp; ring
         _ < _ := by gcongr

variable [OC.WireAPI] [OC.PathAPI]

def Drill (B : Base) (v : InfinitePlace F) (u : FinPlace F)
    (σ : F.G) (s r d b : ℝ) (q N : ℕ) (η : ℝ) (D : F) : Prop :=
  ∃ (p : Fin N → Fin N → PriceList F)
    (c : Cauchy (B.place F (.infinite (σ • v))) (r*s)
      (B.place F (σ • u).toPlace) d (fun j i => (p j i).twist B)),
    0 < c.Z.rank ∧ c.W.rank ≤ b*c.Z.rank ∧
    ∀ j i, j ≠ i → Credit σ r q η D i.val j.val (p j i)

private lemma drill_now (ord : B.Ordinary) (u : FinPlace F) {q : ℕ} {b d : ℝ}
    (hk : 0 < k) (hl : k ≤ l) (hr : 0 < r) (he : 0 < η) (hb : 1 ≤ b)
    (margin : l + 2*k < 1/2-2/q) (large : ∀ z : InfinitePlace F, 100 ≤ log (z D))
    (hard : l*η*(9-log (v D)) ≤ -s)
    (nz : D ≠ 0) (int : IsIntegral ℤ D)
    (neg : log (u.toPlace.abv D) < 0)
    (tight : ((b-1)*r*η*k)*log (u.toPlace.abv D) ≤ -d)
    (σ : F.G) (N : ℕ) : Drill B v u σ s r d b q N η D := by
  choose p h using fun (j i : Fin N) => pair hk hl hr he margin large hard σ i.val j.val
  have fin (i : Fin N) (z : FinPlace F) : z.toPlace.abv (point D σ i.val) ≤ 1 := by
    simpa only [point,Nat.cast_zero,mul_zero,map_zero,sub_zero] using
      (finDiff D σ z i.val 0).trans ((σ⁻¹ • z).abv_int_le_one (⟨D,int⟩ : 𝓞 F))
  have short (i j : Fin N) :
      (σ • u).toPlace.abv (point D σ i.val - point D σ j.val) ≤
      exp (log (u.toPlace.abv D)) := by
    rw [exp_log (u.toPlace.abv.pos_iff.mpr nz)]
    exact (finDiff ..).trans (by rw [inv_smul_smul])
  have hkl : 0 < r*η*k := by positivity
  have hl' := hk.trans_le hl
  obtain ⟨c,hz,hw⟩ := factory ord p hkl.le (by positivity)
    (show r*η*k ≤ b*(r*η*k) from le_mul_of_one_le_left hkl.le hb)
    _ fin (fun j i ne => (h j i (fun e => ne (Fin.ext e))).1)
    (σ • u) _ d neg (by linarith) short
  refine ⟨p,c,hz.symm ▸ hkl,by rw [hw,hz], fun j i ne => ?_⟩
  exact (h j i (fun e => ne (Fin.ext e))).2

variable [InkAPI] {L : Type} [Lattice L] [OrderTop L] [Ranked L]
variable {w : ℝ} {χ : Pin → L} {clear : L → Prop} {anchor : L → ℝ → Prop}

/-- Compatibility of Pascal and marker constructions. -/
lemma Hot.drill (hot : Hot w χ clear anchor) (ord : B.Ordinary)
    {δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) (cap : Place.weight (.infinite v)*s+δ < w)
    (u : FinPlace F) (σ : F.G) (hr : 0 < r) :
    ∃ q : ℕ, 0 < q ∧ ∀ d : ℝ, 0 < d → ∃ b : ℝ, 0 < b ∧
      ∀ (N : ℕ) (d₀ : Pin), 0 ≤ d₀ → d₀.Through F → Pin.width d₀ < w →
        ∃ η D, Drill B v u σ s r d b q N η D ∧
          Burn w χ clear anchor q N d₀ (markHot v s δ) η D := by
  obtain ⟨axis,ha,get⟩ := hot
  have hH : 0 < 2*s+δ := by positivity
  obtain ⟨l,ls,lt⟩ := exists_between (show s/(2*s+δ) < 1/2 by
    rw [div_lt_iff₀ hH]; linarith)
  have lp := (div_pos hs hH).trans ls
  obtain ⟨k,kp,kt⟩ := exists_between (show 0 < min l ((1/2-l)/2) from
    lt_min lp (by linarith))
  have margin : l+2*k < 1/2 := by linarith [(lt_min_iff.mp kt).2]
  have divlim (x : ℝ) : Tendsto (fun n : ℕ => x/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have mem : ∀ᶠ q : ℕ in atTop, l + 2*k < 1/2-2/q :=
    ((divlim 2).const_sub (1/2)).eventually (lt_mem_nhds (by simpa using margin))
  obtain ⟨q,hq,m,burn⟩ := ((eventually_gt_atTop 0).and
    (mem.and (get F v s δ hs hδ cap))).exists
  refine ⟨q,hq,?_⟩
  intro d hd
  let η (n : ℕ) := axis/n
  have pos : ∀ᶠ n in atTop, 0 < η n := (eventually_gt_atTop 0).mono
    fun _ hn => div_pos ha (Nat.cast_pos.mpr hn)
  have he : Tendsto η atTop (𝓝 0) := divlim axis
  obtain ⟨D,c,jets,hc,tight⟩ := burst v u hH η he pos
  let b := d/(r*k*c) + 1
  have den : 0 < r*k*c := by positivity
  have hb : 1 ≤ b := le_add_of_nonneg_left (div_pos hd den).le
  refine ⟨b,zero_lt_one.trans_le hb,?_⟩
  intro N d₀ hp hf hw
  have adv : ∀ᶠ n in atTop, l*(η n * 9 - η n * log (v (D n))) ≤ -s :=
    (((he.mul_const 9).sub jets.centre).const_mul l).eventually
      (ge_mem_nhds (by rw [div_lt_iff₀ hH] at ls; linarith))
  obtain ⟨n,a,big,z,h,ep,burn'⟩ :=
    (adv.and (jets.large.and (jets.good.and (tight.and
      (pos.and (burn N d₀ hp hf hw D jets)))))).exists
  refine ⟨η n,D n,drill_now ord u kp (lt_min_iff.mp kt).1.le hr ep hb m big
    (by linarith) z.1 z.2 ?_ ?_ σ N, burn'⟩
  · by_contra! g
    linarith [mul_nonneg ep.le g]
  · have nn : 0 ≤ (b-1)*r*k := mul_nonneg (mul_nonneg (sub_nonneg.mpr hb) hr.le) kp.le
    have eq : (b-1)*(r*k*c) = d := by
      rw [show b-1 = d/(r*k*c) by unfold b; ring]
      exact div_mul_cancel₀ d den.ne'
    linarith [mul_le_mul_of_nonneg_left h nn]

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
