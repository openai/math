module
import Mathlib.Analysis.Complex.ExponentialBounds
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Carry

/-!
# Local slot action, over a band in a single color

Through a window, a one-color slot sees one seed at a time.
Hence scalar action inequalities measured at the matching
place of the coefficient field pass to row matrices.
-/

@[expose] public section
noncomputable section

open OAI.ArithmeticGeometry.Langlands

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First _root_.NumberField
open scoped Ac

open Filter Digit
variable {g : ℕ} {τ : PlaceTower} {F : GField}
variable {M : Press g τ} {W : Width g} {a : Vec g} {c : F.G} {I : Band} {h : ℝ} {P : Mark g}

namespace Port
variable (r : Port τ F)

abbrev p := r.v.p
abbrev log := logP r.p
abbrev S := AinfOrder r.p F

def tinted (c : F.G) : FinPlace F :=
  r.place.restrict (c⁻¹).toRingEquiv.toRingHom

lemma p_place : r.place.p = r.p := FinPlace.p_restrict ..

lemma p_tinted : (r.tinted c).p = r.p :=
  (FinPlace.p_restrict ..).trans r.p_place

lemma cast_norm (x : F) : ‖r.cast x‖ = r.place.toPlace.abv x := by
  simp only [cast,through,RingHom.comp_apply,place, FinPlace.abv_restrict]
  rw [norm_algebraMap']
  exact τ.norm_cast ..

lemma read_norm (x : F) :
    ‖readColor r.cast c x‖ = (r.tinted c).toPlace.abv x := by
  rw [tinted, FinPlace.abv_restrict, ← r.cast_norm]
  rfl

lemma narrow (I : Band) (p : Nat.Primes) : I.hi - I.lo ≤ logP p := by
  apply I.short.trans
  exact le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num : (0:ℝ)<2)
    (by exact_mod_cast p.2.two_le))

abbrev ink (c : F.G) (I : Band) (h H : ℝ) (n : ℕ) (u : ℝ) : Ideal r.S :=
  slotIdeal r.cast (profile c I h) 0 H n u

variable {H u : ℝ} {n : ℕ}

lemma ink_empty (hh : 0 ≤ h) (e : hits r.p u I.lo I.hi = ∅) :
    r.ink c I h H n u = ⊤ := by
  simp only [ink,slotIdeal,profile, Pi.zero_apply,pow_zero,one_mul,
    word_bar _ _ _ _ _ hh,e,Finset.prod_empty]
  exact boxPair_one_left _

lemma ink_hit (hh : 0 ≤ h) {k} (hk : k ∈ hits r.p u I.lo I.hi) :
    r.ink c I h H n u =
      boxSlice r.p ((seed r.cast (k,c))^⌈n.factorial * h⌉₊)
        (roundDepth r.p n.factorial H u) := by
  simp only [ink,slotIdeal,profile, Pi.zero_apply,pow_zero,one_mul,
    word_bar _ _ _ _ _ hh,hit_only (narrow I _) hk,Finset.prod_singleton,bud_singleton]

variable [BoxBranchAPI]

lemma coprime {d : 𝓞 F} (hd : d ∉ (r.tinted c).asIdeal) (k : ℤ) :
    IsCoprime (seed r.cast (k,c)) (algebraMap (𝓞 F) r.S d) := by
  let b := BoxBranchAPI.branch (readColor r.cast c) (-k)
  suffices h : (1 : r.S) ∈ boxPair (seed r.cast (k,c)) (algebraMap (𝓞 F) r.S d) from
    mem_boxPair.mp h

  have m := (b.match_iff (algebraMap (𝓞 F) r.S d) 0).mpr (by
    rw [AinfOrder.eval_right,r.read_norm]
    simp only [Rat.cast_zero,mul_zero,pRad_zero]
    exact le_antisymm ((r.tinted c).abv_int_le_one d)
      (not_lt.mp (mt ((r.tinted c).abv_int_lt_one_iff d).mp hd)))
  rw [seed,m.eq, b.mem_slice]
  simp

lemma ink_inverse (hh : 0 ≤ h) {d : 𝓞 F} (hd : d ∉ (r.tinted c).asIdeal) :
    ∃ t : r.S, 1 - algebraMap (𝓞 F) r.S d * t ∈ r.ink c I h H n u := by
  rcases (hits r.p u I.lo I.hi).eq_empty_or_nonempty with e|⟨k,hk⟩
  · rw [r.ink_empty hh e]; exact ⟨1, trivial⟩
  obtain ⟨a,t,m⟩ := (r.coprime hd k).pow_left (m:=⌈n.factorial * h⌉₊)
  refine ⟨t,?_⟩
  rw [r.ink_hit hh hk,mul_comm _ t, ← m,add_sub_cancel_right]
  exact Ideal.mul_mem_left _ _ (boxPair_left _ _)

abbrev hue (c : F.G) := (r.tinted c).toPlace.abv
abbrev dip := algebraMap (𝓞 F) r.S

lemma ink_div (hh : 0 ≤ h) {x y : 𝓞 F} (hy : 0 < r.hue c y)
    (e : r.hue c x ≤ r.hue c y) :
    ∃ z : r.S, r.dip x - r.dip y * z ∈ r.ink c I h H n u := by
  have ny : (y:F) ≠ 0 := fun he => by rw [he,map_zero] at hy; exact hy.false
  obtain ⟨a,d,f⟩ := (r.tinted c).exists_primeCompl_mul_eq_of_integer ((x:F)/y)
    (((r.tinted c).abv_le_one_iff _).mp (by rw [map_div₀]; exact (div_le_one hy).mpr e))
  have eq : x * d.1 = y * a := by
    apply (IsFractionRing.injective (𝓞 F) F)
    rw [map_mul,map_mul, ← f, ← mul_assoc]
    change _ = (y:F)*((x:F)/y)*_
    rw [mul_comm (y:F),div_mul_cancel₀ _ ny]
  obtain ⟨t,m⟩ := r.ink_inverse (c:=c) (I:=I) (H:=H) (u:=u) (n:=n) hh d.property
  refine ⟨r.dip a * t,?_⟩
  rw [← mul_assoc,← map_mul, ← eq,map_mul,mul_assoc,← mul_one_sub]
  exact Ideal.mul_mem_left _ _ m

omit [BoxBranchAPI] in
lemma hue_pow (c : F.G) (l : ℕ) :
    r.hue c (((r.p.val:𝓞 F)^l : 𝓞 F) : F) = ((r.p.val:ℝ)^l)⁻¹ := by
  push_cast
  rw [map_pow, ← r.p_tinted (c:=c), FinPlace.abv_p, inv_pow]

variable {b : Vec g} {A : Coeff F a b}

lemma plenty_of_rich (hh : 0 ≤ h) {k : ℕ → ℕ}
    (tk : (frame g).Trend r.p (fun n => k n) 0)
    (e : ∀ᶠ n in U.f, Rich (r.tinted c) (((r.p.val:ℝ)^k n)⁻¹) (A n)) :
    Plenty r.cast A (profile c I h) H := by
  refine ⟨k,tk,e.mono fun n hn u _ x => ?_⟩
  obtain ⟨z,B,m,le⟩ := hn
  have hp : 0 < (r.p.val:ℝ) := by exact_mod_cast r.p.2.pos
  have hz : 0 < r.hue c z := lt_of_lt_of_le (by positivity) le
  obtain ⟨t,d⟩ := r.ink_div (I:=I) (H:=H) (u:=u) (n:=n) hh hz ((r.hue_pow _ _).trans_le le)
  rw [map_pow,map_natCast] at d
  refine ⟨(B.map r.dip).mulVec (t • x),fun i => ?_⟩
  have m' : (A n * B).map r.dip = r.dip z • 1 := by
    rw [m]
    ext; simp [Matrix.one_apply]; split <;> simp
  change ((A n).map r.dip).mulVec _ i - (r.p.val:r.S) ^ k n * x i ∈ r.ink c I h H n u
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, m', Matrix.smul_mulVec,Matrix.one_mulVec,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sub_mul]
  exact Ideal.mul_mem_right _ _ (by rwa [← neg_sub,Submodule.neg_mem_iff])

lemma plenty_unit (hh : 0 ≤ h)
    (e : ∀ᶠ n in U.f, Rich (r.tinted c) 1 (A n)) :
    Plenty r.cast A (profile c I h) H := by
  apply r.plenty_of_rich (k:=fun _ => 0) hh ((frame g).trend_const _ _)
  simpa

lemma plenty_fraction (hh : 0 ≤ h) {y : Vec g}
    (e : ∀ᶠ n in U.f, Rich (r.tinted c) (1 / Fintype.card (Slot y n)) (A n)) :
    Plenty r.cast A (profile c I h) H := by
  obtain ⟨b,hb⟩ := OrdFrame.Gauge.axes (axes y)
  have lp := logP_pos r.p.val
  have hp : 0 < (r.p.val:ℝ) := by exact_mod_cast r.p.2.pos
  have qb : ∀ᶠ n in U.f, (Fintype.card (Slot y n) : ℝ) ≤ b n := by
    simp only [Nat.card_eq_fintype_card] at hb; exact hb
  let k n := ⌈Real.log (b n) / logP r.p⌉₊
  apply r.plenty_of_rich (k:=k) hh
  · have top := b.tends.add ((frame g).trend_const r.p 1)
    rw [zero_add] at top
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
    · exact .of_forall fun _ => by dsimp; positivity
    refine qb.mono fun n hn => ?_
    have one : 1 ≤ (Fintype.card (Slot y n):ℝ) := by exact_mod_cast Fintype.card_pos
    have hceil := Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (one.trans hn)) lp.le)
    dsimp; rw [← add_div]
    exact div_le_div_of_nonneg_right (by
      grw [hceil.le]; rw [add_mul, div_mul_cancel₀ _ lp.ne']) (by positivity)
  · filter_upwards [qb,e] with n hn rich
    have h : b n ≤ (r.p.val:ℝ)^k n := by
      apply (Real.log_le_log_iff (b.pos n) (by positivity)).mp
      rw [Real.log_pow]
      exact (div_le_iff₀ lp).mp (Nat.le_ceil _)
    obtain ⟨z,B,m,l⟩ := rich
    refine ⟨z,B,m,le_trans ?_ l⟩
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) (hn.trans h)

variable {l : ℝ}

lemma seed_contact (c : F.G) (j : ℤ) :
    (r.p.val:r.S) ∈ boxSlice r.p (seed r.cast (j,c)) ((r.p.val:ℚ)^j) := by
  have m := (BoxBranchAPI.branch (readColor r.cast c) (-j)).match_p
  rw [neg_neg] at m
  rw [seed, ← m.eq]
  exact boxPair_right _ _

lemma ink_lower (hl : 0 ≤ l) (le : l ≤ h) (k : ℕ) {j : ℤ} (hj : j ∈ hits r.p u I.lo I.hi)
    (time : roundDepth r.p n.factorial H u ≤
      (k - (⌈n.factorial * h⌉₊ - ⌈n.factorial * l⌉₊ : ℚ)) * (r.p.val:ℚ)^j) {x}
    (hx : x ∈ r.ink c I l H n u) :
    (r.p.val:r.S)^k * x ∈ r.ink c I h H n u := by
  rw [r.ink_hit hl hj, boxSlice,mem_boxPair] at hx
  rw [r.ink_hit (hl.trans le) hj]
  let a := ⌈n.factorial * h⌉₊
  let b := ⌈n.factorial * l⌉₊
  have ab : b ≤ a := Nat.ceil_mono (by gcongr)
  have hp : 0 < (r.p.val:ℚ) := by exact_mod_cast r.p.2.pos
  obtain ⟨s,t,rfl⟩ := hx
  rw [mul_add]
  refine Ideal.add_mem _ ?_ ?_
  · rw [mul_left_comm _ s,mul_comm ((r.p.val:r.S)^k)]
    apply Ideal.mul_mem_left
    have he : a = b+(a-b) := (Nat.add_sub_of_le ab).symm
    rw [show ⌈n.factorial * h⌉₊ = _ from he,pow_add]
    apply boxPair_mul_mem
    exact power_hit _ _ _ _ (by positivity) (r.seed_contact c j)
      (by rw [Nat.cast_sub ab]; exact time)
  · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (boxPair_right _ _))

lemma steers (hl : 0 ≤ l) (le : l ≤ h)
    {k : ℕ → ℕ} {t : ℝ}
    (tk : (frame g).Trend r.p (fun n => k n) t)
    (hn : 0 ≤ H) (hh : H < Real.exp I.lo * (t - (h-l)*logP r.p))
    (e : ∀ᶠ n in U.f, ∀ i j, r.hue c (A n i j) ≤ ((r.p.val:ℝ)^(k n))⁻¹) :
    Steers r.cast A (profile c I h) (profile c I l) H := by
  rw [sub_mul] at hh
  have d := (frame g).trend_ceil r.p (hl.trans le) |>.sub ((frame g).trend_ceil r.p hl)
  have time := ((tk.sub d).left _).depth_lt hh
  have pos := d.lt tk (sub_pos.mp (pos_of_mul_pos_right (hn.trans_lt hh) (Real.exp_pos _).le))
  filter_upwards [e,time,pos] with n val tm nn u _ i j x hx
  change r.dip (A n i j) * x ∈ r.ink c I h H n u
  rcases (hits r.p u I.lo I.hi).eq_empty_or_nonempty with no|⟨m,hm⟩
  · rw [r.ink_empty (hl.trans le) no]; trivial
  have hp : 0 < (r.p.val:ℝ) := by exact_mod_cast r.p.2.pos
  obtain ⟨z,hz⟩ := r.ink_div (n:=n) (H:=H) (u:=u) (I:=I) (hl.trans le)
    (by rw [hue_pow]; positivity) ((val i j).trans_eq (r.hue_pow ..).symm)
  rw [map_pow,map_natCast] at hz
  have hz' := Ideal.mul_mem_right x (r.ink ..) hz
  rw [sub_mul] at hz'
  rw [← sub_add_cancel (r.dip _ * x) ((r.p.val:r.S)^k n * z * x)]
  apply Ideal.add_mem _ hz'
  rw [mul_comm _ z, mul_assoc]
  apply Ideal.mul_mem_left
  refine r.ink_lower hl le _ hm ?_ hx
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  apply le_of_mul_le_mul_left _ (Real.exp_pos u)
  refine (tm u).le.trans ?_
  rw [mul_comm _ ((r.p.val:ℝ)^m), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hits_pow hm).1.le (sub_nonneg.mpr nn.le)

end Port
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
/-! # Apple slip

Local comparison by contact-expansion of transfer rows.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First _root_.NumberField
open scoped Ac

variable {g : ℕ} {τ : PlaceTower} {F : GField}
variable {M : Press g τ} {W : Width g} {a : Vec g} {c : F.G} {I : Band} {h : ℝ} {P : Mark g}
open Mesh Filter Digit

lemma Port.twist_dist (r : Port τ F) {p q : Apple} (hp : p.Over F) (hq : q.Over F) :
    Apple.dist (r.tinted c) (twist c p) (twist c q) = Apple.dist r.place p q := by
  obtain ⟨u,hu,e⟩ := hp.det_gal (F.surjective_proj c).choose hq
  unfold Apple.liftGal at e
  rw [(F.surjective_proj c).choose_spec] at e
  have e' : (Apple.det' F (twist c p) (twist c q) : F) = u * c (Apple.det' F p q) :=
    congrArg (fun x : 𝓞 F => (x:F)) e
  have one (v : FinPlace F) : v.toPlace.abv u = 1 := by
    obtain ⟨z,ez⟩ := hu.exists_right_inv
    refine le_antisymm (v.abv_int_le_one _) ?_
    rw [← v.toPlace.abv.map_one, show (1:F) = u*z from congrArg (fun x : 𝓞 F => (x:F)) ez.symm,
      map_mul]
    exact mul_le_of_le_one_right (v.toPlace.abv.nonneg _) (v.abv_int_le_one _)
  rw [Apple.dist, Apple.dist, e', map_mul,one,one_mul,tinted, FinPlace.abv_restrict]
  simp

open scoped Matrix

lemma pad_nonzero {R : Type} [CommRing R] {α : Type} {n : ℕ} {b l : Vec g}
    {A : Matrix (Slot a n) α R} {i j}
    (h : (ins R a b l n * A) i j ≠ 0) :
    ∃ x, In x b l ∧ (ins R a b l n * A) i j = A x j := by
  rw [Matrix.mul_apply] at h ⊢
  obtain ⟨x,hx,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have m := left_ne_zero_of_mul nz
  refine ⟨x,ins_in m,?_⟩
  rw [Finset.sum_eq_single_of_mem x hx, ins_one (ins_nonzero m), one_mul]
  intro y _ ne
  by_contra z
  exact ne (funext fun k => Fin.ext
    ((ins_nonzero (left_ne_zero_of_mul z) k).symm.trans (ins_nonzero m k)))

lemma pad_nonzero' {R : Type} [CommRing R] {α : Type} {n : ℕ} {b l : Vec g}
    {A : Matrix α (Slot a n) R} {i j}
    (h : (A * (ins R a b l n)ᵀ) i j ≠ 0) :
    ∃ x, In x b l ∧ (A * (ins R a b l n)ᵀ) i j = A i x := by
  have eq : (A * (ins R a b l n)ᵀ) i j = (ins R a b l n * Aᵀ) j i := by
    change (A * _)ᵀ j i = _
    rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  rw [eq] at h ⊢
  exact pad_nonzero h

variable {k y : Vec g} {i : Fin g} {Q : Mark g} {m : ℕ}

def block (a : Vec g) (c : F.G) (P Q : Mark g) (y : Vec g) (j : Mesh.Grid g m) :=
  Rmat F (actual c P) a y *ₜ Dmat F (actual c Q) a *ₜ tr (cell F a j)

-- With a positive lag X tolerant of other coordinates, obtain valuation bound.
lemma block_bound (r : Port τ F) (hp : Over F P) (hq : Over F Q)
    (same : ∀ s, s ≠ i → P s = Q s) (hy : Pos y)
    (hk : 0 ≤ k) (hi : 0 < k i) (j : Mesh.Grid g m)
    {X : ℝ} (hx : 0 ≤ X) (e : k i * X ≤ k ⬝ᵥ lo a j - k ⬝ᵥ y) :
    ∀ᶠ n in U.f, ∀ u v,
      r.hue c (block a c P Q y j n u v) ≤ Apple.dist r.place (P i) (Q i) ^ tick n X := by
  have low : ∀ᶠ n in U.f, ∀ s, tick n (lo a j s) ≤ deg n (y s) → lo a j s ≤ y s := by
    refine eventually_all.mpr fun s => ?_
    rcases le_total (lo a j s) (y s) with h|h
    · exact .of_forall fun _ _ => h
    filter_upwards [tick_le (hy s).le h,deg_eq (hy s)] with n en fn gn using by omega
  have up : ∀ᶠ n in U.f, y i + X ≤ lo a j i →
      deg n (y i) + tick n X ≤ tick n (lo a j i) := by
    by_cases h : y i + X ≤ lo a j i
    · filter_upwards [tick_add (hy i).le hx, tick_le (add_nonneg (hy i).le hx) h,
        deg_eq (hy i)] with n e₁ e₂ e₃ _ using by omega
    exact .of_forall fun _ e' => (h e').elim
  filter_upwards [low,up] with n hn un u v
  let nn := Apple.dist_nonneg r.place (P i) (Q i)
  generalize hz : block a c P Q y j n u v = z
  rw [block,cmul_apply,cmul_apply,Rmat,rows, Matrix.mul_assoc (ins _ _ _ _ _)] at hz
  by_cases ne : z = 0
  · rw [ne]; simp only [map_zero]; positivity
  obtain ⟨w,hw,ew⟩ := pad_nonzero' (hz.trans_ne ne)
  obtain ⟨x,hy',ex⟩ := pad_nonzero (ew.symm.trans_ne (hz.trans_ne ne))
  have eq := hz.symm.trans (ew.trans ex)
  have dx := in_zero_iff.mp hy'
  have neg (s : Fin g) (hs : s ≠ i) : k s * (lo a j s - y s) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (hk s) (sub_nonpos.mpr (hn s ((hw s).1.trans ?_)))
    rw [← change_same (actual_over hq c) (eq.symm.trans_ne ne)
      (congrArg (twist c) (same s hs))]
    exact dx s
  have qi : y i + X ≤ lo a j i := by
    rw [← le_sub_iff_add_le', ← mul_le_mul_iff_right₀ hi]
    refine e.trans ?_
    rw [← dotProduct_sub,dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact add_le_of_nonpos_right (Finset.sum_nonpos fun s h => neg s (Finset.ne_of_mem_erase h))
  rw [eq]
  refine (Axis.contact (r.tinted c) (actual_over hq c) i x w).trans ?_
  rw [actual,actual,Function.comp_apply,Function.comp_apply, r.twist_dist (hp i) (hq i)]
  apply pow_le_pow_of_le_one nn (Apple.dist_le_one ..)
  exact Nat.le_sub_of_add_le' ((Nat.add_le_add_right (dx i) _).trans
    ((un qi).trans (hw i).1))


variable {l : ℝ} [BoxBranchAPI]

lemma Port.steer_real (r : Port τ F) {A : Coeff F a y}
    {X z H : ℝ} (hx : 0 ≤ X) (hz : 0 < z)
    (e : ∀ᶠ n in U.f, ∀ i j, r.hue c (A n i j) ≤ z ^ tick n X)
    (hl : 0 ≤ l) (le : l ≤ h)
    (hn : 0 ≤ H) (hh : H < Real.exp I.lo * (X*(-Real.log z) - (h-l)*r.log)) :
    Steers r.cast A (profile c I h) (profile c I l) H := by
  rw [← div_lt_iff₀' (Real.exp_pos _), lt_sub_iff_add_lt] at hh
  obtain ⟨t,low,high⟩ := exists_between hh
  have lp : 0 < r.log := logP_pos _
  have ht := (add_nonneg (div_nonneg hn (Real.exp_pos _).le)
    (mul_nonneg (sub_nonneg.mpr le) lp.le)).trans low.le
  have trend := (frame g).trend_ticks r.p ht
  rw [← lt_sub_iff_add_lt,div_lt_iff₀' (Real.exp_pos _)] at low
  refine r.steers hl le trend hn low ?_
  have time := (tick_limit hx).mul_const (-Real.log z)
  filter_upwards [e,Tendsto.eventually_lt trend time high] with n m lt i j
  apply (m i j).trans
  have hp : 0 < (r.p.val:ℝ) := by exact_mod_cast r.p.2.pos
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_inv,Real.log_pow, Real.log_pow, ← neg_le_neg_iff, neg_neg, ← mul_neg]
  rw [div_mul_eq_mul_div,div_lt_div_iff_of_pos_right (by positivity)] at lt
  exact lt.le

omit [BoxBranchAPI] in
private lemma latency {X K C L E a D H : ℝ}
    (hk : 0 < K) (hl : 0 < L) (he : 0 < E) (slope : K * L ≤ C)
    (ha : 0 ≤ a) (hd : 0 ≤ D)
    (time : K * H ≤ D * E * C) (lag : a + D < K * X) :
    0 ≤ X ∧ H < E * (X * C - a * L) := by
  constructor
  · exact nonneg_of_mul_nonneg_right ((add_nonneg ha hd).trans lag.le) hk
  apply lt_of_mul_lt_mul_left _ hk.le
  calc K * H ≤ D * E * C := time
       _ = E * (D*C) := by ring
       _ < E * (K*X*C - a*C) := by
        refine mul_lt_mul_of_pos_left ?_ he
        rw [lt_sub_iff_add_lt', ← add_mul]
        exact mul_lt_mul_of_pos_right lag ((mul_pos hk hl).trans_le slope)
       _ ≤ E * (K*X*C - a*(K*L)) := by gcongr
       _ = _ := by ring


variable {t u : ℝ}

lemma block_steer (r : Glass τ F) (hp : Over F P) (hq : Over F Q)
    (same : ∀ s, s ≠ i → P s = Q s) (hy : Pos y)
    (hk : 0 ≤ k) (hi' : 0 < k i) (step : h ≤ t)
    (slope : k i * r.log ≤ Apple.contact r.place (P i) (Q i))
    (time : k i * r.dur ≤ (t-h) * Real.exp I.lo * Apple.contact r.place (P i) (Q i))
    (j : Mesh.Grid g m)
    (lag : u + k ⬝ᵥ y + k ⬝ᵥ Mesh.span m a < h)
    (hl : 0 ≤ l) (le : l ≤ u) (cap : t - k ⬝ᵥ hi a j ≤ l) :
    Steers r.cast (block a c P Q y j) (profile c I u) (profile c I l) r.dur := by
  let X := (k ⬝ᵥ lo a j - k ⬝ᵥ y) / k i
  have e : k i * X = _ := mul_div_cancel₀ _ hi'.ne'
  have lp := logP_pos r.p.val
  have late : (u-l)+(t-h) < k i * X := by
    rw [e]
    rw [hi,dotProduct_add] at cap
    linarith
  obtain ⟨hx,hh⟩ := latency hi' lp (Real.exp_pos _) slope
    (sub_nonneg.mpr le) (sub_nonneg.mpr step) time late
  have pos := (mul_pos hi' lp).trans_le slope
  have dist : 0 < Apple.dist r.place (P i) (Q i) :=
    (hp i).dist_pos _ (hq i) (by rintro eq; rw [eq,Apple.contact_self] at pos; exact pos.false)
  exact r.steer_real hx dist (block_bound _ hp hq same hy hk hi' j hx e.le)
    hl le r.dur_nonneg hh

variable [Powered M]

omit [BoxBranchAPI] in
lemma sp_array_pass (r : Glass τ F) (ha : Pos a)
    {f : Vec g → ℝ} (p : Drop a h f) (e : Fits W F I h)
    {V : Width g} (eu : Fits V F I u) (hu : 0 ≤ u)
    {B : Coeff F y a} (ht : Tall V W B)
    (steer : ∀ (j : Mesh.Grid g m) {l}, 0 ≤ l → l ≤ u → f (hi a j) ≤ l →
      Steers r.cast (B *ₜ tr (cell F a j)) (profile c I u) (profile c I l) r.dur) :
    (r.seg M (row V W B)).push (r.sp (rect M V y c I u)) ≤
      r.sp (stair M W a c I zeroMark m f) := by
  rw [stair_array ha e p,Bus.sp_fill]
  apply Bus.test (u:=fun _ => r.sp (rect M W (Mesh.span m a) c I u))
  · rw [← Bus.sp_fill,array_rect]
    exact r.push_le (push_slot profile_step ht)
  intro j _
  change (r.seg M (row W W (tr (cell F a j)))).push _ ≤ _
  have tc : Tall W W (tr (cell F a j)) := tall_same (bound_tr cell_bound)
  rw [← Mor.seq_push, ← Glass.seg_seq,row_cmul _ _ tc]
  rcases le_total u (f (hi a j)) with le|le
  · exact r.push_le ((push_slot profile_step (ht.mul tc)).trans (rect_mono le_rfl le))
  let l := max (f (hi a j)) 0
  have el : Fits W F I l := (p.hi e ha j).max fits_zero
  have eq : rect M W (Mesh.span m a) c I (f (hi a j)) = rect M W (Mesh.span m a) c I l := by
    unfold l; rcases le_total 0 (f (hi a j)) with h|h
    · rw [max_eq_left h]
    · rw [max_eq_right h,rect_bot h,rect_bot le_rfl]
  rw [eq]
  exact ((power M).rowTests _ _).sends (ht.mul tc).2 profile_step profile_step
    eu.loaded.fits el.loaded.fits r.le
    (steer j (le_max_right ..) (max_le le hu) (le_max_left ..))

lemma slip (r : Glass τ F)
    (ha : Pos a) (hp : Over F P) (hq : Over F Q)
    (same : ∀ s, s ≠ i → P s = Q s)
    (hk : 0 ≤ k) (hi' : 0 < k i) (step : h ≤ t)
    (slope : k i * r.log ≤ Apple.contact r.place (P i) (Q i))
    (time : k i * r.dur ≤ (t-h) * Real.exp I.lo * Apple.contact r.place (P i) (Q i))
    (e : Fits W F I t) :
    r.sp (pit M W a c I P k h) ≤ r.sp (pit M W a c I Q k t) := by
  change r.sp (low M W a c I P (coneFn k h)) ≤ _
  rw [low_sp _ ha hp (e.mono step) (drop_cone hk)]
  refine iSup₂_le fun y dy => iSup₂_le fun u ⟨hu,lh⟩ => ?_
  change u < h - k ⬝ᵥ y at lh
  have eu := e.mono (le_trans (by linarith [dy.dot hk] : u ≤ h) step)
  have mesh : Tendsto (fun n => u + k ⬝ᵥ y + k ⬝ᵥ Mesh.span n a) atTop
      (nhds (u + k ⬝ᵥ y)) := by
    have d : Continuous ((k ⬝ᵥ ·) : Vec g → ℝ) := by fun_prop
    simpa using tendsto_const_nhds (x:=u+k ⬝ᵥ y) |>.add (d.tendsto _ |>.comp (span_tends a))
  obtain ⟨m,lag⟩ := (mesh.eventually (gt_mem_nhds ((lt_sub_iff_add_lt).mp lh))).exists
  have ap := actual_over hp c
  have aq := actual_over hq c
  let B := Rmat F (actual c P) a y *ₜ Dmat F (actual c Q) a
  obtain ⟨Z,ht⟩ := ((safe_T aq ha).tall W).exists
  have safe := safe_R ap dy
  have bs : Safe B := safe.mul (safe_D aq ha)
  obtain ⟨V,bt,rt⟩ := ((bs.tall Z).and (safe.tall W)).exists
  have cancel : B *ₜ Tmat F (actual c Q) a = Rmat F (actual c P) a y := by
    funext n; unfold B
    rw [cmul_assoc,cmul_apply,cmul_apply,DT aq,Matrix.mul_one]
  rw [tile_eq dy.pos,sp_span r eu.loaded rt ((split_R ap dy).plenty r),
      ← cancel, ← row_cmul _ _ ht,r.seg_seq, Mor.seq_push]
  have p := drop_cone (a:=a) (h:=t) hk
  have inside := sp_array_pass (M:=M) (c:=c) (m:=m) r ha p (e.wider ht.1)
    (eu.wider rt.1) hu.le bt (by
      intro j l hl le cap
      exact block_steer r hp hq same dy.pos hk hi' step slope time j lag hl le cap)
  refine le_trans (Mor.push_mono _ inside) (r.push_le ?_)
  rw [(carry_T e ht).stair ha p]
  exact stair_le ha hq e p

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
