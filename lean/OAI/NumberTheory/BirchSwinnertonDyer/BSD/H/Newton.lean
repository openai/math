module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.ImplBase

/-!
# Newton pairs

Encode the polynomial basis changes through their coefficient arrays.
We must bound costs at *every* finite place, and ℓ¹ masses under translation
at each infinite place.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.H.Newton
open Filter

variable {I : Type} [Fintype I]

abbrev Multi (I : Type) := I → ℕ

open Classical in
def e (i : I) : Multi I := Pi.single i 1

omit [Fintype I] in
@[simp] lemma e_self (i : I) : e i i = 1 := by classical simp [e]

omit [Fintype I] in
@[simp] lemma e_ne {i j : I} (h : j ≠ i) : e i j = 0 := by classical simp [e,h]

def wt (w : I → ℝ) (m : Multi I) := ∑ i, w i * m i

@[simp] lemma wt_add (w : I → ℝ) (m n) :
    wt w (m+n) = wt w m + wt w n := by simp [wt,mul_add,Finset.sum_add_distrib]

@[simp] lemma wt_zero (w : I → ℝ) : wt w 0 = 0 := by simp [wt]

@[simp] lemma wt_e (w : I → ℝ) (i) : wt w (e i) = w i := by
  classical
  simp [wt,e,Pi.single_apply]

lemma wf (w : I → ℝ) (hw : ∀ i, 0 < w i) : WellFounded (fun m n => wt w m < wt w n) := by
  let R m n := wt w m ≤ wt w n
  have : IsPreorder _ R := { refl := fun _ => le_rfl, trans := fun _ _ _ => le_trans }
  have h : WellQuasiOrdered R := by
    intro f
    obtain ⟨a,b,hab,he⟩ := wellQuasiOrdered_le f
    exact ⟨a,b,hab, Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (he i)) (hw i).le⟩
  exact Subrelation.wf (fun a => ⟨a.le,a.not_ge⟩) h.wellFounded

variable {F : Type} [Field F]

abbrev Vec (I F : Type) [Field F] := Multi I →₀ F

section
omit [Fintype I]

/-- Multiply by variable i (on coefficients, i.e. raise degree). -/
def shift (i : I) : Vec I F →ₗ[F] Vec I F := Finsupp.lmapDomain F F (· + e i)

@[simp] lemma shift_self (i : I) (T : Vec I F) (m) : shift i T (m+e i) = T m :=
  Finsupp.mapDomain_apply_of_injective (add_left_injective _) ..

lemma shift_support {i : I} {T : Vec I F} {n} (h : shift i T n ≠ 0) :
    ∃ m, T m ≠ 0 ∧ m+e i = n := by
  classical
  simpa using Finsupp.mapDomain_support
    (Finsupp.mem_support_iff.mpr h)

def bump (i : I) : (Multi I → F) →ₗ[F] (Multi I → F) where
  toFun f m := if m i = 0 then 0 else f (m - e i)
  map_add' _ _ := by ext; simp; split <;> simp
  map_smul' _ _ := by ext; simp

lemma bump_self (i : I) (f : Multi I → F) (m) : bump i f (m+e i) = f m := by simp [bump, show m + e i - e i = m by ext; simp]

lemma bump_zero (i : I) (f : Multi I → F) (m) (h : m i = 0) : bump i f m = 0 :=
  _root_.ite_eq_left h

lemma e_le (i : I) (m) (h : m i ≠ 0) : e i ≤ m := by
  intro j
  rcases eq_or_ne j i with rfl | g
  · simpa using Nat.one_le_iff_ne_zero.mpr h
  · simp [g]

end

/-- Translated row coefficients. -/
def entry (z : I → F) (m n : Multi I) : F :=
  ∏ i, Band.entry (z i) (m i,n i)

def row (z : I → F) : Vec I F →ₗ[F] (Multi I → F) :=
  Finsupp.linearCombination F (entry z)

open Polynomial in
lemma entry_shift (z : I → F) (i : I) (m) :
    entry z (m+e i) = bump i (entry z m) + z i • entry z m := by
  classical
  let rest (m' n : Multi I) := ∏ j ∈ Finset.univ.erase i, Band.entry (z j) (m' j,n j)
  have h (u v) : entry z u v = Band.entry (z i) (u i,v i) * rest u v :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hl (n) : rest (m+e i) n = rest m n :=
    Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
  have hr (n) : rest m (n+e i) = rest m n :=
    Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
  funext n
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul,h,h,hl]
  rcases eq_or_ne (n i) 0 with hn | hn
  · rw [bump_zero _ _ _ hn,hn]
    simp [Band.entry,pow_succ,mul_add]
    ring
  · obtain ⟨w,rfl⟩ := exists_add_of_le (e_le i n hn)
    rw [add_comm (e i) w,bump_self, h, hr]
    simp [Band.entry,pow_succ,mul_add]
    ring

lemma row_shift (z : I → F) (i : I) (T : Vec I F) :
    row z (shift i T) = bump i (row z T) + z i • row z T := by
  induction T using Finsupp.induction_linear with
  | zero => simp
  | add T U ih jh => simp [ih,jh]; abel
  | single => simp [row,shift,entry_shift]; rw [smul_comm]

variable (q : I → I → F)

def step (i : I) (c : F) (T : Vec I F) :=
  shift i T - (∑ j, q i j • shift j T) - c • T

lemma row_step (z : I → F) (i : I) (c : F) (T : Vec I F) :
    row z (step q i c T) =
      ((z i - ∑ j, q i j * z j) - c) • row z T +
      (bump i (row z T) - ∑ j, q i j • bump j (row z T)) := by
  simp [step,row_shift,sub_smul,mul_smul,Finset.sum_smul,Finset.sum_add_distrib]
  abel

structure Lower (w : I → ℝ) (T : Vec I F) (m : Multi I) : Prop where
  diag : T m = 1
  lt {n} : n ≠ m → T n ≠ 0 → wt w n < wt w m

lemma Lower.le {w T} {m : Multi I} (h : Lower (F:=F) w T m) {n} (hn : T n ≠ 0) :
    wt w n ≤ wt w m :=
  if e : n = m then by rw [e] else (h.lt e hn).le

lemma lower_step {w T} {m : Multi I}
    (i : I) (c : F) (hw : 0 < w i) (hq : ∀ j, q i j ≠ 0 → w j < w i)
    (h : Lower w T m) :
    Lower w (step q i c T) (m+e i) := by
  have eq (n) (hn : wt w m + w i ≤ wt w n) : step q i c T n = shift i T n := by
    have hz : T n = 0 := by_contra fun g => ((lt_add_of_pos_right _ hw).trans_le hn).not_ge (h.le g)
    simp only [step,Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.finsetSum_apply,hz,smul_zero,sub_zero]
    rw [Finset.sum_eq_zero,sub_zero]
    intro j _
    rw [smul_eq_mul]
    by_contra! hne
    obtain ⟨r,hr,rfl⟩ := shift_support (right_ne_zero_of_mul hne)
    rw [wt_add,wt_e] at hn
    exact (add_lt_add_of_le_of_lt (h.le hr) (hq j (left_ne_zero_of_mul hne))).not_ge hn
  refine ⟨by rw [eq _ (by simp),shift_self,h.diag], ?_⟩
  intro n hn g
  rw [wt_add,wt_e]
  by_contra! hle
  rw [eq n hle] at g
  obtain ⟨r,hr,rfl⟩ := shift_support g
  rw [wt_add,wt_e] at hle
  exact (h.lt (fun e => hn (by rw [e])) hr).not_ge (by linarith only [hle])

variable [NumberField F] [Places F]

lemma abs_sub_le {v : FPlace F} {x y : F} {b : ℝ} (hx : v.abs x ≤ b) (hy : v.abs y ≤ b) :
    v.abs (x-y) ≤ b := by
  rw [sub_eq_add_neg]
  exact (v.isNonarchimedean_abs x (-y)).trans (max_le hx (by simpa))

lemma abs_sum_le {J : Type*} {s : Finset J} {f : J → F} {v : FPlace F} {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ j, v.abs (f j) ≤ b) : v.abs (∑ j ∈ s, f j) ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (v.isNonarchimedean_abs ..).trans (max_le (h _) ih)

def Safe (v : FPlace F) (w : I → ℝ) (T : Vec I F) (m : Multi I) : Prop :=
  ∀ n, v.abs (T n) ≤ Real.exp (wt w m - wt w n)

lemma safe_step (v : FPlace F) {w T} {m : Multi I}
    (i : I) (c : F) (hc : v.abs c ≤ Real.exp (w i))
    (hq : ∀ j, v.abs (q i j) ≤ Real.exp (w i - w j))
    (h : Safe v w T m) :
    Safe v w (step q i c T) (m+e i) := by
  intro n
  have hf (j : I) : v.abs (shift j T n) ≤ Real.exp (wt w m + w j - wt w n) := by
    rcases eq_or_ne (shift j T n) 0 with hz | hz
    · rw [hz,map_zero]; positivity
    obtain ⟨r,_,rfl⟩ := shift_support hz
    simpa using h r
  simp only [step,Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.finsetSum_apply,
    smul_eq_mul,wt_add,wt_e]
  refine abs_sub_le (abs_sub_le (hf i) (abs_sum_le (by positivity) (fun j => ?_))) ?_
  · rw [map_mul]
    refine (mul_le_mul (hq j) (hf j) (v.abs.nonneg _) (by positivity)).trans_eq ?_
    rw [← Real.exp_add]; ring_nf
  · rw [map_mul]
    refine (mul_le_mul hc (h n) (v.abs.nonneg _) (by positivity)).trans_eq ?_
    rw [← Real.exp_add]; ring_nf

/-- Archimedean ℓ¹ bound. -/
def Mass (σ : IPlace F) (w : I → ℝ) (f : Multi I → F) (b : ℝ) : Prop :=
  ∀ s : Finset (Multi I), ∑ n ∈ s, σ.abs (f n) * Real.exp (wt w n) ≤ b

namespace Mass

variable {σ : IPlace F} {w : I → ℝ} {f g : Multi I → F} {b c : ℝ}

lemma mono (h : Mass σ w f b) (e : b ≤ c) : Mass σ w f c :=
  fun s => (h s).trans e

lemma add (h : Mass σ w f b) (k : Mass σ w g c) : Mass σ w (f+g) (b+c) := by
  intro s
  apply le_trans _ (add_le_add (h s) (k s))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (σ.abs.add_le ..) (Real.exp_pos _).le

lemma sub (h : Mass σ w f b) (k : Mass σ w g c) : Mass σ w (f-g) (b+c) := by
  rw [sub_eq_add_neg]
  exact h.add (fun s => by simpa using k s)

lemma smul (h : Mass σ w f b) (a : F) : Mass σ w (a • f) (σ.abs a * b) := by
  intro s
  simpa [Finset.mul_sum,mul_assoc] using mul_le_mul_of_nonneg_left (h s) (σ.abs.nonneg a)

lemma sum {J : Type*} {f : J → Multi I → F} {b : J → ℝ}
    (h : ∀ j, Mass σ w (f j) (b j)) (s : Finset J) :
    Mass σ w (∑ j ∈ s, f j) (∑ j ∈ s, b j) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro t; simp
  | @insert j s hj ih => simpa [hj] using (h j).add ih

lemma bump_le (h : Mass σ w f b) (i : I) :
    Mass σ w (bump i f) (Real.exp (w i) * b) := by
  classical
  intro s
  let t := s.preimage (· + e i) (add_left_injective _).injOn
  apply le_trans _ (mul_le_mul_of_nonneg_left (h t) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  apply ge_of_eq
  refine Finset.sum_of_injOn (· + e i) (add_left_injective _).injOn
    (fun _ hx => by simpa [t] using hx) ?_ ?_
  · intro n hn hi
    rw [bump_zero, map_zero, zero_mul]
    by_contra g
    obtain ⟨r,er⟩ := exists_add_of_le (e_le i n g)
    rw [add_comm] at er
    exact hi ⟨r, Finset.mem_preimage.mpr (by rwa [← er]), er.symm⟩
  · intro _ _
    rw [bump_self,wt_add,wt_e,Real.exp_add]
    ring

end Mass

def radius (σ : IPlace F) (w : I → ℝ) (z : I → F) (i : I) (c : F) :=
  σ.abs ((z i - ∑ j, q i j * z j) - c) +
    (Real.exp (w i) + ∑ j, σ.abs (q i j) * Real.exp (w j))

lemma mass_step (σ : IPlace F) (w : I → ℝ) (z : I → F) (i : I) (c : F) {T b}
    (h : Mass σ w (row z T) b) :
    Mass σ w (row z (step q i c T)) (radius q σ w z i c * b) := by
  rw [row_step,radius,add_mul,add_mul,Finset.sum_mul]
  simp only [mul_assoc]
  exact (h.smul _).add ((h.bump_le i).sub (Mass.sum (fun _ => (h.bump_le _).smul _) _))

lemma radius_ge (σ : IPlace F) (w : I → ℝ) (z : I → F) (i : I) (c : F) :
    Real.exp (w i) ≤ radius q σ w z i c :=
  (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (σ.abs.nonneg _) (Real.exp_pos _).le)).trans
    (le_add_of_nonneg_left (σ.abs.nonneg _))

def waste (v : I → ℝ) (m : Multi I) := ∑ i, if m i = 0 then 0 else v i

lemma waste_shift (v : I → ℝ) (m : Multi I) (i : I) :
    waste v (m+e i) = waste v m + (if m i = 0 then v i else 0) := by
  rw [← sub_eq_iff_eq_add', waste,waste, ← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp; split <;> simp
  · intro j _ hj; simp [hj]
  · simp

variable (B : I → F)

/-- Newton change-of-basis test. Uniform in weight vectors. -/
structure Stamp (m : Multi I) (T : Vec I F) : Prop where
  lower (w : I → ℝ) : (∀ i, 0 < w i) →
    (∀ i j, q i j ≠ 0 → w j < w i) → Lower w T m
  safe (v : FPlace F) (w : I → ℝ) :
    (∀ i, v.abs (B i) ≤ Real.exp (w i)) →
    (∀ i j, v.abs (q i j) ≤ Real.exp (w i - w j)) → Safe v w T m
  arch (σ : IPlace F) (u v : I → ℝ) (z : I → F) :
    (∀ i, 0 ≤ v i) →
    (∀ i, radius q σ u z i 0 * radius q σ u z i (B i) ≤ Real.exp (2*(u i + v i))) →
    Mass σ u (row z T) (Real.exp (wt (u+v) m + waste v m))

lemma stamp_zero : Stamp q B 0 (Finsupp.single 0 1) := by
  classical
  constructor
  · exact fun _ _ _ => ⟨by simp,fun hn h => (h (by simp [hn])).elim⟩
  · intro _ _ _ _ n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simpa [hn] using (Real.exp_pos _).le
  · intro σ u v z _ _ s
    have h n : (row z (Finsupp.single 0 1)) n = if n = 0 then 1 else 0 := by
      simp [row,entry,Band.entry,Polynomial.coeff_one,Finset.prod_boole,funext_iff]
    simp [h,waste]
    split <;> simp

lemma stamp_one {m T} (h : Stamp q B m T) (i) (hi : m i = 0) :
    Stamp q B (m+e i) (step q i 0 T) := by
  constructor
  · exact fun w hw g => lower_step _ _ _ (hw _) (g _) (h.lower w hw g)
  · exact fun v w hw g => safe_step _ _ _ _ (by rw [map_zero]; positivity) (g _)
      (h.safe v w hw g)
  · intro σ u v z hv hg
    have hr : radius q σ u z i 0 ≤ Real.exp (u i + v i + v i) := by
      have lo := (Real.exp_pos _).le.trans (radius_ge q σ u z i 0)
      apply le_of_mul_le_mul_right _ (Real.exp_pos (u i))
      rw [← Real.exp_add, show u i + v i + v i + u i = 2*(u i + v i) by ring]
      exact (mul_le_mul_of_nonneg_left (radius_ge ..) lo).trans (hg i)
    apply (mass_step _ _ _ _ _ _ (h.arch σ u v z hv hg)).mono
    apply (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le).trans_eq
    rw [← Real.exp_add, wt_add, wt_e, Pi.add_apply,waste_shift,_root_.ite_eq_left hi]
    ring_nf

lemma stamp_two {m T} (h : Stamp q B m T) (i) :
    Stamp q B (m+e i+e i) (step q i (B i) (step q i 0 T)) := by
  constructor
  · exact fun w hw g => lower_step _ _ _ (hw _) (g _)
      (lower_step _ _ _ (hw _) (g _) (h.lower w hw g))
  · exact fun v w hw g => safe_step _ _ _ _ (hw i) (g _)
      (safe_step _ _ _ _ (by rw [map_zero]; positivity) (g _) (h.safe v w hw g))
  · intro σ u v z hv hg
    apply (mass_step _ _ _ _ _ _ (mass_step _ _ _ _ _ _ (h.arch σ u v z hv hg))).mono
    rw [mul_left_comm, ← mul_assoc]
    apply (mul_le_mul_of_nonneg_right (hg i) (Real.exp_pos _).le).trans
    simp only [← Real.exp_add, Real.exp_le_exp, wt_add, wt_e, Pi.add_apply,waste_shift]
    split_ifs <;> linarith only [hv i]

theorem stamp (m : Multi I) : ∃ T, Stamp q B m T := by
  let w : I → ℝ := fun _ => 1
  induction m using (wf w (fun _ => zero_lt_one)).induction with
  | h m ih =>
    by_cases h : ∀ i, m i = 0
    · obtain rfl : m = 0 := funext h
      exact ⟨_,stamp_zero q B⟩
    obtain ⟨i,hi⟩ := not_forall.mp h
    obtain ⟨r,rfl⟩ := exists_add_of_le (e_le i m hi)
    rw [add_comm]
    by_cases hr : r i = 0
    · obtain ⟨_,hT⟩ := ih r (by simp [w])
      exact ⟨_,stamp_one q B hT i hr⟩
    obtain ⟨s,rfl⟩ := exists_add_of_le (e_le i r hr)
    obtain ⟨_,hT⟩ := ih s (by
      rw [wt_add,wt_add,wt_e,show w i = 1 from rfl]; linarith)
    rw [add_comm (e i) s]
    exact ⟨_,stamp_two q B hT i⟩

omit [NumberField F] [Places F] in
lemma row_expand (T : Vec I F) (z : I → F) (n) :
    row z T n = ∑ k ∈ T.support, T k * entry z k n := by
  rw [row, Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply]; rfl

omit [NumberField F] [Places F] in
lemma row_diag [DecidableEq (Multi I)] (T : Vec I F) (z : I → F) (n m)
    (h : T m = 1) :
    row z T n = entry z m n + ∑ k ∈ T.support.erase m, T k * entry z k n := by
  rw [row_expand, ← Finset.add_sum_erase _ _ (Finsupp.mem_support_iff.mpr
      (show T m ≠ 0 from h.trans_ne one_ne_zero)), h, one_mul]

lemma row_integral (T : Vec I F) (v : FPlace F) (z : I → F)
    (h : ∀ k, v.abs (T k) ≤ 1) (hz : ∀ i, v.abs (z i) ≤ 1)
    (n) : v.abs (row z T n) ≤ 1 := by
  rw [row_expand]
  apply abs_sum_le zero_le_one
  intro k
  rw [map_mul, entry, map_prod]
  exact _root_.le_trans (_root_.mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => v.abs.nonneg _) (h k))
    (Finset.prod_le_one₀ (fun _ _ => v.abs.nonneg _) (fun _ _ => Band.entry_le (hz _) _))

end BSD.H.Newton

namespace BSD.H.Sensor
open Filter Newton Topology PF

variable {F : Type} [Field F] [NumberField F] [Places F]
    {A : Type} (s : Sensor F A)

abbrev M := Multi s.I
abbrev Pair := s.M × s.M
def plain (x : A) (r : s.Pair) := entry (fun i => s.z i x) r.1 r.2

abbrev u (σ : IPlace F) (i : s.I) := s.cert.u i σ
abbrev v (σ : IPlace F) (i : s.I) := s.cert.v i σ
def gross (σ : IPlace F) := ∑ i, s.v σ i

def Clean (dye : A → s.Pair → F) (w : s.I → ℝ) : Prop :=
  (∀ i, 0 < w i) ∧
    TriStep 1 (wt w) (fun m (r : A × s.M) => s.plain r.1 (m,r.2))
      (fun m r => dye r.1 (m,r.2))

structure Dye where
  val : A → s.Pair → F
  clean : ∀ᶠ r : ℝ in atTop, ∀ᶠ w in 𝓝 (fun i => r * (s.band i).a), s.Clean val w
  basic : ∀ᶠ v in cofinite, ∀ x, BasicAt v (val x)
  arch (x : A) (σ : IPlace F) (m : s.M) :
    Mass σ (s.u σ) (fun n => val x (m,n))
      (Real.exp (wt (s.u σ + s.v σ) m + s.gross σ))

private def rim := (atTop : Filter ℝ).bind (fun r => 𝓝 (fun i => r * (s.band i).a))

private lemma rim_aux (g : (s.I → ℝ) → ℝ) (hg : Continuous g) {c : ℝ} (hc : 0 < c)
    (h : ∀ r, g (fun i => r * (s.band i).a) = r*c) (x : F) :
    ∀ᶠ w in s.rim, 0 < g w ∧ ∀ v : FPlace F, v.abs x ≤ Real.exp (g w) := by
  obtain ⟨b,hb,hx⟩ := abs_bound x
  change ∀ᶠ r : ℝ in atTop, ∀ᶠ w in 𝓝 (fun i => r * (s.band i).a), _
  filter_upwards [eventually_gt_atTop (b/c)] with r hr
  have : b < g (fun i => r * (s.band i).a) := by rw [h]; exact (div_lt_iff₀ hc).mp hr
  exact (hg.continuousAt.eventually (lt_mem_nhds this)).mono fun w hw =>
    ⟨hb.trans_lt hw,fun v => (hx v).trans (Real.exp_le_exp.mpr hw.le)⟩

theorem exists_dye : Nonempty s.Dye := by
  classical
  obtain ⟨q,B,hq,hg⟩ := s.cert.gauge
  choose T h using stamp q B
  refine ⟨⟨fun x r => row (fun i => s.z i x) (T r.1) r.2, ?_,?_,?_⟩⟩
  · change ∀ᶠ w in s.rim, s.Clean _ w
    have h1 := eventually_all.mpr (fun i => s.rim_aux (fun w => w i)
      (continuous_apply _) (s.band i).pos (fun _ => rfl) (B i))
    have h2 := eventually_all.mpr (fun i => eventually_all.mpr (fun j =>
      eventually_all.mpr (fun hij => s.rim_aux (fun w => w i - w j) (by fun_prop)
        (sub_pos.mpr (hq i j hij)) (fun _ => (mul_sub ..).symm) (q i j))))
    filter_upwards [h1,h2] with w hw hq
    have hp i := (hw i).1
    refine ⟨hp, fun m => ?_⟩
    have low := (h m).lower w hp (fun i j hij => sub_pos.mp (hq i j hij).1)
    refine ⟨(T m).support.erase m,T m,fun k hk =>
      ⟨low.lt (Finset.mem_erase.mp hk).1
        (Finsupp.mem_support_iff.mp (Finset.mem_erase.mp hk).2), fun v => ?_⟩,
      fun _ => row_diag _ _ _ _ low.diag⟩
    rw [one_mul]
    refine (h m).safe v w (fun i => (hw i).2 v) (fun i j => ?_) k
    rcases eq_or_ne (q i j) 0 with e | e
    · rw [e,map_zero]; positivity
    · exact (hq i j e).2 v
  · filter_upwards [eventually_all.mpr (fun i => cofinite_abs (B i)),
      eventually_all.mpr (fun i => eventually_all.mpr (fun j => cofinite_abs (q i j)))]
      with v hb hq x r
    refine row_integral _ _ _ (fun k => ?_) (fun _ => s.integral ..) _
    simpa [wt] using (h r.1).safe v 0 (by simpa) (by simpa) k
  · intro x σ m
    have hv i : 0 ≤ s.v σ i := s.cert.nonneg ..
    refine ((h m).arch σ (s.u σ) (s.v σ) _ hv (fun i => by
      simpa [radius] using hg i x σ)).mono ?_
    exact Real.exp_le_exp.mpr (add_le_add le_rfl (Finset.sum_le_sum fun _ _ =>
      by split <;> first | exact le_rfl | exact hv _))

private lemma geometric (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, Total (fun m : s.M => Real.exp (-wt (fun _ => δ) m)) (Real.exp C) := by
  have hgeom := hasSum_geometric_of_lt_one (Real.exp_pos (-δ)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ))
  have h : Total (fun n : ℕ => Real.exp (-(δ*n))) (1 - Real.exp (-δ))⁻¹ := by
    simp_rw [mul_comm δ, ← mul_neg, Real.exp_nat_mul]
    have hp : ∀ n : ℕ, 0 ≤ Real.exp (-δ) ^ n := fun _ => by positivity
    exact ⟨hp,fun t => sum_le_hasSum t (fun _ _ => hp _) hgeom⟩
  have hp : 0 < (1 - Real.exp (-δ))⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ)))
  use ∑ _ : s.I, Real.log (1 - Real.exp (-δ))⁻¹
  simp only [wt,← Finset.sum_neg_distrib,Real.exp_sum,Real.exp_log hp]
  exact Total.pi (fun _ => h)

def penalty (δ : ℝ) (C : IPlace F → ℝ) (p : s.Pair) (σ : IPlace F) :=
  wt (fun i => s.u σ i + (s.v σ i + δ)) p.1 - wt (s.u σ) p.2 + C σ

lemma Dye.cover {s : Sensor F A} (D : s.Dye) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C, ∀ x, Fits (D.val x) (s.penalty δ C) 1 := by
  classical
  obtain ⟨c,hc⟩ := s.geometric δ hδ
  refine ⟨fun σ => s.gross σ + c, fun x => fit ?_⟩
  intro σ t
  have ht : t ⊆ (t.image Prod.fst) ×ˢ (t.image Prod.snd) :=
    fun _ hp => Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hp,Finset.mem_image_of_mem _ hp⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ =>
      mul_nonneg (σ.abs.nonneg _) (Real.exp_pos _).le)).trans
  rw [Finset.sum_product, ← Real.exp_zero, ← add_neg_cancel c, Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right (hc.bound (t.image Prod.fst)) (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ => ?_
  let z := -wt (fun i => s.u σ i + (s.v σ i + δ)) m - (s.gross σ + c)
  have e (n : s.M) :
      -s.penalty δ (fun τ => s.gross τ + c) (m,n) σ = wt (s.u σ) n + z := by
    dsimp [penalty,z]; ring
  simp_rw [e, Real.exp_add, ← mul_assoc]
  rw [← Finset.sum_mul]
  apply (mul_le_mul_of_nonneg_right (D.arch x σ m _) (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_add, ← Real.exp_add]
  simp [z,wt,add_mul,Finset.sum_add_distrib]
  ring_nf

end BSD.H.Sensor

end OAI.NumberTheory.BirchSwinnertonDyer
