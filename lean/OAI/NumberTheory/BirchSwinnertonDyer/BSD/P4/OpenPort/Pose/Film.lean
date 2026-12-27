module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Pose.Meter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpenPortWind
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DWt.Decaying

/-!
# Affine clock law; step plates and their error
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.OpenPort.Pose

open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth Slice P3.Vol P3.Stars

variable {P : Probe} [P.Saturated]
local notation "H" => PropCat.complexify P

variable {I J : Type} {w : I → ℝ} {S : I → Slot P}

/-- Estimates for some fixed and some moving sector families. -/
structure Vent (S : I → Slot P) (w : I → ℝ) : Prop where
  cap {J : Type} (g : J → I) {U : J → Set ℝ} (hu : ∀ j, (U j).OrdConnected) :
    Runs (w ∘ g) (w ∘ g) 0 0 (fun j => ((S (g j)).cap (U j)).mat)
  digit {J : Type} (g : J → I) (f : J → Aff)
      (hf : ExpLin (w ∘ g) (fun j => ell (f j).slope)) :
    Clock.Wind (w ∘ g) (w ∘ g) (fun j => ((S (g j)).whole (f j)).bits) ∧
    Clock.Wind (w ∘ g) (w ∘ g) (fun j => ((S (g j)).frac (f j)).bits)

lemma Vent.reindex (h : Vent S w) (g : J → I) : Vent (S ∘ g) (w ∘ g) where
  cap f := h.cap (g ∘ f)
  digit f := h.digit (g ∘ f)

namespace Slot

structure Lens (S : Slot P) : Prop where
  digit {J : Type} (f : J → Aff) (hf : ExpLin 0 (fun j => ell (f j).slope)) :
    Clock.Wind 0 0 (fun j => (S.whole (f j)).bits) ∧
    Clock.Wind 0 0 (fun j => (S.frac (f j)).bits)

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Pose.Vent.lens (h : Vent S w) (i : I) :
    (S i).Lens where
  digit f hf := by
    obtain ⟨h₁,h₂⟩ := h.digit (fun _ => i) f (hf.mono (.const _ 0))
    exact ⟨h₁.mono (.const _ _) (.const _ _), h₂.mono (.const _ _) (.const _ _)⟩

namespace Lens
variable {S : Slot P} (L : S.Lens)

def full (L : S.Lens) (f : Aff) : S.Watch :=
  ⟨S.whole f, (L.digit (fun _ => f) (.const _ _)).1.tame ()⟩

def fraction (L : S.Lens) (f : Aff) : S.Watch :=
  ⟨S.frac f, (L.digit (fun _ => f) (.const _ _)).2.tame ()⟩

abbrev time (f : Aff) := (L.full f).clock.time
abbrev heart (f : Aff) := (L.full f).clock.wheel
abbrev skin (f : Aff) := (L.fraction f).clock.wheel

private lemma rate (f : Aff) {c : I → ℝ} (hc : ∀ i, |c i| ≤ 1) :
    Runs 0 0 0 0 (fun i => (L.time (f.scale (c i))).asHom.mat) := by
  have h : ExpLin 0 (fun i => ell (f.scale (c i)).slope) := by
    refine (ExpLin.const _ (ell f.slope)).of_le' fun i => ?_
    change |ell (c i*f.slope)| ≤ _
    rw [abs_of_nonneg (ell_nonneg _)]
    unfold ell
    rw [abs_mul]
    exact Real.log_le_log (by positivity)
      (by gcongr; exact mul_le_of_le_one_left (abs_nonneg _) (hc i))
  let g i := f.scale (c i)
  have ends (s : ℝ) : Moderate 0 (fun i => g i s) := by
    simpa only [g, Aff.scale_apply] using
      (((Moderate.const 0 (1:ℝ)).of_le' hc).mul (.const _ (f s)))
  have hlo := (ends S.q.l).min (ends S.q.r)
  have hhi := (ends S.q.l).max (ends S.q.r)
  refine Clock.Wind.time (x := fun i => (L.full (g i)).clock) (L.digit g h).1 hlo ?_
  refine ((Moderate.const _ (1:ℝ)).max ((Moderate.const _ (2:ℝ)).mul
    (hhi.sub hlo))).of_le' fun i => ?_
  rw [abs_of_pos (ClockFace.width_pos _)]
  exact ClockFace.cover_width _ _

private lemma bounded_periodic {X : DSeq (Ban ℝ P)}
    (E : ℝ →+ Mat X X) (he : E 1 = 0)
    (hr : ∀ c : ℕ → ℝ, (∀ n, |c n| ≤ 1) →
      Runs 0 0 0 0 (fun n => E (c n))) (x : ℝ) :
    E x = 0 := by
  let c (n : ℕ) := Int.fract ((2:ℝ)^n*x)
  have num (n : ℕ) : Real.exp (-(Real.log 2 * n)) = ((2:ℝ)^n)⁻¹ := by
    rw [Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have eq (n : ℕ) : Real.exp (-(Real.log 2 * n)) • E (c n) = E x := by
    let k := ⌊(2:ℝ)^n*x⌋
    have h : c n = (2^n:ℕ) • x - k • (1:ℝ) := by
      simp [c,k,Int.fract,-Int.self_sub_floor,nsmul_eq_mul,zsmul_eq_mul]
    rw [h,map_sub,map_nsmul,map_zsmul,he,smul_zero,sub_zero,num,
      ← Nat.cast_smul_eq_nsmul ℝ]
    push_cast
    rw [inv_smul_smul₀ (by positivity)]
  obtain ⟨l,-,hl⟩ := hr c fun n => by
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  have scaled := hl.smul (a := fun n : ℕ => Real.exp (-(Real.log 2 * n)))
    (e := fun n => -(Real.log 2 * n)) (by simp)
  exact DWt.zero_of_decay (Real.log_pos (show 1 < (2:ℝ) by norm_num))
     (((scaled.congr eq).mono (.const _ 0)).of_le (fun _ => by simp))

lemma scale (f : Aff) (c : ℝ) : L.time (f.scale c) = c • L.time f := by
  let g (r : ℝ) := (L.time (f.scale r)).asHom.mat - r • (L.time f).asHom.mat
  have hadd (r s : ℝ) : g (r+s) = g r + g s := by
    have h : L.time (f.scale r) + L.time (f.scale s) = L.time (f.scale (r+s)) :=
      Watch.add_time _ _ _ (fun t _ => by
        change f.scale r t + f.scale s t = _
        rw [Aff.scale_apply, Aff.scale_apply, ← add_mul]
        exact (f.scale_apply _ _).symm)
    unfold g
    rw [← h, add_smul, sub_add_sub_comm]
    rfl
  have h0 : g 0 = 0 := by simpa using hadd 0 0
  let E := AddMonoidHom.mk' g hadd
  apply MatSystem.hom_ext
  apply sub_eq_zero.mp
  refine bounded_periodic E ?_ ?_ c
  · change g 1 = 0
    have : f.scale 1 = f := by cases f; simp [Aff.scale]
    simp [g,this]
  intro d hd
  have ha : Runs 0 0 0 0 (fun _ : ℕ => (L.time f).asHom.mat) := by
    have h : f.scale 1 = f := by cases f; simp [Aff.scale]
    simpa [h] using L.rate f (fun _ : ℕ => le_of_eq abs_one)
  exact (L.rate f hd).sub
    (ha.smul_moderate (by simp only [Real.norm_eq_abs]
                          exact (Moderate.const _ 1).of_le' fun i => by simpa using hd i))

lemma heart_scale (f : Aff) (c : ℝ) (w : ℂ) :
    L.heart (f.scale c) w = L.heart f (c*w) :=
  Clock.wheel_scale _ _ _ (L.scale ..) _

lemma heart_affine (f : Aff) (w : ℂ) :
    L.heart f w = Complex.exp (-f.base*w) • (S.spoke.wheel (f.slope*w)) := by
  let j : Aff := ⟨1,0⟩
  have same : L.time j = S.spoke.time :=
    (L.full j).congr_time S.native (fun s _ => by
      change 1 * s + 0 = s
      ring)
  have h : L.time (j.scale f.slope) = f.slope • S.spoke.time := by rw [L.scale, same]
  rw [← Clock.wheel_scale _ _ _ h]
  have eq : ∀ s, f s = (j.scale f.slope) s + f.base := by
    simp [Aff.apply, Aff.scale, j]
  have := (L.full f).translate (L.full _) .univ _ (fun s _ _ => eq s) w
  rw [cap_univ, Category.id_comp, Category.id_comp] at this
  exact this

lemma local_heart (f : Aff) (w : ℂ) {k : ℤ} {a : Set ℝ} (ha : S.Reads a)
    (h : ∀ s ∈ S.q.domain, s ∈ a → ⌊f s⌋ = k) :
    S.cap a ≫ L.heart f w = Complex.exp (-k*w) • (S.cap a ≫ L.skin f w) := by
  have := (L.full f).translate (L.fraction f) ha k (fun s hs hs' => by
    change f s = Int.fract (f s) + k
    rw [Int.fract,h s hs hs', sub_add_cancel]) w
  push_cast at this
  exact this

def residue (f : Aff) (d : ℕ) (w : ℂ) : S.Y ⟶ S.Y :=
  L.skin (f.scale (2^d)) (-(w / 2^d))

def chop (f : Aff) (d : ℕ) (w : ℂ) : S.Y ⟶ S.Y :=
  L.heart f w ≫ L.residue f d w

lemma local_chop (f : Aff) (w : ℂ) (d : ℕ) (t : ℝ)
    {a : Set ℝ} (ha : S.Reads a)
    (h : ∀ s ∈ S.q.domain, s ∈ a → bin d (f s) = bin d (f t)) :
    S.cap a ≫ L.chop f d w =
      Complex.exp (-head d (f t)*w) • S.cap a := by
  have h₁ := L.local_heart (f.scale (2^d)) (w/2^d) (k := bin d (f t)) ha
    (fun s hs hs' => by rw [Aff.scale_apply]; exact h _ hs hs')
  rw [L.heart_scale, show ((2^d:ℝ):ℂ) * (w/2^d) = w by push_cast; field_simp] at h₁
  have inv (g : Aff) (z : ℂ) : L.skin g z ≫ L.skin g (-z) = 𝟙 _ := by
    unfold skin; rw [← Clock.wheel_add, add_neg_cancel, Clock.wheel_zero]
  rw [chop,residue,← Category.assoc,h₁,Linear.smul_comp,Category.assoc,inv,Category.comp_id]
  rw [head]
  push_cast
  ring_nf

end Lens
end Slot
end BSD.P4.OpenPort.Pose

namespace BSD.P4.OpenPort.Pose

open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth Slice P3.Vol P3.Stars

variable {P : Probe} [P.Saturated]

namespace Slot
variable (S : Slot P)

def image (d : ℕ) : S.Y ⟶ S.Y := (S.q.frame d).take S.cap
def target : S.Y ⟶ S.Y := Real.exp (-S.q.shift) • S.spoke.wheel S.q.z

lemma read_gate (n : ℕ) : S.Reads (S.q.gate n) := .interval (S.q.gate_interval _)
lemma cap_gate_zero : S.cap (S.q.gate 0) = 0 :=
  cap_zero (S.read_gate _) (fun s hs (h : S.q.a s < (0:ℕ)) =>
    (S.q.a_nonneg hs).not_gt (by simpa using h))

namespace Lens
variable {S} (L : S.Lens)

include L in
lemma target_eq : S.target = L.heart S.q.a 1 ≫ L.heart S.q.b τ := by
  rw [L.heart_affine,L.heart_affine]
  simp only [Aim.a,Aim.b,mul_one,Complex.ofReal_zero,neg_zero,zero_mul,Complex.exp_zero,one_smul]
  rw [Linear.smul_comp, ← Clock.wheel_add]
  have h : ((S.q.z.im / (2 * Real.pi):ℝ):ℂ) * τ = S.q.z.im * Complex.I := by
    unfold τ; push_cast; field_simp
  rw [h, Complex.re_add_im, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.coe_smul]
  rfl

/-- Plate `d+1` is the step approximation indexed by `d`. -/
def plate (n : ℕ) : S.Y ⟶ S.Y :=
  S.cap (S.q.gate n) ≫ L.chop S.q.a (n-1) 1 ≫ L.chop S.q.b (n-1) τ

lemma plate_zero : L.plate 0 = 0 := by rw [plate,cap_gate_zero,Limits.zero_comp]

lemma plate_gate {m n : ℕ} (h : m ≤ n) :
    S.cap (S.q.gate n) ≫ L.plate m = L.plate m := by
  have : S.q.gate m ⊆ S.q.gate n :=
    fun x (hs : S.q.a x < m) => hs.trans_le (Nat.cast_le.mpr h)
  rw [plate,← Category.assoc,← cap_inter (S.read_gate _) (S.read_gate _),
    Set.inter_eq_self_of_subset_right this]

lemma local_plate (d : ℕ) (t : ℝ) {u : Set ℝ} (hu : S.Reads u)
    (h : ∀ s ∈ S.q.domain, s ∈ u → S.q.key d s = S.q.key d t) :
    S.cap u ≫ L.plate (d+1) = pulse d (S.q.a t) (S.q.b t) • S.cap u := by
  have ha := L.local_chop S.q.a 1 d t hu
    (fun _ hs h' => congrArg Prod.fst (h _ hs h'))
  have hb := L.local_chop S.q.b τ d t hu
    (fun _ hs h' => congrArg Prod.snd (h _ hs h'))
  have hg (s) (hs : s ∈ S.q.domain) (hu : s ∈ u) :
      s ∈ S.q.gate (d+1) ↔ S.q.a t < d+1 := by
    have hst : bin d (S.q.a s) = bin d (S.q.a t) := congrArg Prod.fst (h s hs hu)
    exact (bin_lt_iff hst (d+1)).trans (by simp)
  rw [plate, Nat.add_sub_cancel, ← Category.assoc,
    ← cap_inter hu (S.read_gate _), pulse]
  split
  · rename_i ht
    rw [cap_congr (hu.inter (S.read_gate _)) hu
        (fun s hs => and_iff_left_iff_imp.mpr fun hus => (hg _ hs hus).mpr ht),
      ← Category.assoc, ha, Linear.smul_comp, hb, smul_smul, ← Complex.exp_add, mul_one]
  · rename_i ht
    rw [cap_zero (hu.inter (S.read_gate _))
        (fun s hs h => ht ((hg _ hs h.1).mp h.2)), Limits.zero_comp,zero_smul ℂ (S.cap u)]

lemma local_delta (d : ℕ) (t : ℝ) {u : Set ℝ} (hu : S.Reads u)
    (h : ∀ s ∈ S.q.domain, s ∈ u → S.q.key d s = S.q.key d t) :
    S.cap u ≫ (L.plate (d+1) - L.plate d) =
      delta d (S.q.a t) (S.q.b t) • S.cap u := by
  rw [Preadditive.comp_sub,L.local_plate d t hu h]
  cases d with
  | zero => rw [delta,L.plate_zero,Limits.comp_zero,sub_zero]
  | succ d =>
    rw [L.local_plate d t hu (fun _ hs hs' => S.q.key_prev (h _ hs hs')),delta,sub_smul]

lemma plate_sub (d : ℕ) : L.plate (d+1) - L.plate d = S.image d := by
  have support : S.cap (S.q.gate (d+1)) ≫ (L.plate (d+1) - L.plate d) =
      L.plate (d+1) - L.plate d := by
    rw [Preadditive.comp_sub,L.plate_gate le_rfl,L.plate_gate (Nat.le_succ d)]
  have part : S.cap (S.q.gate (d+1)) = ∑ k ∈ (S.q.frame d).keys, S.cap (S.q.cell d k) := by
    refine cap_sum (S.read_gate _) (fun _ _ => .interval (S.q.interval ..))
      (S.q.frame d).pairwise (fun s hs => ⟨fun hg => ?_, ?_⟩)
    · have hc : s ∈ S.q.cell d (S.q.key d s) := ⟨⟨hs,hg⟩,rfl⟩
      exact ⟨_,S.q.mem_keys.mpr ⟨s,hc⟩,hc⟩
    · rintro ⟨k, -, h⟩; exact h.1.2
  rw [← support,part,Preadditive.sum_comp,image,Frame.take]
  refine Finset.sum_congr rfl fun k hk => ?_
  have ht := S.q.sample_mem (S.q.mem_keys.mp hk)
  exact L.local_delta d (S.q.sample d k) (.interval (S.q.interval d k))
    (fun s _ hs => hs.2.trans ht.2.symm)

lemma heart_tau (f : Aff) : L.heart f τ = L.skin f τ := by
  have h : S.cap Set.univ = ∑ k ∈ S.bins f, S.cap (unitCell f k) :=
    cap_sum .univ (fun _ _ => .interval (unit_interval ..))
      (fun _ _ => unit_disjoint _) (fun s hs => iff_of_true trivial ⟨_, S.mem_bins f hs,rfl⟩)
  rw [← Category.id_comp (L.heart f τ), ← Category.id_comp (L.skin f τ), ← S.cap_univ,
    h, Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [L.local_heart f τ (k := k) (.interval (unit_interval f k)) (fun _ _ h => h),
    ← Int.cast_neg, τ, Complex.exp_int_mul_two_pi_mul_I, one_smul]

def tail (n : ℕ) := S.cap (S.q.gate n)ᶜ ≫ L.heart S.q.a 1

lemma tail_zero : L.tail 0 = L.heart S.q.a 1 := by
  rw [tail, cap_compl (S.read_gate _), cap_gate_zero, sub_zero, Category.id_comp]

open Filter in
lemma tail_sum (n : ℕ) :
    HasSum (fun k : ℕ => (Real.exp (-((k:ℝ)+n)) •
        (S.cap (unitCell S.q.a (k+n)) ≫ L.skin S.q.a 1)).mat)
      (L.tail n).mat := by
  let f := S.q.a
  refine tendsto_const_nhds.congr' ?_
  change _ =ᶠ[atTop] _
  filter_upwards [eventually_ge_atTop ((S.bins f).image fun j => (j-(n:ℤ)).toNat)] with u hu
  have h : S.cap (S.q.gate n)ᶜ = ∑ k ∈ u, S.cap (unitCell f (k+n)) := by
    refine cap_sum (S.read_gate _).compl (fun _ _ => .interval (unit_interval ..))
      (fun _ _ h => unit_disjoint _ (by omega)) (fun s hs => ?_)
    change ¬ f s < n ↔ _
    rw [not_lt, show (n:ℝ) = ((n:ℤ):ℝ) by simp, ← Int.le_floor]
    constructor
    · intro hn
      exact ⟨_, hu (Finset.mem_image_of_mem _ (S.mem_bins f hs)),
        by change ⌊f s⌋ = _; omega⟩
    · rintro ⟨k,-,(hk : ⌊f s⌋ = _)⟩; omega
  rw [tail, h, Preadditive.sum_comp, MatSystem.mat_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [L.local_heart _ _ (k := k+n) (.interval (unit_interval f _)) (fun _ _ h => h),
      ← Complex.coe_smul, Complex.ofReal_exp, mul_one]
    push_cast
    rfl

def error (n : ℕ) := L.plate n - S.target

lemma error_eq (n : ℕ) :
    L.error n =
      (S.cap (S.q.gate n) ≫ L.heart S.q.a 1 ≫
       (((L.residue S.q.a (n-1) 1 - 𝟙 _) ≫ L.chop S.q.b (n-1) τ) +
       (L.heart S.q.b τ ≫ (L.residue S.q.b (n-1) τ - 𝟙 _)))) -
        (L.tail n ≫ L.heart S.q.b τ) := by
  rw [error, plate, L.target_eq, tail, cap_compl (S.read_gate _)]
  simp only [chop, Preadditive.comp_add, Preadditive.comp_sub, Preadditive.sub_comp,
    Category.assoc, Category.id_comp, Category.comp_id]
  abel

lemma image_eq (d : ℕ) : S.image d = L.error (d+1) - L.error d := by
  rw [← L.plate_sub, error,error, sub_sub_sub_cancel_right]

end Lens
end Slot
end BSD.P4.OpenPort.Pose

end OAI.NumberTheory.BirchSwinnertonDyer
