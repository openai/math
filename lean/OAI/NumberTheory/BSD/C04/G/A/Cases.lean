module

public import OAI.NumberTheory.BSD.C04.G.A.Angle

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Move

open HeckeWeil.AR MeasureTheory Set


variable {ι : Type*} {X : Type*} [Flags X] {Y : ι → Type*} [∀ i, WBT (Y i)]

/-- A list of comparisons from `f` to flags satisfying `p`, guaranteed
total parameter at least `r` (normalized by the step budget B = MΛ).
`d` in the list is αΛ, not α. -/
def Comparisons (ν : ι → ℝ) (R : ∀ i, X → Y i)
    (B r e : ℝ) (f : X) (p : X → Prop) : Prop :=
  ∃ (s : Finset ι) (d : ι → ℝ),
    (B * r ≤ ∑ i ∈ s, ν i * d i) ∧
    ∀ i ∈ s, 0 ≤ d i ∧ ∃ g, p g ∧
      dist (R i (dil (d i) f)) (R i (dil (d i) g)) ≤ d i * e

variable {ν : ι → ℝ} {R : ∀ i, X → Y i} {h : X → WithTop ℝ}
  {B r e : ℝ} {f : X} {p : X → Prop}

lemma Comparisons.imp {q : X → Prop} (c : Comparisons ν R B r e f p)
    (imp : ∀ g, p g → q g) : Comparisons ν R B r e f q := by
  obtain ⟨s,d,t,h⟩ := c
  refine ⟨s,d,t,fun i hi => ?_⟩
  obtain ⟨a,g,b,j⟩ := h i hi
  exact ⟨a,g,imp g b,j⟩

variable (H : Arithmetic ν R h) (rate1 : rate X = 1) (hB : 0 < B)
variable [CutTheory X]
include rate1

lemma old_pays {a b c δ : ℝ} {P : Obj X}
    (cmps : Comparisons ν R B r e f p)
    (hr : 0 ≤ r) (hab : a ≤ b)
    (cheap : (wallet H hB).can (cut f b) c)
    (contains : ∀ g, p g → gap (cut g a) P ≤ δ) :
    (wallet H hB).Pays P (cut f b) (r * (b-a)) (c + r * ((b-a) * δ + e)) := by
  apply Wallet.pays_of_credit cheap
  intro W hW
  let price := (b-a) * (gap (cut f b) W - δ) - e
  obtain ⟨s,d,tot,loc⟩ := cmps
  rw [show _ - r * ((b-a)*δ+e) = r * price by unfold price; ring]
  apply credit H hB rate1 _ _ hab s d hr tot price e
  intro i hi
  obtain ⟨hd,g,hg,h⟩ := loc i hi
  refine ⟨hd,f,g,fun _ => gap (cut f b) W - δ, h, intervalIntegrable_const, ?_, ?_⟩
  · intro t ht
    have miss := (gap_mono_left (antitone_cut g ht.1.le) W).trans
      ((gap_anti_right _ hW).trans (contains g hg))
    rw [gap_of_le (antitone_cut f ht.2.le), sub_zero]
    exact sub_le_sub le_rfl miss
  · simp [price, mul_sub]

section
omit rate1 [CutTheory X]

def area (V : Obj X) (g : X) (a b : ℝ) : ℝ :=
  ∫ t in a..b, len (V ⊓ cut g t)

lemma intArea (V : Obj X) (g : X) (a b : ℝ) :
    IntervalIntegrable (fun t => len (V ⊓ cut g t)) volume a b := by
  apply Antitone.intervalIntegrable
  intro x y h
  exact len_mono (inf_le_inf le_rfl (antitone_cut _ h))

lemma area_ge {V : Obj X} {g : X} {a b δ : ℝ}
    (hab : a ≤ b) (endgap : gap V (cut g b) ≤ δ) :
    (b-a) * (len V - δ) ≤ area V g a b := by
  rw [← smul_eq_mul, ← intervalIntegral.integral_const]
  apply intervalIntegral.integral_mono_on hab intervalIntegrable_const (intArea ..)
  intro t ht
  have h := (gap_anti_right V (antitone_cut g ht.2)).trans endgap
  rw [gap_eq] at h
  exact sub_le_comm.mp h

lemma area_scaled (V : Obj X) (g : X) (u w : ℝ) :
    area V g u (u+w) =
      w * (∫ s in (0:ℝ)..1, len (V ⊓ cut g (u+s*w))) := by
  simpa [area, mul_comm w] using
    (intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
      (fun t => len (V ⊓ cut g t)) w u).symm

end

lemma area_credit {a b A : ℝ} (V : Obj X)
    (cmps : Comparisons ν R B r e f p)
    (hr : 0 ≤ r) (hab : a ≤ b)
    (low : ∀ g, p g → A ≤ area V g a b) :
    (wallet H hB).Credit V (cut f a)
      (r * (A - (b-a) * len (V ⊓ cut f a) - e)) := by
  obtain ⟨s,d,tot,loc⟩ := cmps
  apply credit H hB rate1 _ _ hab s d hr tot _ e
  intro i hi
  obtain ⟨hd,g,hg,h⟩ := loc i hi
  refine ⟨hd,g,f,fun t => len (V ⊓ cut g t) - len (V ⊓ cut f a),
    by rwa [dist_comm], (intArea ..).sub intervalIntegrable_const, ?_, ?_⟩
  · intro t ht
    rw [gap_of_le (antitone_cut f ht.1.le), gap_eq, gap_eq]
    exact le_of_eq (by ring)
  · rw [intervalIntegral.integral_sub (intArea ..) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    exact sub_le_sub (sub_le_sub (low g hg) le_rfl) le_rfl

lemma new_pays {a b c d δ : ℝ} {P : Obj X}
    (cmps : Comparisons ν R B r e f p)
    (hr : 0 ≤ r) (hab : a ≤ b) (hr' : r * (b-a) ≤ 1)
    (cheap : (wallet H hB).can (cut f a) c)
    (upper : (wallet H hB).can P (len P + d))
    (avoid : len (P ⊓ cut f a) ≤ δ)
    (cover : ∀ g, p g → gap P (cut g b) ≤ δ) :
    (wallet H hB).Pays ⊥ P (-1)
      (d + ((1-r*(b-a)) * len P + c + r*(2*(b-a)*δ+e))) := by
  refine Wallet.pays_of_lower upper ?_ (credit_zero H hB P)
  intro V w hV hw
  have bound := (area_credit H rate1 hB V cmps hr hab
    (fun g hg => area_ge hab ((gap_mono_left hV _).trans (cover g hg)))).bound hw cheap
  have inter := (len_mono (inf_le_inf hV le_rfl)).trans avoid
  have a' := mul_le_mul_of_nonneg_left inter (mul_nonneg hr (sub_nonneg.mpr hab))
  have b' := mul_le_mul_of_nonneg_left (len_mono hV) (sub_nonneg.mpr hr')
  cash only [bound, a', b']

lemma test_credit (V : Obj X) (next : X) {w δ d k : ℝ}
    (cmps : Comparisons ν R B r e f p)
    (hr : 0 ≤ r) (hw : 0 ≤ w) (lower : k ≤ r*w) (upper : r*w ≤ 1)
    (err : r * (δ+e) ≤ d) (u : ℝ)
    (retain : ∀ g, p g → area V next u (u+w) - δ ≤ area V g u (u+w)) :
    (wallet H hB).Credit V (cut f u)
      (k * (∫ s in (0:ℝ)..1, len (V ⊓ cut next (u+s*w))) - d - len (V ⊓ cut f u)) := by
  apply (area_credit H rate1 hB V cmps hr (by cash) retain).mono
  rw [area_scaled]
  have nn : 0 ≤ ∫ s in (0:ℝ)..1, len (V ⊓ cut next (u+s*w)) :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => len_nonneg _)
  cash only [mul_le_mul_of_nonneg_right lower nn,
    mul_le_mul_of_nonneg_right upper (len_nonneg (V ⊓ cut f u)), err]

omit rate1 [CutTheory X] in
lemma test_credit_zero (V : Obj X) (f : X) {k d : ℝ}
    (hk : k ≤ 1) (hd : 0 ≤ d) (u : ℝ) :
    (wallet H hB).Credit V (cut f u)
      (k * (∫ s in (0:ℝ)..1, len (V ⊓ cut f (u+s*0))) - d - len (V ⊓ cut f u)) := by
  apply (credit_zero H hB _ _).mono
  simp
  cash only [hk, hd, len_nonneg (V ⊓ cut f u)]

end OAI.NumberTheory.BSD.C04.G.Move
