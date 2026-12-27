module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Ink.Shade


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

namespace Ink

/-- Rectangle ideal on Ink. -/
def panel (p : Nat.Primes) (k : ℕ) (b : ℝ) : Ideal (Ink p) :=
  Ideal.span {shade p b} ⊔ Ideal.span {(p : Ink p)^k}

/-- Extend the rectangle ideal to any Ink algebra. -/
def panelOn (p : Nat.Primes) (R : Type*) [CommRing R] [Algebra (Ink p) R]
    (k : ℕ) (b : ℝ) : Ideal R := Ideal.map (algebraMap (Ink p) R) (panel p k b)

variable {p : Nat.Primes} {k : ℕ} {b : ℝ}

@[simp] lemma panelOn_self : panelOn p (Ink p) k b = panel p k b := by
  rw [panelOn, Algebra.algebraMap_self, Ideal.map_id]

variable {R : Type*} [CommRing R] [Algebra (Ink p) R]

lemma panelOn_eq :
    panelOn p R k b =
      Ideal.span {algebraMap _ _ (shade p b)} ⊔ Ideal.span {(p : R)^k} := by
  simp [panelOn, panel, Ideal.map_sup, Ideal.map_span]

lemma mem_panelOn {x : R} :
    x ∈ panelOn p R k b ↔ ∃ y, (p : R)^k ∣ x - shade p b • y := by
  rw [panelOn_eq, Submodule.mem_sup]
  simp only [Ideal.mem_span_singleton, Algebra.smul_def]
  constructor
  · rintro ⟨_,⟨y,rfl⟩,z,h,rfl⟩
    exact ⟨y, by rwa [add_sub_cancel_left]⟩
  · exact fun ⟨y,h⟩ => ⟨_,⟨y,rfl⟩,_,h,by abel⟩

lemma shade_smul_mem_panelOn (x : R) :
    shade p b • x ∈ panelOn p R k b :=
  mem_panelOn.mpr ⟨x, by simp⟩

lemma pow_mem_panelOn : (p : R)^k ∈ panelOn p R k b :=
  mem_panelOn.mpr ⟨0, by simp⟩

lemma shade_mem_panel : shade p b ∈ panel p k b := by
  simpa using shade_smul_mem_panelOn (k := k) (p := p) (b := b) (1 : Ink p)

lemma pow_mem_panel : (p : Ink p)^k ∈ panel p k b := by
  rw [← panelOn_self]; exact pow_mem_panelOn

end Ink

namespace Font

open Ink

variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A]

/-- All the first k digits are deep to b. Negative b imposes nothing.
Equivalently, membership in the rectangle ideal. -/
def Depth (k : ℕ) (b : ℝ) (x : Font p A) : Prop := ∀ i < k, Deep b (x.digit i)

namespace Depth

variable {k k' : ℕ} {a b : ℝ} {x y : Font p A}

lemma mono (hx : Depth k b x) (hk : k' ≤ k) (hab : a ≤ b) : Depth k' a x :=
  fun _ hi => (hx _ (hi.trans_le hk)).mono hab

@[simp] lemma zero : Depth k b (0 : Font p A) := by simp [Depth]

@[simp] lemma zero_count : Depth 0 b x := by simp [Depth]

lemma nonpos (hb : b ≤ 0) : Depth k b x :=
  fun _ _ => (Deep.zero_iff.mpr (Tilt.norm_le_one _)).mono hb

@[simp] lemma zero_bound : Depth k 0 x := nonpos le_rfl

@[simp] lemma posPart : Depth k b⁺ x ↔ Depth k b x := by
  rcases le_total 0 b with h|h
  · rw [posPart_of_nonneg h]
  · simp [posPart_of_nonpos h, nonpos h]

lemma of_forall_lt (h : ∀ a < b, Depth k a x) : Depth k b x :=
  fun _ hi => Deep.of_forall_lt fun _ ha => h _ ha _ hi

lemma of_pow_dvd (hx : (p : Font p A)^k ∣ x) : Depth k b x := by
  intro i hi
  rw [(pow_dvd ..).mp hx i hi]; simp

lemma iff_of_pow_dvd (h : (p : Font p A)^k ∣ x - y) :
    Depth k b x ↔ Depth k b y :=
  forall₂_congr fun i hi => by rw [(pow_dvd_sub ..).mp h i hi]

lemma pow_dvd (h : ∀ b, Depth k b x) : (p : Font p A)^k ∣ x :=
  (Font.pow_dvd ..).mpr fun i hi => Deep.eq_zero fun b => h b i hi

lemma eq_zero (h : ∀ k b, Depth k b x) : x = 0 := by
  apply Font.ext
  intro i
  rw [digit_zero]
  exact Deep.eq_zero fun b => h (i+1) b i (by omega)

lemma one_count : Depth 1 b x ↔ Deep b (lead x) := by simp [Depth, lead_eq_digit]

lemma ghost (j : ℤ) (hb : (p:ℝ)^j * b ≤ Real.log p) :
    Deep ((p:ℝ)^j * b) (ghost j x) ↔ Depth 1 b x := by
  rw [one_count, deep_ghost _ _ hb]

lemma ghost_zero (hb : b ≤ Real.log p) :
    Deep b (Font.ghost 0 x) ↔ Depth 1 b x := by
  simpa using ghost (x := x) 0 (b := b) (by simpa)

lemma phi (j : ℤ) :
    Depth k ((p:ℝ)^j * b) (phi j x) ↔ Depth k b x := by
  simp [Depth, Tilt.deep_phi]

lemma p_mul :
    Depth (k+1) b ((p : Font p A)*x) ↔ Depth k b x := by
  constructor
  · exact fun h i hi => by simpa using h (i+1) (by omega)
  · rintro h (_|i) hi
    · simp
    · simpa using h i (by omega)

variable [FontFrame p A]

@[simp] lemma algebraMap_iff {x : Ink p} :
    Depth k b (algebraMap _ (Font p A) x) ↔ Depth k b x := by
  simp [Depth, digit_algebraMap, Deep, Tilt.norm_algebraMap_tilt]

lemma shift (ha : 0 ≤ a) :
    Depth k (a + b) (shade p a • x) ↔ Depth k b x := by
  simp only [Depth, Deep, digit_shade_smul, Tilt.norm_smul_tilt, norm_veil,
    posPart_of_nonneg ha, neg_add, Real.exp_add, mul_le_mul_iff_right₀ (Real.exp_pos _)]

lemma shade_smul (x : Font p A) : Depth k b (shade p b • x) := by
  rcases le_total b 0 with h|h
  · exact nonpos h
  · simpa using (shift (x := x) h).mpr (zero_bound (k := k))

private lemma exists_lift (b : ℝ) (x : Font p A) :
    ∃ y : Font p A, ∀ i, Deep b (x.digit i) → x.digit i = (shade p b • y).digit i := by
  classical
  have aux (i) (h : Deep b (x.digit i)) :=
    (algebraMap_veil_dvd p b (x.digit i)).mpr h
  unfold Dvd.dvd at aux
  choose! f hf using aux
  exact ⟨ofDigits f, fun i hi => by
    rw [digit_shade_smul, digit_ofDigits, Algebra.smul_def]
    exact hf _ hi⟩

lemma all_count : (∀ k, Depth k b x) ↔ ∃ y, shade p b • y = x := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := exists_lift b x
    exact ⟨y,Font.ext (fun i => (hy i (h (i+1) i (by omega))).symm)⟩
  · rintro ⟨y,rfl⟩ k; exact shade_smul _

lemma iff_exists :
    Depth k b x ↔ ∃ y, (p : Font p A)^k ∣ x - shade p b • y := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := exists_lift b x
    exact ⟨y,(pow_dvd_sub ..).mpr fun i hi => hy i (h i hi)⟩
  · rintro ⟨y,h⟩; exact (iff_of_pow_dvd h).mpr (shade_smul _)

lemma iff_panel : Depth k b x ↔ x ∈ panelOn p _ k b := by rw [iff_exists, mem_panelOn]

lemma add (hx : Depth k b x) (hy : Depth k b y) : Depth k b (x+y) :=
  iff_panel.mpr (add_mem (iff_panel.mp hx) (iff_panel.mp hy))

lemma sub (hx : Depth k b x) (hy : Depth k b y) : Depth k b (x-y) :=
  iff_panel.mpr (sub_mem (iff_panel.mp hx) (iff_panel.mp hy))

lemma neg (hx : Depth k b x) : Depth k b (-x) :=
  iff_panel.mpr (neg_mem (iff_panel.mp hx))

lemma iff_of_sub (h : Depth k b (x-y)) : Depth k b x ↔ Depth k b y :=
  ⟨fun hx => by simpa using hx.sub h, fun hy => by simpa using h.add hy⟩

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Font p A} (h : ∀ i ∈ s, Depth k b (f i)) :
    Depth k b (∑ i ∈ s, f i) := iff_panel.mpr (sum_mem fun i hi => iff_panel.mp (h i hi))

lemma mul_left (hy : Depth k b y) (x : Font p A) : Depth k b (x*y) :=
  iff_panel.mpr (Ideal.mul_mem_left _ x (iff_panel.mp hy))

lemma mul_right (hx : Depth k b x) (y : Font p A) : Depth k b (x*y) := by
  rw [mul_comm]; exact hx.mul_left _

lemma smul (hx : Depth k b x) (y : Ink p) : Depth k b (y • x) := by
  rw [Algebra.smul_def]; exact hx.mul_left _

lemma mul (hx : Depth k a x) (hy : Depth k b y) : Depth k (a+b) (x*y) := by
  rcases le_total a 0 with h|h
  · exact (hy.mul_left _).mono le_rfl (by linarith)
  obtain ⟨z,hz⟩ := iff_exists.mp hx
  replace hz : (p : Font p A)^k ∣ x*y-shade p a • (z*y) := by
    rw [← smul_mul_assoc, ← sub_mul]; exact dvd_mul_of_dvd_left hz _
  exact (iff_of_pow_dvd hz).mpr ((shift h).mpr (hy.mul_left _))

lemma map {B : Type*} [NormedCommRing B] [WNice B] [NormedAlgebra (CPlus p) B]
    [FontFrame p B] (hx : Depth k b x) (f : Font p A →ₗ[Ink p] Font p B) :
    Depth k b (f x) := by
  obtain ⟨y,z,h⟩ := iff_exists.mp hx
  refine iff_exists.mpr ⟨f y, f z, ?_⟩
  rw [← map_smul, ← map_sub, h, ← map_natCast (algebraMap (Ink p) (Font p A)),
    ← map_pow, ← Algebra.smul_def, map_smul, Algebra.smul_def, map_pow, map_natCast]

end Depth
end Font

namespace Ink

open Font

variable {p : Nat.Primes} {k l : ℕ} {a b : ℝ} {x : Ink p}

lemma mem_panel : x ∈ panel p k b ↔ Depth k b x := by
  rw [Depth.iff_panel, panelOn_self]

lemma panel_mono (hk : k ≤ l) (h : a ≤ b) : panel p l b ≤ panel p k a :=
  fun _ hx => mem_panel.mpr ((mem_panel.mp hx).mono hk h)

@[simp] lemma panel_posPart : panel p k b⁺ = panel p k b := by
  ext; simp [mem_panel]

@[simp] lemma panel_zero : panel p k 0 = ⊤ := by ext; simp [mem_panel]

@[simp] lemma panel_zero_count : panel p 0 b = ⊤ := by ext; simp [mem_panel]

lemma panel_nonpos (hb : b ≤ 0) : panel p k b = ⊤ := by
  rw [← panel_posPart, posPart_of_nonpos hb, panel_zero]

lemma shade_mul_mem_panel_iff (ha : 0 ≤ a) :
    shade p a * x ∈ panel p k (a+b) ↔ x ∈ panel p k b := by
  rw [mem_panel, mem_panel]; exact Depth.shift ha

lemma p_mul_mem_panel_iff :
    (p : Ink p)*x ∈ panel p (k+1) b ↔ x ∈ panel p k b := by
  rw [mem_panel, mem_panel]; exact Depth.p_mul

end Ink

namespace Font

open Ink

variable (p : Nat.Primes) (A : Type*) [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A]
  [FontFrame p A]

/-- All the first k digits vanish modulo the ideal of strictly positive valuations. -/
def blur (k : ℕ) : Ideal (Font p A) where
  carrier := {x | ∃ b > 0, Depth k b x}
  zero_mem' := ⟨1, zero_lt_one, Depth.zero⟩
  add_mem' := fun ⟨a,ha,hx⟩ ⟨b,hb,hy⟩ =>
    ⟨min a b, lt_min ha hb, (hx.mono le_rfl (min_le_left ..)).add
      (hy.mono le_rfl (min_le_right ..))⟩
  smul_mem' := fun _ _ ⟨a,ha,hx⟩ => ⟨a, ha, hx.mul_left _⟩

def thick : Ideal (Font p A) := ⨅ k, blur p A k

variable {p A} {k : ℕ} {x : Font p A}

lemma mem_blur : x ∈ blur p A k ↔ ∃ b > 0, Depth k b x := Iff.rfl

lemma mem_thick : x ∈ thick p A ↔ ∀ k, x ∈ blur p A k := by
  simp [thick, Submodule.mem_iInf]

lemma thick_le_blur : thick p A ≤ blur p A k := iInf_le _ k

lemma shade_smul_mem_thick {b : ℝ} (hb : 0 < b) (x : Font p A) :
    shade p b • x ∈ thick p A :=
  mem_thick.mpr fun _ => mem_blur.mpr ⟨b,hb,Depth.shade_smul _⟩

lemma blur_anti {l : ℕ} (h : k ≤ l) : blur p A l ≤ blur p A k := by
  rintro x ⟨b,hb,hx⟩
  exact ⟨b,hb,hx.mono h le_rfl⟩

lemma blur_eq : blur p A k = thick p A ⊔ Ideal.span {(p : Font p A)^k} := by
  apply le_antisymm
  · rintro x ⟨b,hb,hx⟩
    obtain ⟨y,hy⟩ := Depth.iff_exists.mp hx
    exact Submodule.mem_sup.mpr
      ⟨_,shade_smul_mem_thick hb y,_,Ideal.mem_span_singleton.mpr hy, by abel⟩
  · exact sup_le thick_le_blur fun x hx => mem_blur.mpr ⟨1, zero_lt_one,
      Depth.of_pow_dvd (Ideal.mem_span_singleton.mp hx)⟩

@[simp] lemma blur_zero : blur p A 0 = ⊤ := by simp [blur_eq]

lemma p_mul_mem_blur :
    (p : Font p A)*x ∈ blur p A (k+1) ↔ x ∈ blur p A k := by
  simp [mem_blur, Depth.p_mul]

lemma p_mul_mem_thick :
    (p : Font p A)*x ∈ thick p A ↔ x ∈ thick p A :=
  ⟨fun h => mem_thick.mpr fun _ => p_mul_mem_blur.mp (thick_le_blur h),
    fun h => Ideal.mul_mem_left _ _ h⟩

lemma phi_mem_blur (j : ℤ) : phi j x ∈ blur p A k ↔ x ∈ blur p A k := by
  have H {j} {x : Font p A} : x ∈ blur p A k → phi j x ∈ blur p A k := by
    rintro ⟨b,hb,hx⟩
    exact ⟨_,mul_pos (pz_pos ..) hb,(Depth.phi _).mpr hx⟩
  exact ⟨fun h => by simpa [← phi_add] using H (j := -j) h, H⟩

lemma phi_mem_thick (j : ℤ) : phi j x ∈ thick p A ↔ x ∈ thick p A := by
  simp [mem_thick, phi_mem_blur]

lemma map_mem_blur {B : Type*} [NormedCommRing B] [WNice B] [NormedAlgebra (CPlus p) B]
    [FontFrame p B] (f : Font p A →ₗ[Ink p] Font p B) (hx : x ∈ blur p A k) :
    f x ∈ blur p B k := by
  obtain ⟨b,hb,h⟩ := hx
  exact ⟨b,hb,h.map f⟩

lemma map_mem_thick {B : Type*} [NormedCommRing B] [WNice B] [NormedAlgebra (CPlus p) B]
    [FontFrame p B] (f : Font p A →ₗ[Ink p] Font p B) (hx : x ∈ thick p A) :
    f x ∈ thick p B :=
  mem_thick.mpr fun _ => map_mem_blur _ (thick_le_blur hx)

end Font
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
