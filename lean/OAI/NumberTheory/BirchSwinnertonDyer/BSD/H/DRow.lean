module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.WittDepth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bits


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

/-- A row to k digits, with chosen lifts for reading on symbols.
Only the induced map modulo p^k matters for the row condition. -/
structure DRow (p : Nat.Primes) (D : Type*) [AddCommGroup D] where
  k : ℕ
  read : D → Ink p
  read_add : ∀ x y, (p : Ink p)^k ∣ read (x+y) - read x - read y

namespace DRow

open Font Ink

variable {p : Nat.Primes} {D D' D'' : Type*} [AddCommGroup D] [AddCommGroup D'] [AddCommGroup D'']

variable (r : DRow p D)

lemma read_zero : (p : Ink p)^r.k ∣ r.read 0 := by simpa using r.read_add 0 0

abbrev holes : Ideal (Ink p) := Ideal.span {(p : Ink p)^r.k}

def readClip : D →+ Ink p ⧸ r.holes where
  toFun x := r.holes.mkQ (r.read x)
  map_zero' := Submodule.Quotient.mk_eq_zero _ |>.mpr (Ideal.mem_span_singleton.mpr r.read_zero)
  map_add' x y := by
    rw [← map_add, ← sub_eq_zero, ← map_sub]
    exact Submodule.Quotient.mk_eq_zero _ |>.mpr
      (Ideal.mem_span_singleton.mpr (by rw [← sub_sub]; exact r.read_add ..))

/-- Linear reading extended to Bits. -/
def clip : Bits p D →ₗ[Ink p] Ink p ⧸ r.holes :=
  Bits.lift p r.readClip

def Fits (x : Bits p D) (y : Ink p) : Prop := r.clip x = r.holes.mkQ y

lemma fits_inc (x : D) : r.Fits (Bits.inc p x) (r.read x) :=
  Bits.lift_inc p r.readClip x

lemma fits_zero : r.Fits 0 0 := by simp [Fits]

def lift (x : Bits p D) : Ink p := (r.clip x).out

lemma fits_lift (x : Bits p D) : r.Fits x (r.lift x) :=
  (Quotient.out_eq _).symm

variable {r} {x x' : Bits p D} {y y' : Ink p}

lemma Fits.add (h : r.Fits x y) (h' : r.Fits x' y') : r.Fits (x+x') (y+y') :=
  (map_add ..).trans ((congrArg₂ _ h h').trans (map_add ..).symm)

lemma Fits.sub (h : r.Fits x y) (h' : r.Fits x' y') : r.Fits (x-x') (y-y') :=
  (map_sub ..).trans ((congrArg₂ _ h h').trans (map_sub ..).symm)

lemma Fits.smul (h : r.Fits x y) (a : Ink p) : r.Fits (a • x) (a * y) := by
  unfold Fits at *
  rw [map_smul, h, ← map_smul, smul_eq_mul]

lemma Fits.sum {ι : Type*} {x : ι → Bits p D} {y : ι → Ink p} {s : Finset ι}
    (h : ∀ i ∈ s, r.Fits (x i) (y i)) : r.Fits (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  unfold Fits; rw [map_sum,map_sum]; exact Finset.sum_congr rfl h

lemma Fits.iff (h : r.Fits x y) : r.Fits x y' ↔ (p : Ink p)^r.k ∣ y-y' := by
  unfold Fits at *
  rw [h, ← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).trans Ideal.mem_span_singleton

/-- Induction on the graph of the row. -/
lemma Fits.induction {P : Bits p D → Ink p → Prop} (h : r.Fits x y)
    (inc : ∀ z, P (Bits.inc p z) (r.read z))
    (pow : P 0 ((p : Ink p)^r.k))
    (add : ∀ {x x' y y'}, P x y → P x' y' → P (x+x') (y+y'))
    (smul : ∀ a : Ink p, ∀ {x y}, P x y → P (a • x) (a*y)) :
    P x y := by
  have H (z) : ∃ w, r.Fits z w ∧ P z w := by
    induction z using Bits.inductionOn with
    | inc a z => exact ⟨_, (r.fits_inc z).smul a, smul a (inc z)⟩
    | add x x' hx hx' =>
      obtain ⟨_,h₁,h₂⟩ := hx
      obtain ⟨_,h₃,h₄⟩ := hx'
      exact ⟨_,h₁.add h₃, add h₂ h₄⟩
  obtain ⟨w,fw,pw⟩ := H x
  obtain ⟨a,ha⟩ := h.iff.mp fw
  rw [sub_eq_iff_eq_add.mp ha, mul_comm _ a]
  simpa using add (smul a pow) pw

variable (r)

lemma lift_add (x x') : (p : Ink p)^r.k ∣ r.lift (x+x') - (r.lift x + r.lift x') :=
  (r.fits_lift _).iff.mp ((r.fits_lift x).add (r.fits_lift x'))

lemma lift_smul (a x) : (p : Ink p)^r.k ∣ r.lift (a • x) - a * r.lift x :=
  (r.fits_lift _).iff.mp ((r.fits_lift x).smul a)

lemma lift_inc (x) : (p : Ink p)^r.k ∣ r.lift (Bits.inc p x) - r.read x :=
  (r.fits_lift _).iff.mp (r.fits_inc x)

def target (b : ℝ) : Submodule (Ink p) (Ink p ⧸ r.holes) :=
  Submodule.map r.holes.mkQ (panel p r.k b)

lemma comap_target (b : ℝ) :
    Submodule.comap r.holes.mkQ (r.target b) = panel p r.k b := by
  rw [target, Submodule.comap_map_mkQ, panel, sup_eq_right.mpr le_sup_right]

/-- Model kernel of a row test at depth b. -/
def ker (b : ℝ) : Submodule (Ink p) (Bits p D) :=
  (r.target b).comap r.clip

variable {a b : ℝ}

variable {r} in
lemma Fits.mem_ker (h : r.Fits x y) : x ∈ r.ker b ↔ Depth r.k b y := by
  unfold Fits at h
  rw [ker, Submodule.mem_comap, h, ← Submodule.mem_comap, comap_target, mem_panel]

lemma mem_ker : x ∈ r.ker b ↔ Depth r.k b (r.lift x) :=
  (r.fits_lift x).mem_ker

lemma inc_mem_ker {x : D} :
    Bits.inc p x ∈ r.ker b ↔ Depth r.k b (r.read x) :=
  (r.fits_inc x).mem_ker

lemma ker_anti (hab : a ≤ b) : r.ker b ≤ r.ker a := by
  intro z
  rw [mem_ker, mem_ker]; exact fun h => h.mono le_rfl hab

@[simp] lemma ker_posPart : r.ker b⁺ = r.ker b := by ext; simp [mem_ker]

lemma ker_nonpos (hb : b ≤ 0) : r.ker b = ⊤ := by ext; simp [mem_ker,Depth.nonpos hb]

@[simp] lemma ker_zero : r.ker 0 = ⊤ := ker_nonpos _ le_rfl

lemma ker_of_zero (h : r.k = 0) : r.ker b = ⊤ := by ext; simp [mem_ker,h]

lemma shift (ha : 0 ≤ a) :
    shade p a • x ∈ r.ker (a+b) ↔ x ∈ r.ker b := by
  rw [((r.fits_lift x).smul _).mem_ker, mem_ker]; exact Depth.shift ha

lemma slide_le_ker : slide b ⊤ ≤ r.ker b := by
  rw [slide_le_iff]
  intro x _
  rw [((r.fits_lift x).smul _).mem_ker]; exact Depth.shade_smul _

lemma slide_ker (ha : 0 ≤ a) :
    slide a (r.ker b) = slide a ⊤ ⊓ r.ker (a+b) := by
  ext
  rw [Submodule.mem_inf, mem_slide, mem_slide_top]
  constructor
  · rintro ⟨_,hx,rfl⟩; exact ⟨⟨_,rfl⟩,(r.shift ha).mpr hx⟩
  · rintro ⟨⟨_,rfl⟩,hx⟩; exact ⟨_,(r.shift ha).mp hx,rfl⟩

/-- Pullback a row along a symbol homomorphism. -/
def comp (f : D' →+ D) : DRow p D' where
  k := r.k
  read x := r.read (f x)
  read_add _ _ := by rw [map_add]; exact r.read_add ..

@[simp] lemma comp_k (f : D' →+ D) : (r.comp f).k = r.k := rfl
@[simp] lemma comp_read (f : D' →+ D) (x) :
    (r.comp f).read x = r.read (f x) := rfl
@[simp] lemma comp_id : r.comp (.id D) = r := rfl

lemma comp_comp (f : D' →+ D) (g : D'' →+ D') :
    (r.comp f).comp g = r.comp (f.comp g) := rfl

lemma fits_comp (f : D' →+ D) (x) :
    (r.comp f).Fits x y ↔ r.Fits (Bits.map p f x) y := by
  have h : (r.comp f).clip = r.clip.comp (Bits.map p f) := by
    apply Bits.ext
    intro u
    change _ = r.clip (Bits.map p f (Bits.inc p u))
    rw [Bits.map_inc]
    exact ((r.comp f).fits_inc u).trans (r.fits_inc (f u)).symm
  unfold Fits
  rw [h]; rfl

lemma ker_comp (f : D' →+ D) (b : ℝ) :
    (r.comp f).ker b = Submodule.comap (Bits.map p f) (r.ker b) := by
  ext x
  rw [mem_ker, Submodule.mem_comap, ((r.fits_comp _ _).mp ((r.comp f).fits_lift x)).mem_ker]
  rfl

/-- Reduce precision. -/
def take (k : ℕ) : DRow p D where
  k := min k r.k
  read := r.read
  read_add x y := dvd_trans (pow_dvd_pow _ (min_le_right ..)) (r.read_add x y)

@[simp] lemma take_k (k) : (r.take k).k = min k r.k := rfl
@[simp] lemma take_read (k) : (r.take k).read = r.read := rfl

lemma take_of_ge {k} (h : r.k ≤ k) : r.take k = r := by
  cases r; simp_all [take]

variable {r} in
lemma Fits.take (h : r.Fits x y) (k) : (r.take k).Fits x y := by
  exact h.induction (P := (r.take k).Fits) ((r.take k).fits_inc)
    (by rw [((r.take k).fits_zero).iff]; simp; exact pow_dvd_pow _ (min_le_right ..))
    add (fun a _ _ g => g.smul a)

lemma ker_le_take (k) : r.ker b ≤ (r.take k).ker b := by
  intro x; rw [mem_ker, ((r.fits_lift x).take k).mem_ker]
  exact fun h => h.mono (min_le_right ..) le_rfl

/-- Frobenius shift of the coefficients. -/
def twist (j : ℤ) : DRow p D where
  k := r.k
  read x := phi j (r.read x)
  read_add x y := by
    simpa using map_dvd (phi j) (r.read_add x y)

@[simp] lemma twist_k (j : ℤ) : (r.twist j).k = r.k := rfl

@[simp] lemma twist_read (j : ℤ) (x) :
    (r.twist j).read x = phi j (r.read x) := rfl

@[simp] lemma twist_zero : r.twist 0 = r := by
  cases r; simp [twist]

lemma twist_add (i j : ℤ) : r.twist (i+j) = (r.twist j).twist i := by
  simp [twist, phi_add]

variable {r} in
lemma Fits.twist (h : r.Fits x y) (j : ℤ) :
    (r.twist j).Fits (Bits.phi p j x) (phi j y) := by
  refine h.induction (P := fun x y => (r.twist j).Fits (Bits.phi p j x) (phi j y)) ?_ ?_ ?_ ?_
  · intro z; rw [Bits.phi_inc]; exact (r.twist j).fits_inc z
  · simp [(r.twist j).fits_zero.iff]
  · intro _ _ _ _ h h'
    rw [map_add,map_add]; exact h.add h'
  · intro a _ _ h
    rw [map_mul, Bits.phi_smul]; exact h.smul _

lemma phi_mem_ker_twist (j : ℤ) :
    Bits.phi p j x ∈ (r.twist j).ker ((p:ℝ)^j * b) ↔ x ∈ r.ker b := by
  rw [((r.fits_lift x).twist j).mem_ker, mem_ker]; exact Depth.phi j

namespace Cast

lemma dvd (p : Nat.Primes) (k : ℕ) (x y : ℤ)
    (h : (x : ZMod ((p:ℕ)^k)) = y) :
    (p : Ink p)^k ∣ (x : Ink p) - y := by
  have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd (x-y) ((p:ℕ)^k)).mp (by simp [h])
  simpa using map_dvd (Int.castRingHom (Ink p)) h'

end Cast

/-- The coordinate row on one cyclic p-group. -/
def cast (p : Nat.Primes) (k : ℕ) : DRow p (ZMod ((p:ℕ)^k)) where
  k := k
  read x := x.val
  read_add x y := by
    rw [sub_sub]
    simpa using Cast.dvd p k (x+y).val (x.val+y.val) (by simp)

variable (p) (k : ℕ)

@[simp] lemma cast_k : (cast p k).k = k := rfl
@[simp] lemma cast_read (x) : (cast p k).read x = x.val := rfl

lemma fits_cast_int (z : ℤ) :
    (cast p k).Fits (Bits.inc p (z : ZMod ((p:ℕ)^k))) z := by
  rw [((cast p k).fits_inc _).iff, cast_k, cast_read]
  simpa using Cast.dvd p k (z : ZMod ((p:ℕ)^k)).val z (by simp)

lemma fits_cast_cycle (z : Ink p) :
    (cast p k).Fits (Bits.cycle p _ z) z := by
  rw [Bits.cycle_apply]
  simpa using (fits_cast_int p k 1).smul z

lemma comap_cast_ker_cycle :
    Submodule.comap (Bits.cycle p _) ((cast p k).ker b) = panel p k b := by
  ext
  rw [Submodule.mem_comap, (fits_cast_cycle p k _).mem_ker, mem_panel]
  rfl

lemma cast_ker :
    (cast p k).ker b = slide b ⊤ := by
  apply le_antisymm _ (slide_le_ker _)
  intro x hx
  obtain ⟨z,rfl⟩ := Bits.cycle_surjective _ _ x
  rw [(fits_cast_cycle ..).mem_ker, cast_k, Depth.iff_exists] at hx
  obtain ⟨y,hy⟩ := hx
  rw [mem_slide_top]
  refine ⟨Bits.cycle p _ y, ?_⟩
  rw [← map_smul, eq_comm, ← sub_eq_zero, ← map_sub, Bits.cycle_zero_iff,
    Nat.cast_pow]; exact hy

variable {p}

/-- To identify a reading after pullback, it suffices to give a linear formula
for the lift, checked on generators. -/
lemma fits_map (f : D' →+ D) (g : Bits p D' →ₗ[Ink p] Ink p)
    (h : ∀ z, (p : Ink p)^r.k ∣ r.read (f z) - g (Bits.inc p z))
    (x : Bits p D') : r.Fits (Bits.map p f x) (g x) := by
  induction x using Bits.inductionOn with
  | inc a x =>
    rw [map_smul, map_smul, Bits.map_inc]
    exact ((r.fits_inc _).iff.mpr (h x)).smul a
  | add x y hx hy =>
    rw [map_add,map_add]; exact hx.add hy

section

variable (g : D' →+ Ink p) (f : D' →+ D)
  (s : D → D') (hs : Function.RightInverse s f)
  (hg : ∀ x, f x = 0 → (p : Ink p)^k ∣ g x)

/-- Descend a linear reading to the quotient alphabet, choosing lifts. -/
def descend : DRow p D where
  k := k
  read x := g (s x)
  read_add x y := by
    rw [← map_sub, ← map_sub]
    exact hg _ (by simp [hs _])

@[simp] lemma descend_k : (descend k g f s hs hg).k = k := rfl
@[simp] lemma descend_read (x) : (descend k g f s hs hg).read x = g (s x) := rfl

lemma descend_dvd (x) :
    (p : Ink p)^k ∣ (descend k g f s hs hg).read (f x) - g x := by
  rw [descend_read, ← map_sub]
  exact hg _ (by simp [hs _])

lemma fits_descend (x) :
    (descend k g f s hs hg).Fits (Bits.map p f x) (Bits.lift p g x) :=
  fits_map _ f _ (fun z => by rw [Bits.lift_inc]; exact descend_dvd ..) x

end
end DRow
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
