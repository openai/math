module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre.Batch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorGMetreOrient

/-! # Cubic resonance

Three leaves, with two orientations each; a grid of slots, each with a tag.
Characters for the rotation adding paired key and (slot-marker) tag
offsets to each leaf, subject to zero total addition over the leaves.

* A neutral pair of voices must be opposites in a single slot.
* A neutral triple must be a chord in a single slot (all three
  leaves, same orientation).
* An invariant cubic on a hyperfinite superposition therefore extracts
  exactly the trilinear chord contributions -- provided it admits
  hyperfinite expansion one argument at a time. No estimate summing
  over modes and no asymptotic error at this step.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre.Motif

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped FastAdd

variable [Zoom]

abbrev Leaf := Fin 3
abbrev Voice := Leaf × Bool
abbrev Wheel := { s : Leaf → K × K // (∑ i, s i) = 0 }

/-- False is the reflected orientation. -/
def hum (r : K) (b : Bool) (z : K × K) : KC :=
  KC.wave ((if b then 1 else -1) * (z.1 + r * z.2))

def tone (r : K) (i : Voice) (s : Wheel) : KC :=
  hum r i.2 (s.1 i.1)

/-! ## Comparing tones -/

private theorem wave_half : KC.wave (1/2) = -1 := by
  have hne : KC.wave (1/2) ≠ 1 := by
    intro h
    have p := IntK.zero.add_one_le (KC.wave_eq_one_iff.mp h) (by norm_num)
    norm_num at p
  have hs : KC.wave (1/2) ^ 2 = 1 := by rw [sq, ← KC.wave_add]; norm_num
  exact (sq_eq_one_iff.mp hs).resolve_left hne

private theorem separate {a c : K} (h : ∀ t, KC.wave (a*t) = KC.wave (c*t)) : a = c := by
  by_contra he
  have hw (t) : KC.wave ((a-c)*t) = 1 := by
    rw [sub_mul, KC.wave_sub, h t, div_self (KC.wave_ne_zero _)]
  have e := hw ((1/2)/(a-c))
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr he), wave_half] at e
  norm_num at e

private theorem by_hum {r t : K} {b c} (h : ∀ z, hum r b z = hum t c z) :
    r = t ∧ b = c := by
  let a (u : Bool) : K := if u then 1 else -1
  have he : a b = a c :=
    separate fun u => by simpa only [hum, mul_zero, add_zero] using h (u,0)
  have bc : b = c := by cases b <;> cases c <;> first | rfl | norm_num [a] at he
  have et : a b * r = a c * t :=
    separate fun u => by simpa only [hum, mul_assoc, zero_add] using h (0,u)
  rw [he] at et
  exact ⟨mul_left_cancel₀ (by cases c <;> simp [a]) et, bc⟩

private theorem hum_ne (r b z) : hum r b z ≠ 0 := KC.wave_ne_zero _

private theorem hum_neg (r b z) : hum r b (-z) = (hum r b z)⁻¹ := by
  simp only [hum, Prod.fst_neg, Prod.snd_neg, mul_neg, ← neg_add, KC.wave_neg]

private theorem hum_flip (r b z) : hum r (!b) z = (hum r b z)⁻¹ := by
  rw [hum, hum, ← KC.wave_neg]
  congr 1
  cases b <;> simp

private def diff (j k : Leaf) (z : K × K) : Wheel :=
  ⟨fun i => (if j = i then z else 0) - (if k = i then z else 0), by simp [Finset.sum_sub_distrib]⟩

-- Parity rotation: half turns at both leaves other than j.

private def parity (j : Leaf) : Wheel :=
  let z : K × K := (1/2, 0)
  ⟨fun i => z - (if j = i then 3 • z else 0), by simp [Finset.sum_sub_distrib, Leaf]⟩

private theorem parity_ne (r) (i : Voice) {j} (h : i.1 ≠ j) :
    tone r i (parity j) = -1 := by
  simp only [tone, parity, ite_eq_right (Ne.symm h), sub_zero, hum, mul_zero, add_zero]
  cases i.2 <;> simp [KC.wave_neg, wave_half, -one_div]

private theorem parity_eq (r) (i : Voice) : tone r i (parity i.1) = 1 := by
  have p : (parity i.1).1 i.1 = (-1, 0) := by
    simp only [parity, ↓reduceIte]
    apply Prod.ext <;> norm_num [nsmul_eq_mul]
  rw [tone,p,hum]
  cases i.2 <;> simp [KC.wave_neg]

def twin (i : Voice) : Voice := (i.1, !i.2)

structure Chord (i j k : Voice) : Prop where
  ij : i.1 ≠ j.1
  ik : i.1 ≠ k.1
  jk : j.1 ≠ k.1
  bj : i.2 = j.2
  bk : i.2 = k.2

variable {r t u : K} {i j k : Voice}

theorem tone_solo (h : ∀ s, tone r i s = 1) : False := by
  obtain ⟨j,hj⟩ := exists_ne i.1
  have e := h (parity j)
  rw [parity_ne _ _ (Ne.symm hj)] at e
  norm_num at e

theorem tone_duo (h : ∀ s, tone r i s * tone t j s = 1) : r = t ∧ j = twin i := by
  have he : j.1 = i.1 := by
    by_contra g
    have e := h (parity i.1)
    rw [parity_eq, parity_ne _ _ g] at e
    norm_num at e
  obtain ⟨l,hl⟩ := exists_ne i.1
  have e : t = r ∧ j.2 = (!i.2) := by
    refine by_hum fun z => ?_
    have e := h (diff i.1 l z)
    rw [tone,tone,he] at e
    simp only [diff, ↓reduceIte, ite_eq_right hl, sub_zero] at e
    rw [hum_flip]
    exact eq_inv_of_mul_eq_one_right e
  exact ⟨e.1.symm, Prod.ext he e.2⟩

omit [Zoom] in
private theorem fresh : ∀ a b : Leaf, ∃ c, a ≠ c ∧ b ≠ c := by decide

private theorem trio_ne (h : ∀ s, tone r i s * tone t j s * tone u k s = 1) :
    i.1 ≠ j.1 := by
  intro he
  obtain ⟨l, hj,hk⟩ := fresh j.1 k.1
  have e := h (parity l)
  rw [parity_ne _ _ (he ▸ hj), parity_ne _ _ hj, parity_ne _ _ hk] at e
  norm_num at e

private theorem match_pair (h : ∀ s, tone r i s * tone t j s * tone u k s = 1)
    (ij : i.1 ≠ j.1) (ik : i.1 ≠ k.1) (jk : j.1 ≠ k.1) :
    r = t ∧ i.2 = j.2 := by
  refine by_hum fun z => ?_
  have h0 : hum u k.2 0 = 1 := by simp [hum]
  have e := h (diff i.1 j.1 z)
  simp only [tone, diff, ↓reduceIte, ite_eq_right ij, ite_eq_right (Ne.symm ij), ite_eq_right ik, ite_eq_right jk,
    sub_zero, zero_sub, hum_neg, h0, mul_one] at e
  exact (div_eq_one_iff_eq (hum_ne _ _ _)).mp (by rwa [div_eq_mul_inv])

theorem tone_trio (h : ∀ s, tone r i s * tone t j s * tone u k s = 1) :
    r = t ∧ r = u ∧ Chord i j k := by
  have h' : ∀ s, tone r i s * tone u k s * tone t j s = 1 := fun s => by
    rw [mul_right_comm, h]
  have h'' : ∀ s, tone t j s * tone u k s * tone r i s = 1 := fun s => by
    rw [mul_comm, ← mul_assoc, h]
  have ij := trio_ne h
  have ik := trio_ne h'
  have jk := trio_ne h''
  obtain ⟨hrt,bj⟩ := match_pair h ij ik jk
  obtain ⟨hru,bk⟩ := match_pair h' ik ij jk.symm
  exact ⟨hrt,hru, ij,ik,jk, bj,bk⟩

/-! ## Finite diagonal identities -/

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

section
omit [Zoom]

private theorem pair_sum (f : Voice → Voice → B) (swap : ∀ i j, f i j = f j i)
    (supp : ∀ i j, f i j ≠ 0 → j = twin i) :
    ∑ i, ∑ j, f i j = (2:ℕ) • ∑ l : Leaf, f (l,true) (l,false) := by
  have row (i) : ∑ j, f i j = f i (twin i) :=
    Fintype.sum_eq_single _ fun j ne => not_ne_iff.mp (fun hz => ne (supp i j hz))
  simp_rw [row]
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_bool, swap (l,false), two_smul ℕ]
  rfl

private theorem six (g : Fin 3 → Fin 3 → Fin 3 → B)
    (p : ∀ i j k, g i j k = g j i k)
    (q : ∀ i j k, g i j k = g i k j)
    (d : ∀ i k, g i i k = 0) :
    ∑ i, ∑ j, ∑ k, g i j k = (6:ℕ) • g 0 1 2 := by
  have d' (i j) : g i j i = 0 := by rw [q,d]
  have d'' (i j) : g i j j = 0 := by rw [p,d']
  simp only [Fin.sum_univ_three,d,d',d'',add_zero,zero_add]
  rw [p 2 1, q 1 2, p 1 0, p 2 0, q 0 2]
  abel

private theorem chord_sum (f : Voice → Voice → Voice → B)
    (p : ∀ i j k, f i j k = f j i k)
    (q : ∀ i j k, f i j k = f i k j)
    (supp : ∀ i j k, f i j k ≠ 0 → Chord i j k) :
    ∑ i, ∑ j, ∑ k, f i j k = (6:ℕ) • ∑ b, f (0,b) (1,b) (2,b) := by
  have col (i j) : ∑ k, f i j k = ∑ k, f i j (k,i.2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Fintype.sum_eq_single _ fun b ne => ?_
    exact not_ne_iff.mp fun hz => ne (supp i j _ hz).bk.symm
  have row (i) : ∑ j, ∑ k, f i j k = ∑ j, ∑ k, f i (j,i.2) (k,i.2) := by
    simp_rw [col]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Fintype.sum_eq_single _ fun b ne => ?_
    exact Finset.sum_eq_zero fun k _ => not_ne_iff.mp fun hz => ne (supp i _ _ hz).bj.symm
  simp_rw [row]
  rw [Fintype.sum_prod_type_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact six (fun i j k => f (i,b) (j,b) (k,b)) (fun _ _ _ => p ..) (fun _ _ _ => q ..)
    (fun _ _ => not_ne_iff.mp fun hz => (supp _ _ _ hz).ij rfl)

end

/-! ## Form invariance -/

variable {α : Type}

section
variable [Module K A] [Prices A] [Batched A] [Module KC A]
variable [Module K B] [Prices B] [Batched B] [Module KC B]

/-- The superposition in a slot. -/
def beat (v : α → Voice → A) (m : α) : A := ∑ i, v m i

/-- The full superposition. -/
def massed (μ : MeasureZ α) (v : α → Voice → A) := batch μ (beat v)

/-- Spectrum of the individual atoms; admissibility for the atoms and
the superposition. -/
structure Spectrum (M : Submodule KC A) (rot : Wheel → A → A) (μ : MeasureZ α)
    (tag : α → K) (v : α → Voice → A) : Prop where
  atom {m} : m ∈ μ.set → ∀ i, v m i ∈ M
  mass : massed μ v ∈ M
  eigen {m} : m ∈ μ.set → ∀ i s, rot s (v m i) = tone (tag m) i s • v m i
  oncers : Oncers μ
  inj : μ.set.InjOn tag

variable {M : Submodule KC A} {rot : Wheel → A → A} {μ : MeasureZ α}
  {tag : α → K} {v : α → Voice → A} {m n p : α}

/-- Hyperfinite expansion hypothesis in one argument. -/
def Expands (μ : MeasureZ α) (v : α → Voice → A) (L : A → B) : Prop :=
  L (massed μ v) = ∫ᴮ m, L (beat v m) ∂μ

omit [Module K A] [Prices A] [Batched A] [Module K B] [Prices B] [Batched B] in
theorem quiet_atom {L : A → B} (hl : LinOn M L)
    (fixed : ∀ ⦃a⦄, a ∈ M → ∀ s, L (rot s a) = L a)
    {a} (ha : a ∈ M) (eig : ∀ s, rot s a = tone r i s • a) :
    L a = 0 := by
  by_contra hz
  refine tone_solo (r := r) (i := i) fun s => ?_
  have e := fixed ha s
  rw [eig, hl.smul _ ha] at e
  exact (smul_left_injective KC hz) (e.trans (one_smul _ _).symm)

namespace Spectrum

variable (h : Spectrum M rot μ tag v)
include h

theorem mem (hm : m ∈ μ.set) : beat v m ∈ M :=
  M.sum_mem fun _ _ => h.atom hm _

/-- Linear extraction. -/
theorem solo {L : A → B} (hl : LinOn M L)
    (fixed : ∀ ⦃a⦄, a ∈ M → ∀ s, L (rot s a) = L a)
    (ex : Expands μ v L) : L (massed μ v) = 0 := by
  rw [ex]
  refine batch_vanish fun m hm => ?_
  rw [beat, hl.sum (fun _ _ => h.atom hm _)]
  exact Finset.sum_eq_zero fun i _ => quiet_atom hl fixed (h.atom hm _) (h.eigen hm i)

/-- Quadratic extraction. -/
theorem duo {L : A → A → B} (hl : Sym2On M L)
    (fixed : ∀ ⦃a b⦄, a ∈ M → b ∈ M → ∀ s, L (rot s a) (rot s b) = L a b)
    (ex : ∀ ⦃a⦄, a ∈ M → Expands μ v (L a)) :
    L (massed μ v) (massed μ v) =
      ∫ᴮ m, (2:ℕ) • ∑ j, L (v m (j,true)) (v m (j,false)) ∂μ := by
  have support {m n} (hm : m ∈ μ.set) (hn : n ∈ μ.set) (i j)
      (hz : L (v m i) (v n j) ≠ 0) : m = n ∧ j = twin i := by
    have pair (s) : tone (tag m) i s * tone (tag n) j s = 1 := by
      apply smul_left_injective KC hz
      have a := h.atom hm i
      have b := h.atom hn j
      have e := fixed a b s
      rw [h.eigen hm, h.eigen hn, (hl.left (M.smul_mem _ b)).smul _ a,
        (hl.right a).smul _ b] at e
      beta_reduce
      rw [mul_smul, one_smul]
      exact e
    obtain ⟨e,g⟩ := tone_duo pair
    exact ⟨h.inj hm hn e, g⟩
  have beats {m n} (hm : m ∈ μ.set) (hn : n ∈ μ.set) :
      L (beat v m) (beat v n) = ∑ i, ∑ j, L (v m i) (v n j) :=
    ((hl.left (h.mem hn)).sum fun i _ => h.atom hm i).trans
      (Finset.sum_congr rfl fun i _ => (hl.right (h.atom hm i)).sum fun j _ => h.atom hn j)
  rw [ex h.mass]
  refine batch_congr fun m hm => ?_
  rw [hl.swap h.mass (h.mem hm), ex (h.mem hm), h.oncers.atom hm, beats hm hm]
  · exact pair_sum (fun i j => L (v m i) (v m j))
      (fun i j => hl.swap (h.atom hm i) (h.atom hm j))
      (fun i j hz => (support hm hm i j hz).2)
  · intro n hn ne
    rw [beats hm hn]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      not_ne_iff.mp fun hz => ne (support hm hn i j hz).1.symm

/-- Cubic extraction. -/
theorem trio {L : A → A → A → B} (hl : Sym3On M L)
    (fixed : ∀ ⦃a b c⦄, a ∈ M → b ∈ M → c ∈ M → ∀ s, L (rot s a) (rot s b) (rot s c) = L a b c)
    (ex : ∀ ⦃a b⦄, a ∈ M → b ∈ M → Expands μ v (L a b)) :
    L (massed μ v) (massed μ v) (massed μ v) =
      ∫ᴮ m, (6:ℕ) • ∑ b, L (v m (0,b)) (v m (1,b)) (v m (2,b)) ∂μ := by
  have support {m n p} (hm : m ∈ μ.set) (hn : n ∈ μ.set) (hp : p ∈ μ.set) (i j k)
      (hz : L (v m i) (v n j) (v p k) ≠ 0) : m = n ∧ m = p ∧ Chord i j k := by
    have tri (s) : tone (tag m) i s * tone (tag n) j s * tone (tag p) k s = 1 := by
      apply smul_left_injective KC hz
      have a := h.atom hm i
      have b := h.atom hn j
      have c := h.atom hp k
      have e := fixed a b c s
      rw [h.eigen hm, h.eigen hn, h.eigen hp,
        (hl.left (M.smul_mem _ b) (M.smul_mem _ c)).smul _ a,
        (hl.middle a (M.smul_mem _ c)).smul _ b,
        (hl.right a b).smul _ c] at e
      beta_reduce
      rw [mul_smul,mul_smul,one_smul]
      exact e
    obtain ⟨e,g,j⟩ := tone_trio tri
    exact ⟨h.inj hm hn e, h.inj hm hp g, j⟩
  have beats {m n p} (hm : m ∈ μ.set) (hn : n ∈ μ.set) (hp : p ∈ μ.set) :
      L (beat v m) (beat v n) (beat v p) = ∑ i, ∑ j, ∑ k, L (v m i) (v n j) (v p k) :=
    ((hl.left (h.mem hn) (h.mem hp)).sum fun i _ => h.atom hm i).trans <|
    Finset.sum_congr rfl fun i _ =>
    ((hl.middle (h.atom hm i) (h.mem hp)).sum fun j _ => h.atom hn j).trans <|
    Finset.sum_congr rfl fun j _ => (hl.right (h.atom hm i) (h.atom hn j)).sum fun k _ => h.atom hp k
  rw [ex h.mass h.mass]
  refine batch_congr fun m hm => ?_
  have cm := h.mem hm
  have last (n) (hn : n ∈ μ.set) :
      L (beat v m) (massed μ v) (beat v n) =
      ∑ i, ∑ j, ∑ k, L (v m i) (v n j) (v m k) := by
    rw [hl.swap23 cm h.mass (h.mem hn), ex cm (h.mem hn), h.oncers.atom hm, beats hm hn hm]
    intro p hp ne
    rw [beats hm hn hp]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ =>
      not_ne_iff.mp fun hz => ne (support hm hn hp i j k hz).2.1.symm
  rw [hl.swap23 h.mass h.mass cm, hl.swap12 h.mass cm h.mass, ex cm h.mass,
    h.oncers.atom hm, last m hm]
  · exact chord_sum (fun i j k => L (v m i) (v m j) (v m k))
      (fun i j k => hl.swap12 (h.atom hm i) (h.atom hm j) (h.atom hm k))
      (fun i j k => hl.swap23 (h.atom hm i) (h.atom hm j) (h.atom hm k))
      (fun i j k hz => (support hm hm hm i j k hz).2.2)
  · intro n hn ne
    rw [last n hn]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ =>
      not_ne_iff.mp fun hz => ne (support hm hn hm i j k hz).1.symm

end Spectrum

end

/-! ## Phases and conjugation -/

open Tint (re im wash bar)
open scoped ComplexConjugate

variable {R S : Type} [AddCommGroup R] [Tint A R]

section
omit [Zoom]
variable [Tint.Plus A R]

theorem re_nsmul (n : ℕ) (a : A) : re (n • a) = n • re a := map_nsmul Tint.reAdd _ _

theorem re_sum (s : Finset α) (f : α → A) : re (∑ i ∈ s, f i) = ∑ i ∈ s, re (f i) :=
  map_sum Tint.reAdd ..

theorem im_sum (s : Finset α) (f : α → A) : im (∑ i ∈ s, f i) = ∑ i ∈ s, im (f i) :=
  map_sum Tint.imAdd ..

end

variable [Module KC A]

/-- Phase rotate on each leaf. -/
def strike (z : α → Leaf → KC) (v : α → Leaf → A) (m : α) (i : Voice) : A :=
  let a := z m i.1 • v m i.1
  if i.2 then a else bar a

/-- Orchestration: the real superposition in a slot. -/
def tutti (z : α → Leaf → KC) (v : α → Leaf → A) (m : α) : R :=
  ∑ j, (2:ℕ) • re (z m j • v m j)

variable (z : α → Leaf → KC) (v : α → Leaf → A)

theorem wash_tutti [Tint.Plus A R] [Hue R A] (m) :
    wash (tutti z v m) = beat (strike z v) m := by
  rw [beat, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  apply Tint.ext
  · simp only [Tint.re_wash, re_sum, Tint.re_add, strike, Bool.false_eq_true,
      ↓reduceIte, tutti, Tint.re_bar, two_smul]
  · simp only [Tint.im_wash, im_sum, Tint.im_add, strike, Bool.false_eq_true,
      ↓reduceIte, Tint.im_bar, add_neg_cancel, Finset.sum_const_zero]

variable [Module KC B] {M : Submodule KC A} {m : α}

omit [AddCommGroup A] [Module KC A] in
theorem bar_cmul [SMul KC A] [Module K R] [Tint.Turns A R] (c : KC) (a : A) :
    bar (c • a) = conj c • bar a := by
  apply Tint.ext <;> simp [Tint.re_cmul, Tint.im_cmul]
  abel

theorem pair_phase [Module K R] [Tint.Turns A R]
    {L : A → A → B} (hl : Sym2On M L)
    (c : KC) (hc : c * conj c = 1) {a : A} (ha : a ∈ M) (ha' : bar a ∈ M) :
    L (c • a) (bar (c • a)) = L a (bar a) := by
  rw [bar_cmul, (hl.left (M.smul_mem _ ha')).smul _ ha, (hl.right ha).smul _ ha',
    ← mul_smul, hc, one_smul]

theorem chord_phase [AddCommGroup S] [Tint B S] [Tint.Plus B S]
    {L : A → A → A → B} (hl : Sym3On M L)
    (real : ∀ ⦃a b c⦄, a ∈ M → b ∈ M → c ∈ M → L (bar a) (bar b) (bar c) = bar (L a b c))
    (hv : ∀ j, v m j ∈ M) :
    re (∑ b, L (strike z v m (0,b)) (strike z v m (1,b)) (strike z v m (2,b))) =
      (2:ℕ) • re ((z m 0 * z m 1 * z m 2) • L (v m 0) (v m 1) (v m 2)) := by
  have h j := M.smul_mem (z m j) (hv j)
  rw [Fintype.sum_bool]
  simp only [strike, Bool.false_eq_true, ↓reduceIte]
  rw [real (h 0) (h 1) (h 2), Tint.re_add, Tint.re_bar,
    (hl.left (h 1) (h 2)).smul _ (hv 0),
    (hl.middle (hv 0) (h 2)).smul _ (hv 1),
    (hl.right (hv 0) (hv 1)).smul _ (hv 2),
    mul_smul, mul_smul, two_smul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre.Motif
