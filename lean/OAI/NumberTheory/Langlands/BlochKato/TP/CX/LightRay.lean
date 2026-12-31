module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.SignalPair
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.Signal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderPalette

/-!
# Single-ray cost estimates
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Function Studio Scale Filter

open Real (log exp)

variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]
  {r : Rotor K p J}

structure Torch (h : TimeGroup K → Prop) (m M : ℝ) (a : Pole K) : Prop where
  nonneg : 0 ≤ a
  pin : a.1 = 0
  width : Pole.width a = m
  bound (z : TimeGroup K) : a.2 z ≤ M
  ray (z : TimeGroup K) : a.2 z ≠ 0 → h z

def leftTorch (n : ℕ) : ℝ := exp (-rayLag n)
def rightTorch (n : ℕ) : ℝ := exp (0.08 * rayLag n)

def leftLevel (n : ℕ) : ℝ := exp (-2 * rayLag n)
def rightLevel (n : ℕ) : ℝ := n ^ 22

structure Lit (r : Rotor K p J) (n : ℕ) : Prop where
  left {m : ℝ} : 0 ≤ m → m ≤ leftLevel n → ∀ t : ℝ,
    ∃ a, Torch (rayL r n t) m (leftTorch n) a
  right {m : ℝ} : 0 ≤ m → m ≤ rightLevel n → ∀ (t : ℝ) (v : K),
    ∃ b, Torch (rayR r n t v) m (rightTorch n) b

private theorem light {h : TimeGroup K → Prop} {m M m' C : ℝ} (hm : 0 ≤ m)
    (mb : m ≤ m') (cost : m' * C ≤ M)
    (a : Anchor K) (ha : 0 ≤ a) (w : Anchor.width a = 1)
    (bd : ∀ z, a z ≤ C) (ray : ∀ z, a z ≠ 0 → h z) :
    ∃ p, Torch h m M p := by
  refine ⟨Pole.anchor (m • a), ?_, rfl, by simp [w], ?_, ?_⟩
  · rw [Pole.anchor_nonneg]
    intro z; exact mul_nonneg hm (ha z)
  · exact fun z => (mul_le_mul mb (bd z) (ha z) (hm.trans mb)).trans cost
  · intro z hz
    exact ray z (right_ne_zero_of_mul (show m * a z ≠ 0 from hz))

private theorem burnL (C : ℝ) (d : ℕ) :
    ∀ᶠ n in uf.f, leftLevel n * (C / rayErr n ^ d) ≤ leftTorch n := by
  unfold leftLevel leftTorch rayErr rayLag
  growth [huge_N]

private theorem burnR (C : ℝ) (d : ℕ) :
    ∀ᶠ n in uf.f, rightLevel n * (C / rayErr n ^ d) ≤ rightTorch n := by
  unfold rightLevel rightTorch rayErr rayLag
  growth [huge_N]

theorem rayErr_small : ∀ᶠ n in uf.f, rayErr n ≤ 0.01 := by
  unfold rayErr
  growth [huge_N]

theorem light_up (s : r.Sound) {l : LieQuotient K} (hl : r.Lesser l) :
    ∀ᶠ n in uf.f, Lit r n := by
  obtain ⟨d,C,-,through⟩ := s.signal hl
  filter_upwards [burnL C d, burnR C d, rayErr_small] with n left right err
  specialize through (rayErr n) (Real.exp_pos _) (err.trans (by norm_num))
  constructor
  · intro m hm mb t
    obtain ⟨a,ha,w,bd,ray⟩ := through 1 t
    exact light hm mb left a ha w bd (by simpa [rayL, s.U_one] using ray)
  · intro m hm mb t v
    obtain ⟨a,ha,w,bd,ray⟩ := through v (-(t-rayLag n))
    refine light hm mb right a.check (fun z => ha z⁻¹)
      (by simpa) (fun z => bd z⁻¹) ?_
    intro z hz
    obtain ⟨e,g⟩ := ray z⁻¹ hz
    refine ⟨?_,g⟩
    change |-z.1.toAdd - -_| ≤ _ at e
    rwa [← neg_sub', abs_neg] at e

omit [Fintype J] in
theorem grip_torch (r : Rotor K p J) :
    ∀ᶠ n in uf.f, ∀ E : Seam K,
    (∀ z : TimeGroup K, |z.1.toAdd - rayLag n| ≤ 0.02 →
      exp (-(0.9 * rayLag n)) ≤ E z) →
    ∀ t v m m' a b, Torch (rayL r n t) m (leftTorch n) a →
      Torch (rayR r n t v) m' (rightTorch n) b → E.Grip a b := by
  have money : ∀ᶠ n in uf.f, leftTorch n + exp (0.02 - rayLag n) * rightTorch n ≤
      exp (-(0.9 * rayLag n)) := by
    unfold leftTorch rightTorch rayLag
    growth [huge_N]
  filter_upwards [money, rayErr_small] with n cost err E filled t v m m' a b ha hb
  refine ⟨a.2, b.2, ha.nonneg.2, hb.nonneg.2, Prod.ext ha.pin rfl, Prod.ext hb.pin rfl,
    fun z w hz hw => ?_⟩
  have bound : |(z*w⁻¹).1.toAdd - rayLag n| ≤ 0.02 := by
    have left := abs_le.mp (ha.ray z hz.ne').1
    have right := abs_le.mp (hb.ray w hw.ne').1
    change |z.1.toAdd + -w.1.toAdd - _| ≤ _
    rw [abs_le]; constructor <;> linarith
  refine le_trans ?_ (cost.trans (filled _ bound))
  exact add_le_add (ha.bound z) (mul_le_mul (Real.exp_le_exp.mpr
    (by linarith [(abs_le.mp bound).1])) (hb.bound w) hw.le (Real.exp_pos _).le)

def lightTime {ι : Type} [Fintype ι] (i : ι) : ℝ :=
  ((Fintype.equivFin ι) i).val

private theorem together {ι : Type} [Fintype ι] {i j : ι}
    (h : |lightTime i - lightTime j| ≤ 0.02) : i = j := by
  unfold lightTime at h
  suffices ∀ a b : ℕ, |(a:ℝ) - b| ≤ 0.02 → a=b from
    (Fintype.equivFin ι).injective (Fin.ext (this _ _ h))
  intro a b e
  obtain ⟨e1,e2⟩ := abs_le.mp e
  have : a < b+1 := by exact_mod_cast (show (a:ℝ)<b+1 by linarith)
  have : b < a+1 := by exact_mod_cast (show (b:ℝ)<a+1 by linarith)
  omega

structure Flare (r : Rotor K p J) (n : ℕ) {ι : Type} [Fintype ι]
    (m : ℝ) (a : ι → Pole K) : Prop where
  light (i : ι) : Torch (rayL r n (lightTime i)) (m / Fintype.card ι) (leftTorch n) (a i)
  split {i j} : i ≠ j → a i ⊓ a j = 0
  total : Pole.width (∑ i, a i) = m

omit [Fintype J] in
private theorem disjoint {n : ℕ} {ι : Type} [Fintype ι] {i j : ι} {m a b}
    (err : rayErr n ≤ 0.01)
    (ha : Torch (rayL r n (lightTime i)) m (leftTorch n) a)
    (hb : Torch (rayL r n (lightTime j)) m (leftTorch n) b)
    (ne : i ≠ j) : a ⊓ b = 0 := by
  refine le_antisymm ?_ (le_inf ha.nonneg hb.nonneg)
  constructor
  · exact inf_le_left.trans ha.pin.le
  intro z
  by_contra! h
  have hz : 0 < a.2 z := lt_of_lt_of_le h inf_le_left
  have hz' : 0 < b.2 z := lt_of_lt_of_le h inf_le_right
  apply ne
  apply together
  have := abs_le.mp (ha.ray z hz.ne').1
  have := abs_le.mp (hb.ray z hz'.ne').1
  rw [abs_le]; constructor <;> linarith

theorem flares (s : r.Sound) {l : LieQuotient K} (hl : r.Lesser l) :
    ∀ᶠ (n : ℕ) in uf.f, ∀ {ι : Type} [Fintype ι],
    exp (log n ^ 400) ≤ Fintype.card ι →
    ∀ m : ℝ, 0 ≤ m → m ≤ rightLevel n → ∃ a : ι → Pole K, Flare r n m a := by
  have : ∀ᶠ n in uf.f, rightLevel n / exp (log n ^ 400) ≤ leftLevel n := by
    unfold rightLevel leftLevel rayLag
    growth [huge_N]
  filter_upwards [this, light_up s hl, rayErr_small] with n h hn err ι f card m hm bd
  have pos : (0:ℝ) < Fintype.card ι := (Real.exp_pos _).trans_le card
  have mb : m / Fintype.card ι ≤ leftLevel n :=
    (div_le_div₀ (hm.trans bd) bd (Real.exp_pos _) card).trans h
  choose a ha using fun i : ι => hn.left (div_nonneg hm pos.le) mb (lightTime i)
  refine ⟨a, ha, fun {i j} => disjoint err (ha i) (ha j), ?_⟩
  simp [fun i => (ha i).width, mul_div_cancel₀ _ pos.ne']

end OAI.NumberTheory.Langlands.BlochKato.TP.CX
