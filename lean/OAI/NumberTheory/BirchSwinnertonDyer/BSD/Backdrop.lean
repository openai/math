module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesControl

/-!
# Finite backgrounds for trials

We use poles uniform over each rational place and with no time part.
Thus in the scalar-family applications of the trials there is no issue with
the uniform-level condition on pins. We use only finite background here
(archimedean start provided separately).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

namespace P2.Pole

/-- A single size controlling width, depth and support. Normalized ≥2. -/
def cost (p : Pole) : ℝ :=
  sInf {b : ℝ | 2 ≤ b ∧ |p.width| ≤ b ∧ p.BoundedBy b}

variable {p : Pole}

private lemma cost_lower {a}
    (h : ∀ b, 2 ≤ b → |p.width| ≤ b → p.BoundedBy b → a ≤ b) :
    a ≤ p.cost := by
  refine le_csInf ?_ fun b hb => h b hb.1 hb.2.1 hb.2.2
  obtain ⟨b,hb⟩ := p.exists_boundedBy
  exact ⟨2 ⊔ (|p.width| ⊔ b), le_sup_left, le_sup_left.trans le_sup_right,
    hb.mono (le_sup_right.trans le_sup_right)⟩

lemma two_le_cost (p : Pole) : 2 ≤ p.cost := cost_lower (by intros; assumption)

lemma cost_nonneg (p : Pole) : 0 ≤ p.cost := by linarith [p.two_le_cost]

lemma abs_width_le_cost (p : Pole) : |p.width| ≤ p.cost :=
  cost_lower (by intros; assumption)

lemma boundedBy_cost (p : Pole) : p.BoundedBy p.cost :=
  ⟨fun x => cost_lower (fun _ _ _ h => h.depth x),
    fun {_} hx => cost_lower (fun _ _ _ h => h.size hx)⟩

lemma cost_le {b} (hb : 2 ≤ b) (hw : |p.width| ≤ b) (hp : p.BoundedBy b) :
    p.cost ≤ b :=
  csInf_le ⟨2, fun _ h => h.1⟩ ⟨hb,hw,hp⟩

lemma cost_chop (p : Pole) (d : ℝ) (v : Place ℚ) (hv : v.size ≤ p.cost) :
    (p + d • atBase v).cost ≤ p.cost + |d| := by
  have h := le_add_of_nonneg_right (a := p.cost) (abs_nonneg d)
  refine cost_le (p.two_le_cost.trans h) ?_ ⟨?_, ?_⟩
  · rw [width_add, width_smul, width_atBase, mul_one]
    exact (abs_add_le ..).trans (add_le_add_left p.abs_width_le_cost _)
  · intro x
    rw [add_apply, smul_apply]
    apply (abs_add_le ..).trans (add_le_add (p.boundedBy_cost.depth x) ?_)
    rw [atBase_apply]
    split <;> simp
  · intro x hx
    apply LE.le.trans _ h
    by_cases e : p x = 0
    · rw [add_apply, e, zero_add, smul_apply] at hx
      exact ((boundedBy_atBase v).size (right_ne_zero_of_mul hx)).trans hv
    · exact p.boundedBy_cost.size e

end P2.Pole

lemma P2.Controlled.pole_cost {I : Type} {u : I → ℝ} {p : I → Pole} (hp : Controlled u p) :
    ExpLin u (fun i => (p i).cost) := by
  obtain ⟨b,hb,bd⟩ := hp.pole_bound
  apply ((ExpLin.const _ 2).max (hp.pole_mass.abs.max hb)).of_le'
  intro i
  rw [abs_of_nonneg (p i).cost_nonneg]
  exact Pole.cost_le le_sup_left (le_sup_left.trans le_sup_right)
    ((bd i).mono (le_sup_right.trans le_sup_right))

namespace P3.Odd

/-- Uniform rational finite background. -/
@[ext]
structure Backdrop where
  vals : Place ℚ →₀ ℝ
  finite : vals (.infinite ()) = 0

namespace Backdrop

instance : Zero Backdrop := ⟨⟨0,rfl⟩⟩

def pole (b : Backdrop) : Pole := Pole.uniform b.vals

def mass (b : Backdrop) : ℝ := b.pole.width
def size (b : Backdrop) : ℝ := b.pole.cost

lemma abs_mass_le (b : Backdrop) : |b.mass| ≤ b.size := b.pole.abs_width_le_cost

/-- Pole with archimedean starting point s. -/
def atDepth (b : Backdrop) (s : ℝ) : Pole :=
  b.pole - s • Pole.atBase (.infinite ())

@[simp] lemma atDepth_width (b : Backdrop) (s) :
    (b.atDepth s).width = b.mass - s := by
  simp [atDepth,mass]

def pin (b : Backdrop) (p : Nat.Primes) (d : ℝ) : Backdrop :=
  ⟨b.vals + Finsupp.single (.finite p) d, by simp [b.finite]⟩

lemma pin_pole (b : Backdrop) (p : Nat.Primes) (d) :
    (b.pin p d).pole = b.pole + d • Pole.atBase (.finite p) := by
  simp [pin,pole]

@[simp] lemma pin_zero (b : Backdrop) (p) : b.pin p 0 = b := by simp [pin]

lemma pin_add (b : Backdrop) (p d e) :
    (b.pin p d).pin p e = b.pin p (d + e) := by simp [pin,add_assoc]

abbrev bump (b : Backdrop) (d : ℝ) : Backdrop := b.pin ⟨2,Nat.prime_two⟩ d

lemma size_bump (b : Backdrop) (d : ℝ) : (b.bump d).size ≤ b.size + |d| := by
  rw [size, pin_pole]
  refine Pole.cost_chop _ _ _ (by simpa using b.pole.two_le_cost)

lemma controlled_iff {I : Type} (u : I → ℝ) (b : I → Backdrop) :
    Controlled u (fun i => (b i).pole) ↔ ExpLin u (fun i => (b i).size) :=
  ⟨fun h => h.pole_cost, fun h =>
    let ⟨F⟩ : Nonempty Level := inferInstance
    ⟨⟨F, fun _ => Pole.atLevel_uniform _ F⟩, _, h, fun _ => Pole.boundedBy_cost _⟩⟩

end Backdrop
end P3.Odd
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
