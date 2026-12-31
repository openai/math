module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Curve
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tack

/-!
# Active pin shifts

`drip` is positive (pole increase), so a regular slot at depth vector
`d` uses twist `-drip K i d`.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio

/-- Regard a depth vector as a pin. -/
def jet : Holes →ₗ[ℝ] Pin := Pin.atField (algebraMap ℚ _)

@[simp] lemma jet_apply (d : Holes) (x : PinPoint) : jet d x = d x.rational := by simp [jet]

@[simp] lemma jet_single (v : VPlace) (t : ℝ) :
    jet (Finsupp.single v t) = t • Pin.base v := Voice.ext fun x => by
  simp [Finsupp.single_apply, eq_comm]

lemma jet_mono : Monotone jet := fun _ _ h _ => by simp only [jet_apply]; exact h _

lemma jet_nonneg {d} (h : 0 ≤ d) : 0 ≤ jet d := by simpa using jet_mono h

lemma jet_sup (d e) : jet (d ⊔ e) = jet d ⊔ jet e := Voice.ext fun _ => by simp

lemma jet_inf (d e) : jet (d ⊓ e) = jet d ⊓ jet e := Voice.ext fun _ => by simp

lemma jet_cofinal (p : Pin) : ∃ d, p ≤ jet d := by
  obtain ⟨c, h⟩ := p.bdd
  let ok v := ∀ x : PinPoint, x.rational = v → p x = 0
  have f : (Function.support (fun v => if ok v then 0 else c)).Finite := by
    have : ({v | ok v}ᶜ).Finite := p.finite
    exact this.subset fun _ ne m => ne (ite_eq_left m)
  refine ⟨.ofSupportFinite _ f, fun x => ?_⟩
  rw [jet_apply]
  change _ ≤ if ok _ then _ else _
  split
  · rename_i e; exact (e x rfl).le
  · exact (le_abs_self _).trans (h x)

@[simp] lemma jet_width (d) : Pin.width (jet d) = charge d := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add _ _ i j => simp [i,j]
  | single _ _ => simp

variable (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

def drip (i : ℕ) : Holes →+ Paint K :=
  (tack K i).toAddMonoidHom.comp jet.toAddMonoidHom

variable (i : ℕ)

lemma drip_mono : Monotone (drip K i) := fun _ _ h => tack_mono K i (jet_mono h)

lemma drip_nonneg {d} (h : 0 ≤ d) : 0 ≤ drip K i d := by simpa using drip_mono K i h

lemma drip_single (v t) : drip K i (Finsupp.single v t) = tack K i (t • Pin.base v) := by
  rw [← jet_single]; rfl

/-- Active pin twists, used in localization. -/
inductive Pegs (s : Finset ℕ) : Paint K → Prop where
| zero : Pegs s 0
| cons {j d} : j ∈ s → Pegs s d → (p : Pin) → Pegs s (tack K j p + d)

def mist (s : Finset ℕ) : Set (Paint K) := {d | Pegs K s d}

namespace Pegs
variable {K i} {s t : Finset ℕ} {d e : Paint K}

lemma add (h : Pegs K s d) (k : Pegs K s e) : Pegs K s (d+e) := by
  induction h with
  | zero => simpa
  | cons i _ p ih => simpa only [add_assoc] using cons i ih p

lemma neg (h : Pegs K s d) : Pegs K s (-d) := by
  induction h with
  | zero => simpa using (zero : Pegs K s 0)
  | cons i _ p ih => simpa only [neg_add, map_neg] using cons i ih (-p)

lemma sub (h : Pegs K s d) (k : Pegs K s e) : Pegs K s (d-e) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma widen (h : Pegs K s d) (k : s ⊆ t) : Pegs K t d := by
  induction h with
  | zero => exact zero
  | cons i _ p ih => exact cons (k i) ih p

/-- Induct to majorize by a twist satisfying P. -/
lemma above {P : Paint K → Prop} (h : Pegs K s d) (z : P 0)
    (step : ∀ j ∈ s, ∀ p, 0 ≤ p → ∀ e, P e → P (tack K j p + e)) :
    ∃ e, d ≤ e ∧ 0 ≤ e ∧ Pegs K s e ∧ P e := by
  induction h with
  | zero => exact ⟨0, le_rfl, le_rfl, zero, z⟩
  | cons i _ p ih =>
    obtain ⟨e,b,n,m,k⟩ := ih
    exact ⟨_, add_le_add (tack_mono _ _ le_sup_left) b,
      add_nonneg ((tack_nonneg _ _).mpr le_sup_right) n,
      cons i m _, step _ i _ le_sup_right e k⟩

lemma tack (hi : i ∈ s) (p : Pin) : Pegs K s (tack K i p) := by
  simpa using cons hi (zero : Pegs K s 0) p

lemma drip (hi : i ∈ s) (d : Holes) : Pegs K s (drip K i d) := tack hi _

end Pegs

lemma directed_mist (s) : DirectedOn (· ≤ ·) (mist K s) := by
  intro d hd e he
  obtain ⟨u,b,n,h,_⟩ := Pegs.above (P := fun _ => True) (Pegs.sub he hd)
    trivial (by simp)
  exact ⟨u+d, h.add hd, le_add_of_nonneg_left n, sub_le_iff_le_add.mp b⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
