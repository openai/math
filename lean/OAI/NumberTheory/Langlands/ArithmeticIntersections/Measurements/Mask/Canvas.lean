module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Peak
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Config.Relief

/-!
# The masking relation

`Z = V + ∑ U`. We work here with the raw signals, in worlds where
they are compact with the basic spectral bounds.

* `Ready`: the basics, at a given downward shift B (tax).
* `Tint`: side prices on U's.
* `Paint`: also head prices on V's.
* `Print`: padded target attained Z's (at zero tax).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

open Vertical World Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L I J W : Type}

structure Canvas (p : ℕ) [Fact p.Prime] (L I J : Type) where
  Z : I → FixedRaw p L
  U : I → Bool → J → FixedRaw p L

namespace Canvas

variable (m : Canvas p L I J)

def V [Fintype J] (i : I) : FixedRaw p L := m.Z i - ∑ s : Bool, ∑ j : J, m.U i s j

variable [Engine] [Nontrivial N] [Finite L] {D : Stage p N (.fixed L)}
variable (r : Config I J W) (a : Apt N)

def Tint (B : ℝ) (w : World D) : Prop :=
  ∀ i s j, w.High a (m.U i s j) (fun q => r.F i s j q - B)

def Paint [Fintype J] (B : ℝ) (w : World D) : Prop :=
  m.Tint r a B w ∧ ∀ i, w.High a (m.V i) (fun q => r.head i q - B)

def Print (w : World D) : Prop :=
  ∀ i, w.High a (m.Z i) (r.peak i)

variable {r a}

structure Ready (hr : r.Valid) (a : Apt N) (B : ℝ) (w : World D) : Prop where
  z (i) : w.Compact (m.Z i)
  gz (i) : Grade (w.el (m.Z i)) 0
  u (i s j) : w.Compact (m.U i s j)
  gu (i s j) : Grade (w.el (m.U i s j)) (r.d i s j - B)
  side (i s j) : (D.model.cuts w 0 a).On (hr.wing s) (w.el (m.U i s j))

namespace Ready

open Assembly Assembly.Model

variable {m} {hr : r.Valid} {B : ℝ} {w v : World D}
variable (h : m.Ready hr a B w)
include h

lemma extend (hs : w ≤ v) : m.Ready hr a B v where
  z i := (h.z i).extend hs
  u i s j := (h.u i s j).extend hs
  gz i := by
    rw [el,← Good.map_val hs ((h.z _).live 0)]
    exact (h.gz i).of_norm_le (Good.norm_map_le ..)
  gu i s j := by
    rw [el,← Good.map_val hs ((h.u ..).live 0)]
    exact (h.gu i s j).of_norm_le (Good.norm_map_le ..)
  side i s j := by
    rw [CellCuts.On,el,← Good.map_val hs ((h.u ..).live 0), ← Good.map_cuts,
      (h.side i s j).proj_eq]

variable [Fintype J]

omit h in
private lemma compact_sum {ι : Type} {f : ι → FixedRaw p L} (s : Finset ι)
    (h : ∀ i, w.Compact (f i)) :
    w.Compact (∑ i ∈ s, f i) :=
  s.sum_induction f _ (fun _ _ => Data.Compact.add) Data.compact_zero (fun i _ => h i)

lemma cv (i) : w.Compact (m.V i) :=
  (h.z i).sub (compact_sum _ fun _ => compact_sum _ fun _ => h.u ..)

lemma eq_v (i) :
    w.el (m.V i) = w.el (m.Z i) - ∑ s : Bool, ∑ j : J, w.el (m.U i s j) :=
  Means.eq ((el_means (h.z i)).sub
    (Means.sum _ fun _ _ => Means.sum _ fun _ _ => el_means (h.u ..)))

lemma gv (i) {b : ℝ} (h₀ : b ≤ 0) (hb : ∀ s j, b ≤ r.d i s j - B) : Grade (w.el (m.V i)) b := by
  rw [h.eq_v]
  exact ((h.gz i).mono h₀).sub (grade_sum fun _ _ => grade_sum fun _ _ => (h.gu ..).mono (hb ..))

end Ready

end Canvas

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
