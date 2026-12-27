module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Gradient

/-!
# Joint kernel of the parallel readings
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open SharedCat Common.Hodge Marker Set
open FM
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes} {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {W : Window p C}

namespace Stroke

variable (g : Stroke p)

/-- Lift of −(L^p−L). -/
def braid : Bow p :=
  .comb (bud (g.slope.val ^ (p : ℕ))) (bud (-g.slope.val)) (bud (g.base ^ (p : ℕ) - g.base))

lemma braid_d (n) : g.braid.d n = p := rfl

lemma braid_floor (i : Fp p) (n) (t z : CpInt p) :
    floor p (t ^ (p:ℕ) - (t + ((bud (g.base ^ (p:ℕ) - g.base)).int n +
       (bud (g.slope.val ^ (p:ℕ))).int n * z ^ (p:ℕ) +
       (bud (-g.slope.val)).int n * z))) =
    floor p ((t - (bud g.slope.val).int n * z - (bud (g.base-digit i)).int n) ^ (p:ℕ) -
      (t - (bud g.slope.val).int n * z - (bud (g.base-digit i)).int n)) := by
  let := floor_char p
  have e : (sprout p n (digit i)) ^ (p : ℕ) = sprout p n (digit i) := by
    rw [← map_pow,show digit i ^ (p : ℕ) = digit i by simpa using digit_pow i 1]
  simp only [map_sub (floor p),map_add (floor p),map_mul (floor p),map_pow (floor p),floor_bud]
  simp only [map_sub,map_neg,map_pow,sub_pow_expChar,mul_pow,e]
  ring

lemma braid_bound (i : Fp p) {n t z} (hz : Bound 0 z)
    (ht : Bound (cool p n) ((g.through (digit i)).apply n t z)) :
    Bound (cool p n) (g.braid.apply n t z) := by
  have h0 : Bound 0 t := (Bow.unit _ _ _ hz).mp (ht.mono (cool_pos ..).le)
  have he := (floor_eq ..).mp (g.braid_floor i n ⟨t,Bound.norm.mp h0⟩ ⟨z,Bound.norm.mp hz⟩)
  rw [through,Plane.line_apply] at ht
  have hh := ((ht.pow (p:ℕ)).mono (le_mul_of_one_le_left (cool_pos ..).le
    (by exact_mod_cast p.prop.one_lt.le))).sub ht
  exact hh.sub_iff.mp (he.mono (cool_le_one ..))

end Stroke

namespace Dial.Medium

variable {D : Dial p} {z : Ori} (m : D.Medium z)

variable (g : Stroke p)

lemma braid_valid : (m.plane W).Valid g.braid 1 :=
  ⟨zero_le_one,fun n => by
    rw [(m.cool W).x,(m.cool W).y,one_mul]
    exact le_rfl⟩

variable {f : El W.room}

lemma braid_one (hf : f ∈ (m.plane W).total 1 z.aperture)
    (hb : f ∈ (m.plane W).order g.braid D.breadth) (i) :
    f ∈ (m.plane W).order (g.through (digit i)) D.s := by
  let l := (m.braid_valid (W := W) g).full (.root 0)
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.prop.pos
  have ht := (l.test (p : ℝ)⁻¹ 0 D.s).get hf ((l.order _).gives hb)
    (fun _ _ e => by rw [zero_mul,add_zero,le_inv_mul_iff₀ hp]; exact e)
  refine mem_of_le ((m.plane W).test_mono (Eventually.of_forall fun n x y e => ?_) le_rfl) ht
  rw [Plane.orderZone,(m.cool W).x,Stroke.through_d,Nat.cast_one,mul_one] at e
  rw [Plane.region,Stroke.braid_d,mul_right_comm,inv_mul_cancel₀ hp.ne',one_mul,(m.cool W).x]
  simpa using And.intro (g.braid_bound i e.2 e.1) e.2

def rebraid := (m.plane W).remainder g.braid 1 D.breadth

lemma braid_read (hf : f ∈ (m.plane W).total 1 z.aperture) (i) :
    f - m.rebraid g ❯ f ∈ (m.plane W).order (g.through (digit i)) D.s :=
  m.braid_one g (Subobject.sub_mem _ hf ((m.braid_valid g).remainder_full ..))
    ((m.braid_valid g).remainder_order hf _) i

lemma braid_joint (hf : f ∈ (m.plane W).total 1 z.aperture) :
    f ∈ (m.plane W).order g.braid D.breadth ↔
      ∀ i, f ∈ (m.plane W).order (g.through (digit i)) D.s := by
  refine ⟨m.braid_one g hf,fun h => ((m.braid_valid g).remainder_zero hf).mp ?_⟩
  refine m.detect g ((m.braid_valid g).remainder_low ..) (fun i => ?_)
  change m.rebraid g ❯ _ ∈ _
  simpa using Subobject.sub_mem _ (h i) (m.braid_read g hf i)

/-- A candidate with the right readings gives the interpolant upon
taking remainder by L^p−L. -/
lemma finish {y} (hy : y ∈ (m.plane W).total 1 z.aperture)
    (hr : ∀ i, y - ink i • (m.crop W ❯ f) ∈
      (m.plane W).order (g.through (digit i)) D.s) :
    m.rebraid g ❯ y = m.gradient W g ❯ f := by
  obtain ⟨ht,hu,h⟩ := m.interpolate g f
  refine (m.braid_valid g).remainder_unique hy hu ht
    ((m.braid_joint g (Subobject.sub_mem _ hy hu)).mpr (fun i => ?_))
  simpa using Subobject.sub_mem _ (hr i) (h i)

def bound (t B : ℝ) := (D.panel W).deg t ⊓ (m.plane W).total 1 B

lemma bound_mono {t B u A} (ht : t ≤ u) (hB : B ≤ A) :
    m.bound (W := W) t B ≤ m.bound u A :=
  inf_le_inf ((D.panel W).deg_mono ht) ((m.plane W).total_mono 1 hB)

lemma finish_bound {y t B} (h : B ≤ z.aperture)
    (ht : y ∈ (D.panel W).deg t)
    (hy : y ∈ (m.plane W).total 1 B)
    (hr : ∀ i, y - ink i • (m.crop W ❯ f) ∈
      (m.plane W).order (g.through (digit i)) D.s) :
    m.gradient W g ❯ f ∈ m.bound t B := by
  have full := mem_of_le ((m.plane W).total_mono 1 h) hy
  rw [← m.finish g full hr]
  have v := m.braid_valid (W := W) g
  exact mem_inf.mpr ⟨v.preserves _ full ((v.full (.root 0)).degX t) ht, v.remainder_total hy _⟩

end Dial.Medium

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
