module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Functor

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Deformation

/-- Section of a line, normalized to equal 1 where invertible. -/
@[ext]
structure Gauge (S : Scheme.{0}) where
  L : S.Line
  t : S.Raw
  reg : L.Reg t
  norm (s) : IsUnit (t s) → t s = 1

namespace Gauge

variable {S T X : Scheme.{0}} (g h : Gauge S)

/-- Good (=invertible) locus. -/
def good : S.Opens := S.unitOpen g.t

lemma mem_good (s) : s ∈ g.good ↔ IsUnit (g.t s) := g.reg.mem_unitOpen

lemma regAt_good (s) (hs : s ∈ g.good) : g.L.RegAt s 1 :=
  (g.reg s).congr (Filter.eventually_of_mem (g.good.isOpen.mem_nhds hs)
    fun t ht => g.norm t ((g.mem_good t).mp ht))

instance : One (Gauge S) where
  one := ⟨1,1,LineBundle.reg_one _,fun _ _ => rfl⟩

@[simp] lemma one_L : (1 : Gauge S).L = 1 := rfl
@[simp] lemma one_t : (1 : Gauge S).t = 1 := rfl

instance : Mul (Gauge S) where
  mul g h := ⟨_,_,g.reg.mul h.reg,fun s hs => by
    rw [Pi.mul_apply, IsUnit.mul_iff] at hs
    rw [Pi.mul_apply,g.norm s hs.1,h.norm s hs.2,one_mul]⟩

@[simp] lemma mul_L : (g*h).L = g.L * h.L := rfl
@[simp] lemma mul_t : (g*h).t = g.t * h.t := rfl

instance : CommMonoid (Gauge S) where
  mul_assoc _ _ _ := Gauge.ext (mul_assoc ..) (mul_assoc ..)
  one_mul _ := Gauge.ext (one_mul _) (one_mul _)
  mul_one _ := Gauge.ext (mul_one _) (mul_one _)
  mul_comm _ _ := Gauge.ext (mul_comm ..) (mul_comm ..)

@[simp] lemma pow_L (n : ℕ) : (g^n).L = g.L^n := by induction n <;> simp_all [pow_succ]
@[simp] lemma pow_t (n : ℕ) : (g^n).t = g.t^n := by induction n <;> simp_all [pow_succ]

@[simp] lemma good_one : (1 : Gauge S).good = ⊤ := by ext; simp [mem_good]

@[simp] lemma good_mul : (g*h).good = g.good ⊓ h.good := by ext; simp [mem_good]

lemma good_pow (n : ℕ) (hn : n ≠ 0) : (g^n).good = g.good := by
  ext; simp [mem_good, isUnit_pow_iff hn]

lemma eq_one : g = 1 ↔ ∀ s, s ∈ g.good := by
  constructor
  · rintro rfl; simp
  · intro h
    have e : g.t = 1 := funext fun s => g.norm s ((g.mem_good _).mp (h s))
    exact Gauge.ext (LineBundle.eq_one_of_reg_one (e ▸ g.reg)) e

def pull (f : T ⟶ S) : Gauge T where
  L := f.lineMap g.L
  t := f.rawMap g.t
  reg := g.reg.pull f
  norm s := by
    rw [Scheme.Hom.rawMap_apply, isUnit_map_iff]
    intro hs
    rw [g.norm _ hs, map_one]

variable (f : T ⟶ S)

@[simp] lemma pull_L : (g.pull f).L = f.lineMap g.L := rfl
@[simp] lemma pull_t : (g.pull f).t = f.rawMap g.t := rfl

@[simp] lemma pull_good : (g.pull f).good = f ⁻¹ᵁ g.good :=
  (g.reg.preimage_unitOpen f).symm

lemma pull_eq_one : g.pull f = 1 ↔ ∀ s, f s ∈ g.good := by
  rw [eq_one,pull_good]; rfl

@[simp] lemma pull_one : (1 : Gauge S).pull f = 1 := by rw [pull_eq_one]; simp

lemma pull_mul : (g*h).pull f = g.pull f * h.pull f := Gauge.ext (map_mul ..) (map_mul ..)

lemma pull_comp (a : X ⟶ T) : g.pull (a ≫ f) = (g.pull f).pull a :=
  Gauge.ext (line_comp ..) (raw_comp ..)

/-- Normalize. -/
lemma of_reg {L : S.Line} {t : S.Raw} (ht : L.Reg t) :
    ∃ (g : Gauge S) (u : S.Rawˣ), g.L = S.principalLine u * L ∧ g.t = u.val * t ∧
      g.good = S.unitOpen t := by
  let u : S.Rawˣ := (LineBundle.unitize t)⁻¹
  let g : Gauge S := {
    L := S.principalLine u * L
    t := u.val * t
    reg := LineBundle.reg_principal_mul.mpr ht
    norm := fun s hs => by
      rw [Pi.mul_apply, IsUnit.mul_iff] at hs
      rw [Pi.mul_apply, ← LineBundle.unitize_apply hs.2]
      exact congrFun (LineBundle.unitize t).inv_mul s }
  refine ⟨g,u,rfl,rfl,?_⟩
  ext s
  change s ∈ g.good ↔ s ∈ S.unitOpen t
  rw [g.mem_good,ht.mem_unitOpen]
  exact IsUnit.mul_iff.trans (and_iff_right (Pi.isUnit_iff.mp u.isUnit s))

end Gauge
end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
