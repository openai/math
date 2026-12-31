module

public import OAI.NumberTheory.Langlands.Bose.Step
public import OAI.NumberTheory.Langlands.Bose.Placements
public import OAI.NumberTheory.Langlands.Bose.ProfilePL
import Mathlib.Algebra.MvPolynomial.Equiv

/-! # Opening a clipping clause -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor
open _root_.MeasureTheory Filter Topology

open MvPolynomial

namespace Clause

def fan (c : Clause Space) : Fan Space where
  I := Fin c.endpoints.length
  nonempty := ⟨⟨0, by simp [endpoints]⟩⟩
  e := c.endpoints.get

theorem mem_fan {c : Clause Space} {a} : a ∈ c.fan ↔ a ∈ c.endpoints :=
  List.mem_iff_get.symm

@[simp] theorem prof_fan (c : Clause Space) : c.fan.prof = c.profile := by
  ext z
  obtain ⟨a, ha, e⟩ := c.fan.exists_eq z
  refine le_antisymm (e.le.trans (c.le_profile (mem_fan.mp ha) z)) ?_
  exact profile_le (fun _ h => Fan.le_prof (mem_fan.mpr h) z)

theorem Steep.peak {c : Clause Space} (h : c.Steep) : c.fan.Peak c.o := by
  refine ⟨mem_fan.mpr c.mem_endpoints, fun a ha => ?_⟩
  exact (List.mem_cons.mp (mem_fan.mp ha)).imp id (h a)

def root (c : Clause Space) := Single.root 0 c.o

end Clause

variable {A : Type} [CommRing A]

theorem Clause.fan_sheet (c : Clause Space) (b) (y : A) :
    c.fan.sheet b y = taps b c.endpoints y := by
  unfold taps
  conv_rhs => rw [← List.ofFn_get c.endpoints, List.map_ofFn, List.prod_ofFn]
  rfl

theorem Mask.fan (c : Clause Space) (b) (y : A) :
    (base c).sheet b y = c.fan.sheet b y := by rw [sheet_base, c.fan_sheet]

private theorem lower (c : Clause Space) (b) (v : Sheet Space (Polynomial A)) :
    c.root.lower b (v.map (uniqueAlgEquiv A Unit).symm) = extract b c.o v := by
  induction v using Sheet.inductionOn with | mk F x =>
    rw [Roots.lower, Sheet.zipWith_comm, Sheet.map_mk, extract, rootLeg,
      Sheet.zipWith_mk, Sheet.zipWith_mk]
    refine Sheet.reindex ((Equiv.refl _).prodCongr (Equiv.funUnique Unit ℕ)) ?_ ?_ ?_
    · simp [Roots.fmt, Clause.root, Single.root]
      intros; exact ⟨fun h _ => h, fun h => h ()⟩
    · simp [Roots.fmt, Clause.root, Single.root, finsum_eq_sum_of_fintype]
    · rintro ⟨i, n⟩
      rw [Roots.extract_apply, ite_eq_left ?_, coeff_uniqueAlgEquiv_symm]
      rfl
      exact fun hz => (hz rfl).elim

def normer (b : ℝ) (m : Mask Space) (c : Clause Space) : ℝ :=
  ∫ z, maskKernel m c z ∂beta b

set_option backward.isDefEq.respectTransparency.types false in
theorem Mask.clip_lower (m : Mask Space) (c : Clause Space) (b) (y : A) :
    (m.clip c).sheet b y =
      (c.root.lower b (m.sheet b (C y + X ()) * taps b c.more (X ()))).shift
      (-normer b m c) := by
  let φ := (uniqueAlgEquiv A Unit).symm.toAlgHom.toRingHom
  have hc : φ (Polynomial.C y) = C y := (uniqueAlgEquiv A Unit).symm.commutes y
  have hx : φ Polynomial.X = X () := by simp [φ, uniqueAlgEquiv]
  rw [sheet_clip, ← lower]
  change Sheet.shift (c.root.lower b (Sheet.map _ φ)) _ = _
  rw [Sheet.map_mul_hom, m.map_sheet, map_add, hc, map_taps, hx, normer]

variable {K : Type} [Field K] [Algebra K A]
  (σ : Stage Space K) (s : Back Space K A) (x : Sheet Space A)

theorem Stage.bill_shift (d : ℝ) :
    bill σ.p s (x.shift d) = bill σ.p s x + d := by
  simp only [bill, Back.applyTo, Sheet.zipWith_shift_right, σ.sheet.shift]

theorem Clause.bill_fan (c : Clause Space)
    (w : Sheet Space (MvPolynomial Unit A)) :
    bill σ.p (c.root.extend σ.b s) (w * c.fan.sheet σ.b (X ())) =
    bill σ.p (c.root.extend σ.b s) (w * taps σ.b c.more (X ())) := by
  rw [c.fan_sheet, Clause.endpoints, taps_cons, mul_comm (tap ..), ← mul_assoc]
  exact le_antisymm (pays_zero.mpr (c.root.root_taps s _ σ ()).free |>.le.trans (by simp))
    ((σ.tap_del _ _ _).del_right _).le

theorem Mask.clip_bill (m : Mask Space) (c : Clause Space) (y : A) :
    bill σ.p s (x * (m.clip c).sheet σ.b y) =
    bill σ.p (c.root.extend σ.b s)
      (x.map C * c.fan.sheet σ.b (X ()) * m.sheet σ.b (C y + X ())) +
      ↑(-normer σ.b m c) := by
  rw [clip_lower, Sheet.mul_shift, σ.bill_shift,
    mul_right_comm (x.map C), Clause.bill_fan, mul_assoc,
    c.root.bill_extend, c.root.lower_mul]

theorem Mask.clip_pull (m : Mask Space) (c : Clause Space) (y : A) :
    Pull σ s (x*(m.clip c).sheet σ.b y)
      (c.root.extend σ.b s) (x.map C * c.fan.sheet σ.b (X ()) * m.sheet σ.b (C y + X ()))
      (Roots.lift K A Unit) := by
  apply Pull.of_bill (-normer σ.b m c)
  intro z
  rw [mul_right_comm x, clip_bill, Sheet.map_mul_hom, mul_right_comm (x.map C),
      mul_right_comm (_ * _) (z.map C)]
  rfl

theorem Fan.Peak.bill (hd : σ.Euclidean) {F : Fan Space} {c : Clause Space}
    (pk : F.Peak c.o) :
    bill σ.p (c.root.extend σ.b s) (x.map C * F.sheet σ.b (X ())) =
      bill σ.p s x + ↑(excess σ.b F.prof (aff c.o)) := by
  rw [← pk.price hd, Single.price_eq, ← Clause.root, ← c.root.bill_independent, F.sheet_map, map_X]

theorem Mask.Valid.gap {m : Mask Space} {c : Clause Space} (h : (m.clip c).Valid) :
    Gap m.profile c.fan.prof := by
  have ⟨_, l, k⟩ := Mask.valid_clip.mp h
  exact ⟨m.pl, c.fan.pl, by rwa [k.peak.fee]⟩

theorem Mask.Valid.normer {m : Mask Space} {c : Clause Space} (h : (m.clip c).Valid) (b) :
    normer b m c = excess b c.fan.prof (aff c.o) + excess b m.profile c.fan.prof := by
  have pk := (Mask.valid_clip.mp h).2.2.peak
  unfold Bose.normer excess
  rw [← integral_add (pk.int b) (h.gap.int b), pk.delta_eq]
  congr 1; ext z
  simp only [maskKernel, delta, c.prof_fan, Pi.sub_apply]; grind

def Mask.route : Mask Space → Route
  | base c => .single c.fan
  | clip m c => m.route + .single c.fan

@[simp] theorem Mask.route_prof (m : Mask Space) : m.route.prof = m.profile := by
  induction m <;> ext <;> simp [route, profile, *]

/-- Inserting a mask: viewed from inside, this installs an entire path.
Extension provides price comparisons both ways, enabling nesting. -/
theorem Mask.unpack (m : Mask Space) (y : A) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (t : Back Space K B)
      (z : Sheet Space B) (φ : A →ₐ[K] B),
      Push σ s x t z φ ∧ Pull σ s (x * m.sheet σ.b y) t z φ ∧
      m.route.Has σ t z (φ y) := by
  induction m generalizing A with
  | base c =>
    rw [fan]
    exact ⟨A, inferInstance, inferInstance, s, _, _, Step.refl.push.right _, Step.refl.pull,
      Route.Has.single (Covers.self.left _)⟩
  | clip m c ih =>
    obtain ⟨B, _, _, t, z, φ, h, g, k⟩ := ih (c.root.extend σ.b s)
      (x.map C * c.fan.sheet σ.b (X ())) (C y + X ())
    refine ⟨B, inferInstance, inferInstance, t, z, _, (c.root.push.right _).trans h,
      (m.clip_pull ..).trans g, ?_⟩
    change (m.route + Route.single c.fan).Has σ t z (φ (C y))
    rw [map_add] at k
    have cov := h.covers (Covers.self.left _)
    simpa using k.add (.single cov.neg)

end OAI.NumberTheory.Langlands.Bose
