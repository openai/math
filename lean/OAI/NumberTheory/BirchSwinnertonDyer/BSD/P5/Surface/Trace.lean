module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Signs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerSha
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Fpqc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilTrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.WeilSha

/-!
The rank and Sha assertions for E/K, given those for E/M (and infinite order of P).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface

open Common

namespace Fields

open WeierstrassCurve WeierstrassCurve.Affine

variable {K L : Type} [Field K] [Field L]

private lemma horizontal_X (W : Affine K) {a b c y : K}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : W.Equation a y) (hb : W.Equation b y) (hc : W.Equation c y) :
    W.addX a b 0 = c := by
  rw [equation_iff] at ha hb hc
  unfold addX
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp _).resolve_left (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hbc)) (sub_ne_zero.mpr hac))
  linear_combination (b - c) * ha + (c - a) * hb + (a - b) * hc

private lemma horizontal (W : WeierstrassCurve K) [W.IsElliptic]
    (i : K →+* L) {a b c y : L} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (ha hb hc) :
    Cubic.aff W i a y ha + Cubic.aff W i b y hb + Cubic.aff W i c y hc = 0 := by
  classical
  rw [← (Cubic.ofPt W i).symm.injective.eq_iff]
  simp only [map_add, map_zero, Cubic.ofPt_symm_aff, Point.mk]
  rw [add_eq_zero_iff_eq_neg, Point.add_of_X_ne hab, Point.neg_some, Point.some.injEq]
  rw [slope_of_X_ne hab, sub_self, zero_div, addY, negAddY,
    horizontal_X _ hab hbc hac ha hb hc, zero_mul, zero_add]
  exact ⟨rfl, rfl⟩

end Fields

namespace Intersection.Chart

variable {K M : Type} [Field K] [NumberField K] [Field M] [Algebra K M]
variable {s : BaseField K} {t : Intersection s M} (c : t.Chart)

private lemma pos (i : Fin 3) :
    (c.v i.castSucc).comp (algebraMap K M) = s.pos := by
  rw [c.v_comp, _root_.ite_eq_right]
  fin_cases i <;> decide

/-- Image under the trace to K, viewed at s.pos. -/
def trace : s.E.pts M →+ s.E.pt s.pos :=
  s.E.map _ (c.pos 0) + s.E.map _ (c.pos 1) + s.E.map _ (c.pos 2)

private lemma image (i : Fin 3) :
    ∃ h, s.E.map _ (c.pos i) t.P =
      Cubic.aff s.er.W s.pos (c.v i.castSucc t.α) (s.pos s.b ^ 2) h := by
  change ∃ h, (Cubic.grp _).map _ (c.pos i) _ = _
  rw [P, Cubic.map_aff]
  have : s.pos s.b ^ 2 = c.v i.castSucc ((algebraMap K M s.b) ^ 2) := by
    rw [← c.pos i, RingHom.comp_apply, map_pow]
  rw [this]
  exact ⟨_, rfl⟩

lemma trace_P : c.trace t.P = 0 := by
  obtain ⟨_, h₀⟩ := c.image 0
  obtain ⟨_, h₁⟩ := c.image 1
  obtain ⟨_, h₂⟩ := c.image 2
  rw [trace, AddMonoidHom.add_apply, AddMonoidHom.add_apply, h₀, h₁, h₂]
  have a := c.v0.2.trans c.v1.1
  have b := c.v1.2.trans (s.pos_b_lt_one.trans c.v2.1)
  exact Fields.horizontal _ _ a.ne b.ne (a.trans b).ne ..

lemma trace_base (x : s.E.pts K) :
    c.trace (s.E.map (algebraMap K M) (by rfl) x) =
      s.E.map (g := s.pos) s.pos (by rfl) ((3 : ℤ) • x) := by
  have key (i : Fin 3) : s.E.map _ (c.pos i) (s.E.map (algebraMap K M) (by rfl) x) =
      s.E.map (g := s.pos) s.pos (by rfl) x := s.E.map_map_eq (c.pos i) x
  rw [trace, AddMonoidHom.add_apply, AddMonoidHom.add_apply,
    key 0, key 1, key 2, map_zsmul]
  abel

end Intersection.Chart

namespace Fields

open Module

lemma rank_pos {G : Type} [AddCommGroup G] [Module.Finite ℤ G] (x : G)
    (hx : x ∉ Submodule.torsion ℤ G) : 0 < finrank ℤ G := by
  apply Nat.pos_of_ne_zero
  intro h
  obtain ⟨a, ha, he⟩ := finrank_eq_zero_iff.mp h x
  exact hx ((Submodule.mem_torsion_iff x).mpr ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, he⟩)

private lemma image_tors {G H : Type} [AddCommGroup G] [AddCommGroup H] [Module.Finite ℤ G]
    (x : G) (hx : x ∉ Submodule.torsion ℤ G) (h : finrank ℤ G = 1)
    (f : G →+ H) (he : f x = 0) (y : G) :
    ∃ a : ℤ, a ≠ 0 ∧ a • f y = 0 := by
  let A := f.toIntLinearMap.ker
  have : 0 < finrank ℤ A := by
    apply rank_pos ⟨x, he⟩
    rw [Submodule.mem_torsion_iff] at hx ⊢
    rintro ⟨a, ha⟩
    exact hx ⟨a, congr_arg Subtype.val ha⟩
  have e := A.finrank_quotient_add_finrank.trans h
  have hq := (show ∀ {a b : ℕ}, a + b = 1 → 0 < b → a = 0 by omega) e this
  obtain ⟨a, ha, hy⟩ := finrank_eq_zero_iff.mp hq (A.mkQ y)
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
  exact ⟨a, ha, by rw [← map_zsmul]; exact hy⟩

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
variable {s : BaseField K} (t : Intersection s M)

lemma rank_down (hp : t.P ∉ Submodule.torsion ℤ (s.E.pts M)) (hr : (s.EM M).rank = 1) :
    s.E.rank = 0 := by
  have := s.E.mordellWeil K
  have : Module.Finite ℤ (s.E.pts M) := s.E.fg _
  obtain ⟨c⟩ := t.chart
  refine finrank_eq_zero_iff.mpr fun x => ?_
  obtain ⟨a, ha, h⟩ := image_tors t.P hp hr c.trace c.trace_P (s.E.map (algebraMap K M) (by rfl) x)
  refine ⟨a * 3, mul_ne_zero ha (by decide),
    s.E.map_injective_ff (g := s.pos) (ff_field s.pos) (by rfl) ?_⟩
  rw [c.trace_base, ← map_zsmul, ← mul_smul] at h
  rwa [map_zero]

include t in
lemma sha_down [Places K] [Places M]
    (h : ∀ x : (s.EM M).Sha, 2 • x = 0 → x = 0) (x : s.E.Sha) (hx : 2 • x = 0) :
    x = 0 := by
  let e := GS.resSha K (s.E.toGS.bc (algebraMap K M))
  have he : (s.E.toGS.resUnit M).onSha x = 0 := by
    rw [← e.injective.eq_iff, map_zero]
    change ∀ x : (s.E.toGS.bc (algebraMap K M)).Sha, 2 • x = 0 → x = 0 at h
    apply h
    rw [← map_nsmul, ← map_nsmul, hx, map_zero, map_zero]
  have hr := congr_arg (s.E.toGS.resTrace M).onSha he
  rw [map_zero, ← AddMonoidHom.comp_apply, ← GS.onSha_comp, GS.resUnit_resTrace, t.degree] at hr
  rw [show 3 = 2 + 1 from rfl, add_smul, one_smul, two_smul,
    GS.onSha_add, GS.onSha_add, GS.onSha_id, AddMonoidHom.add_apply,
    AddMonoidHom.add_apply, AddMonoidHom.id_apply, ← two_smul ℕ x, hx, zero_add] at hr
  exact hr

end Fields

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface
