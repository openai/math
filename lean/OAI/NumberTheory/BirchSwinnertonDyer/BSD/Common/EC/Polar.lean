module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PairingDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Polarization
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PuncturedImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightComparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CrossPolar

/-!
# Polarization from the origin divisor
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Common.EC

open LineBundle Sch

variable {K : Type} [Field K] (E : EC K)

local notation "k" => AlgebraicClosure K
local notation "ac" => algebraMap K k

private def Origin (L : LineBundle E.space) (m : ℕ) : Prop :=
  ∃ u : (L.bc ac).Section, u.order (0 : E.pt ac) = 2*m ∧
    ∀ P : E.pt ac, P ≠ 0 → u.order P = 0

private noncomputable abbrev line : LineBundle E.space := pointLine (0 : E.pts K)
private noncomputable abbrev sym := line E * (line E).pull (-𝟙 E.toGS).space

attribute [local instance] integral_curve proper_curve smooth_dim_curve
set_option backward.isDefEq.respectTransparency false

private lemma sym_origin : Origin E (sym E) 1 := by
  let x₀ : E.space.pts K := (0 : E.pts K)
  let s := (pointSection x₀).bc ac
  have zx : E.space.map ac rfl x₀ = (0 : E.pt ac) := map_zero (E.toGS.map ac rfl)
  have hs : s.order (0 : E.pt ac) = 1 := by
    rw [← zx]
    exact ((pointSection x₀).order_bc ac x₀).trans (pointSection_order x₀)
  have off (x : E.pt ac) (hx : x ≠ 0) : s.order x = 0 :=
    Section.order_eq_zero.mpr (mt (pointSection_zero x₀ (i:=ac) x).mp (by rwa [zx]))
  let f : E.space.bc ac ⟶ E.space.bc ac := (-𝟙 (E.toGS.bc ac)).space
  have : IsIso f.scheme.left :=
    (GS.isIso_scheme_iff _).mpr ((GS.isIso_iff_app _).mpr (fun _ => neg_bijective))
  have nf (x : E.pt ac) : f.onPts k x = -x := rfl
  refine ⟨s.mul (s.pull f), ?_⟩
  change (s.mul (s.pull f)).order _ = _ ∧ ∀ x, _ → (s.mul (s.pull f)).order x = 0
  constructor
  · rw [Section.order_mul, hs, Section.order_pull, f.ramification_of_etale, nf, neg_zero, hs]
    norm_num
  · intro x h
    rw [Section.order_mul, off x h, Section.order_pull, nf, off _ (neg_ne_zero.mpr h), zero_mul, zero_add]

private lemma sym_ample : (sym E).IsAmpleClosed := by
  apply ample_of_degree_pos
  unfold sym line
  rw [degree_mul, degree_pull, pointLine_degree, mul_one]
  positivity

variable {E} {L M : LineBundle E.space} {m : ℕ}

private lemma Origin.map (o : Origin E L m) (e : L.Iso M) : Origin E M m := by
  obtain ⟨u, h⟩ := o
  refine ⟨(e.bc ac).sections u, ?_⟩
  simp only [LineBundle.Iso.order_sections]; exact h

private lemma Origin.pow (o : Origin E L 1) (n : ℕ) : Origin E (L^n) n := by
  obtain ⟨u, h, h'⟩ := o
  refine ⟨u.pow n, ?_, fun x hx => ?_⟩
  · change (u.pow n).order _ = _
    rw [Section.order_pow, h]
    simp [mul_comm]
  · change (u.pow n).order _ = _
    rw [Section.order_pow, h' x hx]; simp

private lemma Origin.unique (o : Origin E L m) (p : Origin E M m) : Nonempty (L.Iso M) := by
  obtain ⟨u, h, h'⟩ := o
  obtain ⟨v, g, g'⟩ := p
  have fin : (2 : ℕ∞)*m ≠ ⊤ := by exact_mod_cast _root_.ENat.natCast_ne_top (2*m)
  have nu : u ≠ 0 := by rintro rfl; rw [Section.order_zero] at h; exact fin h.symm
  have nv : v ≠ 0 := by rintro rfl; rw [Section.order_zero] at g; exact fin g.symm
  have eq : u.cDiv nu = v.cDiv nv := by
    apply Cartier.ext_coeff
    intro x
    have r : u.order x = v.order x := by
      rcases eq_or_ne x (0 : E.pt ac) with rfl|hx
      · exact h.trans g.symm
      · exact (h' x hx).trans (g' x hx).symm
    obtain ⟨a, ha, ea⟩ := Section.order_coeff nu x
    obtain ⟨b, hb, eb⟩ := Section.order_coeff nv x
    rw [ha, hb] at r
    rw [ea, eb, show a = b by exact_mod_cast r]
  exact iso_of_bc_curve (((Cartier.iso_line_iff _).mpr ⟨u.rframe nu, eq⟩).some.trans
    ((Cartier.iso_line_iff _).mpr ⟨v.rframe nv, rfl⟩).some.symm)


variable [NumberField K] [Places K]

public theorem polar_impl (E : EC K) :
    Nonempty E.HeightTest ∧ ∃ f : E.Hom E.dual, IsIso f ∧ AV.IsPolarization f ∧
      ∀ t : E.HeightTest, ∃ C, ∀ P a, |t.m * E.height (algebraMap K K)
        P (f.app (algebraMap K K) P) - t.height P a| ≤ C := by
  constructor
  · obtain ⟨m, hm, n, s, F, h⟩ := sym_ample E
    exact ⟨⟨m, hm, _, (sym_origin E).pow m, n, s, h.generated⟩⟩
  obtain ⟨P, -, hi, hp, ⟨e⟩⟩ := E.exists_cross_pairing (line E) (pointLine_degree _)
  refine ⟨P.linear, hi, hp, fun t => ?_⟩
  obtain ⟨u⟩ := Origin.unique (show Origin E t.L t.m from t.origin)
    (((sym_origin E).map e.symm).pow _)
  let s j := u.sections (t.s j)
  have g : Generated s := by
    intro S _ a x
    have h := congrArg (Submodule.map (u.app x).toLinearMap) (t.gen x)
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
        LinearMap.range_eq_top.mpr (u.app x).surjective] at h
    exact h
  obtain ⟨C, h⟩ := E.height_comparison (algebraMap K K) P.linear _ s g
  refine ⟨C, fun x a => ?_⟩
  have r := h x (a.map (u.app x))
  simpa only [s, LineBundle.Iso.sections_app, LineMod.Frame.coord_map, HeightTest.height] using r

end BSD.Common.EC

end OAI.NumberTheory.BirchSwinnertonDyer
