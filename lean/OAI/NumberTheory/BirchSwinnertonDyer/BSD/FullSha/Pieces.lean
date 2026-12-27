module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Flags
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Cubby.Links.PerLink
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Box

/-!
# Link pieces of the gain

Express gain as sum of local gains. For the two families of
interest (switched F and original G), describe the contribution
of one branch to a piece. Namely factor its map to the link object
as an epi followed by some arrow. The contribution then comes
from box scores with the dawn flag imaged along that epi.

The cell lattice costs nothing over a link: its discrepancy is
p-primary and the links are remote from p. In pole terms this is
validity, so we can descend to the link using feed rules on boxes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Limits
open P2 P2.H SharedCat P2.SimpleScore
open Classical

variable {A : Arith} [Shifts A] {k : Knob} {s : Stage k}
variable {K₀ K K' : Level} {h : K₀ ≤ K} {h' : K ≤ K'} {p : Nat.Primes}
variable {V M : A.C} [Neutral V] [Neutral M]
variable {Q : Pins K p → SimpleScore (Cut V)} {d : Drum s p K'}
variable {U : d.Point → Gate V M} {Y : SimpleScore (Cut M)}
variable (L : Loaded s Q h h' d U Y)
variable {c : Cubby s h} {T : Tape A} [T.Base]
variable (q : c.Links T h') (l : Link h h') (σ : Branch h)

open MeasureTheory
namespace Cubby.Links

/-- Contribution of one branch to a level at a link. -/
def piece (f : SimpleScore (Cut (c.twig M Q T σ))) (t : ℝ) :
    Subobject (q.obj l ⊗ (V ⊗ M)) :=
  (P2.H.sat (f.level t)).push (q.arrow l σ ⊗ₘ ((s.cell Q σ).arrow ▷ M))

def basin (f : ∀ σ, SimpleScore (Cut (c.twig M Q T σ))) (t : ℝ) :=
  l.cell.sup (fun σ => q.piece l σ (f σ) t)

/-- Gain at one link. -/
def share (f : ∀ σ, SimpleScore (Cut (c.twig M Q T σ))) : ℝ :=
  ∫ t in Set.Ioc (0:ℝ) (4*s.L), size (q.basin l f t)

section
variable (f : ∀ σ, SimpleScore (Cut (c.twig M Q T σ)))

omit [Neutral V] [Neutral M] [T.Base] in
lemma share_nonneg : 0 ≤ q.share l f :=
  integral_nonneg (fun _ => size_nonneg _)

lemma basin_integrable (hf : ∀ σ, (f σ).Rational) :
    IntegrableOn (fun t => size (q.basin l f t)) (Set.Ioc 0 (4*s.L)) := by
  have he : Antitone (fun t => size (q.basin l f t)) := by
    intro x y hxy
    exact size_mono (Finset.sup_mono_fun fun σ _ =>
      Subobject.push_mono _ (((f σ).sat (hf σ)).antitone hxy))
  exact (he.intervalIntegrable ..).1

lemma share_le (hf : ∀ σ, (f σ).Rational) (hm : mass (V ⊗ M) = 1) :
    q.share l f ≤ 4*s.L * deg (q.obj l) := by
  have he (t) : size (q.basin l f t) ≤ deg (q.obj l) := by
    refine (size_mono le_top).trans_eq ?_
    rw [size_eq_subdeg, subdeg_top, deg_tensor_right, hm,
      mass_eq_zero.mpr (q.kill l).torsion, zero_mul, mul_one, zero_add]
  calc
    _ ≤ ∫ _t in Set.Ioc (0:ℝ) (4*s.L), deg (q.obj l) :=
      integral_mono (q.basin_integrable l f hf) (integrableOn_const measure_Ioc_lt_top.ne)
        he
    _ = _ := by rw [setIntegral_const, Real.volume_real_Ioc_of_le (by positivity),
                      sub_zero, smul_eq_mul]

omit [Neutral V] [Neutral M] [T.Base] in
lemma drainSize_eq (t : ℝ) :
    c.drainSize T f t = ∑ l, size (q.basin l f t) := by
  simp_rw [size_eq_subdeg]
  rw [drainSize, ← (q.part.right (V ⊗ M)).subdeg_stack]
  congr 1
  simpa only [drain, piece, basin, mouth, tensorHom_def', Subobject.push_comp] using
    q.mouth_images (fun σ => (P2.H.sat ((f σ).level t)).push
      ((c.branch T σ) ◁ ((s.cell Q σ).arrow ▷ M)))

lemma gain_eq (hf : ∀ σ, (f σ).Rational) :
    c.gain T f = ∑ l, q.share l f := by
  simp_rw [gain, share, q.drainSize_eq f]
  exact integral_finsetSum _ (fun l _ => q.basin_integrable l f hf)

end
end Cubby.Links

namespace Stage

variable (s Q M)

/-- Returning from the cell. -/
def unwind :=
  (RIso.lattice _ (s.liftCut_cell Q σ)).right M

omit [Neutral M] in
lemma unwind_hom :
    (s.unwind M Q σ).hom = RHom.map ((s.cell Q σ).arrow ▷ M) :=
  (RHom.map_whiskerRight ..).symm

end Stage

namespace Loaded

include L in
lemma valid_unwind : (s.unwind M Q σ).Valid (l.depth s A).zone := by
  apply RIso.Valid.right
  rw [RIso.valid_lattice_iff]
  exact le_antisymm ((Meter.index_anti _ (by simp) (L.ink.down_le_cell σ)).trans_eq (by
    rw [Meter.index_down, (l.depth_coprm_shiftP s L.unram _).zone_cost, mul_zero]))
    (Meter.index_nonneg ..)

/-- Cell-free right flag after switching on this branch. -/
def shade := L.move σ ▶ᵣ Y.cylR V

include L in
lemma rational_cyl : (Y.cylR V).Rational := L.rational.cylR _

lemma rational_shade : (L.shade σ).Rational :=
  L.rational_cyl.act _

lemma unwind_cellBase :
    s.unwind M Q σ ▶ᵣ L.cellBase σ = Y.cylR V := by
  rw [cellBase, Stage.unwind, RIso.right, RIso.act_tensor_cylR, RIso.act_refl]

lemma unwind_cellMove :
    s.unwind M Q σ ▶ᵣ L.cellMove σ = L.shade σ := by
  let e := s.unwind M Q σ
  change e ▶ᵣ (e.symm.conjIso (L.move σ)) ▶ᵣ L.cellBase σ = _
  simp only [RIso.conjIso_apply, RIso.symm_symm, RIso.act_trans, RIso.act_act_symm, e,
    unwind_cellBase, shade]

variable {C : A.C}

/-- Mixed box with unchanged signal. -/
def over (a : SimpleScore (Subobject C)) :=
  a.box (Y.cylR V) L.rational_cyl

/-- Mixed box with signal moved as on branch σ. -/
def beside (a : SimpleScore (Subobject C)) :=
  a.box (L.shade σ) (L.rational_shade σ)

end Loaded

namespace Cubby

variable (c T) {C : A.C} (p₀ : c.branch T σ ⟶ C) [Epi p₀]

/-- Dawn flag on a quotient; agrees with `Links.echo` on an epi arrow. -/
def shimmer :=
  ((c.dawnB T σ).sat (c.rational_dawnB T σ)).push p₀

end Cubby

namespace Loaded

variable {C : A.C} (p₀ : c.branch T σ ⟶ C) [Epi p₀] (j : C ⟶ q.obj l)

include L in
private lemma piece_cell (hk : (l.depth s A).Kills C) (he : p₀ ≫ j = q.arrow l σ)
    {f : SimpleScore (Cut ((s.cell Q σ : A.C) ⊗ M))}
    {g : SimpleScore (Cut (V ⊗ M))}
    (hf : f.Rational) (hg : g.Rational) (hfg : s.unwind M Q σ ▶ᵣ f = g) (t : ℝ) :
    q.piece l σ (c.dawnB T σ ⊠ₐ f) t =
      (((c.shimmer T σ p₀).box g hg).level t).push (j ▷ (V ⊗ M)) := by
  subst g
  rw [RIso.box_act hk _ (L.valid_unwind l σ) hf]
  rw [level_move, RIso.feed_hom, Stage.unwind_hom, RHom.feed_map,
    Cubby.shimmer, ← push_box, level_push, box,
    ← sat_tensor (c.rational_dawnB T σ) hf, level_sat,
    ← Subobject.push_comp, ← Subobject.push_comp]
  rw [whisker_exchange, ← Category.assoc, ← comp_whiskerRight, he, ← tensorHom_def]
  rfl

lemma piece_F (hk : (l.depth s A).Kills C) (he : p₀ ≫ j = q.arrow l σ) (t : ℝ) :
    q.piece l σ (L.F c T σ) t =
      ((L.beside σ (c.shimmer T σ p₀)).level t).push (j ▷ (V ⊗ M)) :=
  L.piece_cell q l σ p₀ j hk he (L.rational_cellMove σ) (L.rational_shade σ)
    (L.unwind_cellMove σ) t

lemma piece_G (hk : (l.depth s A).Kills C) (he : p₀ ≫ j = q.arrow l σ) (t : ℝ) :
    q.piece l σ (L.G c T σ) t =
      ((L.over (c.shimmer T σ p₀)).level t).push (j ▷ (V ⊗ M)) :=
  L.piece_cell q l σ p₀ j hk he (L.rational_cellBase σ) L.rational_cyl
    (L.unwind_cellBase σ) t

lemma piece_G_feed (hk : (l.depth s A).Kills C) (he : p₀ ≫ j = q.arrow l σ)
    (τ : Branch h) (hv : (L.move τ).Valid (l.depth s A).zone) (t : ℝ) :
    (q.piece l σ (L.G c T σ) t).push ((L.move τ).hom.feed _) =
      ((L.beside τ (c.shimmer T σ p₀)).level t).push (j ▷ (V ⊗ M)) := by
  rw [L.piece_G q l σ p₀ j hk he, beside]
  unfold shade
  rw [RIso.box_act hk _ hv L.rational_cyl,
    level_move, ← Subobject.push_comp, ← Subobject.push_comp,
    RIso.feed_hom, RHom.feed_natural hk (q.kill l) hv.1]
  rfl

end Loaded
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
