module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Soil
import OAI.Algebra.Order.MultiplicationBounds

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits DeskTheory Proof.Fieldwork

open NumberField Spectrum Real Filter
open scoped Topology

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {S : Scene} {α I J : Type} [Fintype I] [Fintype J]
  {P : Setup K S}
  {e : I → Entry K} (d : Pitch)
  [PrismAPI] [WAPI] [Laws P]

/-- Strict room. Use a collecting rate tuned to the self-band
mass. This saves the fixed "one" from the non-strict estimate;
note the exponential dependence for large gap w. -/
lemma low_strict_sep {x : Desk P α} {f : J → α → 𝓞 K}
    (pnt : PNT.Basic) (sep : Separate e)
    (vine : Vineyard e x f) (inj : Separates f)
    {B : ℝ} (hB : 0 ≤ B) (width : ∀ j, Width (f j) B)
    (be : breadth e * d.η ≤ 1) (ee : ell e * d.η ≤ 1)
    {w} (hw : 1 ≤ w) (room : B + 7 + w ≤ ell e) :
    d.η^2 / (1+d.η^2) * wt K * x.e ≤
      Fintype.card J * (100 * exp (-w)) := by
  have lim := (tendsto_exp_neg_atTop_nhds_zero.mul_const x.ht).const_add
    (Fintype.card J * (100 * exp (-w)))
  rw [zero_mul,add_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards [soil_palette d pnt P sep be ee] with t ht
  obtain ⟨σ,q⟩ := ht
  have rate : wt K * (d.tube (-t)).mu ≤
      (ell e - 6) / exp (-t) - (B+w)/(d.tube (-t)).a := by
    rw [d.a,← sub_div, le_div_iff₀' (exp_pos _), mul_left_comm, area]
    apply le_trans _ (show 1 ≤ ell e - 6 - (B+w) by linarith)
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right wt_le_one (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith))
  obtain ⟨y,m,tag⟩ := q.collection vine hB width hw rate
  have pay := fresh_tag pnt (fun _ _ eqn =>
    inj (funext fun j => hue_inj σ (congrFun eqn j))) tag
  have z := m.ht
  rw [d.a, ← mul_div_assoc, le_div_iff₀' (exp_pos _)] at z
  rw [← area d (-t)]
  change _ ≤ _ * (100 * exp (-w)) + exp (-t) * x.ht
  linarith only [z, mul_le_mul_of_nonneg_left pay (exp_pos (-t)).le]

theorem low_strict {x : Desk P α} {f : α → J → 𝓞 K}
    (pnt : PNT.Basic) (sep : Separate e)
    (vine : Vineyard e x (Function.swap f))
    {B : ℝ} (hB : 0 ≤ B) (width : ∀ j, Width (fun a => f a j) B)
    (be : breadth e * d.η ≤ 1) (ee : ell e * d.η ≤ 1)
    {w} (hw : 1 ≤ w) (room : B + 7 + w ≤ ell e) :
    d.η^2 / (1+d.η^2) * wt K * x.H f ≤
      Fintype.card J * (100 * exp (-w)) := by
  obtain ⟨y,im⟩ := Grading.image x f
  rw [← im.e]
  refine low_strict_sep d pnt sep (image_vine vine im)
    Subtype.val_injective hB ?_ be ee hw room
  rintro j σ ⟨_,a,rfl⟩
  exact width j σ a

end OAI.NumberTheory.EllipticRank.Casting
