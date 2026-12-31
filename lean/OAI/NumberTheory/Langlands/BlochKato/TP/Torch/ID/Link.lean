module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Ghost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Low
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular

/-! Link the marker to compact pins -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open ArithmeticIntersections FundamentalCurve Tower Arith TimeGroup _root_.Filter
open scoped Ac _root_.Topology

variable {B : Base} {T : Tower B} {q : LieQuotient T.K}
  {r : ℝ} {t : Tape B.P r} {l : t.Label q.G} {w : ℝ}

open Level _root_.NumberField
variable {F : GField} {χ : Pin → (t.T w).Cut} {anchor : (t.T w).Cut → ℝ → Prop}

/-- Lit marker, with finite ignition on the undisplaced tests. -/
structure Lit (F : GField) (hl : (lie q).IsTape l) (hw : 0 < w)
    (χ : Pin → (t.T w).Cut) (anchor : (t.T w).Cut → ℝ → Prop) : Prop where
  le : artin T F ≤ lie q
  mult : t.mult = 1
  wick : Wick w χ (t.T w).Clear anchor
  anchored (f : Profile q.G) (small : f.mass < w) : anchor (l.kernel w f) f.mass
  van (v : FinPlace F) (d s : ℝ) (hs : 0 < s) (lt : s < d)
      (cap : v.toPlace.weight*d < w) :
    ∀ᶠ u in rays hl hw 1, u.beam (B.place F v.toPlace) s (χ (dot F v.toPlace d)) = ⊥

namespace Lit
variable {hl : (lie q).IsTape l} {hw : 0 < w} (k : Lit F hl hw χ anchor)
include k

lemma zero : χ 0 = (⊤ : (t.T w).Cut) := by
  apply eq_of_le_of_rk_ge le_top
  rw [hl.tape.rk_T hw.le,k.mult,k.wick.rank _ le_rfl]
  simp


variable [B.Valid] [B.R.Ambient] [LevelSourceAPI] [KernelAPI]
  [T.Valid] [SecondCountableTopology T.K]

lemma tests (z : (lie q).Z) : Tests w χ anchor (scale z) (rays hl hw z) :=
  rays_tests hl hw z k.wick fun f m => by rw [k.mult,one_mul]; exact k.anchored f m

lemma tests_one : Tests w χ anchor 1 (rays hl hw 1) := by simpa using k.tests 1

omit [B.R.Ambient] [LevelSourceAPI] [KernelAPI] [T.Valid] [SecondCountableTopology T.K] in
lemma cold_one : Cold χ 1 (rays hl hw 1) F 1 := by
  intro v d s hs lt
  rw [one_mul] at lt
  rw [one_smul]
  rcases lt_or_ge (v.toPlace.weight*d) w with h|h
  · exact k.van v d s hs lt h
  have eq : ⊥ = χ (dot F v.toPlace d) := by
    apply eq_of_le_of_rk_ge bot_le
    rw [k.wick.rank _ (dot_nn (hs.trans lt).le),dot_width,
      max_eq_right (sub_nonpos.mpr h),Sb.rk_bot]
  rw [← eq]
  exact .of_forall fun u => u.sector _ hs.le (by rw [Bundle.sat_bot]; exact bot_le)

variable [FocusSlopeAPI] [HaveSpectrum] [HaveStabCompat] [HavePin]
  [B.R.Grouping] [B.R.GroupingEval]

lemma match_fin (v : FinPlace F) {d : ℝ} (hd : 0 < d) :
    χ (dot F v.toPlace d) = kPin q l w (dot F v.toPlace d) :=
  (ghost hl k.le hw (track_finite v) k.mult hd.le).finite k.tests_one k.cold_one
    (rays_bright hl hw k.mult) hd


lemma cold (z : (lie q).Z) :
    Cold χ (scale z) (rays hl hw z) F (((lie q).toArtin k.le z.2)⁻¹) := by
  intro v d s hs lt
  have hd := pos_of_mul_pos_right (hs.trans lt) (scale_pos z).le
  rw [k.match_fin v hd]
  exact rays_van hl k.le hw (track_finite v) hd.le z hs.le lt

lemma aligned (est : Estimates B) (am : T.ArchMatch) {p : Pin}
    (hp : 0 ≤ p) (hf : p.Through F) : χ p = kPin q l w p := by
  refine dots (fun p => χ p = kPin q l w p) ?_ ?_ ?_ hp hf
  · rw [k.zero,Grid.zero hl hw.le]
  · intro v d hd
    cases v with
    | finite v => exact k.match_fin v hd
    | infinite v =>
        exact (ghost hl k.le hw (tracks am _) k.mult hd.le).infinite k.tests_one k.cold_one
          (rays_bright hl hw k.mult) hd est
  · intro a b ap af bp bf _ ae be
    rw [k.wick.sup _ _ ap bp,(grid am).sup hl hw.le ap ⟨_,k.le,af⟩ bp ⟨_,k.le,bf⟩,ae,be]


lemma kite (est : Estimates B) (v : InfinitePlace F) (z : (lie q).Z) {d ε : ℝ}
    (hd : 0 < d) (he : 0 < ε)
    (cap : Place.weight (.infinite v) * d < w)
    (a : w < Place.weight (.infinite v) * d + ε / 2)
    (b : scale z * w < Place.weight (.infinite v) * (scale z*d) + ε / 2) :
    Kite (lie q) z (B.place F (.infinite v))
      (B.place F (((lie q).toArtin k.le z.2)⁻¹ • Place.infinite v)) d (scale z*d) ε := by
  obtain ⟨δ,pos,lt⟩ := exists_between (sub_pos.mpr cap)
  have cap' : Place.weight (.infinite v) * d + δ < w := by linarith only [lt]
  have s := k.tests_one.kite k.cold_one est v hd pos he cap' (by simpa using a)
  rw [one_smul,one_mul] at s
  have u := (k.tests z).kite (k.cold z) est v hd pos he cap' b
  rw [rays,eventually_map] at s u
  have := solar_neBot hl
  obtain ⟨f,⟨k₀,k₁⟩,m,n⟩ :=
    (((ray_K_one hl hw).and (ray_K hl hw z)).and (s.and u)).exists
  rw [k₀] at m
  rw [k₁] at n

  refine ⟨_,hl.tape.neutral hw.le,_,_,k.wick.clean _ (mark_nn hd.le pos.le),
    hl.mem_kernel hw.le f,m,?_⟩
  rw [hl.eval_kernel hw.le f z]
  exact n

end Lit

lemma kite_width {F : GField} (v : InfinitePlace F) {d ε r : ℝ}
    (hd : 0 < d) (he : 0 < ε) (hr : 0 < r) :
    ∃ w > 0, Place.weight (.infinite v) * d < w ∧
      w < Place.weight (.infinite v) * d + ε / 2 ∧
      r * w < Place.weight (.infinite v) * (r*d) + ε / 2 := by
  have hp := mul_pos (Place.weight_pos (.infinite v)) hd
  obtain ⟨b,p,q⟩ := exists_between (lt_min (half_pos he) (div_pos (half_pos he) hr))
  obtain ⟨s,t⟩ := lt_min_iff.mp q
  exact ⟨_,add_pos hp p,by linarith,by linarith,by linarith [(lt_div_iff₀ hr).mp t]⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
