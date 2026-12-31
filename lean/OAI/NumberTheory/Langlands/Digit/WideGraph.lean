module

public import OAI.NumberTheory.Langlands.Digit.MovesBound
public import OAI.NumberTheory.Langlands.Digit.WideMotion
public import OAI.NumberTheory.Langlands.Digit.API
import OAI.NumberTheory.Langlands.Digit.MovesGenerators
import OAI.NumberTheory.Langlands.Digit.RowAPI
import OAI.NumberTheory.Langlands.Study.StudyWittModule

/-! # Spreads in graph presentations

Even if the auxiliary label is very large, for rows or columns the passive
spread can be bounded in terms of the mass of the target label only. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Digit

open Set BLine Real

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable {D E : Type} [AddCommGroup D] [AddCommGroup E]
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
variable {h k : ℝ}

lemma Spread.mono {U : K → DShell p D} {B B' : ℝ} (hs : Spread V U B) (hb : B ≤ B') :
    Spread V U B' := fun z hz y hy => (hs z hz y hy).trans hb

lemma ShowsWith.mono {U : K → DShell p D} {e} {B B' : ℝ}
    (hs : ShowsWith S V U h k e B) (hb : B ≤ B') :
    ShowsWith S V U h k e B' := by
  cases hs with
  | fst _ _ h i j l s => exact .fst _ _ h i j l (s.mono hb)
  | snd _ _ h i j l s => exact .snd _ _ h i j l (s.mono hb)

variable [ShellAPI] [Finite D] [Finite E] [PPower p D] [PPower p E]

lemma ShowsOn.withSpread {U : K → DShell p D} (hs : ShowsOn S V U h k) (hk : h ≤ k) :
    ∃ e B, ShowsWith S V U h k e B := by
  cases hs with
  | fst X e hX hb he heq =>
    have w z := ((hb.twist _).right.window (hX.twist (he.step_at z)).right)
    exact ⟨_,_,.fst X e hX hb he heq (fun z _ y _ => (w z).dSq_mass_bound (w y) hk)⟩
  | snd X e hX hb he heq =>
    have w z := ((hb.twist _).left.window (hX.twist (he.step_at z)).left)
    exact ⟨_,_,.snd X e hX hb he heq (fun z _ y _ => (w z).dSq_mass_bound (w y) hk)⟩

lemma spread_via (U : K → DShell p D) (X : DShell p D) (hX : IsShell X)
    (hu : ∀ z, (physical p D).Window h k (U z)) (hk : h ≤ k) {m : ℝ}
    (hr : ∀ z, (physical p D).rank (U z) X ≤ (k-h) * m) :
    Spread V U ((2*(k-h))^2 * m) := by
  intro z _ y _
  have hy : (physical p D).rank X (U y) ≤ (k-h) * m :=
    ((physical p D).rank_comm ..).le.trans (hr y)
  have h := ((physical p D).rank_triangle (hu z).valid hX (hu y).valid).trans
    (_root_.add_le_add (hr z) hy)
  exact ((hu z).dSq_upper (hu y) hk).trans ((mul_le_mul_of_nonneg_left h
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr hk))).trans_eq (by ring))

section Pair
variable (X : DShell p D) (Y : DShell p E)
variable (m : ℝ → Tilt p (Cp p) → DA p D →ₗ[AinfC p] DA p E)
variable (hX : IsShell X) (hY : IsShell Y)
variable (hs : StepOn m (slit p)) (hr : ∀ u ∈ slit p, ∀ x, S.MRegOn V (fun z => m u z x))
variable (hbX : BetweenOn h k X (-logP p) 0) (hbY : BetweenOn h k Y (-logP p) 0) (hk : h ≤ k)
include hX hY hs hr hbX hbY hk

local notation "L" => physical p D
local notation "R" => physical p E

private lemma shows_pair :
    (∀ U : K → DShell p D, (∀ z, pt z ∈ V → ∀ u ∈ slit p,
      U z u = X u ⊓ (Y u).comap (locMap (m u z))) →
      ShowsWith S V U h k .left ((2*(k-h))^2 * (L).mass)) ∧
    (∀ U : K → DShell p E, (∀ z, pt z ∈ V → ∀ u ∈ slit p,
      U z u = Y u ⊔ (X u).map (locMap (m u z))) →
      ShowsWith S V U h k .right ((2*(k-h))^2 * (R).mass)) := by
  let W (z) := graph X Y (fun u => m u z)
  have he : IsoOn S V (fun u z => shearEquiv (m u z)) :=
    { step := hs.map fun f z => shearEquiv (f z)
      reg := fun u hu x => (Study.mRegOn_const x).sub
        ((hr u hu (DA.map p (AddMonoidHom.fst D E) x)).map (DA.map p (AddMonoidHom.inr D E))) }
  have hw z : IsShell (W z) := (hX.direct hY).twist (he.step_at z)
  have hb z : BetweenOn h k (W z) (-logP p) 0 := (hbX.direct hbY).twist _
  have hl z : (L).Window h k (left (W z)) := (hb z).left.window (hw z).left
  have hr z : (R).Window h k (right (W z)) := (hb z).right.window (hw z).right
  have cg z : (L).cost (left (W z)) + (R).cost (right (W z)) = (L).cost X + (R).cost Y :=
    (cost_grade (hw z)).symm.trans ((cost_twist _ (hX.direct hY)).trans (cost_direct hX hY))
  constructor
  · intro U hU
    refine .fst (direct X Y) _ (hX.direct hY) (hbX.direct hbY) he
      (fun z hz u hu => (hU z hz u hu).trans (left_graph X Y (fun v => m v z) u).symm)
      (spread_via _ Y hY hr hk ?_)
    intro z
    have hy : Y ≤ right (W z) := fun u => by unfold W; rw [right_graph]; exact le_sup_left
    have hx : h * (L).mass ≤ (L).cost X := (hbX.window hX).cost_lower
    rw [(R).rank_comm, (R).rank_eq_cost_sub hY (hr z).valid
      ((R).gap_of_le hY (hr z).valid hy)]
    linarith [(hl z).cost_upper, cg z]
  · intro U hU
    refine .snd (direct X Y) _ (hX.direct hY) (hbX.direct hbY) he
      (fun z hz u hu => (hU z hz u hu).trans (right_graph X Y (fun v => m v z) u).symm)
      (spread_via _ X hX hl hk ?_)
    intro z
    have hx : left (W z) ≤ X := fun u => by unfold W; rw [left_graph]; exact inf_le_left
    have hy : (R).cost Y ≤ k * (R).mass := (hbY.window hY).cost_upper
    rw [(L).rank_eq_cost_sub (hl z).valid hX ((L).gap_of_le (hl z).valid hX hx)]
    linarith [(hr z).cost_lower, cg z]

theorem ShowsWith.rows {U : K → DShell p D}
    (he : ∀ z, pt z ∈ V → ∀ u ∈ slit p, U z u = X u ⊓ (Y u).comap (locMap (m u z))) :
    ShowsWith S V U h k .left ((2*(k-h))^2 * (L).mass) :=
  (shows_pair X Y m hX hY hs hr hbX hbY hk).1 U he

theorem ShowsWith.images {U : K → DShell p E}
    (he : ∀ z, pt z ∈ V → ∀ u ∈ slit p, U z u = Y u ⊔ (X u).map (locMap (m u z))) :
    ShowsWith S V U h k .right ((2*(k-h))^2 * (R).mass) :=
  (shows_pair X Y m hX hY hs hr hbX hbY hk).2 U he

end Pair

open MeasureTheory
variable {ι : Type} [Finite ι]
variable {U : Tilt p (Cp p) → DShell p D}

/-- Analytic columns with arbitrary bounded measurable weights, added to a fixed lattice. -/
theorem ShowsWith.generators (a : ℝ → K → ι → DA p D) (hs : StepOn a (slit p))
    (hr : ∀ u ∈ slit p, ∀ i, S.MRegOn V (fun z => a u z i))
    (w : ι → ℝ → ℝ) (Y : DShell p D) (hY : IsShell Y)
    (hb : BetweenOn h k Y (-logP p) 0)
    (hw : ∀ i, AEMeasurable (w i) (volume.restrict (slit p)))
    (hbw : ∀ i, ∀ u ∈ slit p, w i u ∈ Icc (h * exp (-u)) (k * exp (-u)))
    (hk : h ≤ k)
    (he : ∀ z, pt z ∈ V → ∀ u ∈ slit p,
      U z u = Y u ⊔ ⨆ i, shift (w i u) (A ∙ inc p _ (a u z i))) :
    ShowsWith S V U h k .right ((2*(k-h))^2 * (physical p D).mass) := by
  obtain ⟨_,_,_,_,X,m,hX,hbX,hs',hr',eq⟩ := existsMap_generators a hs hr w hw hbw
  exact .images X Y m hX hY hs' hr' hbX hb hk (fun z hz u hu => by rw [he z hz u hu,eq])

/-- Analytic columns up to a positive depth buffer. -/
theorem ShowsWith.columns {t : ℝ} (a : ℝ → K → ι → DA p D) (hs : StepOn a (slit p))
    (hr : ∀ u ∈ slit p, ∀ i, S.MRegOn V (fun z => a u z i))
    (ht : 0 ≤ t)
    (he : ∀ z, pt z ∈ V → ∀ u ∈ slit p,
      U z u = shift (t * exp (-u)) (std p _) ⊔
        Submodule.span A (range (fun i => inc p _ (a u z i)))) :
    ShowsWith S V U 0 t .right ((2*(t-0))^2 * (physical p D).mass) := by
  refine .generators a hs hr (fun _ _ => 0) _ (isShellOn_std.delta t) ?_
    (fun _ => aemeasurable_const) ?_ ht ?_
  · exact betweenOn_zero.mpr fun u _ => ⟨le_rfl, shift_le (by positivity)⟩
  · exact fun _ _ _ => ⟨(zero_mul _).le, by positivity⟩
  · intro z hz u hu
    simp only [he z hz u hu, Submodule.span_range_eq_iSup, shift_zero, delta]

open Filter

omit [ShellAPI] in
theorem scaled_spread [API]
    {F : ℕ → Type} [∀ i, AddCommGroup (F i)] [∀ i, Finite (F i)] [∀ i, PPower p (F i)]
    {s : Scale} {u : K → OShell p F} (hf : s.FiniteRate F)
    (hu : ∀ᶠ i in s.l, ∃ a, ShowsWith S V (fun z => u z i) (s.n i*h) (s.n i*k) a
      ((2 * (s.n i*k - s.n i*h))^2 * (physical p (F i)).mass)) :
    ∃ (a : Digit.End) (B : ℝ), ∀ᶠ i in s.l,
      ShowsWith S V (fun z => u z i) (s.n i*h) (s.n i*k) a ((s.n i : ℝ)^3 * s.M i * B) := by
  obtain ⟨C,hC⟩ := hf
  let B := (2 * (k-h))^2 * C
  let P i a := ShowsWith S V (fun z => u z i) (s.n i*h) (s.n i*k) a ((s.n i : ℝ)^3 * s.M i * B)
  have h : ∀ᶠ i in s.l, P i .left ∨ P i .right := by
    filter_upwards [hu,hC] with i hi hci
    obtain ⟨a,ha⟩ := hi
    have : P i a := ha.mono (by
      rw [mass_physical]
      exact (mul_le_mul_of_nonneg_left hci (sq_nonneg _)).trans_eq (by unfold B; ring))
    cases a <;> tauto
  rcases Ultrafilter.eventually_or.mp h with h|h <;> exact ⟨_,_,h⟩

end OAI.NumberTheory.Langlands.Digit
