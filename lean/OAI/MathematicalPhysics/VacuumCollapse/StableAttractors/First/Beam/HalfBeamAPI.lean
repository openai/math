module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.HalfSpool
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path.HalfPress -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path.HalfTurns -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.API -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

-- internal

/-!
# Beam estimates at the radiative frequency scale

For [V] D1.3, D2–3.

The API:

* construction of the beam symbols `stock` and their variation `touch`
* `ReelSpec` (assumptions on the inputs including the source term);
  `Wound` (output symbol estimates)
* `ReelSpec.accuracy` for plane approximation and solution error
* also joint continuity for these symbols.

In brief: solve the transport problems at zero insertion (`deep`)
and the linearized transport for the amplitude (`input`).
At the varied data (`actual`), get the transport errors and
spool mismatch sufficiently small by Taylor (`matching`).
Now apply the stamp estimates (from Press).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam

set_option autoImplicit false

open scoped Dominance

open Roll Filter Topology

/-! ### Radiation deck and symbols -/

-- begin internal

open Beam.Path

namespace Path

variable [Trial]

def blank (b : Cell) (m : Field) : Deck :=
  ⟨b.g, b.g, amp b.g b.β, m, 0⟩

/-- Given the radiative amplitude and source symbol, solve for
the matrix corrector; this gives an accurate deck (see `deep_spec`). -/
def deep (b : Cell) (m : Field) : Deck :=
  { blank b m with
    r := correct b.g (blank b m).K (blank b m).source }

/-- Variation of metric and amplitude from input variations. -/
def input (b : Cell) : Cell →ₗ[ℝ] Turn where
  toFun j := (j.g, damp b.g b.β (j.g, j.β))
  map_add' j k := Prod.ext rfl ((damp b.g b.β).map_add (j.g, j.β) (k.g, k.β))
  map_smul' t j := Prod.ext rfl ((damp b.g b.β).map_smul t (j.g, j.β))

end Path

-- end internal

/-- Symbols at zero insertion, with order-zero source (principal frozen
mass action). Tailored to evolution scale ε=1/freq. -/
public def stock [Trial] : Cell → ℝ → (Phase → Profile) → Spool := /-impl-/
  fun b R m => (deep b m).reel R freq⁻¹

/-- Low insertion symbols, as a linear map on variations. -/
public def touch [Trial] : Cell → ℝ → (Phase → Profile) → (Cell →ₗ[ℝ] Spool) := /-impl-/
  fun b R m => (poke (deep b m) R freq⁻¹).comp (input b)

variable [Run]
attribute [local instance] Run.curr

variable {b j : ℋ Cell} {R : ℋ ℝ} {m : ℋ (Phase → Profile)}

/-- The scaled field coefficients and time profile, on the large cylinder. -/
public theorem dir_sym {z : ℋ (X 4)} (hz : Ev (Large z)) (a : Fin 4) :
    N.g.Sym ⊤ (dir a) z 1 1 ∧ N.g.Sym ⊤ (fun y => C (y 0)) z 1 1 := /-impl-/
  ⟨dir_f hz a, C_f hz⟩

/-! ### Radiation estimates -/

/-- Assumptions on fixed inputs (ε suppressed: 1/freq). -/
public structure ReelSpec (b : ℋ Cell) (R : ℋ ℝ) (m : ℋ (Phase → Profile)) : Prop where
  bg : Background b
  damp : Damped m 1 1
  supp : Ev (tsupport m ⊆ seed b.g)
  radius : Ev (1 ≤ R)
  size : N.Bd 0 R
  cover : Ev (∀ p ∈ seed b.g, p.2 ∈ band R)

/-- Symbol of size exponent `e` in a fixed zone and frequency band. -/
@[expose] public def Wound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℋ ℝ) (e : ℝ) (f : ℋ (Phase → E)) : Prop :=
  Ev (∀ p ∈ tsupport f, p.1 ∈ tsupport (zone 0) ∧ p.2 ∈ band (4 * R)) ∧
  ∀ p : ℋ Phase, N.g.Sym ⊤ f p 1 (freq ^ e)

-- begin internal

open Gauge

-- `freq` under the Run

local notation "ν" => (N.val)

namespace Path
open scoped Accelerate
set_option synthInstance.maxSize 512 -- products of normed spaces

omit [Run] in
lemma muted_iff {p : Phase} {E : Type} [Zero E] {f : Phase → E} :
    Muted p f ↔ p ∉ tsupport f :=
  notMem_tsupport_iff_eventuallyEq.symm

lemma eps_small : N.g.Dom ν⁻¹ (1 : ℋ ℝ) := by dominance

variable {p : ℋ Phase}

section
variable (h : ReelSpec b R m)
include h

lemma spec_radius : Radius R := ⟨h.radius, h.size⟩

lemma seed_scene : Ev (∀ p ∈ seed b.g, scene R p) := by
  evt [h.bg.climate.seed_spec.2.1, h.cover] with hr hc
  exact fun p hp => ⟨hr p hp, hc p hp⟩

lemma active (hp : Ev (p ∈ seed b.g)) : Active p :=
  (spec_radius h).active_scene ((hp.and (seed_scene h)).mono fun h => h.2 _ h.1)

lemma quiet : Ev (∀ p, p ∉ seed b.g → (blank b m).Quiet p) := by
  evt [h.bg.amp_spec.2.1, h.supp] with ha hm
  exact fun p hn =>
    ⟨muted_iff.mpr (fun hp => hn (ha hp)), muted_iff.mpr (fun hp => hn (hm hp)),
      Eventually.of_forall fun _ => rfl⟩

lemma base : Play R (blank b m) where
  radius := spec_radius h
  g := cloud_climate h.bg.climate
  bg := cloud_climate h.bg.climate
  amp := h.bg.amp_spec.1
  mass := h.damp
  spin _ := Sym.zero
  quiet := by
    evt [seed_scene h, quiet h] with hi hq
    exact fun p hn => hq p (mt (hi p) hn)

lemma source_support : Ev (tsupport (blank b m).source ⊆ seed b.g) := by
  evt [quiet h] with hq
  intro p hp
  by_contra hn
  exact muted_iff.mp (hq p hn).src hp

lemma skew : SkewOn (blank b m).K (seed b.g) where
  skew := Ev.all (by intros; exact axle_skew ..)
  sym p hp := (base h).axle_sym (active h hp)

lemma deep_spec : Play R (deep b m) ∧ ∀ p : ℋ Phase, TinyAt (deep b m).bad2 p := by
  have h₀ := base h
  obtain ⟨hd, hs, ht⟩ := h.bg.climate.correct_spec (skew h) h₀.source_damped (source_support h)
  refine ⟨⟨h₀.radius, h₀.g, h₀.bg, h₀.amp, h₀.mass, hd, ?_⟩, ht⟩
  evt [h₀.quiet, seed_scene h, hs] with hq hi hs
  intro p hn
  have h := hq p hn
  exact ⟨h.a, h.m, muted_iff.mpr fun hp => hn (hi p (hs hp))⟩

variable {e : ℝ}

lemma wind (hj : Variation j 1 (ν ^ e)) :
    Gust (ν ^ e) (input b j) ∧
    Ev (tsupport (input b j).2 ⊆ seed b.g) := by
  obtain ⟨hd, hs, -⟩ := h.bg.damp_spec hj (by dominance) (by dominance) (by dominance)
  simp only [one_mul] at hd
  refine ⟨⟨by dominance, fun x hx => ?_, hd⟩, hs⟩
  simpa only [one_div] using! Inputs.metric hj x hx

end

lemma deep_family {A : ℋ Type} [∀ [Cur], TopologicalSpace A] [∀ [Cur], Nonempty A]
    {B : ℋ (A → Cell)} {F : ℋ (A → Field)}
    (h : ∀ a : ℋ A, ReelSpec (B a) R (F a)) (hb : JCell B) (hf : Pack F) :
    JDeck (fun a => deep (B a) (F a)) := by
  have h₀ : JDeck (fun a => blank (B a) (F a)) :=
    ⟨hb.metric, hb.metric, hb.amp_family (fun a => (h a).bg), hf,
      fun _ => Ev.all (fun _ _ _ => joint_const)⟩
  refine ⟨h₀.bg, h₀.g, h₀.amp, h₀.mass, hb.metric.correct_family
    (fun a => (h a).bg.climate) ?_ (h₀.source (fun a => base (h a)))
    (Ev.forall_dep.mpr fun a => source_support (h a))⟩
  exact fun n => Ev.forall_dep.mpr fun a => Ev.forall_iff.mpr fun p =>
    Ev.imp_iff.mpr fun hp => h₀.K_joint (base (h a)) (active (h a) hp) n

/-! ### Perturbation of metric -/

lemma segment_small {t : ℋ ℝ} (ht : Ev (t ∈ Set.Icc 0 1)) :
    N.g.Dom t (1 : ℋ ℝ) := by
  dominance only [show Ev (0 ≤ t) from ht.mono And.left, show Ev (t ≤ 1) from ht.mono And.right]

variable {e : ℝ}
  (h : ReelSpec b R m) (hj : Variation j 1 (ν ^ e)) (he : e < 0)
include h hj he

lemma cloud {t : ℋ ℝ} (ht : N.g.Dom t 1) : Cloud (b.g + t • j.g) where
  metric x hx :=
    ((cloud_climate h.bg.climate).metric x hx).add
      (((Sym.const ht).smul ((wind h hj).1.metric x hx)).mono (by dominance only [he]))
  bank _ hx := by
    have hp := h.bg.perturb_temporal hj (N.pow_mag _) he ht hx
    exact ⟨hp.mono And.left, fun x => x ^ (0.01:ℝ) + 1, hp.mono And.right⟩

/-! ### Matching to the actual deck -/

/-- The deck with variations added. This keeps the matrix corrector
unchanged. Its spool will differ slightly from `stock + touch`. -/
def actual [Trial] (b : Cell) (m : Field) (j : Cell) : Deck :=
  bend (deep b m) (input b j)

lemma played : Play R (actual b m j) := by
  have hd := (deep_spec h).1
  obtain ⟨hv, hs⟩ := wind h hj
  refine ⟨hd.radius, ?_, hd.bg, ?_, hd.mass, hd.spin, ?_⟩
  · simpa only [one_smul] using! cloud h hj he (t := 1) .refl
  · intro p
    exact (hd.amp p).add ((hv.amp p).mono (by dominance only [he]))
  · evt [hd.quiet, hs, seed_scene h] with hd hs hi
    intro p hn
    have hq := hd p hn
    have hm : Muted p (input b j).2 := muted_iff.mpr fun hp => hn (hi p (hs hp))
    exact ⟨hq.a.plus hm, hq.m, hq.r⟩

/-- Second-order smallness for spool mismatch and first defect coefficient;
first-order smallness for second defect coefficient. Via Taylor remainders for
spool and transport errors. -/
lemma matching {S : ℋ Spool}
    (hS : ∀ p : ℋ Phase, TinyAt (S - (stock b R m + touch b R m j)) p)
    (p : ℋ Phase) :
    Air p (ν ^ (2*e)) (S - (actual b m j).reel R ν⁻¹) ∧
    Air p (ν ^ (2*e)) (actual b m j).err1 ∧
    Air p (ν ^ e) (actual b m j).err2 := by
  have hv := (wind h hj).1
  obtain ⟨hd, h₂⟩ := deep_spec h
  let d : ℋ Deck := deep b m
  let v : ℋ Turn := input b j
  have hh (t : ℋ ℝ) (ht : Ev (t ∈ Set.Icc 0 1)) :=
    hd.line (d := d) (v := v) (t := t) hv (by dominance only [he, segment_small ht])
      (cloud h hj he (segment_small ht)) eps_small p
  have ha := played h hj he
  have hr : N.g.Dom ((ν ^ e)^2) (ν ^ (2*e)) := by dominance only []
  refine ⟨?_, ha.err1_sym fun hp => ?_, ha.err2_sym fun hp => ?_⟩
  · have hx := (OnLine.second
      (f := fun t => (bend d (t • v)).reel R ν⁻¹) (fun t ht => (hh t ht).1)).mono hr
    simp only [zero_smul, bend_zero, one_smul] at hx
    apply ((hS p (2*e)).sub hx).congr
    evt [hd.poke_eq eps_small hv.smooth] with hk
    change poke d R _ v = _ at hk
    change _ =ᶠ[𝓝 p] (S - (d.reel R ν⁻¹ + poke d R ν⁻¹ v)) -
      ((actual b m j).reel R ν⁻¹ - (d.reel R ν⁻¹ + pokeRaw d R ν⁻¹ v))
    rw [hk, sub_sub_sub_cancel_right]
  · exact (h.bg.perturb_transport hj (N.pow_mag _) he hp.large hp.hard).mono hr
  · have hx := OnLine.first (f := fun t => (bend d (t • v)).bad2)
      (fun t ht => (hh t ht).2 hp)
    simp only [zero_smul, bend_zero, one_smul] at hx
    exact Air.of_sub hx (h₂ p e)

end Path

-- end internal

/-! ### Output guarantees -/

namespace ReelSpec

public theorem regular (h : ReelSpec b R m) :
    Wound R 0 (stock b R m) := /-impl-/ by
  constructor
  · exact (deep_spec h).1.reel_support _
  · intro p
    simp only [Real.rpow_zero]
    exact (deep_spec h).1.reel_sym eps_small _

variable {e : ℝ}

public theorem insertion (h : ReelSpec b R m) (hj : Variation j 1 (freq ^ e)) :
    Wound R e (touch b R m j) := /-impl-/ by
  have hv := (wind h hj).1
  have hd := (deep_spec h).1
  refine ⟨?_, hd.poke_sym eps_small hv⟩
  evt [hd.poke_support eps_small hv.smooth, hd.radius.curtain_support] with hp hs
  exact fun p h => hs p (hp h)

/-- Low beam accuracy, allowing negligible symbol errors. The solution defect
has the prescribed frozen order-zero source. -/
public theorem accuracy (h : ReelSpec b R m)
    (hj : Variation j 1 (freq ^ e)) (he : e ≤ -1)
    {D : ℋ Spool}
    (hD : ∀ p : ℋ Phase, TinyAt (D - (stock b R m + touch b R m j)) p)
    (hs : Ev (∀ p ∈ tsupport D, Large p.1))
    {M : ℋ ℕ} (hm : N.Bd 1 (Nat.cast (R := ℝ) M)) (hm' : Ev (10 * R * freq ≤ M))
    (i : ℋ (Slot M)) (z : ℋ (X 4)) :
    (∀ w, N.g.Sym ⊤ (planeErr freq⁻¹ (b.g+j.g) (loudness b j) D w i) z 1 freq⁻¹ ∧
      N.g.Sym ⊤ (re ∘ planeErr freq⁻¹ (b.g+j.g) (loudness b j) D w i) z 1 (freq⁻¹ ^ 2)) ∧
    N.g.Sym ⊤
      (fun x => defect freq⁻¹ b.g (b.g+j.g) D i x +
        freq⁻¹ ^ 2 • toCX (m (x, η freq⁻¹ i)) i.2)
      z 1 (freq ^ (max (-3) (2 * e))) := /-impl-/ by
  have neg : e < 0 := he.trans_lt (by norm_num)
  have k := matching h hj neg hD
  generalize hq : max (-3) (2*e) = q
  have hl : -3 ≤ q := hq ▸ le_max_left _ _
  have hr : 2 * e ≤ q := hq ▸ le_max_right _ _
  have hu : q ≤ -2 := by rw [← hq]; exact max_le (by norm_num) (by linarith only [he])
  have hp : Press M ν⁻¹ (ν ^ q) R (actual b m j) D :=
    { play := played h hj neg
      tempo := ⟨by dominance only, eps_small, by dominance only [hl], by dominance only [hu]⟩
      box_size := by dominance only [hm]
      box_buffer := by
        have hf : Ev (0 < ν) := by dominance only
        evt [hf, hm', h.radius] with hf hm' hR
        rw [le_inv_mul_iff₀ hf]
        refine le_trans ?_ hm'
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (by linarith only [hR]) hf.le
      diff := fun p => (k p).1.mono (by dominance only [hr])
      room := hs }
  exact ⟨fun w => hp.plane w i,
    hp.defect_air i ((k _).2.1.mono (by dominance only [hr]))
      ((k _).2.2.mono (by dominance only [he, hl]))⟩

end ReelSpec

variable {A : ℋ Type} [∀ [Cur], TopologicalSpace A] [∀ [Cur], Nonempty A]
variable {B J : ℋ (A → Cell)} {F : ℋ (A → Phase → Profile)}

public theorem stock_family (h : ∀ a : ℋ A, ReelSpec (B a) R (F a))
    (hb : JCell B) (hf : Family (fun _ => Set.univ) F) :
    Family (fun _ => Set.univ) (fun a => stock (B a) R (F a)) := /-impl-/
  (deep_family h hb hf).reel (fun a => (deep_spec (h a)).1) eps_small

public theorem touch_family (h : ∀ a : ℋ A, ReelSpec (B a) R (F a))
    (hb : JCell B) (hf : Family (fun _ => Set.univ) F) (hj : JCell J) :
    Family (fun _ => Set.univ) (fun a => touch (B a) R (F a) (J a)) := /-impl-/
  (deep_family h hb hf).poke (fun a => (deep_spec (h a)).1)
    (show JTurn (fun a => input (B a) (J a)) from
      ⟨hj.metric, hb.damp_family (fun a => (h a).bg) hj⟩) eps_small

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam
