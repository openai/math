module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Char.Iterate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcOrdinaryUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras

/-!
# Pointwise commutator estimates for characteristic energies

Mixed ambient jets and angular differences. Estimates hold at points with
an *envelope* bounding high jets of solution and shifts; these are inputs
later from an L² probe argument.

* Algebra adapted to a possibly large envelope S, with low jets also
  bounded independently. `Bi.charge` trades one loss: e.g. a high jet
  of a coefficient may cost an extra factor `T ~ 1+|S|` in `Bi.comm`.
  Recur through compositions in `Climb.post`: this ultimately pays
  jets of coefficients on field (`Climb.coeff`) and gains a full S
  on forcing (`Climb.source`, via extra smallness at zero field).
* `diff_comm`: handles noncommuting angular differences by
  the linear-pullback identity. Envelope at both shifted points.
* Under `Active` bootstrap, there need be only a single large jet
  factor in `block` (commuted residual bound). `f_y` gains
  fast decay since the field satisfies the equations.
* `incomingA`/`incomingB`: on edges via `Edge.trace` one gains a
  cost unit and reduces planar orders on other needed jets.
* `spendA`/`spendB`: planar energy derivatives paid (upper bounds)
  apart from the principal terms. Those pay for themselves by angular
  summation by parts: their sum is `refund` (differences of band fluxes)
  up to `toll`, only needing a low angular derivative of coefficients.
* `spend_high`, `spend_lowA`/`spend_lowB`: high and low budgets for
  planar energy derivatives (modulo refunds). Low case law is
  separate for each component field; refund for shift only, use
  high-budget derivative of other component for cross term.
* `Zone.uniform_two_level` is the nonstandard planar flux lemma
  where these estimates (once averaged) are needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Char

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section
open scoped Dominance VPrice

section

open scoped VDom

/-- One-sided upper bound at a cost (its absolute value times a constant). -/
def Upper (x a : ℋ ℝ) := max x 0 ≪₀ a

namespace Upper

variable {x y a b : ℋ ℝ}

lemma of_dom (hy : y ≪₀ a) (he : Ev (x ≤ y)) : Upper x a :=
  hy.mono_left (by evt [he]; vprice)

lemma congr (h : Upper x a) (he : Ev (x = y)) : Upper y a :=
  Gauge.Dom.congr h (by evt [he]; rw [he])

lemma trans (h : Upper x a) (ha : a ≪₀ b) : Upper x b := Gauge.Dom.trans h ha

lemma add (hx : Upper x a) (hy : Upper y a) : Upper (x+y) a :=
  of_dom (Gauge.Dom.add hx hy) (Ev.all (add_le_add (le_max_left ..) (le_max_left ..)))

lemma add_dom (hx : Upper x a) (hy : y ≪₀ a) : Upper (x+y) a :=
  hx.add (of_dom hy (Ev.all le_rfl))

end Upper

open Set Filter
open scoped Quaternion Topology

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {m n l : ℕ} {u v w : Word}
  {x : ℋ Shell} {S a : ℋ ℝ}

/-! ## High/low algebra -/

lemma fits_split (hw : Fits m n w) (h : (u ++ v).Perm w) :
    Fits m n u ∧ Fits m n v ∧ cost u + cost v = cost w := by
  have hp : planes (u++v) = planes w := (h.map _).sum_eq
  have hc : cost (u++v) = cost w := by simp only [cost, hp, h.length_eq]
  rw [planes_append] at hp
  rw [cost_append] at hc
  have := hw.cost; have := hw.planes
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hc⟩

/-- Pay a product: coefficient (size `a` with possible loss when hit by many
derivatives) times field (`S`). One of the factors must allow the low-order rate. -/
lemma Bi.charge {B : E → F → G} (h : Bi B)
    (high : Prop) {y : ℋ E} {z : ℋ F}
    (hy : ∀ T : ℋ ℝ, (1 : ℋ ℝ) ≪₀ T → (high → S ≪₀ T) → y ≪₀ a*T)
    (hz : z ≪₀ S) (hs : high → z ≪₀ 1) :
    B y z ≪₀ a*S := by
  by_cases low : high → S ≪₀ 1
  · simpa only [mul_one] using h.dom (hy 1 Gauge.Dom.refl low) hz
  · obtain ⟨hi, hn⟩ := Classical.not_imp.mp low
    have big := (Gauge.Dom.total S 1).resolve_left hn
    simpa only [mul_one] using h.dom (hy S big (fun _ => Gauge.Dom.refl)) (hs hi)

/-- Therefore also pay the Leibniz commutator at that scale, even if g is one
unit more expensive (as for the stencil). -/
lemma Bi.comm {B : E → F → G} (h : Bi B) (hm : m ≤ 2*l)
    {f : ℋ (Shell → E)} {g : ℋ (Shell → F)}
    (hf : Ev (CAt m f x)) (hg : Ev (CAt m g x))
    (hf' : ∀ u, Fits m n u → ∀ T : ℋ ℝ, (1 : ℋ ℝ) ≪₀ T →
      (l < cost u → S ≪₀ T) → pds u f x ≪₀ a*T)
    (hg' : ∀ v, Fits m n v → cost v < m → pds v g x ≪₀ S)
    (hg0 : ∀ v, cost v < l → pds v g x ≪₀ 1)
    (hw : Fits m n w) :
    pds w (fun y => B (f y) (g y)) x - B (f x) (pds w g x) ≪₀ a*S := by
  have term (p : Word × Word) (hp : p ∈ (splits w).tail) :
      B (pds p.2 f x) (pds p.1 g x) ≪₀ a*S := by
    obtain ⟨hperm, hne⟩ := splits_tail hp
    obtain ⟨hv, hu, he⟩ := fits_split hw hperm
    have hp := (List.length_pos_iff.mpr hne).trans_le (length_le_cost _)
    have hc := hw.cost
    exact h.charge _ (hf' _ hu) (hg' _ hv (by omega)) (fun _ => hg0 _ (by omega))
  apply (Gauge.Dom.list_sum _ term).congr
  obtain ⟨L, rfl⟩ := h
  evt [hf, hg]
  have hl : (w.length : ℕ∞) ≤ m := by exact_mod_cast hw.length
  have e := pds_bilinear L.flip w (hg.lower hl) (hf.lower hl)
  rw [splits_head w, List.map_cons, List.sum_cons] at e
  exact (sub_eq_iff_eq_add'.mpr e).symm

/-! ## Gaining a full field factor in the commuted source -/

/-- Uniformity of nonempty radial-projection jets even at large plane coordinate. -/
lemma drift_rad (hx : Ev (x.2 ∈ sphere)) (k : ℕ∞) :
    ordinary.Drift k rad x (fun _ => 1) 1 := by
  have hid : ordinary.Drift k (fun x => x) x (fun _ => 1) 1 :=
    Gauge.Drift.of_linear (ContinuousLinearMap.id ℝ Shell) fun _ => by
      simpa only [mul_one] using Gauge.Dom.const (G := ordinary) _
  let f := fun g : ℍ[ℝ] => ‖g‖⁻¹ • g
  have hf : OB k f x.2 1 := by
    refine ob_compact compact_sphere hx (fun g hg => ?_)
    have : ‖g‖ ≠ 0 := (show ‖g‖ = 1 from hg).symm ▸ one_ne_zero
    exact ((contDiffAt_id.norm ℝ (norm_ne_zero_iff.mp this)).inv this).smul contDiffAt_id
  exact hid.fst.prodMk (hf.drift.comp hid.snd.fits_one)

/-- High jets possibly large, low jets bounded independently. -/
structure Climb (l m n : ℕ) (x : ℋ Shell) (f : ℋ (Shell → E)) (S : ℋ ℝ) : Prop where
  unit : Ev (x.2 ∈ sphere)
  cap : m ≤ 2*l
  reg : Ev (CAt (m+1) f x)
  high : ∀ w, Fits m n w → pds w f x ≪₀ S
  low : ∀ w, cost w ≤ l → pds w f x ≪₀ 1

namespace Climb
variable {f : ℋ (Shell → E)} (H : Climb l m n x f S)
include H

lemma nz : Ev (x.2 ≠ 0) :=
  H.unit.mono fun h => norm_ne_zero_iff.mp ((show ‖_‖ = 1 from h).symm ▸ one_ne_zero)

lemma cut {k : ℕ} (hk : k ≤ m)
    {T : ℋ ℝ} (hT : (1 : ℋ ℝ) ≪₀ T) (hi : l < k → S ≪₀ T) : Climb l k n x f T := by
  refine ⟨H.unit, hk.trans H.cap, H.reg.mono (fun h =>
    h.lower (by exact_mod_cast Nat.succ_le_succ hk)), ?_, H.low⟩
  intro w hw
  rcases le_or_gt k l with hl | hl
  · exact (H.low _ (hw.cost.trans hl)).trans hT
  · exact (H.high _ (hw.mono hk le_rfl)).trans (hi hl)

variable {ι : Type} [Axes E ι] [Fintype ι] {g : ℋ (Shell × E → F)}

omit H [Fintype ι] in
lemma base_payment {k : ℕ} {z : ℋ (Shell × E)} (h : OB k g z a)
    (hs : (1 : ℋ ℝ) ≪₀ S) (u : Word) (hu : u.length ≤ k) :
    pds (u.map Sum.inl) g z ≪₀ a*S :=
  (h.bound_one _ (by simpa)).trans (by dominance only [hs])

/-- Pay jets of g on field f at the full field scale.
It suffices that the base jets alone have that rate (at the input point).
In the chain rule, taking a field derivative of g costs this extra gain
but regains it through a field jet; the remaining jets of g on f can be
paid at suitable scales by induction. -/
lemma post (hw : Fits m n w) (hg : OB w.length g (rad x, f x) a)
    (hh : ∀ u : Word, u.length ≤ w.length → pds (u.map Sum.inl) g (rad x, f x) ≪₀ a*S) :
    pds w (fun y => g (rad y, f y)) x ≪₀ a*S := by
  induction N : w.length using Nat.strong_induction_on generalizing w g m S with
  | h N ih =>
    cases w using List.reverseRecOn with
    | nil => exact hh [] le_rfl
    | append_singleton w i =>
      let b : ℋ (Shell → Shell × E) := fun y => (rad y, f y)
      have hd (j : Letters (Fin 4) ⊕ ι) (p : Word × Word) (hp : p ∈ splits w) :
          Axes.coord j (pds (p.1++[i]) b x) • pds p.2 (pd j g ∘ b) x ≪₀ a*S := by
        have perm : ((p.1++[i]) ++ p.2).Perm (w++[i]) := by
          apply List.Perm.trans _ ((splits_perm hp).append_right _)
          rw [List.append_assoc, List.append_assoc]
          exact List.Perm.append_left _ List.perm_append_comm
        obtain ⟨hu, hv, hc⟩ := fits_split hw perm
        have hlen : p.2.length + 1 ≤ (w++[i]).length := by
          rw [← perm.length_eq]; simp
        have ih := @ih p.2.length (by omega)
        have g' := hg.qpd j (l := p.2.length) (by exact_mod_cast hlen)
        have r := drift_rad H.unit (p.1++[i]).length
        suffices Axes.coord j (pds (p.1++[i]) rad x, pds (p.1++[i]) f x) •
            pds p.2 (pd j g ∘ b) x ≪₀ a*S by
          apply this.congr
          evt [H.reg, r.uc.ev_nat] with hf hr
          rw [pds_prod _ hr (hf.lower (by exact_mod_cast Nat.le_succ_of_le hu.length))]
        -- Base variable: inherit the gain. Field: trade via `charge`.
        rcases j with j | j
        · have z := ih H hv g' (fun u hu => by
            have := hh (u++[j]) (by simpa using (Nat.succ_le_succ hu).trans hlen)
            simpa only [List.map_append, pds_append] using! this) rfl
          have d := r.bound (p.1++[i]) (by simp) le_rfl
          simp only [List.prod_map_one, mul_one] at d
          simpa only [one_mul] using! (d.clm (Axes.coord j)).smul z
        · have bi : Bi (fun (z : F) (c : ℝ) => c • z) :=
            ⟨(ContinuousLinearMap.lsmul ℝ ℝ).flip, rfl⟩
          exact bi.charge (l < cost p.2)
            (fun T hT hi => ih (H.cut hv.cost hT hi) ⟨le_rfl, hv.planes⟩ g' (base_payment g' hT) rfl)
            ((H.high _ hu).clm (Axes.coord j))
            (fun _ => (H.low _ (by have := hw.cost.trans H.cap; omega)).clm _)
      refine Gauge.Dom.congr (Gauge.Dom.sum Finset.univ (fun j _ =>
        Gauge.Dom.list_sum (splits w) (hd j))) ?_
      evt [H.reg, H.nz, hg.uc.ev_nat] with hf hn hg
      have hb := (contDiffAt_rad hn).prodMk
        (hf.lower (l := (w++[i]).length) (by exact_mod_cast Nat.le_succ_of_le hw.length))
      exact (pds_comp_snoc (f := b) _ _ hg hb).symm

/-- Allow a jet-loss factor T on general coefficients (only needed when the jet
is high-cost and the envelope is large). -/
lemma coeff (hw : Fits m n w) (hg : OB m g (rad x, f x) a)
    (T : ℋ ℝ) (hT : (1 : ℋ ℝ) ≪₀ T) (hi : l < cost w → S ≪₀ T) :
    pds w (fun y => g (rad y, f y)) x ≪₀ a*T :=
  let h := hg.lower (by exact_mod_cast hw.length)
  (H.cut hw.cost hT hi).post ⟨le_rfl, hw.planes⟩ h (base_payment h hT)

/-- Gain on the forcing from its extra smallness at zero field. -/
lemma source (hw : Fits m n w)
    {r : ℝ} (hr : Ev (‖f x‖ ≤ r))
    (hg : ∀ z : ℋ E, Ev (‖z‖ ≤ r) → OB (m+1) g (rad x, z) a)
    (h0 : OB m (fun y => g (y, 0)) (rad x) (a*S)) :
    pds w (fun y => g (rad y, f y)) x ≪₀ a*S := by
  refine H.post hw ((hg _ hr).lower (by exact_mod_cast Nat.le_succ_of_le hw.length)) ?_
  intro u hu
  have hl : (u.length : ℕ∞) ≤ m := by exact_mod_cast hu.trans hw.length
  let v : ℋ (E → F) := fun z => pds (u.map Sum.inl) g (rad x, z)
  have hz : Ev (‖(0 : E)‖ ≤ r) := hr.mono fun h => by simpa using (norm_nonneg _).trans h
  have hv : v 0 ≪₀ a*S :=
    (h0.bound_one u hl).congr (((hg _ hz).lower (hl.trans le_self_add)).uc.ev_nat.mono
      (pds_left u))
  -- MVT on the field segment.
  have sub : v (f x) - v 0 ≪₀ a*‖f x - 0‖ := by
    refine Gauge.dom_segment fun z ht => ?_
    have b := hg z (by
      evt [hr, hz, ht]
      exact ((convexOn_norm convex_univ).le_max_of_mem_segment trivial trivial ht).trans
        (max_le hz hr))
    have hd := b.uc.pds (u.map Sum.inl) (l := 1) (by
      rw [List.length_map, add_comm]
      exact add_le_add hl le_rfl)
    refine ⟨(hd.diff le_rfl).mono (fun h =>
      h.comp z ((differentiableAt_const _).prodMk differentiableAt_id)), fun i => ?_⟩
    exact (b.bound_one (Sum.inr i :: u.map Sum.inl) (by simpa using hl)).congr
      ((hd.ev_one le_rfl).mono fun h => (pds_right [i] h).symm)
  change v (f x) ≪₀ _
  vdom [sub, hv, show f x ≪₀ S from H.high [] Fits.nil]

end Climb

/-! ## Differencing -/

def rot (i : Fin 3) (t : ℝ) : Shell →L[ℝ] Shell :=
  (ContinuousLinearMap.id ℝ Plane).prodMap
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (turn i t))

lemma rot_apply (i : Fin 3) (t : ℝ) (y : Shell) : rot i t y = roll i t y := rfl

lemma correction_rot (i : Fin 3) (t : ℝ) (j k : Letters (Fin 4))
    (h : planar k ≠ planar j) : correction (rot i t) j k = 0 := by
  rcases j with j|j
  · have he : rot i t (axis _ (.inl j)) = axis _ (.inl j) :=
      Prod.ext rfl (zero_mul _)
    rw [correction, he, sub_self, map_zero]
  · rcases k with k|k
    · let y := axis Shell (.inr j)
      change Axes.coord k (y.1 - y.1) = 0
      rw [sub_self, map_zero]
    · exact (h rfl).elim

lemma roll_comm (i : Fin 3) {t : ℋ ℝ} (ht : t ≪₀ 1)
    {f : ℋ (Shell → E)}
    (hf : Ev (CAt w.length f (roll i t x)))
    (hd : ∀ u : Word, cost u = cost w → planes u = planes w →
      pds u f (roll i t x) ≪₀ S) :
    pds w (f ∘ roll i t) x - pds w f (roll i t x) ≪₀ t*S := by
  refine dom_linear_diff (rot i t) (fun _ => True) ht ?_ w hf
    (fun j _ u hl hp => by
      have hp : planes (j::u) = planes w := by rw [planes_cons, add_comm, hp]
      exact hd (j::u) (by simp only [cost, hp, List.length_cons, hl]) hp)
  intro j k
  constructor
  · have hcd : ContDiff ℝ 1 (fun t => roll i t (axis _ j)) := by fun_prop
    have hsub := dom_sub hcd ht (Gauge.Dom.const 0) (a := t)
      (by simp only [sub_zero]; exact Gauge.Dom.refl)
    simp only [roll_zero] at hsub
    exact hsub.clm _
  · by_cases h : planar k = planar j
    · exact Or.inl ⟨h, trivial⟩
    · exact Or.inr (Ev.all (correction_rot i t j k h))

lemma cat_diffAng (i : Fin 3) (h : ℝ) {k : ℕ∞} {x : Shell} {f : Shell → E}
    (hf : CAt k f (roll i h x)) (hf' : CAt k f (roll i (-h) x)) :
    CAt k (diffAng h i f) x :=
  (CAt.const _).smul <|
    (hf.comp x (rot i h).contDiff.contDiffAt).sub
      (hf'.comp x (rot i (-h)).contDiff.contDiffAt)

lemma comm_identity (i : Fin 3) (h : ℝ) {x : Shell} {f : Shell → E}
    (hf : CAt w.length f (roll i h x)) (hf' : CAt w.length f (roll i (-h) x)) :
    pds w (diffAng h i f) x - diffAng h i (pds w f) x =
      (2*h)⁻¹ • ((pds w (f ∘ roll i h) x - pds w f (roll i h x)) -
        (pds w (f ∘ roll i (-h)) x - pds w f (roll i (-h) x))) := by
  let g := f ∘ roll i h
  let g' := f ∘ roll i (-h)
  have hg : CAt w.length g x := hf.comp x (rot i h).contDiff.contDiffAt
  have hg' : CAt w.length g' x := hf'.comp x (rot i (-h)).contDiff.contDiffAt
  unfold diffAng
  change pds w (fun y => _ • (g y - g' y)) _ - _ = _
  rw [pds_cmul (f := fun y => g y - g' y) w _ (hg.sub hg'), pds_sub _ hg hg', ← smul_sub]
  exact congrArg _ (sub_sub_sub_comm ..)

lemma diff_comm (i : Fin 3) {t : ℋ ℝ} (ht : t ≪₀ 1) {f : ℋ (Shell → E)}
    (hf : Ev (CAt w.length f (roll i t x)))
    (hf' : Ev (CAt w.length f (roll i (-t) x)))
    (hd : ∀ u : Word, cost u = cost w → planes u = planes w →
      pds u f (roll i t x) ≪₀ S ∧ pds u f (roll i (-t) x) ≪₀ S) :
    pds w (diffAng t i f) x - diffAng t i (pds w f) x ≪₀ S := by
  have a := roll_comm i ht hf (fun u h p => (hd u h p).1)
  have b := roll_comm i ht.neg hf' (fun u h p => (hd u h p).2)
  refine Gauge.Dom.congr ?_ ((hf.and hf').mono fun h =>
    (comm_identity _ _ h.1 h.2).symm)
  refine ((Gauge.Dom.refl (a := (2*t)⁻¹)).smul
    (a.sub (b.trans (by dominance only)))).trans ?_
  dominance only

lemma fd_ang (f : Shell → E) (y) (g : ℍ[ℝ]) :
    fderiv ℝ f y (0, g) = ∑ i, Axes.coord i g • pd (.inr i) f y := by
  rw [fderiv_eq_sum, Fintype.sum_sum_type]
  have h (j) : Axes.coord (.inl j) ((0, g) : Shell) = 0 := map_zero (Axes.coord j)
  simp only [h, zero_smul, Finset.sum_const_zero, zero_add]; rfl

lemma dang_dom {f : ℋ (Shell → E)} (hx : Ev (x.2 ∈ sphere))
    (h : ∀ j, pd (.inr j) f x ≪₀ a) (i : Fin 3) :
    dang i f x ≪₀ a := by
  simp only [dang, fd_ang]
  exact Gauge.Dom.sum _ (fun j _ => by
    have h1 := compact_dom compact_sphere hx
      (contDiff_angular (n := 0) i).continuous.continuousOn
    simpa only [one_mul] using (h1.clm (Axes.coord j)).smul (h j))

lemma roll_sphere (i : Fin 3) (t) {x : Shell} (hx : x.2 ∈ sphere) :
    (roll i t x).2 ∈ sphere := (roll_mem i t (s := univ) (x := x) ⟨trivial, hx⟩).2

lemma roll_sub_dom (i : Fin 3) {s t : ℋ ℝ}
    {f : ℋ (Shell → E)} (hx : Ev (x.2 ∈ sphere))
    (hf : ∀ q : ℋ ℝ, Ev (CAt 1 f (roll i q x)))
    (h : ∀ (q : ℋ ℝ) j, pd (.inr j) f (roll i q x) ≪₀ a) :
    f (roll i t x) - f (roll i s x) ≪₀ (t-s)*a :=
  Gauge.Dom.mvt_gap (f := fun q => f (roll i q x))
    (fun q _ => ⟨_, (hf q).mono (fun hd => hasDerivAt_roll_comp _ _ _ hd.diff1),
      dang_dom (hx.mono (fun hx => roll_sphere i q hx)) (h q) i⟩)

lemma diff_dom (i : Fin 3) {t : ℋ ℝ}
    {f : ℋ (Shell → E)} (hx : Ev (x.2 ∈ sphere))
    (hf : ∀ q : ℋ ℝ, Ev (CAt 1 f (roll i q x)))
    (h : ∀ (q : ℋ ℝ) j, pd (.inr j) f (roll i q x) ≪₀ a) :
    diffAng t i f x ≪₀ a := by
  have h1 := roll_sub_dom i (s := -t) (t := t) hx hf h
  refine ((Gauge.Dom.refl (a := (2*t)⁻¹)).smul h1).trans ?_
  simp only [sub_neg_eq_add, ← two_mul]; dominance only

/-! ## Equation estimates -/

lemma weights (x : ℋ Shell) :
    Ev (0 ≤ wtA x) ∧ Ev (0 ≤ wtB x) ∧ wtB x ≪₀ wtA x :=
  ⟨Ev.all (Zone.slow_pos _).le, Ev.all (Zone.fast_pos _).le, Gauge.Dom.of_le (by
    evt []
    change ‖Zone.fast x.1‖ ≤ |Zone.slow x.1|
    rw [Real.norm_of_nonneg (Zone.fast_pos _).le]
    exact (Zone.fast_le_slow _).trans (le_abs_self _))⟩

lemma rad_mem_tube {s : ℋ (Set Plane)} (hx : Ev (x ∈ tube s)) : Ev (rad x ∈ tube s) :=
  hx.mono fun h => by rwa [rad_eq h.2]

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Difference stencil applied to a vector field. -/
def slopeJet (h : ℝ) (u : Shell → E) (x : Shell) :=
  fun i : Fin 3 => diffAng h i u x

/-- Envelope hypotheses at a single point. -/
structure Load (m n : ℕ) (p : ℋ (Trial ι κ)) (x : ℋ Shell) (S : ℋ ℝ) : Prop where
  here : ∀ w, Fits m n w → pds w p.v x ≪₀ S
  plus : ∀ w, Fits m n w → ∀ i, pds w p.v (roll i p.h x) ≪₀ S
  minus : ∀ w, Fits m n w → ∀ i, pds w p.v (roll i (-p.h) x) ≪₀ S
  slope : ∀ w, Fits m n w → cost w < m → slopeJet p.h (pds w p.v) x ≪₀ S

variable {p : ℋ (Trial ι κ)} {d : State ι κ} {δ : ℋ ℝ} {r M : ℝ}

namespace Active
variable [DecidableEq ι] [DecidableEq κ]
variable (H : Active l p d δ r M)
include H

lemma load_low (hx : Ev (x ∈ tube p.D.set)) (n : ℕ) :
    Load l n p x 1 := by
  refine ⟨fun _ hw => H.low hx hw.cost,
    fun _ hw _ => H.low (hx.mono (roll_mem _ _)) hw.cost,
    fun _ hw _ => H.low (hx.mono (roll_mem _ _)) hw.cost, ?_⟩
  intro w hw hc
  apply Gauge.Dom.pi
  intro i
  apply diff_dom i (hx.mono fun h => h.2)
  · intro q
    evt [H.regV, hx] with hv hx
    exact (hv _ (roll_mem _ _ hx)).pds w
      (by have := hw.length; exact_mod_cast (by omega : 1+w.length ≤ l+6))
  · intro q j
    exact H.low (hx.mono (roll_mem _ _)) (w := .inr j :: w) (by simpa [planar])

lemma regJet : Ev (COn (l+6 : ℕ) p.jet (tube p.D.set)) :=
  H.regV.mono fun hv _ hx => CAt.pi_iff.mpr fun i =>
    cat_diffAng i _ (hv _ (roll_mem _ _ hx)) (hv _ (roll_mem _ _ hx))

lemma h_dom : p.h ≪₀ 1 :=
  compact_dom isCompact_Icc (H.step.mono fun h => ⟨h.1.le, h.2⟩) continuousOn_id

lemma vReg (hx : Ev (x ∈ tube p.D.set)) (hm : m ≤ l+6) : Ev (CAt m p.v x) :=
  (H.regV.and hx).mono fun h => (h.1 _ h.2).lower (by exact_mod_cast hm)

lemma jet_comm (hx : Ev (x ∈ tube p.D.set))
    (hm : m ≤ l+6) (hs : Load m n p x S) (hw : Fits m n w) :
    pds w p.jet x - slopeJet p.h (pds w p.v) x ≪₀ S := by
  apply Gauge.Dom.pi
  intro i
  have hk := hw.length.trans hm
  refine Gauge.Dom.congr
    (diff_comm i H.h_dom (H.vReg (hx.mono (roll_mem _ _)) hk)
      (H.vReg (hx.mono (roll_mem _ _)) hk) (w := w) ?_) ?_
  · intro u hc hp
    have hu : Fits m n u := ⟨hc.trans_le hw.cost, hp.trans_le hw.planes⟩
    exact ⟨hs.plus u hu i, hs.minus u hu i⟩
  · evt [H.regJet, hx] with hj hx
    rw [Pi.sub_apply, ← pds_apply w ((hj _ hx).lower (by exact_mod_cast hk))]
    rfl

lemma jet_pay (hx : Ev (x ∈ tube p.D.set))
    (hm : m ≤ l+6) (hs : Load m n p x S) (hw : Fits m n w) (hc : cost w < m) :
    pds w p.jet x ≪₀ S := by
  vdom [H.jet_comm hx hm hs hw, hs.slope _ hw hc]

lemma jet_low (hx : Ev (x ∈ tube p.D.set)) (hw : cost w < l) :
    pds w p.jet x ≪₀ 1 :=
  H.jet_pay hx (by omega : l ≤ _) (H.load_low hx (planes w)) ⟨hw.le, le_rfl⟩ hw

lemma climb (hx : Ev (x ∈ tube p.D.set))
    (hm : m ≤ l+4) (hs : Load m n p x S) : Climb l m n x p.v S :=
  ⟨hx.mono (fun h => h.2), by have := H.level; omega,
    by simpa using H.vReg hx (by omega : m+1 ≤ _), hs.here, fun _ => H.low hx⟩

lemma A_le (hx : Ev (x ∈ tube p.D.set)) : wtA x ≪₀ 1 := by
  refine ⟨1 + Real.exp (3*M/2), ?_⟩
  evt [H.end_le, hx] with hm hx
  change ‖Zone.slow x.1‖ ≤ _
  rw [Real.norm_of_nonneg (Zone.slow_pos _).le, abs_one, mul_one]
  exact add_le_add (Zone.fast_le hx.1)
    (Real.exp_le_exp.mpr (by gcongr; exact hx.1.1.2.trans hm))

lemma B_le (hx : Ev (x ∈ tube p.D.set)) : wtB x ≪₀ 1 := (weights x).2.2.trans (H.A_le hx)

lemma cross_f (hx : Ev (x ∈ tube p.D.set)) :
    OB (l+8 : ℕ) (fun z => (p.c z).cross) (rad x, p.v x) (wtB x) ∧
    OB (l+8 : ℕ) (fun z => (p.c z).f) (rad x, p.v x) 1 ∧
    ∃ a : ℝ, 0 < a ∧ Ev (a ≤ (p.medium x).f) :=
  let h := H.tame.bounds _ (rad_mem_tube hx) _ (H.radius hx)
  ⟨h.2.1, h.2.2.2.2⟩

lemma coupling (hx : Ev (x ∈ tube p.D.set)) :
    OB (l+8 : ℕ) (fun z => (p.c z).symbol.2) (rad x, p.v x) (wtB x) :=
  (H.cross_f hx).2.1.qsmul (H.cross_f hx).1

lemma symbol (hx : Ev (x ∈ tube p.D.set)) :
    OB (l+8 : ℕ) (fun z => (p.c z).symbol) (rad x, p.v x) (wtA x) :=
  (H.tame.bounds _ (rad_mem_tube hx) _ (H.radius hx)).1.prodMk
    ((H.coupling hx).mono (weights x).2.2)

lemma sym_dom (hx : Ev (x ∈ tube p.D.set)) : (p.medium x).symbol ≪₀ wtA x :=
  (H.symbol hx).val

lemma cross_dom (hx : Ev (x ∈ tube p.D.set)) : (p.medium x).cross ≪₀ wtB x :=
  (H.cross_f hx).1.val

lemma f_dom (hx : Ev (x ∈ tube p.D.set)) : (p.medium x).f ≪₀ 1 :=
  (H.cross_f hx).2.1.val

end Active

lemma pds_transport {s : Set Shell} {x : Shell} (hx : x ∈ closure (interior s))
    (w : Word) (i) (P D : E →L[ℝ] F)
    {v : Shell → E} (hv : CAt (w.length+1) v x)
    {g g₀ b : Shell → F}
    (hg : CAt w.length g x) (hg₀ : CAt w.length g₀ x) (hb : CAt w.length b x)
    (he : ∀ y ∈ s, P (pd i v y) + D (v y) = g y - g₀ y + b y) :
    P (pd i (pds w v) x) + D (pds w v x) =
      pds w g x - pds w g₀ x + pds w b x := by
  have hv₀ := hv.lower (l := w.length) le_self_add
  have hv₁ := hv.pd i le_rfl
  have hsub : CAt w.length (fun y => g y - g₀ y) x := hg.sub hg₀
  have h : pds w (fun y => P (pd i v y) + D (v y)) x =
      pds w (fun y => g y - g₀ y + b y) x :=
    pds_eq_boundary hx (by filter_upwards [self_mem_nhdsWithin] with y hy using he y hy)
      _ ((hv₁.clm P).add (hv₀.clm D)) (hsub.add hb)
  rw [pds_add w (hv₁.clm P) (hv₀.clm D), pds_clm _ _ hv₁, pds_clm _ _ hv₀,
    pds_add _ hsub hb, pds_sub _ hg hg₀, pds_pd _ _ hv] at h
  exact h

namespace Active
open Extensions
variable [DecidableEq ι] [DecidableEq κ]
variable (H : Active l p d δ r M)
include H

/-- Residual in one commuted equation. Abstract over which characteristic
family: derivative direction (`e`), block selector `P`, damping
`D`, angular action `B` on a symbol. Used in `errorA` and `errorB`. -/
lemma block (hx : Ev (x ∈ tube p.D.set))
    (hm : m ≤ l+4) (hs : Load m n p x S) (hδ : δ ≪₀ S) (hw : Fits m n w)
    (e : Edge) (P D : State ι κ →L[ℝ] F)
    (hP : ∀ v : Section ι κ, ∀ y, P (pd e.idx v y) = P ((du v y).1, (dy v y).2))
    {B : E → Jet ι κ → F} (hB : Bi B)
    (sym : Coeff ι κ → E)
    (sym_eq : ∀ c J, P (Coeff.rhs c J) = P c.src + B (sym c) J)
    (hU : OB (l+8 : ℕ) (fun z => sym (p.c z)) (rad x, p.v x) a)
    (hg : ∀ z : ℋ (State ι κ), Ev (‖z‖ ≤ r) →
      OB (l+8 : ℕ) (fun y => P (p.c y).src + D y.2) (rad x, z) a)
    (hk : OB (l+8 : ℕ) (fun y => P (p.c (y, 0)).src) (rad x) (a*δ)) :
    P (pd e.idx (pds w p.v) x) + D (pds w p.v x) -
      B (sym (p.medium x)) (slopeJet p.h (pds w p.v) x) ≪₀ a*S := by
  let U : ℋ (Shell × State ι κ → E) := fun z => sym (p.c z)
  let g : ℋ (Shell × State ι κ → F) := fun z => P (p.c z).src + D z.2
  have he : Ev (∀ y ∈ wide p.D.set, P (pd e.idx p.v y) + D (p.v y) =
      g (rad y, p.v y) - (1-p.t) • g (rad y, 0) + B (U (rad y, p.v y)) (p.jet y)) := by
    evt [H.sol] with sol
    intro y hy
    rw [hP, sol.eqn y hy, Trial.rhs, map_sub, map_smul, sym_eq]
    simp only [Trial.medium, g, U, map_zero, add_zero]
    abel
  have hcl := H.climb hx hm hs
  have hmn : (m : ℕ∞) ≤ (l+8 : ℕ) := by exact_mod_cast (by omega : m ≤ l+8)
  have hmn' : m ≤ l+6 := by omega
  have hl : (w.length : ℕ∞) ≤ m := by exact_mod_cast hw.length
  let u : ℋ (Shell → E) := fun y => U (rad y, p.v y)
  let f : ℋ (Shell → F) := fun y => g (rad y, p.v y)
  let f₀ : ℋ (Shell → F) := fun y => (1-p.t) • g (rad y, 0)
  -- Components in the commuted equation are sufficiently regular.
  have hreg : Ev (CAt m u x ∧ CAt m f x ∧ CAt m p.jet x) := by
    evt [hx, H.regJet, hcl.reg, hcl.nz, (hU.lower hmn).uc.ev_nat,
      ((hg _ (H.radius hx)).lower hmn).uc.ev_nat] with hx hj hv hn hu hg
    have hp : CAt m (fun y => (rad y, p.v y)) x :=
      (contDiffAt_rad hn).prodMk (hv.lower le_self_add)
    exact ⟨(hu.comp x hp :), (hg.comp x hp :), (hj _ hx).lower (by exact_mod_cast hmn')⟩
  -- Forcing: source itself, then homotopy correction.
  have h0 : OB m (fun y => g (y, 0)) (rad x) (a*S) := by
    simp only [g, map_zero, add_zero]
    exact (hk.lower hmn).mono (by dominance only [hδ])
  have h₁ : pds w f x ≪₀ a*S :=
    hcl.source hw (H.radius hx) (fun _ hr =>
      (hg _ hr).lower (by exact_mod_cast (by omega : m+1 ≤ l+8))) h0
  have ha := (Gauge.Dom.const 1).sub H.amp
  have hb := h0.comp (drift_rad hcl.unit _).fits_one
  have hf₀ : OB m f₀ x (a*S) := (Gauge.Sym.const ha).qsmul hb
  have h₂ := hf₀.bound_one w hl
  -- Commutators with coefficients, then angular differences.
  have h₃ := hB.comm hcl.cap (hreg.mono fun h => h.1) (hreg.mono fun h => h.2.2)
    (fun _ hu => hcl.coeff hu (hU.lower hmn))
    (fun _ => H.jet_pay hx hmn' hs) (fun _ => H.jet_low hx) hw
  have h₄ := hB.dom (show u x ≪₀ a from hU.val) (H.jet_comm hx hmn' hs hw)
  apply (((h₁.sub h₂).add h₃).add h₄).congr
  evt [hreg, hcl.reg, hf₀.uc.ev_nat, hx, H.thick, he] with hr hv hg hx hd he
  have ht := pds_transport (hd.dense_wide (tube_wide _ hx)) w e.idx P D
    (hv.lower (add_le_add hl le_rfl))
    (hr.2.1.lower hl) (hg.lower hl)
    (hB.cAt (hr.1.lower hl) (hr.2.2.lower hl)) he
  rw [ht, hB.subR]
  change _ = _ - B (u x) _
  abel

lemma errorA (hx : Ev (x ∈ tube p.D.set))
    (hm : m ≤ l+4) (hs : Load m n p x S) (hδ : δ ≪₀ S) (hw : Fits m n w) :
    (du (pds w p.v) x).1 + d.1 * (pds w p.v x).1 -
      actA (p.medium x).symbol (slopeJet p.h (pds w p.v) x) ≪₀ wtA x*S := by
  let P := ContinuousLinearMap.fst ℝ (Vec ι) (Vec κ)
  let D := (ContinuousLinearMap.mul ℝ (Vec ι) d.1).comp P
  exact H.block hx hm hs hδ hw Edge.first P D (fun _ _ => rfl)
    bi_actA Coeff.symbol Coeff.rhs_fst (H.symbol hx)
    (fun z hz => (H.tame.bounds _ (rad_mem_tube hx) z hz).2.2.1)
    (H.tame.small _ (rad_mem_tube hx)).1

lemma errorB (hx : Ev (x ∈ tube p.D.set))
    (hm : m ≤ l+4) (hs : Load m n p x S) (hδ : δ ≪₀ S) (hw : Fits m n w) :
    (dy (pds w p.v) x).2 + d.2 * (pds w p.v x).2 -
      actB (p.medium x).cross (slopeJet p.h (pds w p.v) x) ≪₀ wtB x*S := by
  let P := ContinuousLinearMap.snd ℝ (Vec ι) (Vec κ)
  let D := (ContinuousLinearMap.mul ℝ (Vec κ) d.2).comp P
  exact H.block hx hm hs hδ hw Edge.second P D (fun _ _ => rfl)
    bi_actB Coeff.cross Coeff.rhs_snd (H.cross_f hx).1
    (fun z hz => (H.tame.bounds _ (rad_mem_tube hx) z hz).2.2.2.1)
    (H.tame.small _ (rad_mem_tube hx)).2

lemma du_post (hx : Ev (x ∈ tube p.D.set))
    (hm : m ≤ l+4) (hs : Load m n p x S) (hδ : δ ≪₀ S)
    (hw : Fits m n w) (hc : cost w < m) :
    (du (pds w p.v) x).1 + d.1 * (pds w p.v x).1 ≪₀ wtA x*S :=
  ((H.errorA hx hm hs hδ hw).add
    (bi_actA.dom (H.sym_dom hx) (hs.slope w hw hc))).congr (Ev.all (sub_add_cancel ..))

lemma dy_post (hx : Ev (x ∈ tube p.D.set))
    (hm : m ≤ l+4) (hs : Load m n p x S) (hδ : δ ≪₀ S)
    (hw : Fits m n w) (hc : cost w < m) :
    (dy (pds w p.v) x).2 + d.2 * (pds w p.v x).2 ≪₀ wtB x*S :=
  ((H.errorB hx hm hs hδ hw).add
    (bi_actB.dom (H.cross_dom hx) (hs.slope w hw hc))).congr (Ev.all (sub_add_cancel ..))

omit H in
private lemma dy_eval {v : Shell → E} {f : Shell × E → F} {x : Shell}
    (hx : x.2 ≠ 0) (hv : CAt 1 v x) (hf : CAt 1 f (rad x, v x)) :
    fderiv ℝ f (rad x, v x) (((0, 1), 0), dy v x) =
      dy (fun y => f (rad y, v y)) x := by
  have hr : HasDerivAt (fun y => rad ((x.1.1, y), x.2)) ((0, 1), 0) x.1.2 :=
    ((hasDerivAt_pair_right x.1.1 x.1.2).prodMk (hasDerivAt_const _ (rad x).2) :)
  have hg : CAt 1 (fun y => f (rad y, v y)) x :=
    hf.comp x ((contDiffAt_rad hx).prodMk hv)
  exact (hf.diff1.along_path (hr.prodMk (hasDerivAt_y hv.diff1)) rfl).unique
    (hasDerivAt_y hg.diff1 :)

lemma f_y (hx : Ev (x ∈ tube p.D.set)) :
    dy (fun y => (p.medium y).f) x ≪₀ wtB x := by
  have hl := H.level
  have hy : dy p.v x ≪₀ 1 := H.low hx (w := [Edge.second.idx])
    ((by decide : cost [Edge.second.idx] ≤ 8).trans hl)
  have hd := H.dy_post hx (Nat.le_add_right ..) (H.load_low hx 0)
    H.small.cv.dom Fits.nil ((by decide : cost [] < 8).trans_le hl)
  simp only [pds_nil, mul_one] at hd
  apply (H.tame.f_y (rad x) (rad_mem_tube hx) (p.v x) (H.radius hx) _ hy hd).congr
  evt [hx, H.vReg hx (m := 1) (by omega),
    (H.cross_f hx).2.1.uc.ev_one (by exact_mod_cast (by omega : 1 ≤ l+8))] with hx hv hf
  exact dy_eval (tube_wide _ hx).2 hv hf

lemma symbol_pd (hx : Ev (x ∈ tube p.D.set)) (j : Letters (Fin 4)) :
    pd j (fun y => (p.medium y).symbol) x ≪₀ wtA x := by
  have hl := H.level
  have hc : cost [j] ≤ l := (cost_le _).trans (by simpa using Nat.le_trans (by decide : 2 ≤ 8) hl)
  have hw : Fits l (planes [j]) [j] := ⟨hc, le_rfl⟩
  have h := (H.climb hx (Nat.le_add_right ..) (H.load_low hx _)).coeff hw
    ((H.symbol hx).lower (by simp)) 1 Gauge.Dom.refl (fun _ => Gauge.Dom.refl)
  simp only [mul_one] at h
  exact h

end Active

def back (h : ℝ) (i : Fin 3) (f : Shell → E) (y : Shell) :=
  h⁻¹ • (f y - f (roll i (-h) y))

lemma Active.back_symbol [DecidableEq ι] [DecidableEq κ] (H : Active l p d δ r M)
    (hx : Ev (x ∈ tube p.D.set)) (i : Fin 3) :
    back p.h i (fun y => (p.medium y).symbol) x ≪₀ wtA x := by
  let f : ℋ (Shell → Symbol ι κ) := fun y => (p.medium y).symbol
  have hy (q : ℋ ℝ) := hx.mono (roll_mem i q)
  have hc (q : ℋ ℝ) : Ev (CAt 1 f (roll i q x)) := by
    evt [H.regM, hy q] with hm hy
    exact CAt.chain contDiff_symbol.contDiffAt
      ((hm _ hy).lower (by exact_mod_cast (by omega : 1 ≤ l+6)))
  have hd := roll_sub_dom i (s := -p.h) (t := 0)
    (hx.mono fun h => h.2) hc (a := wtA x)
    (fun q j => H.symbol_pd (hy q) (.inr j))
  simp only [roll_zero, zero_sub, neg_neg] at hd
  refine ((Gauge.Dom.refl (a := p.h⁻¹)).smul hd).trans ?_
  dominance only

/-! ## Incoming traces -/

namespace Active
variable [DecidableEq ι] [DecidableEq κ]
variable (H : Active l p d δ r M)
include H

lemma incoming (e : Edge) (hx : Ev (x ∈ e.face p.D))
    (P : State ι κ →L[ℝ] F) {b : ℋ (Shell → F)}
    (hb : ∀ y : ℋ Shell, Ev (y ∈ e.face p.D) → OB (l+8) b y δ)
    (he : Ev (∀ y ∈ wide p.D.set, e.here y.1 = e.start p.D y.1 →
      P (p.v y) = p.t • b (rad y)))
    (hw : Fits (l+4) n w)
    (hδ : δ ≪₀ S)
    (hr : 0 < n → ∀ u, Fits (l+2) (n-1) u →
      P (pd e.idx (pds u p.v) x) ≪₀ S) :
    P (pds w p.v x) ≪₀ S := by
  have hv := H.vReg (hx.mono fun h => h.1) (hw.length.trans (by omega))
  let f : ℋ (Shell → F) := fun y => P (p.v y)
  have hf : Ev (CAt w.length f x) := hv.mono fun h => h.clm P
  let g : ℋ (Shell → F) := fun y => p.t • b (rad y)
  have hg : OB w.length g x δ := by
    have hy : Ev (rad x ∈ e.face p.D) := by evt [hx]; rwa [rad_eq hx.1.2]
    have hl : (w.length : ℕ∞) ≤ (l : ℕ∞)+8 :=
      by exact_mod_cast hw.length.trans (by omega : l+4 ≤ l+8)
    exact (Gauge.Sym.const H.amp).qsmul (((hb _ hy).lower hl).comp
      (drift_rad (hx.mono fun h => h.1.2) _).fits_one)
  refine Gauge.Dom.congr ?_ (hv.mono fun h => pds_clm P w h)
  refine e.trace (hx.mono fun h => h.2) w hf (hg.mono hδ) ?_ ?_
  · evt [he, H.thick, hx] with he hd hx
    exact ⟨_, hd.dense_wide (tube_wide _ hx.1), fun y hy => he _
      ⟨e.project_mem hy.1, by simpa [Edge.project] using hy.2⟩ (e.here_project y)⟩
  intro u hl hpl
  have hc := hw.cost; have hp := hw.planes
  apply (hr (by omega) u ⟨by unfold cost at *; omega, by omega⟩).congr
  evt [hv]
  exact (pds_clm P (e.idx :: u) (by rw [List.length_cons, hl]; exact hv)).symm

lemma incomingA (hx : Ev (x ∈ Edge.first.face p.D))
    (hw : Fits (l+4) n w) (hδ : δ ≪₀ S)
    (hs : 0 < n → Load (l+3) (n-1) p x S) :
    (pds w p.v x).1 ≪₀ S := by
  refine H.incoming Edge.first hx (ContinuousLinearMap.fst ..) H.left
    (H.sol.mono fun h => h.fst) hw hδ (fun hn u hu => ?_)
  have hv := hu.mono (Nat.le_add_right (l+2) 1) le_rfl
  have hx' := hx.mono fun h => h.1
  have hd := H.du_post hx' (by omega) (hs hn) hδ hv (Nat.lt_succ_of_le hu.cost)
  have hb := (Gauge.Dom.const d.1).mul ((hs hn).here _ hv).qfst
  simp only [one_mul] at hb
  exact ((hd.trans ((H.A_le hx').qunitmul Gauge.Dom.refl)).sub hb).congr
    (Ev.all (add_sub_cancel_right ..))

lemma incomingB (hx : Ev (x ∈ Edge.second.face p.D))
    (hw : Fits (l+4) n w) (hδ : δ ≪₀ S)
    (hs : 0 < n → Load (l+3) (n-1) p x S) :
    (pds w p.v x).2 ≪₀ S := by
  refine H.incoming Edge.second hx (ContinuousLinearMap.snd ..) H.base
    (H.sol.mono fun h => h.snd) hw hδ (fun hn u hu => ?_)
  have hv := hu.mono (Nat.le_add_right (l+2) 1) le_rfl
  have hx' := hx.mono fun h => h.1
  have hd := H.dy_post hx' (by omega) (hs hn) hδ hv (Nat.lt_succ_of_le hu.cost)
  have hb := (Gauge.Dom.const d.2).mul ((hs hn).here _ hv).qsnd
  simp only [one_mul] at hb
  exact ((hd.trans ((H.B_le hx').qunitmul Gauge.Dom.refl)).sub hb).congr
    (Ev.all (add_sub_cancel_right ..))

end Active

/-! ## Principal terms and summation by parts -/

section
variable (c : Medium ι κ) (h : ℝ) (u : Section ι κ)

def edgeBand (i : Fin 3) (y : Shell) :=
  band i (c y).symbol (u y) (u (roll i h y))

/-- Cost from angular summation by parts with variable coefficients. Only needs
the low-order bound in `back_symbol`. -/
def toll (y : Shell) :=
  ∑ i, band i (back h i (fun x => (c x).symbol) y) (u y) (u (roll i (-h) y))

private lemma summation (y : Shell) :
    ∑ i, 2 * band i (c y).symbol (u y) (slopeJet h u y i) =
    (∑ i, back h i (edgeBand c h u i) y) - toll c h u y := by
  rw [toll, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have e : roll i h (roll i (-h) y) = y := by
    simp [roll, mul_assoc, ← turn_add]
  simp only [slopeJet, diffAng, back, edgeBand, e]
  rw [band_comm i (c (roll i (-h) y)).symbol]
  simp only [band, (bi_half i).smulL, (bi_half i).smulR, (bi_half i).subL, (bi_half i).subR,
    Prod.smul_fst, Prod.fst_sub, dotProduct_smul, smul_dotProduct,
    dotProduct_sub, sub_dotProduct, smul_eq_mul]
  ring

def principalA (y : Shell) :=
  2 * ((u y).1 ⬝ᵥ actA (c y).symbol (slopeJet h u y))

def principalB (y : Shell) :=
  (c y).f * (2 * ((u y).2 ⬝ᵥ actB (c y).cross (slopeJet h u y)))

def refund (y : Shell) :=
  ∑ i, back h i (edgeBand c h u i) y

lemma refund_eq (y : Shell) :
    refund c h u y = principalA c h u y + principalB c h u y + toll c h u y := by
  rw [← sub_eq_iff_eq_add, refund, ← summation, ← Finset.mul_sum, band_sum]
  unfold principalA principalB; ring

lemma friction_pos {a : Vec ι} (ha : 0 ≤ a) (x : Vec ι) : 0 ≤ x ⬝ᵥ (a * x) :=
  Finset.sum_nonneg fun i _ => by
    change 0 ≤ x i * (a i * x i)
    rw [mul_left_comm]
    exact mul_nonneg (ha i) (mul_self_nonneg _)

end

/-- Zeroing the second component so only the shift contributes to the band form. -/
def onlyA (u : Section ι κ) : Section ι κ := fun y => ((u y).1, 0)

lemma cat_onlyA {k : ℕ∞} {u : Section ι κ} {y : Shell} (hu : CAt k u y) :
    CAt k (onlyA u) y := hu.fst.prodMk (CAt.const _)

lemma slope_onlyA (h : ℝ) (u : Section ι κ) (y : Shell) :
    slopeJet h (onlyA u) y = fun i => ((slopeJet h u y i).1, 0) := by
  funext i
  exact Prod.ext rfl (by simp [slopeJet, diffAng, onlyA])

omit [Fintype ι] in
lemma act_onlyA (a : Symbol ι κ) (b : Jet ι κ) :
    actA a (fun i => ((b i).1, 0)) =
    actA a b - actA (0, a.2) (fun i => (0, (b i).2)) := by
  rw [eq_sub_iff_add_eq, actA, actA, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by funext j; simp [partA])

/-! ## Point bounds -/

/-- Two-budget estimate on blocks of a vector, separately. -/
structure Sized (v : ℋ (State ι κ)) (A B : ℋ ℝ) : Prop where
  left : v.1 ≪₀ A
  right : v.2 ≪₀ B

/-- Two-budget point hypothesis for a level of the energy. -/
structure Packet (m n : ℕ) (p : ℋ (Trial ι κ)) (x : ℋ Shell) (δ A B : ℋ ℝ) : Prop where
  na : Ev (0 ≤ A)
  nb : Ev (0 ≤ B)
  small : δ ≪₀ A
  here : ∀ w, Fits m n w → Sized (pds w p.v x) A B
  plus : ∀ w, Fits m n w → ∀ i, Sized (pds w p.v (roll i p.h x)) A B
  minus : ∀ w, Fits m n w → ∀ i, Sized (pds w p.v (roll i (-p.h) x)) A B
  slope : ∀ w, Fits m n w → cost w < m → ∀ i, Sized (diffAng p.h i (pds w p.v) x) A B

variable {A B A' B' : ℋ ℝ}

lemma Sized.total {v : ℋ (State ι κ)} (h : Sized v A B)
    (ha : A ≪₀ S) (hb : B ≪₀ S) : v ≪₀ S :=
  (h.left.trans ha).prodMk (h.right.trans hb)

lemma Packet.load_of (h : Packet m n p x δ A B)
    (ha : A ≪₀ S) (hb : B ≪₀ S) : Load m n p x S :=
  ⟨fun w hw => (h.here w hw).total ha hb,
   fun w hw i => (h.plus w hw i).total ha hb,
   fun w hw i => (h.minus w hw i).total ha hb,
   fun w hw hc => Gauge.Dom.pi fun i => (h.slope w hw hc i).total ha hb⟩

lemma Packet.load (h : Packet m n p x δ A B) : Load m n p x (A+B) :=
  h.load_of (by dominance only [h.na, h.nb]) (by dominance only [h.na, h.nb])

lemma Packet.funds (h : Packet m n p x δ A B) : δ ≪₀ A+B := by dominance only [h.na, h.nb, h.small]

namespace Active
variable [DecidableEq ι] [DecidableEq κ]
variable (H : Active l p d δ r M)
include H

lemma reg₁ (hw : cost w ≤ l+4) :
    Ev (COn 1 (pds w p.v) (tube p.D.set)) :=
  H.regV.mono fun h _ hx => (h _ hx).pds w (by
    have := length_le_cost w; exact_mod_cast (by omega : 1+w.length ≤ l+6))

lemma reg₂ : Ev (COn 1 p.medium (tube p.D.set)) :=
  H.regM.mono fun h _ hx => (h _ hx).lower (by exact_mod_cast (by omega : 1 ≤ l+6))

lemma toll_dom (hx : Ev (x ∈ tube p.D.set)) {u : ℋ (Section ι κ)}
    (na : Ev (0 ≤ A)) (nb : Ev (0 ≤ B)) (h : Sized (u x) A B)
    (hm : ∀ i, Sized (u (roll i (-p.h) x)) A B) :
    toll p.medium p.h u x ≪₀ A * (wtA x * (A+B)) := by
  have hl : A ≪₀ A+B := by dominance only [na, nb]
  have hr : B ≪₀ A+B := by dominance only [na, nb]
  exact Gauge.Dom.sum _ fun i _ =>
    dom_band i (H.back_symbol hx i) (h.total hl hr) ((hm i).total hl hr)
      h.left (hm i).left

section
variable (hx : Ev (x ∈ tube p.D.set))
    (hm : m ≤ l+4) (h : Packet m n p x δ A B) (hw : Fits m n w)
include hx hm h hw

lemma spendA :
    Upper (du (powerA (pds w p.v)) x - principalA p.medium p.h (pds w p.v) x)
      (A * (wtA x * (A+B))) := by
  refine Upper.of_dom ((Gauge.Dom.const 2).qunitmul
    (bi_dot.dom (h.here _ hw).left (H.errorA hx hm h.load h.funds hw))) ?_
  have hd := H.tame.d_nonneg
  evt [hx, H.reg₁ (hw.cost.trans hm)] with hx hu
  rw [du_powerA (hu _ hx), principalA, ← mul_sub, dotProduct_sub, dotProduct_add]
  refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) (by norm_num)
  exact le_add_of_nonneg_right (friction_pos hd.1 _)

lemma spendB :
    Upper (dy (powerB p.medium (pds w p.v)) x - principalB p.medium p.h (pds w p.v) x)
      (B * (wtB x * (A+B))) := by
  have hb := (h.here _ hw).right
  have hd := H.tame.d_nonneg
  obtain ⟨r, pos, hf⟩ := (H.cross_f hx).2.2
  have variation := (H.f_y hx).mul_real (dom_squares hb)
  have err := (H.f_dom hx).qunitmul ((Gauge.Dom.const 2).qunitmul
    (bi_dot.dom hb (H.errorB hx hm h.load h.funds hw)))
  refine Upper.of_dom ((variation.trans (by dominance only [h.na, h.nb])).add err) ?_
  evt [hx, H.reg₁ (hw.cost.trans hm), H.reg₂, hf] with hx hu hc hf
  rw [dy_powerB (hc _ hx) (hu _ hx), principalB, add_sub_assoc, ← mul_sub, ← mul_sub,
    dotProduct_sub, dotProduct_add]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (pos.le.trans hf))
  refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) (by norm_num)
  exact le_add_of_nonneg_right (friction_pos hd.2 _)

end

lemma spend_high (hx : Ev (x ∈ tube p.D.set))
    (h : Packet (l+4) n p x δ A B) (hw : Fits (l+4) n w) :
    Upper (du (powerA (pds w p.v)) x + dy (powerB p.medium (pds w p.v)) x -
        refund p.medium p.h (pds w p.v) x)
      (wtA x * A * (A+B) + wtB x * B^2) := by
  have ha := (H.spendA hx le_rfl h hw).add_dom
    (H.toll_dom hx h.na h.nb (h.here _ hw) (h.minus _ hw)).neg
  have hb := H.spendB hx le_rfl h hw
  refine ((ha.trans ?_).add (hb.trans ?_)).congr ?_
  · dominance only [h.na, h.nb, weights x]
  · dominance only [h.na, h.nb, weights x]
  · evt []; rw [refund_eq]; abel

lemma spend_lowA (hx : Ev (x ∈ tube p.D.set))
    (h : Packet (l+3) n p x δ A B) (hw : Fits (l+3) n w)
    (hi : Packet (l+4) n p x δ A' B') :
    Upper (du (powerA (pds w p.v)) x - refund p.medium p.h (onlyA (pds w p.v)) x)
      (wtA x * (A^2+B^2) + wtB x * B'^2) := by
  let u : ℋ (Section ι κ) := pds w p.v
  have ha := (H.spendA hx (by omega) h hw).add_dom
    (H.toll_dom hx (u := onlyA u) h.na h.nb ⟨(h.here _ hw).left, .zero⟩
      (fun i => ⟨(h.minus _ hw i).left, .zero⟩)).neg
  -- Pay the remaining cross term using B' of the high packet.
  have hv : Fits (l+4) n w := hw.mono (by omega) le_rfl
  have hp : ((0 : Fin 3 → ℝ), (p.medium x).symbol.2) ≪₀ wtB x :=
    Gauge.Dom.prodMk Gauge.Dom.zero ((H.coupling hx).val :)
  have hs : (fun i => ((0 : Vec ι), (slopeJet p.h u x i).2)) ≪₀ B' :=
    Gauge.Dom.pi fun i => Gauge.Dom.prodMk Gauge.Dom.zero
      (hi.slope _ hv (Nat.lt_succ_of_le hw.cost) i).right
  have cross := (Gauge.Dom.const 2).qunitmul
    (bi_dot.dom (h.here _ hw).left (bi_actA.dom hp hs))
  refine ((ha.trans ?_).add_dom (cross.trans ?_)).congr ?_
  · dominance only [h.na, h.nb, weights x]
  · dominance only [weights x]
  · evt []
    dsimp only [u]
    rw [refund_eq, principalA, principalA, slope_onlyA, act_onlyA, dotProduct_sub, mul_sub]
    simp only [principalB, onlyA, zero_dotProduct, mul_zero, add_zero]
    abel

lemma spend_lowB (hx : Ev (x ∈ tube p.D.set))
    (h : Packet (l+3) n p x δ A B) (hw : Fits (l+3) n w)
    (hi : Packet (l+4) n p x δ A' B') (hn : A ≪₀ A') :
    Upper (dy (powerB p.medium (pds w p.v)) x) (wtB x * (A'^2+B^2)) := by
  have hcost := H.spendB hx (by omega) h hw
  -- The whole principal term is a cross term in this direction; use A'.
  have hv : Fits (l+4) n w := hw.mono (by omega) le_rfl
  let u : ℋ (Section ι κ) := pds w p.v
  have hs : (fun i => ((slopeJet p.h u x i).1, (0 : Vec κ))) ≪₀ A' :=
    Gauge.Dom.pi fun i =>
      (hi.slope _ hv (Nat.lt_succ_of_le hw.cost) i).left.prodMk Gauge.Dom.zero
  have hb := (h.here _ hw).right
  have he : principalB p.medium p.h u x ≪₀ B * (wtB x * A') :=
    ((H.f_dom hx).qunitmul ((Gauge.Dom.const 2).qunitmul
      (bi_dot.dom hb (bi_actB.dom (H.cross_dom hx) hs))) :)
  refine ((hcost.trans ?_).add_dom (he.trans ?_)).congr (Ev.all (sub_add_cancel ..))
  · dominance only [hn]
  · dominance only

end Active

/-! ## Angular cancellation -/

open MeasureTheory

section
variable {s : Set Plane} {z : Plane}

omit [NormedSpace ℝ E] in
lemma avg_roll_cont {f : Shell → E} (hf : ContinuousOn f (tube s))
    (i : Fin 3) (t : ℝ) :
    ContinuousOn (fun y => f (roll i t y)) (tube s) :=
  hf.comp (rot i t).continuous.continuousOn (fun _ => roll_mem i t)

lemma back_cont {f : Shell → ℝ} (hf : ContinuousOn f (tube s))
    (i : Fin 3) (h : ℝ) :
    ContinuousOn (back h i f) (tube s) :=
  continuousOn_const.mul (hf.sub (avg_roll_cont hf i _))

lemma avg_back {f : Shell → ℝ} (hf : ContinuousOn f (tube s))
    (i : Fin 3) (h : ℝ) (hz : z ∈ s) :
    avg (back h i f) z = 0 := by
  unfold avg back
  rw [integral_smul, integral_sub (int_slice hf hz) (int_slice (avg_roll_cont hf i _) hz)]
  change _ • (avg f z - avg (fun y => f (roll i (-h) y)) z) = 0
  rw [avg_roll, sub_self, smul_zero]

variable {c : Medium ι κ} {u : Section ι κ} {h : ℝ}

lemma con_A (hu : COn 1 u (tube s)) : COn 1 (powerA u) (tube s) :=
  fun _ hx => reg_powerA (hu _ hx)

lemma con_B (hc : COn 1 c (tube s)) (hu : COn 1 u (tube s)) :
    COn 1 (powerB c u) (tube s) :=
  fun _ hx => reg_powerB (hc _ hx) (hu _ hx)

lemma edge_cont (hc : COn 1 c (tube s)) (hu : COn 1 u (tube s)) (i : Fin 3) :
    ContinuousOn (edgeBand c h u i) (tube s) := by
  apply COn.continuousOn (k := 1)
  intro y hy
  exact reg_band i (CAt.chain contDiff_symbol.contDiffAt (hc y hy)) (hu y hy)
    (CAt.chain (hu _ (roll_mem i h hy)) (rot i h).contDiff.contDiffAt)

lemma avg_less_refund (hc : COn 1 c (tube s)) (hu : COn 1 u (tube s))
    (hz : z ∈ s) {f : Shell → ℝ} (hf : ContinuousOn f (tube s)) :
    avg (fun y => f y - refund c h u y) z = avg f z := by
  have ht (i) := int_slice (back_cont (edge_cont (h := h) hc hu i) i h) hz
  unfold avg refund
  rw [integral_sub (int_slice hf hz) (integrable_finsetSum _ fun i _ => ht i),
    integral_finsetSum _ (fun i _ => ht i), Finset.sum_eq_zero, sub_zero]
  exact fun i _ => avg_back (edge_cont hc hu i) _ _ hz

lemma avg_high (hc : COn 1 c (tube s)) (hu : COn 1 u (tube s)) (hz : z ∈ s) :
    avg (fun y => du (powerA u) y + dy (powerB c u) y - refund c h u y) z =
      dp (avg (powerA u)) z + dq (avg (powerB c u)) z := by
  have a := cont_du (con_A hu)
  have b := cont_dy (con_B hc hu)
  refine (avg_less_refund hc hu hz (a.add b)).trans ?_
  rw [dp_avg (con_A hu) hz, dq_avg (con_B hc hu) hz]
  exact integral_add (int_slice a hz) (int_slice b hz)

lemma avg_low (hc : COn 1 c (tube s)) (hu : COn 1 u (tube s)) (hz : z ∈ s) :
    avg (fun y => du (powerA u) y - refund c h (onlyA u) y) z = dp (avg (powerA u)) z :=
  (avg_less_refund hc (fun _ hx => cat_onlyA (hu _ hx)) hz (cont_du (con_A hu))).trans
    (dp_avg (con_A hu) hz).symm

end

end

/-! ## Nonstandard wrapper for the planar estimate -/

open Set Filter

namespace Upper

variable {x y a b : ℋ ℝ}

lemma sum {ι : Type} (s : Finset ι) {f : ℋ (ι → ℝ)}
    (h : ∀ i ∈ s, Upper (f i) a) : Upper (∑ i ∈ s, f i) a :=
  of_dom (Gauge.Dom.sum s h) (Ev.all (Finset.sum_le_sum fun _ _ => le_max_left ..))

lemma uniform {ι : Type} [Nonempty ι] {p : ℋ (ι → Prop)} {f g : ℋ (ι → ℝ)}
    (h : ∀ i : ℋ ι, Ev (p i) → Upper (f i) (g i) ∧ Ev (0 ≤ g i)) :
    ∀ᶠ K in atTop, Ev (∀ i, p i → f i ≤ K * g i) := by
  obtain ⟨C, _, hh⟩ := Gauge.Dom.uniform_ordinary (p := p) (x := fun i => max (f i) 0) (a := g)
    (fun i hi => (h i hi).1)
  filter_upwards [eventually_ge_atTop C] with K hK
  refine Ev.forall_imp.mpr fun i hi => ?_
  evt [hh, hi, (h i hi).2] with hh hi hn
  specialize hh i hi
  rw [abs_of_nonneg hn] at hh
  exact (le_max_left ..).trans ((le_abs_self _).trans (hh.trans
    (mul_le_mul_of_nonneg_right hK hn)))

open Real

lemma young {s t : ℋ ℝ} (ha : Ev (0 ≤ a)) (hb : Ev (0 ≤ b))
    (hs : Ev (0 ≤ s)) (ht : Ev (0 ≤ t)) (h₁ : s ≪₀ 1)
    (h : Upper x (s * √a * (√a + √b) + t*b)) :
    Upper (x - (a+b)/8) (s*a + t*b) := by
  by_cases he : Ev (x ≤ (a+b)/8)
  · exact of_dom Gauge.Dom.zero (he.mono fun h => sub_nonpos.mpr h)
  have he' := Ev.not_iff.mpr he
  have hd : b ≪₀ s * √a * (√a + √b) + t*b := by
    apply Gauge.Dom.trans _ h
    refine ⟨8, ?_⟩
    evt [ha, hb, he']; vprice
  refine trans (of_dom h ?_) ?_
  · evt [ha, hb]; vprice
  · dominance only [ha, hb, hs, ht, h₁, hd]

end Upper

namespace Zone

structure UPair (D : ℋ Zone) (a b : ℋ (Plane → ℝ)) (δ : ℋ ℝ) : Prop where
  smoothP : Ev (COn 1 a D.set)
  smoothQ : Ev (COn 1 b D.set)
  nnP : ∀ z : ℋ Plane, Ev (z ∈ D.set) → Ev (0 ≤ a z)
  nnQ : ∀ z : ℋ Plane, Ev (z ∈ D.set) → Ev (0 ≤ b z)
  initP : ∀ z : ℋ Plane, Ev (z ∈ D.set ∧ z.1 = D.start z.2) → a z ≪₀ δ^2
  initQ : ∀ z : ℋ Plane, Ev (z ∈ D.set ∧ z.2 = D.start z.1) → b z ≪₀ δ^2

variable {D : ℋ Zone} {a b c d : ℋ (Plane → ℝ)} {δ : ℋ ℝ}

lemma UPair.uniform (h : UPair D a b δ) :
    ∀ᶠ K in atTop, Ev (D.Pair a b (K * δ^2)) := by
  have hp := Upper.uniform (f := a) (g := fun _ => δ^2)
    (p := fun z => z ∈ D.set ∧ z.1 = D.start z.2) (fun z hz =>
      ⟨Upper.of_dom (h.initP z hz) (Ev.all le_rfl), Ev.all (sq_nonneg _)⟩)
  have hq := Upper.uniform (f := b) (g := fun _ => δ^2)
    (p := fun z => z ∈ D.set ∧ z.2 = D.start z.1) (fun z hz =>
      ⟨Upper.of_dom (h.initQ z hz) (Ev.all le_rfl), Ev.all (sq_nonneg _)⟩)
  have hnp : Ev (∀ z ∈ D.set, 0 ≤ a z) :=
    Ev.forall_imp.mpr h.nnP
  have hnq : Ev (∀ z ∈ D.set, 0 ≤ b z) :=
    Ev.forall_imp.mpr h.nnQ
  filter_upwards [hp, hq] with K hp hq
  evt [h.smoothP, h.smoothQ, hnp, hnq, hp, hq] with ha hb hnp hnq hp hq
  exact ⟨ha, hb, hnp, hnq, fun z hz he => hp z ⟨hz, he⟩, fun z hz he => hq z ⟨hz, he⟩⟩

open Real

lemma uniform_two_level
    (h : UPair D a b δ) (l : UPair D c d δ)
    {M : ℝ} (hM : Ev (D.pEnd ≤ M))
    (hs : ∀ z : ℋ Plane, Ev (z ∈ D.set) → slow z ≪₀ 1)
    (hdiv : ∀ z : ℋ Plane, Ev (z ∈ D.set) →
      Upper (dp a z + dq b z)
        (slow z * √(a z) * (√(a z)+√(b z)) + fast z * b z))
    (hp : ∀ z : ℋ Plane, Ev (z ∈ D.set) →
      Upper (dp c z) (slow z * (c z + d z) + fast z * b z))
    (hq : ∀ z : ℋ Plane, Ev (z ∈ D.set) → Upper (dq d z) (fast z * (a z + d z)))
    (z : ℋ Plane) (hz : Ev (z ∈ D.set)) :
    c z ≪₀ δ^2 ∧ d z ≪₀ δ^2 := by
  have hd : ∀ᶠ K in atTop, Ev (∀ z ∈ D.set, (dp a z + dq b z) - (a z + b z)/8 ≤
      K * (slow z * a z + fast z * b z)) := by
    refine Upper.uniform fun z hz => ?_
    have ha := h.nnP z hz; have hb := h.nnQ z hz
    refine ⟨Upper.young ha hb (Ev.all (slow_pos _).le) (Ev.all (fast_pos _).le)
      (hs z hz) (hdiv z hz), ?_⟩
    evt [ha, hb]
    exact add_nonneg (mul_nonneg (slow_pos _).le ha) (mul_nonneg (fast_pos _).le hb)
  have hp' : ∀ᶠ K in atTop, Ev (∀ z ∈ D.set, dp c z ≤
      K * (slow z * (c z + d z) + fast z * b z)) := by
    refine Upper.uniform fun z hz => ⟨hp z hz, ?_⟩
    evt [l.nnP z hz, l.nnQ z hz, h.nnQ z hz] with hc hd hb
    exact add_nonneg (mul_nonneg (slow_pos _).le (add_nonneg hc hd))
      (mul_nonneg (fast_pos _).le hb)
  have hq' : ∀ᶠ K in atTop, Ev (∀ z ∈ D.set, dq d z ≤ K * (fast z * (a z + d z))) := by
    refine Upper.uniform fun z hz => ⟨hq z hz, ?_⟩
    evt [h.nnP z hz, l.nnQ z hz] with ha hd
    exact mul_nonneg (fast_pos _).le (add_nonneg ha hd)
  have he : ∀ᶠ K in atTop, Ev (c z + d z ≤ factor K M * K * δ^2) := by
    filter_upwards [h.uniform, l.uniform, hd, hp', hq', eventually_ge_atTop 0]
      with K hh hl hd hp hq hK
    evt [hh, hl, hd, hp, hq, hz, hM]
    rw [mul_assoc]
    refine two_level hh hl hK (fun x hx => sub_le_iff_le_add.mp (hd x hx)) ?_ hq hz
      (hz.1.2.trans hM)
    intro x hx
    rw [add_comm]
    exact hp x hx
  obtain ⟨K, he⟩ := he.exists
  constructor <;> refine ⟨factor K M * K, ?_⟩ <;>
    evt [l.nnP z hz, l.nnQ z hz, he] <;> vprice

end Zone

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Char
