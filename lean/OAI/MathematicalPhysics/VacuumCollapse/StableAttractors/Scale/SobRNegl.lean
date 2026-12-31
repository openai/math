module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomain
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras

-- internal

/-!
# Negligible interpolation on coned domains

The criterion `Scale.negl_interp_mod` needs only moderately priced
cones and jets. We factor it through interpolation on regions that
are `Fat` at a larger scale (also useful directly).

Corollaries of the Rich-domain interpolation theorem,
for use e.g. in second-part augmented evolution and source passages.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false
public section

open scoped Dominance Sat.Tactic

open Set

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {S : ℋ (Set E)} {f : ℋ (E → F)}

/-- An external region rich in inward segments on all negative-power scales. -/
def Fat (L : Scale)
    {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    (R : Set (ℋ E)) : Prop := /-impl-/
  ∀ a : ℝ, 0 < a → L.g.Rich (fun _ => L.val ^ a) R (fun _ => 1)

namespace Fat

variable {K L : Scale} {R : Set (ℋ E)}

theorem cones {δ : ℋ ℝ} (hd : Ev (0 < δ)) (hdinv : L.Bd 0 δ⁻¹)
    (hs : Ev (CommonCones {S} δ)) :
    L.Fat {x : ℋ E | Ev (x ∈ S)} := /-impl-/ by
  intro a ha
  apply Gauge.rich_cone (Ev.all (Real.rpow_pos_of_pos L.pos _))
  intro x hx
  change Ev (x ∈ S) at hx
  have hv : Ev (∃ v : E, ‖v‖ ≤ 1 ∧ InwardAt S x v δ) := by
    evt [hs]
    obtain ⟨v, hv, e⟩ := hs x
    exact ⟨v, hv, e S rfl⟩
  obtain ⟨v, hv, he⟩ := Ev.exists_and.mp hv
  refine ⟨v, δ, by dominance only [hv], hd, by dominance only [hd, hdinv],
    fun u hu t ht => ⟨?_, .refl⟩⟩
  change Ev (x + t • u ∈ S)
  have hw : Ev ((L.val ^ a)⁻¹ ≤ δ) := by dominance only [hd, hdinv, ha]
  evt [he, hx, hd, hu, ht, hw]
  rcases ht.1.eq_or_lt with e | eta
  · rwa [← e, zero_smul, add_zero]
  · exact interior_subset
      (he x (subset_closure hx) (by simpa using hd.le) u hu t ⟨eta, ht.2.trans hw⟩)

/-- Restrict to a single negligibility class for a much smaller scale. -/
theorem localize (h : L.Fat R) (b : L.Bd 0 K.val) (x : ℋ E) :
    L.Fat {y : ℋ E | R.Mem y ∧ K.Negl (y-x)} := /-impl-/ by
  rintro a ha y ⟨hy, hx⟩ i
  have transfer {v : ℋ E} (hv : L.g.Inward (fun _ => L.val ^ a) R (fun _ => 1) y v) :
      L.g.Inward (fun _ => L.val ^ a) {z : ℋ E | R.Mem z ∧ K.Negl (z-x)} (fun _ => 1) y v := by
    refine ⟨hv.1, fun t ht => ⟨⟨(hv.2 t ht).1, ?_⟩, .refl⟩⟩
    have d := (Gauge.Box.iso (Ev.all (Real.rpow_pos_of_pos L.pos a).ne')).mp hv.1
    have bd : L.Bd (-a) (t • v) := by dominance only [ht.mono (·.1), ht.mono (·.2), d]
    have n := hx.add (Negl.of_boost b bd (neg_neg_of_pos ha))
    exact n.congr (Ev.all (sub_add_eq_add_sub ..))
  obtain ⟨v, d, hv, hw, hd⟩ := h a ha y hy i
  exact ⟨v, d, transfer hv, transfer hw, hd⟩

omit [Fintype ι] in
theorem everywhere : L.Fat (univ : Set (ℋ E)) := /-impl-/ by
  intro a ha
  refine Gauge.rich_width (fun _ => Ev.all (Real.rpow_pos_of_pos L.pos a).ne') ?_
  exact fun _ _ _ _ => ⟨trivial, .refl⟩

/-- Bounded derivatives through k, negligible values
imply negligible jets through k−1, including at boundaries. -/
theorem negl_pds (h : L.Fat R)
    (hf : ∀ y : ℋ E, R.Mem y → L.g.Drift k f y 1 1)
    (small : ∀ y : ℋ E, R.Mem y → L.Negl (f y))
    {x : ℋ E} (hx : R.Mem x) {w : List ι} (hw : w.length < k) :
    L.Negl (pds w f x) := /-impl-/ by
  intro b
  obtain ⟨a, ha⟩ := exists_gt (max 0 (-b))
  obtain ⟨ha, hb⟩ := max_lt_iff.mp ha
  have jet := (h a ha).sym (n := k) (s := L.val ^ (-a*k)) (f := f) (fun y hy => by
    refine ⟨⟨(hf y hy).uc.ev_nat, fun u hu => ?_⟩, ?_⟩
    · have un : u ≠ [] := by
        rintro rfl
        exact (Nat.zero_le _).not_gt (hw.trans_eq hu.symm)
      have g := (hf y hy).bound u un (by exact_mod_cast hu.le)
      simp only [Pi.one_def, List.map_const', hu, List.prod_replicate] at g ⊢
      dominance only [g]
    · dominance only [small y hy]) hx
  dominance only [jet.bound_iso w (by exact_mod_cast hw.le), hw, ha, hb]

end Fat

/-- On a coned domain with inverse aperture only moderately growing,
moderate jets with negligible values are negligible below top order. -/
theorem negl_interp_mod (K : Scale) {δ : ℋ ℝ} (hd : Ev (0 < δ)) (hd' : K.Modt δ⁻¹)
    (hs : Ev (CommonCones {S} δ))
    (hc : Ev (COn k f S))
    (hm : ∀ x : ℋ E, Ev (x ∈ S) →
      ∀ w : List ι, w.length ≤ k → K.Modt (pds w f x))
    (h0 : ∀ x : ℋ E, Ev (x ∈ S) → K.Negl (f x)) :
    ∀ x : ℋ E, Ev (x ∈ S) → ∀ w : List ι, w.length < k → K.Negl (pds w f x) := /-impl-/ by
  -- Saturation: boost while preserving negligibility of all values.
  let P (L : Scale) := ∀ n : ℕ, Ev (∀ x ∈ S, ‖f x‖ ≤ L.val ^ (-(n : ℝ)))
  obtain ⟨L, b, hP⟩ := K.exists_bigger P (by unfold P; sati) fun _ hz _ =>
    Ev.forall_imp.mpr fun x hx => by dominance only [(h0 x hx).change_scale hz]
  intro x hx w hw
  have fat := Fat.cones hd (hd'.boost b) hs
  refine Negl.of_boost b (fat.negl_pds (fun y hy => ?_) (fun y hy => ?_) hx hw (-1)) (by norm_num)
  · refine Gauge.Sym.drift (.of_one_cost ?_ fun u hu _ =>
      Bd.zero_iff.mp ((hm y hy u (by exact_mod_cast hu)).boost b))
    change Ev (y ∈ S) at hy
    apply UCAt.of_ev
    evt [hc, hy]
    exact hc y hy
  · intro a
    obtain ⟨n, hn⟩ := exists_nat_gt (-a)
    exact (Bd.of_le (Ev.forall_imp.mp (hP n) y hy)).mono (neg_le.mp hn.le)

theorem negl_interp (K : Scale) {δ : ℝ} (hd : 0 < δ)
    (hs : Ev (CommonCones {S} δ))
    (hc : Ev (COn k f S))
    (hm : ∀ x : ℋ E, Ev (x ∈ S) →
      ∀ w : List ι, w.length ≤ k → K.Modt (pds w f x))
    (h0 : ∀ x : ℋ E, Ev (x ∈ S) → K.Negl (f x)) :
    ∀ x : ℋ E, Ev (x ∈ S) → ∀ w : List ι, w.length < k → K.Negl (pds w f x) := /-impl-/
  K.negl_interp_mod (Ev.all hd) (by dominance only) hs hc hm h0

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
