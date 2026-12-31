module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalLayer.Geometry
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Definition
import OAI.Analysis.AsymptoticField.BoxI.BoxFlux
import OAI.Analysis.AsymptoticField.Piola
import OAI.Analysis.AsymptoticField.SpatialIntegral.Change
import OAI.Analysis.AsymptoticField.SpatialIntegral.Param

/-!
# Film integration: pullback, work and flux

Used to test the interior momentum equation (Paper II A6.7).

* Change of variables to a periodic chart. We can't just say the edges
  of the period cell are negligible for this integral. Instead localize
  the integrand within four patches that admit different period cuts.
* Divergence theorem on the slab, then Piola to treat divergence terms
  in the physical integrand.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Readout

open Analysis.AsymptoticField BoxI PhysicalLayer Set Filter Function
open scoped Matrix Matrix.Norms.Elementwise FastCol

variable [Scale]

local notation "R" => (2 * cpi)

/-! ## Integration in meridian, angle and height -/

/-- Integral along a height column (third label coordinate,
not necessarily physically vertical). -/
def alongZ (M : Slab) (f : AsymptoticVector3 → 𝓡) (x y : 𝓡) :=
  intervalIntegral 0 M.top fun z => f ![x, y, z]

def integrate (M : Slab) (f : AsymptoticVector3 → 𝓡) :=
  intervalIntegral 0 M.period fun x => intervalIntegral 0 R (alongZ M f x)

def strip (M : Slab) : Set AsymptoticVector3 := {a | a 2 ∈ M.levels}
def core (M : Slab) : Set AsymptoticVector3 := {a | a 2 ∈ uIcc 0 M.top}

variable {M : Slab}

section
variable (h : Atlas M)
include h

lemma open_strip : IsOpen (strip M) := h.levels_open.preimage (continuous_apply (2 : Fin 3))

lemma core_sub : core M ⊆ strip M := by
  intro a ha
  exact h.cover ((uIcc_of_le h.top_pos.le) ▸ (show a 2 ∈ _ from ha))

end

variable {f g : AsymptoticVector3 → 𝓡}

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  {S : Set X} {x y z : X → 𝓡}

/-- Composition with slices. -/
lemma slices (hf : NearlyInternalOn f (core M))
    (hx : NearlyInternalOn x S) (hy : NearlyInternalOn y S) (hz : NearlyInternalOn z S)
    (h : MapsTo z S (uIcc 0 M.top)) :
    NearlyInternalOn (fun t => f ![x t, y t, z t]) S :=
  hf.comp (hx.vec3 hy hz) fun _ ht => h ht

end

lemma slice_z (hf : NearlyInternalOn f (core M)) (x y : 𝓡) :
    NearlyInternalOn (fun z => f ![x, y, z]) (uIcc 0 M.top) :=
  slices hf (.const _) (.const _) .id (mapsTo_id _)

lemma alongZ_ni (hf : NearlyInternalOn f (core M)) : NearlyInternal (uncurry (alongZ M f)) :=
  .intervalIntegral_const (slices hf (.fst (.fst .id)) (.snd (.fst .id)) (.snd .id) fun _ h => h.2)

lemma slice_y (hf : NearlyInternalOn f (core M)) (x : 𝓡) (I : Set 𝓡) :
    NearlyInternalOn (alongZ M f x) I :=
  (alongZ_ni hf).after (f := fun y => (x, y)) ((NearlyInternalOn.const x).prod NearlyInternalOn.id)

lemma slice_x (hf : NearlyInternalOn f (core M)) (I : Set 𝓡) :
    NearlyInternalOn (fun x => intervalIntegral 0 R (alongZ M f x)) I :=
  .intervalIntegral_const ((alongZ_ni hf).mono (subset_univ _))

private lemma prism_sub : prism M.period R M.top ⊆ core M := fun _ h => h.2.2

lemma integrate_sub (hf : NearlyInternalOn f (core M)) (hg : NearlyInternalOn g (core M)) :
    integrate M (fun a => f a - g a) = integrate M f - integrate M g :=
  bulk_sub (hf.mono prism_sub) (hg.mono prism_sub)

/-- Periodicity in meridian and angle. -/
structure Wrap (M : Slab) {E : Type} (f : AsymptoticVector3 → E) : Prop where
  x : ∀ a ∈ core M, f (a + M.period • asymptoticUnitVec 0) = f a
  y : ∀ a ∈ core M, f (a + R • asymptoticUnitVec 1) = f a

/-- Rotate the period cuts without changing the integral. -/
lemma turn (hf : NearlyInternalOn f (core M)) (hp : Wrap M f) (a b : 𝓡) :
    intervalIntegral a (a + M.period)
      (fun x => intervalIntegral b (b + R) (alongZ M f x)) = integrate M f := by
  have perY (x) : Periodic (alongZ M f x) R :=
    fun y => intervalIntegral_congr fun z hz => by rw [line_y]; exact hp.y _ hz
  rw [show (fun x => intervalIntegral b (b + R) (alongZ M f x)) = _
    from funext fun x => intervalIntegral_period (slice_y hf x _) (perY x) b]
  apply intervalIntegral_period (slice_x hf _)
  exact fun x => intervalIntegral_congr fun y _ => intervalIntegral_congr
    fun z hz => by rw [line_x]; exact hp.x _ hz

/-! ## Volume pullback -/

def sectionY (M : Slab) (t : 𝓡 × 𝓡) (a) := M.Y (t, a)

def pull (M : Slab) (t : 𝓡 × 𝓡) (f : AsymptoticVector3 → 𝓡) (a : AsymptoticVector3) :=
  |M.J (t, a)| * f (sectionY M t a)

variable (h : Atlas M) {t : 𝓡 × 𝓡} (ht : t ∈ M.base)
local notation "Y" => sectionY M t
local notation "D" => pull M t

section
include h ht

lemma sectionY_reg : RegularOn (sectionY M t) (strip M) :=
  h.regular.comp ((RegularOn.const _).prod .id) fun _ ha => ⟨ht, ha⟩

lemma J_reg : RegularOn (fun a => M.J (t, a)) (strip M) :=
  ((sectionY_reg h ht).jacobianWithin_univ (open_strip h)).det

lemma pull_ni (hf : NearlyInternal f) :
    NearlyInternalOn (D f) (core M) :=
  ((J_reg h ht).ni.abs.mul (hf.after (sectionY_reg h ht).ni)).mono (core_sub h)

lemma section_wrap {E : Type} (g : AsymptoticVector3 → AsymptoticMatrix3 → E) :
    Wrap M (fun a => g (Y a) (jacobianWithin univ Y a)) := by
  have shift {d : AsymptoticVector3} (hp : ∀ a ∈ strip M, Y (a + d) = Y a) (a) (ha : a ∈ core M) :
      g (Y (a + d)) (jacobianWithin univ Y (a + d)) = g (Y a) (jacobianWithin univ Y a) := by
    have he : (fun x => Y (x + d)) =ᶠ[nhds a] Y :=
      ((open_strip h).eventually_mem (core_sub h ha)).mono (fun _ hx => hp _ hx)
    rw [hp a (core_sub h ha), ← jacobianWithin_comp_add_right]
    exact congrArg _ (jacobianWithin_congr he)
  refine ⟨shift (fun a ha => ?_), shift (fun a ha => ?_)⟩
  · simpa [Slab.dx, sectionY] using h.periodic.meridian (t, a) ⟨ht, ha⟩
  · simpa [Slab.da, sectionY] using h.periodic.angle (t, a) ⟨ht, ha⟩

lemma pull_wrap : Wrap M (D f) := section_wrap h ht (fun a J => |J.det| * f a)

lemma film_core {a : AsymptoticVector3} : (t, a) ∈ M.film ↔ a ∈ core M := by
  change (t ∈ M.base ∧ a 2 ∈ Icc 0 M.top) ↔ a 2 ∈ uIcc 0 M.top
  rw [uIcc_of_le h.top_pos.le, and_iff_right ht]

end

namespace Area

private theorem peel {a b} {n : ℕ} {f : AsymptoticVector (n + 1) → 𝓡} (hf : Spaceable f)
    (hs : ∀ x, f x ≠ 0 → x 0 ∈ Icc a b) :
    spaceIntegral f = intervalIntegral a b (fun t => spaceIntegral (fun y => f (Fin.cons t y))) := by
  obtain ⟨r, eq, l, r'⟩ :=
    (hf.eventually_cons.and ((eventually_ge_atTop (-a)).and (eventually_ge_atTop b))).exists
  rw [eq]
  refine hf.slice_integral.1.intervalIntegral_eq_of_support
    ordConnected_univ trivial trivial trivial trivial
    (fun t _ ht => ?_)
  have h : t ∈ Icc a b := by
    by_contra e
    have hz : (fun y => f (Fin.cons t y)) = fun _ => 0 :=
      funext fun _ => Classical.byContradiction fun w => e (hs _ w)
    exact ht (by rw [hz, spaceIntegral_zero])
  exact ⟨Icc_subset_Icc (neg_le.mp l) r' h, h⟩

private theorem box {a b c d e g} {f : AsymptoticVector 3 → 𝓡} (hf : Spaceable f)
    (hs : ∀ x, f x ≠ 0 → x 0 ∈ Icc a b ∧ x 1 ∈ Icc c d ∧ x 2 ∈ Icc e g) :
    spaceIntegral f =
      intervalIntegral a b (fun x => intervalIntegral c d
        (fun y => intervalIntegral e g (fun z => f ![x, y, z]))) := by
  rw [peel hf (fun _ h => (hs _ h).1)]
  refine intervalIntegral_congr fun x _ => ?_
  rw [peel (hf.slice x) (fun _ h => (hs _ h).2.1)]
  refine intervalIntegral_congr fun y _ => ?_
  rw [peel ((hf.slice x).slice y) (fun _ h => (hs _ h).2.2)]
  refine intervalIntegral_congr fun z _ => ?_
  obtain ⟨r, e⟩ := (((hf.slice x).slice y).slice z).eventually_eq.exists
  rw [e, cubeIntegral]
  congr 1; ext k; fin_cases k <;> rfl

include h ht

/-! ## A cell with open cuts -/

private def cut (M : Slab) (U : Set 𝓡) (a b : 𝓡) : Set AsymptoticVector3 :=
  {x | x 0 ∈ Ioo a (a + M.period) ∧ x 1 ∈ Ioo b (b + R) ∧ x 2 ∈ U}

omit h ht in
private theorem no_wrap {x y a p : 𝓡} (hp : 0 < p) (hx : x ∈ Icc a (a + p))
    (hy : y ∈ Ioo a (a + p)) (hd : (x - y) / p ∈ cInt) :
    x = y := by
  have e : (x - y) / p = 0 := by
    apply le_antisymm
    · apply (cInt_lt_succ_iff hd (zero_mem _)).mp
      rw [div_lt_iff₀ hp]
      linarith [hx.2, hy.1]
    · apply (cInt_lt_succ_iff (zero_mem _) hd).mp
      rw [← sub_lt_iff_lt_add, lt_div_iff₀ hp]
      linarith [hx.1, hy.2]
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp e).resolve_right hp.ne')

section
variable {U : Set 𝓡} {a b : 𝓡}

private theorem same {x y : AsymptoticVector3} (hx : x ∈ strip M) (hy : y ∈ strip M)
    (hx₀ : x 0 ∈ Icc a (a + M.period)) (hx₁ : x 1 ∈ Icc b (b + R))
    (hk : y ∈ cut M U a b) (e : Y x = Y y) :
    x = y := by
  have hd := h.embedded ⟨ht, hx⟩ ⟨ht, hy⟩ e
  ext i
  fin_cases i
  · exact no_wrap h.period_pos hx₀ hk.1 hd.meridian
  · exact no_wrap two_mul_cpi_pos hx₁ hk.2.1 hd.angle
  · exact sub_eq_zero.mp hd.height

private theorem cell (ho : OpenRep U) (hs : U ⊆ M.levels) (a b) :
    IsChange (cut M U a b) Y := by
  have r : cut M U a b ⊆ strip M := fun _ hx => hs hx.2.2
  have d (i : Fin 3) : NearlyInternal
    (fun x : AsymptoticVector3 => x i) := NearlyInternalOn.id.apply i
  refine ⟨((OpenRep.Ioo a (a + M.period)).preimage (d 0)).inter
    (((OpenRep.Ioo b (b + R)).preimage (d 1)).inter (ho.preimage (d 2))),
    (sectionY_reg h ht).mono r,
    fun _ hx _ hy => same h ht (a := a) (b := b) (U := U) (r hx) (r hy)
      (Ioo_subset_Icc_self hx.1) (Ioo_subset_Icc_self hx.2.1) hy,
    fun x hx => h.nonsingular (t, x) ⟨ht, r hx⟩⟩

/-- Change of variables in one patch: the integrand is supported
both on the film and on a compactum in the image of this open cut. -/
private theorem patch (ho : OpenRep U) (hs : U ⊆ M.levels)
    (hf : NearlyInternal f) (hw : support f ⊆ M.shell t.2 t.1)
    {K : Set AsymptoticVector3} (hk : KSet K) (hkc : K ⊆ Y '' cut M U a b)
    (sup : support f ⊆ K) :
    spaceIntegral f = integrate M (D f) := by
  let S := cut M U a b
  have c : IsChange S Y := cell h ht ho hs a b
  obtain ⟨_, kp, ps, qp⟩ := c.cover hk hkc sup
  have rect : ∀ x, pullVol S Y f x ≠ 0 →
      x 0 ∈ Icc a (a + M.period) ∧ x 1 ∈ Icc b (b + R) ∧ x 2 ∈ Icc 0 M.top := by
    intro x hx
    have sx : x ∈ S := ps (c.support_pullVol ps qp hx)
    rw [pullVol, indicator_of_mem sx] at hx
    have vx : f (Y x) ≠ 0 := fun e => hx (by rw [e, smul_zero])
    obtain ⟨z, hz, eq⟩ := Slab.mem_shell.mp (hw vx)
    have de := h.embedded (x := z) (y := x) (h.filmFull hz) ⟨ht, hs sx.2.2⟩ eq
    exact ⟨Ioo_subset_Icc_self sx.1, Ioo_subset_Icc_self sx.2.1,
      (show z 2 = x 2 from sub_eq_zero.mp de.height) ▸ hz.2⟩
  have formula (x : AsymptoticVector3) (hx : x ∈ strip M)
      (hx₀ : x 0 ∈ Icc a (a + M.period)) (hx₁ : x 1 ∈ Icc b (b + R)) :
      pullVol S Y f x = D f x := by
    by_cases m : x ∈ S
    · rw [pullVol, indicator_of_mem m]; rfl
    have zero : f (Y x) = 0 := by
      by_contra n
      obtain ⟨y, hy, e⟩ := hkc (sup n)
      exact m ((same h ht hx (hs hy.2.2) hx₀ hx₁ hy e.symm).symm ▸ hy)
    rw [pullVol, indicator_of_notMem m, pull, zero, mul_zero]
  rw [← c.spaceIntegral_pullVol kp ps hf qp,
    box (c.spaceable_pullVol kp ps hf qp) rect]
  refine Eq.trans ?_ (turn (pull_ni h ht hf) (pull_wrap h ht) a b)
  refine intervalIntegral_congr (fun x hx => intervalIntegral_congr
    (fun y hy => intervalIntegral_congr (fun z hz => ?_)))
  rw [uIcc_of_le (le_add_of_nonneg_right h.period_pos.le)] at hx
  rw [uIcc_of_le (le_add_of_nonneg_right two_mul_cpi_pos.le)] at hy
  exact formula _ (core_sub h (a := ![x, y, z]) hz) hx hy

end

/-! ## Partition into four patches -/

-- Peel off successive patches. For one patch, peel off the product
-- with a mask which is one on the patch and still supported in the chart.
private theorem partition {ι : Type} {U} (ho : OpenRep U) (hs : U ⊆ M.levels)
    {K : ι → Set AsymptoticVector3} (patches : ∀ i, KSet (K i) ∧ ∃ a b, K i ⊆ Y '' cut M U a b)
    (hf : Spaceable f) (hw : support f ⊆ M.shell t.2 t.1)
    {s : Finset ι} (cover : ∀ x ∈ support f, ∃ i ∈ s, x ∈ K i) :
    spaceIntegral f = integrate M (D f) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    apply patch h ht (a := 0) (b := 0) ho hs hf.ni hw kSet_empty (empty_subset _)
    intro x hx
    obtain ⟨i, hi, -⟩ := cover x hx
    simp at hi
  | @insert i s _ ih =>
    obtain ⟨hk, a, b, c⟩ := patches i
    obtain ⟨m, hm, one, L, hl, ml, lc⟩ := KSet.exists_mask hk c (cell h ht ho hs a b).opImage
    let g := fun x => m x * f x
    have gm : support g ⊆ support m := fun _ hx => (mul_ne_zero_iff.mp hx).1
    have gf : support g ⊆ support f := fun _ hx => (mul_ne_zero_iff.mp hx).2
    have ng : Spaceable g := hf.of_support (hm.mul hf.ni) (by simp +contextual [g])
    let r := f - g
    have nr : Spaceable r := hf.sub ng
    have rf : support r ⊆ support f := by
      intro x hx
      change f x - m x * f x ≠ 0 at hx
      intro e
      simp [e] at hx
    have cov (x) (hx : x ∈ support r) : ∃ i ∈ s, x ∈ K i := by
      obtain ⟨j, hj, k⟩ := cover x (rf hx)
      rcases Finset.mem_insert.mp hj with e | j'
      · subst j
        exact (hx (by simp [r, g, one _ k])).elim
      · exact ⟨j, j', k⟩
    have pr := ih nr (rf.trans hw) cov
    have pg := patch h ht ho hs ng.ni (gf.trans hw) hl lc (gm.trans ml)
    have e : D r = fun x => D f x - D g x := funext fun _ => mul_sub ..
    rw [show spaceIntegral r = _ from spaceIntegral_sub hf ng, pg, e,
      integrate_sub (pull_ni h ht hf.ni) (pull_ni h ht ng.ni)] at pr
    exact sub_left_inj.mp pr

omit h ht in
private theorem halves {p : 𝓡} (hp : 0 < p) :
    ∃ k : Bool → Set 𝓡, (∀ x ∈ Icc 0 p, ∃ i, x ∈ k i) ∧
      ∀ i, KSet (k i) ∧ ∃ a, k i ⊆ Ioo a (a + p) := by
  refine ⟨(fun i => if i then Icc 0 (p / 2) else Icc (p / 2) p), ?_, ?_⟩
  · rintro x ⟨l, r⟩
    rcases le_total x (p / 2) with v | v
    · exact ⟨true, l, v⟩
    · exact ⟨false, v, r⟩
  · rintro (_ | _)
    · exact ⟨kSet_Icc, p / 4, Icc_subset_Ioo (by linarith) (by linarith)⟩
    · exact ⟨kSet_Icc, -(p / 4), Icc_subset_Ioo (by linarith) (by linarith)⟩

private theorem integral (hf : NearlyInternal f) (hw : support f ⊆ M.shell t.2 t.1) :
    spaceIntegral f = integrate M (D f) := by
  have kb : KSet (M.shell t.2 t.1) := h.slice_kSet ht
  have sf := IsChange.spaceable_of_support OpenRep.univ kb (subset_univ _) hf hw
  obtain ⟨_, ho, hi, hs⟩ := h.levels
  obtain ⟨k, c, b⟩ := halves h.period_pos
  obtain ⟨k', c', b'⟩ := halves two_mul_cpi_pos
  let P (q : Bool × Bool) := {x : AsymptoticVector3 | x 0 ∈ k q.1 ∧ x 1 ∈ k' q.2 ∧ x 2 ∈ Icc 0 M.top}
  refine partition h ht ho hs (K := fun q => Y '' P q) ?_ sf hw (s := Finset.univ) ?_
  · intro q
    obtain ⟨k₀, a, s₀⟩ := b q.1
    obtain ⟨k₁, d, s₁⟩ := b' q.2
    have p : KSet (P q) := kSet_rect k₀ k₁ kSet_Icc
    have r : P q ⊆ strip M := fun _ hw => h.cover hw.2.2
    exact ⟨p.image ((sectionY_reg h ht).ni.mono r), a, d,
      image_mono fun _ hw => ⟨s₀ hw.1, s₁ hw.2.1, hi hw.2.2⟩⟩
  · intro x hx
    obtain ⟨z, hz, e⟩ := (h.image_slice ht).mp (hw hx)
    obtain ⟨i, hi⟩ := c _ hz.1
    obtain ⟨j, hj⟩ := c' _ hz.2.1
    exact ⟨(i, j), Finset.mem_univ _, z, ⟨hi, hj, hz.2.2⟩, e⟩

end Area

include h ht in
/-- Change of variables on the closed film. -/
theorem area (hf : NearlyInternal f) (hs : ∀ x, x ∉ M.shell t.2 t.1 → f x = 0) :
    spaceIntegral f = integrate M (D f) :=
  Area.integral h ht hf fun _ hx =>
    Classical.byContradiction fun e => hx (hs _ e)

include h ht in
/-- Volume bound given meridian thickness bound. -/
theorem space_le (hf : NearlyInternal f)
    (hs : ∀ x, x ∉ M.shell t.2 t.1 → f x = 0)
    {B} (hB : 0 ≤ B) (hb : ∀ x, x ∈ M.shell t.2 t.1 → ‖f x‖ ≤ B)
    {g : 𝓡 → 𝓡} (hg : NearlyInternal g) (hp : ∀ x, 0 ≤ g x)
    {H} (hH : 0 ≤ H) (hh : ∀ x y, ‖intervalIntegral 0 M.top
      (fun z => |M.J (t, ![x, y, z])|)‖ ≤ H * ‖g x‖) :
    ‖spaceIntegral f‖ ≤ (‖2 * cpi‖ * (B * H)) * ‖intervalIntegral 0 M.period g‖ := by
  rw [area h ht hf hs, integrate]
  have hn := pull_ni h ht hf
  refine norm_intervalIntegral_le_norm_intervalIntegral (slice_x hn ..) (hg.mono (subset_univ _))
    (fun _ _ => hp _) (by positivity) (fun x _ => ?_)
  rw [mul_assoc, mul_assoc]
  nth_rw 1 [show ‖2 * cpi‖ = ‖2 * cpi - 0‖ by rw [sub_zero]]
  refine norm_intervalIntegral_le (slice_y hn ..) fun y _ =>
    (norm_intervalIntegral_le_norm_intervalIntegral (slice_z hn ..)
      (slice_z ((J_reg h ht).ni.abs.mono (core_sub h)) x y)
      (fun _ _ => abs_nonneg _) hB (fun z hz => ?_)).trans
      (mul_le_mul_of_nonneg_left (hh x y) hB)
  rw [pull, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (hb _ (Slab.mem_shell.mpr ⟨_, (film_core h ht).mpr hz, rfl⟩)) (norm_nonneg _)

/-! ## Moving divergence terms to the edges -/

/-- Vertical integral plus boundary flux. -/
def column (M : Slab) (u : AsymptoticVector3 → 𝓡)
    (F : AsymptoticVector3 → AsymptoticVector3) (x y : 𝓡) :=
  alongZ M u x y + (F ![x, y, M.top] 2 - F ![x, y, 0] 2)

include h in
/-- Periodicity kills both horizontal boundary terms; vertical flux remains. -/
theorem integrate_by_parts {F : AsymptoticVector3 → AsymptoticVector3}
    (hf : NearlyInternalOn f (core M)) (hF : RegularOn F (strip M)) (hp : Wrap M F)
    (he : ∀ a ∈ core M, f a - cdiv univ F a = g a) :
    integrate M f = intervalIntegral 0 M.period (fun x => intervalIntegral 0 R (column M g F x)) := by
  have per x z (hz : z ∈ uIcc 0 M.top) : F ![x, R, z] 1 = F ![x, 0, z] 1 := by
    simpa only [← line_y, zero_add] using congrFun (hp.y ![x, 0, z] hz) 1
  symm
  refine (balance (open_strip h) (prism_sub.trans (core_sub h)) hF (fun x _ => per x)
    (hf.mono prism_sub) (g := g) (fun _ ha => he _ (prism_sub ha))).trans ?_
  refine sub_eq_self.mpr (intervalIntegral_eq_zero_of_uIcc fun y _ =>
    intervalIntegral_eq_zero_of_uIcc fun z hz => sub_eq_zero.mpr ?_)
  simpa only [← line_x, zero_add] using congrFun (hp.x ![0, y, z] hz) 0

/-! ## Pulling back flux -/

/-- Oriented normal-area vector, outward for the top face (negative determinant). -/
def surface (Z : AsymptoticVector3 → AsymptoticVector3) (a : AsymptoticVector3) : AsymptoticVector3 :=
  -(dirDerivWithin univ (asymptoticUnitVec 0) Z a ⨯₃ dirDerivWithin univ (asymptoticUnitVec 1) Z a)

def pullFlux (Z F : AsymptoticVector3 → AsymptoticVector3) (a) :=
  -((jacobianWithin univ Z a).adjugate *ᵥ F (Z a))

lemma pullFlux_top (Z F a) :
    pullFlux Z F a 2 = F (Z a) ⬝ᵥ surface Z a := by
  rw [surface, dotProduct_neg, dotProduct_comm]
  change -((jacobianWithin univ Z a).adjugate 2 ⬝ᵥ _) = _
  rw [adjugate_eq_cross]
  rfl

private lemma cdiv_neg (F : AsymptoticVector3 → AsymptoticVector3) (a) :
    cdiv univ (fun x => -F x) a = -cdiv univ F a := by
  simpa using cdiv_smul_post F (-1) a

include h ht

variable {F : AsymptoticVector3 → AsymptoticVector3}

lemma pullFlux_regular (hF : Regular F) :
    RegularOn (pullFlux Y F) (strip M) :=
  let hy := sectionY_reg h ht
  (((hy.jacobianWithin_univ (open_strip h)).adjugate).mulVec (hF.after hy)).neg

/-- Meridian work density: move a divergence term to the edges. -/
def work (M : Slab) (t : 𝓡 × 𝓡) (f : AsymptoticVector3 → 𝓡)
    (F : AsymptoticVector3 → AsymptoticVector3) :=
  column M (pull M t (fun x => f x - cdiv univ F x)) (pullFlux (sectionY M t) F)

lemma work_ni (hf : NearlyInternal f) (hF : Regular F) : NearlyInternal (uncurry (work M t f F)) :=
  let hb := ((pullFlux_regular h ht hF).apply 2).ni.mono (core_sub h)
  (alongZ_ni (pull_ni h ht (hf.sub (hF.cdiv uniqueDiffOn_univ).ni))).add
    ((slices hb (.fst .id) (.snd .id) (.const _) (fun _ _ => right_mem_uIcc)).sub
     (slices hb (.fst .id) (.snd .id) (.const _) (fun _ _ => left_mem_uIcc)))

/-- Film divergence theorem (for a negatively oriented chart). -/
theorem space_eq_work (hf : NearlyInternal f)
    (hs : ∀ x, x ∉ M.shell t.2 t.1 → f x = 0) (hF : Regular F)
    (hj : ∀ a ∈ core M, M.J (t, a) ≤ 0) :
    spaceIntegral f = intervalIntegral 0 M.period fun x => intervalIntegral 0
      (2 * cpi) (work M t f F x) := by
  refine (area h ht hf hs).trans (integrate_by_parts h (pull_ni h ht hf)
    (pullFlux_regular h ht hF) (section_wrap h ht (fun a J => -(J.adjugate *ᵥ F a))) (fun a ha => ?_))
  have hy := (sectionY_reg h ht).regAt ((open_strip h).mem_nhds (core_sub h ha))
  unfold pullFlux pull
  rw [cdiv_neg, cdiv_pull hy (hF.regAt univ_mem), abs_of_nonpos (hj a ha), mul_sub, ← neg_mul]
  rfl

end HarmonicTransfer.Readout

end

end OAI.MathematicalPhysics.NavierStokes
