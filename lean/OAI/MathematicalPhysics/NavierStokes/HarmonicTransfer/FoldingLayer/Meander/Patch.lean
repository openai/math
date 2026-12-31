module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Meander.Cone
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Meander.AreaPreservingExtensionFromDisk
public import OAI.Analysis.AsymptoticField.Radial


open OAI.Analysis.AsymptoticField SmoothRepresentative
open StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace HarmonicTransfer.FoldingLayer.Meander

open Analysis.AsymptoticField Meridian Meridian.Disk
open scoped FastNormed FastCol FastAv

variable [Scale]

section

open Function

/-- The sharp steps used here. -/
def unitSteps {X : Type} [NormedAddCommGroup X] : Set X := {d | ‖d‖ ≤ 1}

/-- Admissible change of coordinates (Jacobian specified separately). -/
structure Action (F : Plane → Plane) (k : 𝓡) : Prop where
  bij : Bijective F
  reg : Regular F
  jac_eq (x) : jac F x = k
  jet (x) : CJetOffset unitSteps F x 1

/-- Unit-Jacobian case. With `Small`, a finishing move (modulo positive radius). -/
abbrev Act (F : Plane → Plane) := Action F 1

variable {F G : Plane → Plane} {a b : 𝓡}

lemma Action.diff (h : Action F a) (x) : DifferentiableAt 𝓡 F x :=
  (h.jet x).reg.diff

lemma Action.comp (g : Action G b) (f : Action F a) :
    Action (fun x => G (F x)) (b*a) :=
  ⟨g.bij.comp f.bij, g.reg.after f.reg,
    fun x => by rw [jac_comp (g.diff _) (f.diff x), g.jac_eq, f.jac_eq],
    fun x => (g.jet _).comp_ball (f.jet x)⟩

lemma Act.then (f : Act F) (g : Act G) : Act (fun x => G (F x)) := by
  simpa only [mul_one] using Action.comp g f

lemma jet_id (x : Plane) : CJetOffset unitSteps (fun x => x) x 1 :=
  (PositiveOrderJetBound.id (by simp) subset_rfl).toOffset zero_le_one

lemma Act.translate (q : Plane) : Act (fun x => q+x) :=
  ⟨(Equiv.addLeft q).bijective, by fun_prop,
    fun x => by
      rw [jac, fderiv_const_add (f := fun x => x)]
      exact jac_id x, fun x => (jet_id x).const_add q⟩

lemma Act.unshift (q : Plane) : Act (fun x => x-q) := by
  simpa [sub_eq_add_neg, add_comm] using Act.translate (-q)

/-- Produces sharp control for the ordinary-scale disk extension. -/
lemma Nice.act (h : Nice F) (j : ∀ x, jac F x = 1) : Act F := by
  refine ⟨h.bij, h.reg, j, fun x => ?_⟩
  by_cases l : Limited x
  · exact AvMapAt.sharp (h.av l).map
  · exact (jet_id x).congr (h.small.remote l)

lemma Small.conjugate {H} (h : Small F) (inv : LeftInverse G H)
    (g : AvReg G) : Small (fun x => G (F (H x))) := by
  obtain ⟨b, l, e⟩ := h
  obtain ⟨r, _, t⟩ := (aCompact_cmag l).bound g
  refine ⟨_, limited_fixed r, fun x hx => ?_⟩
  have k : b < cmag (H x) := lt_of_not_ge fun z =>
    (t (H x) z).not_gt (by rwa [inv x])
  simp only [e _ k, inv x]

/-! ## Diagonal maps -/

def diag (a b : 𝓡) (x : Plane) : Plane := (a*x.1, b*x.2)

lemma diag_inv (ha : a ≠ 0) (hb : b ≠ 0) : LeftInverse (diag a b) (diag a⁻¹ b⁻¹) :=
  fun x => by simp [diag, ha, hb]

lemma diag_d (a b : 𝓡) (x v : Plane) : HasRegularDerivAlongAt x v (diag a b) (diag a b v) :=
  (HasRegularDerivAlongAt.id.fst.const_mul a).prod (HasRegularDerivAlongAt.id.snd.const_mul b)

lemma jac_basis {F : Plane → Plane} {x v w} (p : HasRegularDerivAlongAt x (1, 0) F v)
    (q : HasRegularDerivAlongAt x (0, 1) F w) :
    jac F x = wedge v w := by rw [← p.eqn, ← q.eqn, dirDerivWithin_univ, dirDerivWithin_univ]; rfl

lemma diag_j (a b : 𝓡) (x) : jac (diag a b) x = a*b := by
  rw [jac_basis (diag_d ..) (diag_d ..)]
  simp [diag, wedge]

lemma diag_chart {x} (ha : Limited a) (hb : Limited b) (hx : Limited x) :
    Chart (diag a b) x (a*b) := by
  refine ⟨?_, diag_j ..⟩
  unfold diag; fun_prop

lemma sharp_ne (ha : ‖a‖ = 1) : a ≠ 0 := by intro e; simp [e] at ha

lemma diag_action (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : Action (diag a b) (a*b) := by
  have na := sharp_ne ha
  have nb := sharp_ne hb
  refine ⟨⟨?_, (diag_inv na nb).surjective⟩, by unfold diag; fun_prop, diag_j _ _, ?_⟩
  · simpa using (diag_inv (inv_ne_zero na) (inv_ne_zero nb)).injective
  · exact fun x => (((jet_id x).fst.const_mul a).prod
      ((jet_id x).snd.const_mul b)).mono (by simp [ha, hb])

lemma Act.diagonal (h : Act F) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    Act (fun x => diag a b (F (diag a⁻¹ b⁻¹ x))) := by
  have g : Action (diag a⁻¹ b⁻¹) (a⁻¹*b⁻¹) := diag_action (by simp [ha]) (by simp [hb])
  have k := (diag_action ha hb).comp (h.comp g)
  rw [show a*b*(1*(a⁻¹*b⁻¹)) = 1 by field_simp [sharp_ne ha, sharp_ne hb]] at k
  exact k

lemma diag_change (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (la : Limited a) (lb : Limited b)
    (h : Act F) (k : Small F) :
    ∃ G, Act G ∧ Small G ∧ ∀ x, G (diag a b x) = diag a b (F x) := by
  have r := diag_inv (sharp_ne ha) (sharp_ne hb)
  have l : LeftInverse (diag a⁻¹ b⁻¹) (diag a b) :=
    fun x => (diag_action ha hb).bij.1 (r _)
  exact ⟨_, h.diagonal ha hb, k.conjugate r (fun _ hx => (diag_chart la lb hx).av),
    fun x => by rw [l]⟩

/-! ## Compact stripe profiles -/

/-- Sharp smooth cost; also an ordinary bound on value and first derivative. -/
structure Stripe (f : 𝓡 → 𝓡) : Prop where
  reg : Regular f
  jet (x) : CJetOffset unitSteps f x 1
  cost : ∃ C, Fat C ∧ ∀ x, |f x| ≤ C ∧ |deriv f x| ≤ C ∧ (C < |x| → f x = 0)

variable {f g : 𝓡 → 𝓡}

namespace Stripe

lemma diff (h : Stripe f) (x) : DifferentiableAt 𝓡 f x := (h.jet x).reg.diff

lemma add (h : Stripe f) (k : Stripe g) : Stripe (fun x => f x + g x) := by
  obtain ⟨C, c, p⟩ := h.cost
  obtain ⟨D, d, q⟩ := k.cost
  refine ⟨h.reg.add k.reg, fun x => ((h.jet x).add (k.jet x)).mono (by simp),
    C+D, c.add d, fun x => ?_⟩
  rw [deriv_fun_add (h.diff x) (k.diff x)]
  refine ⟨(abs_add_le ..).trans (add_le_add (p x).1 (q x).1),
    (abs_add_le ..).trans (add_le_add (p x).2.1 (q x).2.1), fun l => ?_⟩
  rw [(p x).2.2 ((lt_add_of_pos_right _ d.pos).trans l),
    (q x).2.2 ((lt_add_of_pos_left _ c.pos).trans l), add_zero]

lemma scale (h : Stripe f) (ha : |a| ≤ 1) : Stripe (fun x => a * f x) := by
  obtain ⟨C, c, p⟩ := h.cost
  have t : ‖a‖ ≤ 1 := Limited.norm (by actrop [ha])
  refine ⟨(RegularOn.const a).mul h.reg, fun x => ((h.jet x).const_mul a).mono (by simpa),
    C, c, fun x => ?_⟩
  rw [deriv_const_mul a (h.diff x), abs_mul, abs_mul]
  have b y := mul_le_of_le_one_left (abs_nonneg y) ha
  exact ⟨(b _).trans (p x).1, (b _).trans (p x).2.1, fun l => by rw [(p x).2.2 l, mul_zero]⟩

lemma neg (h : Stripe f) : Stripe (-f) := by
  change Stripe (fun x => -f x)
  simpa using h.scale (a := -1) (by simp)

lemma of_av (r : Regular f) (h : AvReg f)
    (ha : Limited a) (k : ∀ x, a < |x| → f x = 0) : Stripe f := by
  have z x (l : a < |x|) : f =ᶠ[𝓝 x] fun _ => 0 := by
    have o : OpenRep {y : 𝓡 | a < cmag y} := (OpenRep.Ioi _).preimage ni_cmag
    filter_upwards [o.isOpen.mem_nhds (show a < cmag x by rwa [cmag_real])]
      with y (hy : a < cmag y)
    exact k y (by rwa [cmag_real] at hy)
  refine ⟨r, fun x => ?_, ?_⟩
  · rcases le_or_gt |x| a with l | l
    · exact AvMapAt.sharp (h (by actrop [l, ha])).map
    · exact ((CJetOffset.const _).mono zero_le_one).congr (z x l)
  obtain ⟨C, p, t⟩ := (aCompact_cmag ha).bound (h.prod (h.cd limited_one))
  have c := fat_fixed p
  have low : fixed C ≤ fixed C + |a| := le_add_of_nonneg_right (abs_nonneg a)
  have m := c.mono (c.limited.add ha.abs) low
  have high := (le_abs_self a).trans (le_add_of_nonneg_left c.pos.le)
  refine ⟨_, m, fun x => ?_⟩
  rcases le_or_gt |x| a with l | l
  · have v := (t x (by simpa [cmag_real])).le.trans low
    simp only [cmag_prod, cmag_real, dirDerivWithin_univ, max_le_iff] at v
    exact ⟨v.1, v.2, fun d => k x (high.trans_lt d)⟩
  · rw [k x l, (z x l).deriv_eq]
    simp [m.pos.le]

end Stripe

/-! ## Shear commutator -/

def hor (f : 𝓡 → 𝓡) (x : Plane) : Plane := (x.1 + f x.2, x.2)

def ver (g : 𝓡 → 𝓡) (x : Plane) : Plane := (x.1, x.2 + g x.1)

def comm (f g : 𝓡 → 𝓡) (x : Plane) : Plane :=
  hor (-f) (ver g (hor f (ver (-g) x)))

lemma cd_scalar {x} (h : RegularAt f x) (v : 𝓡) : HasRegularDerivAlongAt x v f (v * deriv f x) :=
  ⟨h, by rw [dirDerivWithin_univ, fderiv_eq_smul_deriv, smul_eq_mul]⟩

lemma hor_d (x v : Plane) (h : RegularAt f x.2) :
    HasRegularDerivAlongAt x v (hor f) (v.1 + v.2 * deriv f x.2, v.2) :=
  (HasRegularDerivAlongAt.id.fst.add
    ((cd_scalar h _).comp HasRegularDerivAlongAt.id.snd)).prod HasRegularDerivAlongAt.id.snd

lemma ver_d (x v : Plane) (h : RegularAt g x.1) :
    HasRegularDerivAlongAt x v (ver g) (v.1, v.2 + v.1 * deriv g x.1) :=
  HasRegularDerivAlongAt.id.fst.prod
    (HasRegularDerivAlongAt.id.snd.add ((cd_scalar h _).comp HasRegularDerivAlongAt.id.fst))

lemma hor_act (h : Stripe f) : Act (hor f) := by
  have i : LeftInverse (hor (-f)) (hor f) := fun x => by simp [hor]
  have j : LeftInverse (hor f) (hor (-f)) := fun x => by simp [hor]
  refine ⟨⟨i.injective, j.surjective⟩,
    (RegularOn.id.fst.add (h.reg.after RegularOn.id.snd)).prod RegularOn.id.snd, ?_, ?_⟩
  · intro x
    rw [jac_basis (hor_d _ _ h.reg.atPoint) (hor_d _ _ h.reg.atPoint)]
    simp [wedge]
  · exact fun x => (((jet_id x).fst.add
      ((h.jet _).comp_ball (jet_id x).snd)).prod (jet_id x).snd).mono (by simp)

lemma ver_act (h : Stripe g) : Act (ver g) := by
  have i : LeftInverse (ver (-g)) (ver g) := fun x => by simp [ver]
  have j : LeftInverse (ver g) (ver (-g)) := fun x => by simp [ver]
  refine ⟨⟨i.injective, j.surjective⟩,
    RegularOn.id.fst.prod (RegularOn.id.snd.add (h.reg.after RegularOn.id.fst)), ?_, ?_⟩
  · intro x
    rw [jac_basis (ver_d _ _ h.reg.atPoint) (ver_d _ _ h.reg.atPoint)]
    simp [wedge]
  · exact fun x => ((jet_id x).fst.prod ((jet_id x).snd.add
      ((h.jet _).comp_ball (jet_id x).fst))).mono (by simp)

lemma comm_act (h : Stripe f) (k : Stripe g) : Act (comm f g) :=
  (((ver_act k.neg).then (hor_act h)).then (ver_act k)).then (hor_act h.neg)

lemma comm_small (h : Stripe f) (k : Stripe g) : Small (comm f g) := by
  obtain ⟨a, l, t⟩ := h.cost
  obtain ⟨b, m, s⟩ := k.cost
  refine ⟨a+b, (l.add m).limited, fun x hx => ?_⟩
  rw [cmag_prod, cmag_real, cmag_real, lt_max_iff] at hx
  rcases hx with hx | hx
  · have e := (s x.1).2.2 ((lt_add_of_pos_left _ l.pos).trans hx)
    have d := (s (x.1 + f x.2)).2.2 (by
      linear_combination hx + abs_sub_abs_le_abs_add x.1 (f x.2) + (t x.2).1)
    simp [comm, hor, ver, e, d]
  · have e := (t x.2).2.2 ((lt_add_of_pos_right _ m.pos).trans hx)
    have d := (t (x.2 + -g x.1)).2.2 (by
      have a := abs_sub_abs_le_abs_add x.2 (-g x.1)
      rw [abs_neg] at a
      linear_combination hx + a + (s x.1).1)
    simp [comm, hor, ver, e, d]

/-! ## Translating the chamber to the right -/

def pulse (r a b x : 𝓡) := a * ccut r (x-b)

variable {r z : 𝓡}

lemma pulse_on (hr : Fat r) {x} (h : |x-b| ≤ r/2) : pulse r a b x = a := by
  rw [pulse, ccut_eq_one hr.pos h, mul_one]

lemma pulse_off (hr : Fat r) {x} (h : r ≤ |x-b|) : pulse r a b x = 0 := by
  rw [pulse, ccut_eq_zero hr.pos h, mul_zero]

lemma pulse_stripe (hr : Fat r) (ha : Limited a) (hb : Limited b) : Stripe (pulse r a b) := by
  refine Stripe.of_av
    (by have := regular_ccut r; unfold pulse; fun_prop) ?_ (hb.abs.add hr.limited) ?_
  · unfold pulse ccut
    fun_prop (disch := first | assumption | exact hr.limited | exact fun _ _ => hr.unit | simp)
  · exact fun x h => pulse_off hr (by linear_combination h + abs_sub_abs_le_abs_sub x b)

-- Horizontal shear sends the chamber to (b, 1), then vertical
-- sends the result to (b, z). Arrange that the initial inverse vertical
-- and final inverse horizontal shears are inactive on the chamber.
lemma move (hb : Limited b) (k : 3 ≤ b) (hz : Limited z) (low : z ≤ 0) :
    ∃ F, Act F ∧ Small F ∧
      (∀ x, x.1 ≤ 1/2 → F x = x) ∧
      (∀ v, cmag v ≤ 1/4 → F ((1, 1)+v) = (b, z)+v) := by
  have r : Fat (1/2 : 𝓡) := fat_one.div fat_two
  let f := pulse (1/2) (b-1) 1
  let g := pulse (1/2) (z-1) b
  have h : Stripe f := pulse_stripe r (hb.sub limited_one) limited_one
  have hg : Stripe g := pulse_stripe r (hz.sub limited_one) hb
  refine ⟨_, comm_act h hg, comm_small h hg, ?_, ?_⟩
  · intro x hx
    have c : f x.2 ≤ b-1 := mul_le_of_le_one_right (by linear_combination k) (ccut_le_one ..)
    have e : g x.1 = 0 := pulse_off r (le_abs.mpr (.inr (by linear_combination k + hx)))
    have d : g (x.1+f x.2) = 0 := pulse_off r (le_abs.mpr (.inr (by linear_combination c + hx)))
    simp [comm, hor, ver, e, d]
  · intro v hv
    rw [cmag_prod, cmag_real, cmag_real, max_le_iff] at hv
    have u := (abs_le.mp hv.1).2
    have w := (abs_le.mp hv.2).2
    have h1 : g (1+v.1) = 0 := pulse_off r (le_abs.mpr (.inr (by linear_combination k + u)))
    have h2 : f (1+v.2) = b-1 := pulse_on r (by norm_num; exact hv.2)
    have h3 : g (b+v.1) = z-1 := pulse_on r (by norm_num; exact hv.1)
    have h4 : f (z+v.2) = 0 := pulse_off r (le_abs.mpr (.inr (by linear_combination w + low)))
    simp [comm, hor, ver, h1, h2, show 1+v.1+(b-1) = b+v.1 by ring, h3,
      show 1+v.2+(z-1) = z+v.2 by ring, h4]
    rfl

/-- From input centered at (1,1), realize a copy of F far to the right. -/
lemma rightward (h : Act F) (s : Small F) (ha : Limited a)
    (hz : Limited z) (low : z ≤ 0) :
    ∃ b : 𝓡, Limited b ∧ a ≤ b ∧
      ∃ G, Act G ∧ Small G ∧
        (∀ x, x.1 ≤ 1/2 → G x = x) ∧
        (∀ v, cmag v ≤ 1/4 → G ((1, 1)+v) = (b, z) + F v) := by
  obtain ⟨c, l, t⟩ := s
  let b := |a| + |c| + 3
  have hb : Limited b := (ha.abs.add l.abs).add (limited_ofNat _)
  refine ⟨b, hb, by unfold b; linear_combination le_abs_self a + abs_nonneg c, ?_⟩
  obtain ⟨M, d, md, left, right⟩ := move hb (by
    unfold b; linear_combination abs_nonneg a + abs_nonneg c) hz low
  let q : Plane := (b, z)
  refine ⟨_, ((d.then (.unshift q)).then h).then (.translate q), ?_, ?_, ?_⟩
  · have f : Small F := ⟨_, l, t⟩
    exact (f.conjugate (G := fun x => q+x) (H := fun x => x-q)
      (fun x => add_sub_cancel q x)
      ((AvReg.const (hb.prod hz)).add .id)).comp md
  · intro x hx
    rw [left x hx, t]
    · abel
    rw [cmag_prod, cmag_real]
    have z : c < -(x.1-b) := by unfold b; linear_combination hx + le_abs_self c + abs_nonneg a
    exact z.trans_le ((neg_le_abs _).trans (le_max_left ..))
  · intro v hv
    rw [right v hv]
    simp [q]

end

/-!
## Adjusting a cone smoothing

On a single cone we can smooth by a compact change in output space.
We will want this compact change at outer scale to license an ordinary
extension, then a *smooth, area-preserving transition* from this change
to one supported on the much smaller scale of the actual vacancy.
-/

open Function

/-- Conjugate to size s. -/
def zoom (F : Plane → Plane) (s : 𝓡) (x : Plane) := s • F (s⁻¹ • x)

variable {F : Plane → Plane} {s : 𝓡} {x : Plane}

lemma Chart.zoomed (hs : Fat s) (hx : Limited x)
    (h : Chart F (s⁻¹ • x) 1) :
    Chart (zoom F s) x 1 := by
  change Chart (fun x => diag s s (F (diag s⁻¹ s⁻¹ x))) x _
  have u := h.comp (diag_chart hs.inv.limited hs.inv.limited hx)
  have v := diag_chart hs.limited hs.limited u.limited
  exact (v.comp (f := fun y => F (s⁻¹ • y)) u).congJac (by field_simp [hs.ne])

lemma Act.zoomed (h : Act F) (hs : ‖s‖ = 1) : Act (zoom F s) :=
  h.diagonal hs hs

lemma Chart.large_zoom (hs : 1 ≤ s) (h : Chart F (s⁻¹ • x) 1) :
    jac (zoom F s) x = 1 ∧ CJetOffset unitSteps (zoom F s) x 1 := by
  have hn : s ≠ 0 := by ctrop [hs]
  constructor
  · have d (a : 𝓡) (y) : DifferentiableAt 𝓡 (diag a a) y :=
      (differentiableAt_id (𝕜 := 𝓡) (x := y)).const_smul a
    change Chart F (diag s⁻¹ s⁻¹ x) _ at h
    have k : DifferentiableAt 𝓡 (fun y => F (diag s⁻¹ s⁻¹ y)) x := h.diff.comp _ (d _ _)
    change jac (fun y => diag s s (F (diag s⁻¹ s⁻¹ y))) x = 1
    rw [jac_comp (d _ _) k, jac_comp h.diff (d _ _),
      diag_j, diag_j, h.jac_eq]
    field_simp
  · -- The output dilation doesn't cost: positive-order jets
    -- get at least one factor of the input contraction.
    let v : VScale := .arch
    have i : VJetOffset v (v.ball 1) (fun y => y) x 1 := .id subset_rfl
    have a := ((h.av.map.jetNorm_ball v).shrink_ball
      (show s⁻¹ ≼ₐ 1 by ctrop [hs])).comp (f := fun y => s⁻¹ • y)
        ((i.const_smul s⁻¹).map)
    unfold zoom
    simpa only [unitSteps, mul_one, mul_inv_cancel₀ hn,
      norm_one] using VJetOffset.sharp (a.const_smul s)

/-- For a map homogeneous from some ordinary radius on, global
regularity and sharp jets follow from ordinary-scale germ control. -/
lemma exterior_act {K} (hk : Fat K) (b : Bijective F)
    (h : ∀ x, Limited x → Chart F x 1)
    (hom : ∀ s : 𝓡, 1 ≤ s → ∀ x, K ≤ rad x → F (s • x) = s • F x) :
    Act F := by
  have eq s (hs : 1 ≤ s) x (hx : K ≤ rad (s⁻¹ • x)) :
      F x = zoom F s x := by
    rw [zoom, ← hom s hs _ hx, smul_inv_smul₀ (by ctrop [hs])]
  let r := K + 1
  have hr := hk.add fat_one
  have kr : K < r := lt_add_one K
  let U := {x | r < rad x}
  let S (x) := rad x / r
  have s1 x (hx : x ∈ U) : 1 ≤ S x := (one_le_div hr.pos).mpr hx.le
  have out x (hx : x ∈ U) : rad ((S x)⁻¹ • x) = r := by
    rw [rad_smul, abs_of_pos (by ctrop [s1 x hx])]
    unfold S; field_simp [(hr.pos.trans hx).ne']
  have lim x (hx : x ∈ U) : Limited ((S x)⁻¹ • x) := by ptrop [out x hx, hr.limited]
  -- At a point x outside, see F locally as a zoom (by *fixed* S x)
  -- of F around an ordinary point.
  have comp x : jac F x = 1 ∧ CJetOffset unitSteps F x 1 := by
    rcases le_or_gt (rad x) r with l | l
    · have c := h x (by ptrop [l, hr.limited])
      exact ⟨c.jac_eq, AvMapAt.sharp c.av.map⟩
    have e : F =ᶠ[𝓝 x] zoom F (S x) := by
      have c : Continuous (fun y : Plane => rad ((S x)⁻¹ • y)) :=
        continuous_rad.comp (f := fun y : Plane => (S x)⁻¹ • y) (by fun_prop)
      exact (c.continuousAt.eventually (lt_mem_nhds (kr.trans_eq (out x l).symm))).mono
        (fun y hy => eq _ (s1 x l) y hy.le)
    have t := (h _ (lim x l)).large_zoom (s1 x l)
    exact ⟨(jac_congr e).trans t.1, t.2.congr e⟩
  refine ⟨b, ?_, fun x => (comp x).1, fun x => (comp x).2⟩
  -- We need global regularity, not just germs; use the variable
  -- zoom parameter to get a single regular formula for the exterior.
  have av : AvReg F := fun x hx => (h x hx).av
  have v : RegularOn F U := by
    have t : RegularOn S U :=
      (Asymptotic.RegOn.rad RegularOn.id fun _ hx => rad_pos.mp (hr.pos.trans hx)).div
      (.const _) (fun _ _ => hr.ne)
    exact (t.smul (av.regOn.comp ((t.inv (fun x hx => by ctrop [s1 x hx])).smul .id)
      lim)).congr fun x hx => eq _ (s1 x hx) x ((out x hx).symm ▸ kr.le)
  have w : RegularOn F {x | rad x < r+1} := av.regOn.mono (fun x (hx : rad x < r+1) =>
    show Limited x from by ptrop [hx, hr.limited])
  refine (w.union v ((OpenRep.Iio _).preimage ni_rad)
    ((OpenRep.Ioi _).preimage ni_rad)).mono (fun x _ => ?_)
  rcases le_or_gt (rad x) r with l | l
  · exact .inl (l.trans_lt (lt_add_one r))
  · exact .inr l

namespace Cone

variable {f : Plane → Plane} (h : Cone f) (g : Round f F)
include h

lemma range_cost : ∃ a b, Fat a ∧ Fat b ∧ ∀ x,
    rad x * a ≤ rad (f x) ∧ rad (f x) ≤ rad x * b := by
  have r := (ni_rad.after h.regular_orbit.ni).mono (subset_univ (Icc 0 1))
  have n := nonempty_Icc.mpr (zero_le_one (α := 𝓡))
  obtain ⟨l, -, low⟩ := kSet_Icc.exists_isMinOn n r
  obtain ⟨u, -, high⟩ := kSet_Icc.exists_isMaxOn n r
  refine ⟨_, _, h.fat_orbit l, h.fat_orbit u, fun x => ?_⟩
  obtain ⟨t, ht, e⟩ := polar x
  have v := (congrArg f e.symm).trans (h.hom (rad_nonneg _) _)
  rw [v, rad_smul, abs_of_nonneg (rad_nonneg x)]
  exact ⟨mul_le_mul_of_nonneg_left (low ht) (rad_nonneg _),
    mul_le_mul_of_nonneg_left (high ht) (rad_nonneg _)⟩

lemma near_zero (hx : x ≈ₛ 0) {r} (hr : Fat r) :
    ∀ᶠ y in aNhd x, rad (f y) ≤ r := by
  obtain ⟨_, b, -, p, t⟩ := h.range_cost
  have a := hr.div p
  rw [hx.aNhd_eq]
  exact Long.rad_basis_zero.eventually_iff.mpr ⟨_, ⟨a.pos, a.unit⟩,
    fun y hy => (t y).2.trans ((lt_div_iff₀ p.pos).mp hy).le⟩

include g

lemma Round.act : Act F := by
  obtain ⟨a, _, p, -, t⟩ := h.range_cost
  refine exterior_act p.inv g.bij (fun _ => g.chart) ?_
  intro s hs x hx
  have k : 1 ≤ rad (f x) := ((inv_le_iff_one_le_mul₀ p.pos).mp hx).trans (t x).1
  rw [g.outside, g.outside k, h.hom (by ctrop [hs])]
  rw [h.hom (by ctrop [hs]), rad_smul]
  exact one_le_mul_of_one_le_of_one_le (hs.trans (le_abs_self s)) k

omit h in
lemma Round.inv_chart (hx : Limited x) : Chart (invFun F) x 1 := by
  obtain ⟨y, rfl⟩ := g.bij.2 x
  have hy : Limited y := by ptrop [hx, g.size y]
  refine (g.chart hy).descend (by ctrop) ?_
  simpa only [leftInverse_invFun g.bij.1 _, one_mul] using Chart.id hy

lemma Round.inv_act : Act (invFun F) := by
  have l := leftInverse_invFun g.bij.1
  have r := rightInverse_invFun g.bij.2
  refine exterior_act fat_one ⟨r.injective, l.surjective⟩ (fun _ => g.inv_chart) ?_
  intro s hs x hx
  obtain ⟨y, rfl⟩ := h.bij.2 x
  have hy := h.hom (zero_le_one.trans hs) y
  have k : 1 ≤ rad (f (s • y)) := by
    rw [hy, rad_smul]
    exact one_le_mul_of_one_le_of_one_le (hs.trans (le_abs_self s)) hx
  rw [← hy, ← g.outside k, ← g.outside hx, l, l]

end Cone

lemma sharp_unit {r} (hr : Limited r) (low : 1 ≼ₐ r) : ‖r‖ = 1 :=
  le_antisymm hr.norm (by simpa using Arch.norm_le low)

lemma norm_fat {r} (hr : Fat r) : ‖r‖ = 1 := sharp_unit hr.limited hr.unit

/-! ## Local output patch -/

/-- First apply `K` to the image: it regularizes the cone and
is supported in radius r. With the cone gone we get to extend.
Then `T` undoes that map down to scale d; only `T` itself needs
to be an admissible finishing move. -/
structure Patch (q : Plane) (f : Plane → Plane) (r d : 𝓡)
    (K T : Plane → Plane) : Prop where
  injective : Injective K
  fixes (y) : r ≤ rad (y-q) → K y = y
  away (y) : Limited y → 1 ≼ₐ rad (y-q) → Chart K y 1
  cone (z) : Limited z → Chart (fun x => K (q + f x)) z 1
  act : Act T
  small : Small T
  finer (y) : d ≤ rad (y-q) → T (K y) = y

lemma zoom_cancel {G} (l : LeftInverse G F) (hs : s ≠ 0) :
    LeftInverse (zoom G s) (zoom F s) := by
  intro x; unfold zoom; rw [inv_smul_smul₀ hs, l, smul_inv_smul₀ hs]

namespace Cone

variable {f : Plane → Plane} (h : Cone f)
include h

lemma Round.zoom_outside (g : Round f F) (hs : 0 < s) (l : s ≤ rad (f x)) :
    zoom F s x = f x := by
  rw [zoom, g.outside, h.hom (by ctrop [hs]), smul_inv_smul₀ hs.ne']
  rw [h.hom (by ctrop [hs]), rad_smul, abs_of_pos (inv_pos.mpr hs)]
  exact (one_le_inv_mul₀ hs).mpr l

/-- K replaces f by its radius r smoothing, and T implements change
of smoothing radius r → d, in cone coordinates centered at q. -/
lemma patch {q r d} (hq : Limited q) (hr : Fat r)
    (hd : 0 < d) (dn : ‖d‖ = 1) (lt : d ≤ r) :
    ∃ K T, Patch q f r d K T := by
  obtain ⟨F, g⟩ := h.round
  let K (y) := q + zoom F r (invFun f (y-q))
  let T (y) := q + zoom F d (zoom (invFun F) r (y-q))
  have e x : K (q+f x) = q + zoom F r x := by
    unfold K
    rw [add_sub_cancel_left, leftInverse_invFun h.inj]
  have a y : K y = q + zoom F r (invFun f (y-q)) := rfl
  have solve y : f (invFun f y) = y := rightInverse_invFun h.bij.2 y
  have fix y (l : r ≤ rad (y-q)) : K y = y := by
    rw [a, g.zoom_outside h hr.pos (by rwa [solve]), solve, add_sub_cancel]
  have fine y (l : d ≤ rad (y-q)) : T (K y) = y := by
    unfold T
    rw [a, add_sub_cancel_left, zoom_cancel (leftInverse_invFun g.bij.1) hr.ne,
      g.zoom_outside h hd (by rwa [solve]), solve, add_sub_cancel]
  have c x (l : Limited x) : Chart (fun z => K (q+f z)) x 1 := by
    simp_rw [e]
    exact ((g.chart (hr.inv.limited.smul l)).zoomed hr l).add_left hq
  refine ⟨_, _, ?_, fix, ?_, c,
    (((Act.unshift q).then ((g.inv_act h).zoomed (norm_fat hr))).then
      ((g.act h).zoomed dn)).then (.translate q), ?_, fine⟩
  · intro x y k
    rw [a, a, add_right_inj] at k
    have k' := ((g.act h).zoomed (norm_fat hr)).bij.1 k
    have k'' := (rightInverse_invFun h.bij.2).injective k'
    exact sub_left_inj.mp k''
  · intro y l hy
    obtain ⟨x, hx⟩ := h.bij.2 (y-q)
    have u : Fat (rad x) := by
      refine ⟨?_, ?_, ?_⟩ <;> ptrop [hy, l, hq, hx, h.size x]
    have l := (limited_iff_rad x).mpr u.2.1
    rw [show y = q + f x by rw [hx, add_sub_cancel]]
    exact ((h.chart u).add_left hq).descend (by ctrop) ((c x l).congJac (by simp))
  · refine ⟨rad q+r, (by ptrop [hq, hr.limited]), fun x l => ?_⟩
    have k : r ≤ rad (x-q) := by
      linear_combination l + cmag_le_rad x + (abs_le.mp (abs_rad_sub_rad_le x q)).2
    simpa only [fix x k] using fine x (lt.trans k)

end Cone

/-- Same scheme with any number of patches; in cone coordinates we
now only promise the chart near the center of that cone. -/
structure Patchwork {ι : Type} (q : ι → Plane) (f : ι → Plane → Plane)
    (s : Finset ι) (d : 𝓡) (K T : Plane → Plane) : Prop where
  injective : Injective K
  act : Act T
  small : Small T
  finer (y) : (∀ i ∈ s, d ≤ rad (y - q i)) → T (K y) = y
  away (y) : Limited y → (∀ i ∈ s, 1 ≼ₐ rad (y - q i)) → Chart K y 1
  cone : ∀ i ∈ s, ∀ z, z ≈ₛ 0 → Chart (fun x => K (q i + f i x)) z 1

/-- Patch any finite number of cones spaced at least 2r apart. -/
theorem patchwork {ι : Type} {q : ι → Plane} {f : ι → Plane → Plane} {r d}
    (hq : ∀ i, Limited (q i)) (h : ∀ i, Cone (f i))
    (hr : Fat r) (sep : ∀ i j, i ≠ j → r+r ≤ rad (q i - q j))
    (hd : 0 < d) (dn : ‖d‖ = 1) (lt : d ≤ r) (s : Finset ι) :
    ∃ K T, Patchwork q f s d K T := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : Act (fun x => x) := by simpa using Act.translate 0
    exact ⟨id, _, injective_id, e, ⟨_, limited_zero, fun _ _ => rfl⟩,
      fun _ _ => rfl, fun _ l _ => Chart.id l, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨K, T, w⟩ := ih
    obtain ⟨L, U, p⟩ := (h i).patch (hq i) hr hd dn lt
    have mem := Finset.mem_insert_self i s

    -- L fixes each old ball. A point it changes thus stays out.
    have gap {j} (hj : j ∈ s) y : r+r ≤ rad (y - q i) + rad (y - q j) := by
      apply (sep i j (by rintro rfl; contradiction)).trans
      rw [rad_sub_rev y (q i)]
      exact rad_triangle ..
    have fix {j} (hj : j ∈ s) y (b : rad (y - q j) ≤ r) : L y = y :=
      p.fixes y (by linear_combination gap hj y + b)
    have split {j} (hj : j ∈ s) y : r ≤ rad (L y - q j) ∨ L y = y :=
      (le_total ..).imp_right fun b => p.injective (fix hj _ b)
    have low {a} (l : r ≤ a) : 1 ≼ₐ a := by ctrop [hr.pos, hr.unit, l]

    have transport {f : Plane → Plane} {y} (c : Chart f y 1)
        (b : ∀ j ∈ s, 1 ≼ₐ rad (f y - q j)) : Chart (K ∘ f) y 1 :=
      ((w.away _ c.limited b).comp c).congJac (by simp)

    -- Compose with the new insertion first: K ∘ L. Near an old cone
    -- the first change is trivial. Near the new one it regularizes, and
    -- the second change then sees an ordinary point away from old cones.
    refine ⟨_, _, w.injective.comp p.injective, w.act.then p.act, p.small.comp w.small, ?_, ?_, ?_⟩
    · intro y b
      have b' j (hj : j ∈ s) : d ≤ rad (L y - q j) := by
        rcases split hj y with l | e
        · exact lt.trans l
        · rw [e]; exact b _ (Finset.mem_insert_of_mem hj)
      rw [Function.comp, w.finer _ b', p.finer _ (b i mem)]
    · intro y l b
      have c := p.away y l (b i mem)
      refine transport c ?_
      intro j hj
      rcases split hj y with k | e
      · exact low k
      · rw [e]; exact b _ (Finset.mem_insert_of_mem hj)
    · intro j hj z hz
      rcases Finset.mem_insert.mp hj with hj | hj
      · subst j
        have c := p.cone z (by ptrop [hz])
        refine transport c ?_
        intro j hj
        apply low
        refine (split hj _).elim id fun e => ?_
        rw [e]
        have a := gap hj (q i + f i z)
        rw [add_sub_cancel_left] at a
        linear_combination a + of_aNhd ((h i).near_zero hz hr)
      · apply (w.cone j hj z hz).congr
        filter_upwards [(h j).near_zero hz hr] with x hx
        exact congrArg K (fix hj _ (by rwa [add_sub_cancel_left]))

end HarmonicTransfer.FoldingLayer.Meander

end

end OAI.MathematicalPhysics.NavierStokes
