module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Meander.Cone
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Prices
public import OAI.Analysis.AsymptoticField.Proper


open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace HarmonicTransfer.FoldingLayer.Meander

open Analysis.AsymptoticField Meridian Meridian.Disk
open scoped FastNormed FastCol FastAv

variable [Scale]

open Function

/-! ## Round disk -/

variable {a b : 𝓡} {x : Plane}

/-- Closed disk, argument is radius squared. -/
def region (a : 𝓡) := {x : Plane | rsq x ≤ a}

lemma region_mono (h : a ≤ b) : region a ⊆ region b :=
  fun _ hx => le_trans hx h

open Cone in
lemma region_compact (ha : Limited a) : ACompact (region a) := by
  have e : region a = spin '' (Icc 0 a ×ˢ Icc 0 1) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨t, ht, h⟩ := spin_onto x
      exact ⟨(rsq x, t), ⟨⟨rsq_nonneg x, hx⟩, ht⟩, h⟩
    · rintro _ ⟨⟨r, t⟩, ⟨⟨hr, k⟩, _⟩, rfl⟩
      exact (spin_rsq hr t).trans_le k
  have i : NearlyInternal spin := (ni_csqrt.after NearlyInternalOn.id.fst).smul
    (regular_circ.ni.after NearlyInternalOn.id.snd)
  refine ⟨e.symm ▸ (kSet_Icc.prod kSet_Icc).image i.onSet, ?_⟩
  rintro x (hx : rsq x ≤ a)
  ptrop [ha, hx]

open Long in
lemma region_neighbor (ha : Limited a) (h : Fat (b-a)) (hx : x ∈ region a) :
    region b ∈ aNhd x := by
  have z : Above (b-a) := ⟨h.pos, h.unit⟩
  exact rsq_neighbor ((region_compact ha).limited hx) (z.mono (sub_le_sub_left hx b))

private lemma split (ha : Fat a) (h : Fat (b-a)) :
    ∃ m, Fat m ∧ Fat (m-a) ∧ Fat (b-m) := by
  have t := h.div fat_two
  exact ⟨_, ha.add t, by simpa, by convert t using 1; ring⟩

/-! ## Compact diffeomorphisms -/

variable {F G : Plane → Plane}

/-- Compact support (ordinary scale) for a change of coordinates. -/
def Small (F : Plane → Plane) : Prop :=
  ∃ c, Limited c ∧ ∀ x, c < cmag x → F x = x

lemma Small.comp (g : Small G) (f : Small F) : Small (fun x => G (F x)) := by
  obtain ⟨a, ha, ea⟩ := f
  obtain ⟨b, hb, eb⟩ := g
  refine ⟨max a b, (max_choice a b).elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb), ?_⟩
  intro x hx
  obtain ⟨ax, bx⟩ := max_lt_iff.mp hx
  simp only [ea _ ax, eb _ bx]

lemma Small.reg (hf : Small F) (h : AvReg F) : Regular F := by
  obtain ⟨c, hc, e⟩ := hf
  have s : OpenRep {x : Plane | cmag x < c+1} := (OpenRep.Iio _).preimage ni_cmag
  have t : OpenRep {x : Plane | c < cmag x} := (OpenRep.Ioi _).preimage ni_cmag
  apply ((h.regOn.mono ?_).union (RegularOn.id.congr ?_) s t).mono
  · intro x _
    rcases le_or_gt (cmag x) c with h'|h'
    · exact .inl (h'.trans_lt (lt_add_one _))
    · exact .inr h'
  · rintro x (hx : cmag x < _)
    change Limited x
    actrop [hc, hx]
  · exact fun x hx => e x hx

lemma Small.remote (hf : Small F) (hx : ¬Limited x) : F =ᶠ[𝓝 x] id := by
  obtain ⟨c, hc, e⟩ := hf
  have cp : c < cmag x := lt_of_not_ge (fun h => hx (by actrop [hc, h]))
  have t : OpenRep {x : Plane | c < cmag x} := (OpenRep.Ioi _).preimage ni_cmag
  exact eventually_of_mem (t.isOpen.mem_nhds cp) (fun x h => e x h)

lemma Small.limited (hf : Small F) (hx : F x ≠ x) : Limited x :=
  not_not.mp (fun h => hx (hf.remote h).self_of_nhds)

open Long

lemma above_one : Above (1 : 𝓡) := ⟨zero_lt_one, by ctrop⟩

lemma Chart.panel (h : Chart F x 1) : Panel F x :=
  ⟨h.av, h.jac_eq.symm ▸ above_one⟩

lemma panel_congr (h : Panel F x) (e : G =ᶠ[aNhd x] F) : Panel G x :=
  ⟨h.av.congr e, (jac_congr (e.filter_mono (nhds_le_aNhd _))).symm ▸ h.above⟩

lemma panel_comp (h : Panel F x) : Panel (fun y => G (F y)) x ↔ Panel G (F x) := by
  have z (g : AvRegAt G (F x)) :
      Above (jac (fun y => G (F y)) x) ↔ Above (jac G (F x)) := by
    rw [jac_comp g.reg.diff h.av.reg.diff, Above, Above, mul_pos_iff_of_pos_right h.above.pos]
    refine and_congr_right fun _ => ?_
    constructor <;> intro e <;> actrop [e, h.above.fat, (jac_av h.av.map).limited]
  exact ⟨fun k => ⟨h.descend k.av, (z (h.descend k.av)).mp k.above⟩,
    fun g => ⟨g.av.comp h.av, (z g.av).mpr g.above⟩⟩

/-- A compactly supported ordinary diffeomorphism; bijectivity
is automatic from the local condition (`Nice.bij`). -/
structure Nice (F : Plane → Plane) : Prop where
  small : Small F
  panel ⦃x : Plane⦄ : Limited x → Panel F x

namespace Nice

lemma av (h : Nice F) : AvReg F := fun _ hx => (h.panel hx).av

lemma reg (h : Nice F) : Regular F := h.small.reg h.av

lemma comp (g : Nice G) (h : Nice F) : Nice (G ∘ F) :=
  ⟨g.small.comp h.small, fun _ hx => (panel_comp (h.panel hx)).mpr (g.panel (h.av hx).limited)⟩

lemma above (h : Nice F) (x) : Above (jac F x) := by
  by_cases l : Limited x
  · exact (h.panel l).above
  rw [jac_congr (h.small.remote l), show id = (fun y : Plane => y) from rfl, jac_id]
  exact above_one

lemma bij (h : Nice F) : Bijective F := by
  obtain ⟨_, l, k⟩ := h.small
  refine h.reg.bijective_of_compact_change (fun x => ?_) (aCompact_cmag l).kset.isBounded
    (fun x hx => k x (lt_of_not_ge hx))
  exact bijective_of_jac (h.above x).pos.ne'

/-- Verify the diffeomorphism condition just on an ordinary compact
containing the support. -/
lemma of_compact {K} (k : ACompact K) (h : EqOn F id Kᶜ) (p : ∀ x ∈ K, Panel F x) :
    Nice F := by
  obtain ⟨r, _, d⟩ := k.bounded
  refine ⟨⟨_, limited_fixed r, fun x hx => h (fun m => (d _ m).not_gt hx)⟩, fun x hx => ?_⟩
  -- Either x is near some point of K, or we can work away from K.
  by_cases j : residue x ∈ residue '' K
  · obtain ⟨y, hy, e⟩ := j
    exact ((anear_iff_residue hx (k.limited hy)).mpr e.symm).mem (p y hy).eventually
  · refine panel_congr (Chart.id hx).panel ?_
    filter_upwards [tendsto_residue hx (k.compact_residue.isClosed.isOpen_compl.mem_nhds j)]
      with y hy
    exact h fun m => hy (mem_image_of_mem _ m)

end Nice

/-! ## Isotopy -/

/-- Can extend, as a diffeomorphism (not necessarily preserving area). -/
def Extendable (a : 𝓡) (F : Plane → Plane) := ∃ H, Nice H ∧ EqOn H F (region a)

lemma extendable_id (a : 𝓡) : Extendable a (fun x => x) :=
  ⟨_, ⟨⟨0, limited_zero, fun _ _ => rfl⟩, fun _ hx => (Chart.id hx).panel⟩, fun _ _ => rfl⟩

lemma Extendable.congr (h : Extendable a F) (e : EqOn F G (region a)) : Extendable a G :=
  h.imp fun _ k => ⟨k.1, k.2.trans e⟩

/-- Extendability survives compact perturbations (on a larger disk)
provided they introduce no singularities. Make a compact
change of coordinates in the *target*. -/
lemma Extendable.perturb {K U} (k : ACompact K) (u : ∀ x ∈ K, U ∈ aNhd x)
    (sub : region a ⊆ K) (inj : InjOn F U)
    (p : ∀ x ∈ K, Panel F x) (q : ∀ x ∈ K, Panel G x) (e : EqOn F G Kᶜ)
    (h : Extendable a F) : Extendable a G := by
  classical
  let T := (F '' U).piecewise (G ∘ invFunOn F U) id
  have t x (hx : x ∈ U) : T (F x) = G x := by
    simp [T, mem_image_of_mem F hx, inj.leftInvOn_invFunOn hx]
  have n : Nice T := by
    refine .of_compact (k.imageAt (fun x hx => (p x hx).av)) ?_ ?_
    · intro y hy
      by_cases m : y ∈ F '' U
      · obtain ⟨x, hx, rfl⟩ := m
        exact (t x hx).trans (e (fun h => hy (mem_image_of_mem F h))).symm
      · simp [T, m]
    · rintro _ ⟨x, hx, rfl⟩
      exact (panel_comp (p x hx)).mp (panel_congr (q x hx) (eventually_of_mem (u x hx) t))
  obtain ⟨_, m, g⟩ := h
  exact ⟨_, n.comp m, fun x hx =>
    (congrArg T (g hx)).trans (t x (of_aNhd (u x (sub hx))))⟩

private lemma panel_step {F : Plane → Plane → Plane} {t}
    (a : AvRegAt (uncurry F) (t, x)) (h : Panel (F t) x) :
    ∀ᶠ y in aNhd (t, x), Panel (F y.1) y.2 := by
  filter_upwards [a.eventually, h.above.along (x := (t, x))
    (Asymptotic.AvMapAt.jac_right a.map).map] with y ay hy
  exact ⟨((AvMapAt.const y.1).prod .id).thenAv ay, hy⟩

/-- Carry a predicate along the interval by local constancy
in the ordinary topology (use actual reals as well). -/
private lemma propagate {P : 𝓡 → Prop} (h : P 0)
    (step : ∀ t ∈ Icc (0:𝓡) 1, ∀ᶠ w in aNhd (t, t),
      w.1 ∈ Icc (0:𝓡) 1 → P w.1 → P w.2) : P 1 := by
  let f (r : unitInterval) := fixed r.val
  have ran r : f r ∈ Icc (0:𝓡) 1 := by
    simpa [f] using And.intro (fixed_le.mpr r.2.1) (fixed_le.mpr r.2.2)
  have lc : IsLocallyConstant (fun r => P (f r)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr (fun r => ?_)
    have t : Tendsto f (𝓝 r) (aNhd (f r)) := by
      simpa only [Function.comp_def, sfixed_real] using
        (tendsto_sfixed 𝓡 r.val).comp (continuous_subtype_val.tendsto r)
    have c : Tendsto (fun _ => f r) (𝓝 r) (aNhd (f r)) :=
      tendsto_const_nhds.mono_right (nhds_le_aNhd _)
    have w := step _ (ran r)
    rw [aNhd_prod] at w
    filter_upwards [(t.prodMk c).eventually w, (c.prodMk t).eventually w]
      with u hu hr using propext ⟨hu (ran u), hr (ran r)⟩
  have e := lc.apply_eq_of_preconnectedSpace 0 1
  simp [f] at e
  exact e.mp h

/-- Extendability on the smaller disk propagates along an isotopy of the larger. -/
lemma Extendable.isotopy {F : 𝓡 → Plane → Plane} (ha : Fat a) (h : Fat (b-a))
    (av : ∀ t ∈ Icc 0 1, ∀ x ∈ region b, AvRegAt (uncurry F) (t, x))
    (pos : ∀ t ∈ Icc 0 1, ∀ x ∈ region b, Above (jac (F t) x))
    (inj : ∀ t ∈ Icc 0 1, InjOn (F t) (region b))
    (start : Extendable a (F 0)) : Extendable a (F 1) := by
  obtain ⟨m, hm, h₁, h₂⟩ := split ha h
  have sm := region_mono (sub_pos.mp h₂.pos).le
  have p t (ht : t ∈ Icc (0:𝓡) 1) x (hx : x ∈ region m) : Panel (F t) x :=
    ⟨((AvMapAt.const t).prod .id).thenAv (av t ht x (sm hx)), pos t ht x (sm hx)⟩
  -- Cut the step from u to v off in the annulus between a and m.
  let χ x := cramp a (m-a) (rsq x)
  let r (w : Plane) x := w.2 + χ x * (w.1 - w.2)
  let G w x := F (r w x) x
  refine propagate (P := fun t => Extendable a (F t)) start (fun t ht => ?_)
  have k := region_compact hm.limited
  have step : ∀ᶠ w in aNhd (t, t), ∀ x ∈ region m, Panel (G w) x := by
    refine k.uniform_aNhd (fun x hx => panel_step ?_ ?_)
    · have l : Limited t := by actrop [ht.1, ht.2]
      refine AvRegAt.comp (g := uncurry F) (f := fun y : Plane × Plane => (r y.1 y.2, y.2)) ?_ ?_
      · simpa [r] using av t ht x (sm hx)
      · have i := AvRegAt.id ((l.prod l).prod (k.limited hx))
        have c := (((Asymptotic.AvRegAt.rsq i.snd).sub (.const ha.limited)).div
          (.const h₁.limited) h₁.unit).cstep
        exact (i.fst.snd.add (c.mul (i.fst.fst.sub i.fst.snd))).prod i.snd
    · simpa [G, r] using p t ht x hx
  filter_upwards [step] with w hw hu h'
  refine (h'.perturb k (fun _ => region_neighbor hm.limited h₂)
    (region_mono (sub_pos.mp h₁.pos).le) (inj _ hu) (p _ hu) hw ?_).congr ?_
  · intro x hx
    have c : χ x = 1 := cramp.right h₁.pos (by simpa using (le_of_not_ge hx : m ≤ rsq x))
    simp [G, r, c]
  · intro x hx
    have c : χ x = 0 := cramp.left h₁.pos hx
    simp [G, r, c]

/-! ## Linear isotopy -/

lemma region_limited_pair (ha : Fat a) (h : Fat (b-a)) {t : 𝓡} (ht : t ∈ Icc 0 1)
    (hx : x ∈ region b) : Limited (t, x) :=
  (by actrop [ht.1, ht.2] : Limited t).prod
    ((region_compact (by simpa using h.limited.add ha.limited)).limited hx)

lemma extendable_sign (ha : Fat a) (h : Fat (b-a)) {s : 𝓡} (sq : s^2 = 1) :
    Extendable a (fun x => s • x) := by
  obtain ⟨u, hu, e⟩ := exists_circ (x := (s, 0)) (by simp [rsq, sq])
  refine (Extendable.isotopy (F := fun t => rot (t*u)) ha h ?_ ?_ ?_ ?_).congr ?_
  · intro t ht x hx
    have i := AvRegAt.id (region_limited_pair ha h ht hx)
    exact Asymptotic.AvRegAt.rot (i.fst.mul (.const (by actrop [hu.1, hu.2]))) i.snd
  · intros; rw [jac_rot]; exact above_one
  · intro t _
    exact (show LeftInverse (rot _) _ from fun _ => rot_neg_rot ..).injective.injOn
  · exact (extendable_id a).congr fun _ _ => by simp
  · intro x _
    simp [rot, e, cmul]
    rfl

/-- The linear case: join to identity by at most two elementary paths. -/
lemma extendable_linear (ha : Fat a) (h : Fat (b-a))
    (L : Plane →L[𝓡] Plane) (av : AvReg L)
    (j : wedge (L (1, 0)) (L (0, 1)) = 1) : Extendable a L := by
  -- Join L to id or -id by straight interpolation, choosing by sign of trace.
  let tr := wedge (1, 0) (L (0, 1)) + wedge (L (1, 0)) (0, 1)
  obtain ⟨s, ls, sq, e⟩ : ∃ s, Limited s ∧ s^2 = 1 ∧ 0 ≤ s * tr := by
    rcases le_total 0 tr with e | e
    · exact ⟨1, by simp [e]⟩
    · exact ⟨-1, by simp [e]⟩
  let P (t : 𝓡) : Plane →L[𝓡] Plane :=
    ((1-t)*s) • ContinuousLinearMap.id 𝓡 Plane + t • L
  have p (t : 𝓡) (ht : t ∈ Icc 0 1) x : Above (jac (P t) x) := by
    have lb : 1/2 ≤ jac (P t) x := by
      rw [jac, (P t).fderiv]
      simp only [P, add_apply, smul_apply, ContinuousLinearMap.id_apply]
      simp only [wedge_add_left, wedge_add_right, wedge_smul_left, wedge_smul_right, j,
        show wedge (R := 𝓡) (1, 0) (0, 1) = 1 by simp [wedge]]
      dsimp [tr] at e
      linear_combination
        2 * sq_nonneg (t-1/2) - (1-t)^2 * sq +
        mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ht.1) e
    exact above_one.div_two.mono lb
  refine (Extendable.isotopy (F := fun t => P t) ha h ?_ (fun t ht x _ => p t ht x)
    ?_ ?_).congr ?_
  · intro t ht x hx
    have i := AvRegAt.id (region_limited_pair ha h ht hx)
    exact ((((AvRegAt.const limited_one).sub i.fst).mul (.const ls)).smul i.snd).add
      (i.fst.smul (i.snd.thenAv (av i.snd.limited)))
  · intro t ht
    have z := (bijective_of_jac (p t ht 0).pos.ne').1
    rw [(P t).fderiv] at z
    exact z.injOn
  · exact (extendable_sign ha h sq).congr fun _ _ => by simp [P]
  · intro x _; simp [P]

/-! ## Isotopy from the derivative -/

/-- Zoom from derivative to original map (also restoring any translation). -/
def alexander (F : Plane → Plane) (t : 𝓡) : Plane → Plane :=
  if t = 0 then fderiv 𝓡 F 0 else fun x => t⁻¹ • (F (t • x) - F 0) + t • F 0

lemma alexander_d {t : 𝓡} (h : DifferentiableAt 𝓡 F (t • x)) :
    fderiv 𝓡 (alexander F t) x = fderiv 𝓡 F (t • x) := by
  rw [alexander]
  split_ifs with n
  · rw [ContinuousLinearMap.fderiv, n, zero_smul]
  · have d := h.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := 𝓡) x).const_smul t)
    refine (((d.sub_const (F 0)).const_smul t⁻¹).add_const (t • F 0)).fderiv.trans ?_
    apply ContinuousLinearMap.ext; intro v
    simp [n]

/-- Joint ordinary regularity for zoom, even at zero time. Write the
divided difference as the average of the derivative along a segment. -/
lemma alexander_av {p : 𝓡 × Plane} (hp : Limited p)
    (a : ∀ s ∈ uIcc (0 : 𝓡) 1, AvRegAt F (s • (p.1 • p.2))) :
    AvRegAt (uncurry (alexander F)) p := by
  let U := {y | Limited y ∧ AvRegAt F y}
  have op : AOpen U := fun _ hy => hy.1.eventually.and hy.2.eventually
  have seg : ∀ᶠ q in aNhd p, ∀ s ∈ uIcc (0 : 𝓡) 1, s • (q.1 • q.2) ∈ U := by
    have k := aCompact_uIcc limited_zero limited_one
    refine k.uniform_aNhd fun s hs => ?_
    have i := AvRegAt.id (hp.prod (k.limited hs))
    have v := i.snd.smul (i.fst.fst.smul i.fst.snd)
    exact v.tendsto (op ⟨v.limited, a s hs⟩)
  have g : RegularOn F U := regularOn_of_av (fun _ h => h.1) (fun _ h => h.2)
  have l : Limited (F 0) := by simpa using (a _ left_mem_uIcc).limited
  have i := AvRegAt.id hp
  have q := i.fst.smul i.snd
  refine ((chordAvg_av (g := F) (.const 0) q.map (by simpa using q.limited) i.snd
    (fun s hs => by simpa using (a s hs).map)).add (i.fst.smul (.const l))).congr ?_
  filter_upwards [seg] with ⟨t, x⟩ h
  by_cases n : t = 0
  · simp [uncurry, alexander, n, chordAvg, intervalIntegral_const, cdir_apply]
  · simp only [uncurry, alexander, ite_eq_right n]
    rw [RegOn.chordAvg g op.isOpen (fun s hs => by simpa using h s hs) t⁻¹ (by simp [n])]

/-- Extend a regular area embedding as a compact diffeomorphism. -/
lemma extendable (ha : Fat a) (h : Fat (b-a)) (inj : InjOn F (region b))
    (c : ∀ x ∈ region b, Chart F x 1) : Extendable a F := by
  have c0 := c 0 (region_mono (sub_pos.mp h.pos).le (by simpa [region] using ha.pos.le))
  have shrink {t : 𝓡} (ht : t ∈ Icc 0 1) {x} (hx : x ∈ region b) : t • x ∈ region b := by
    rw [region, mem_ofPred_eq, rsq_smul]
    exact (mul_le_of_le_one_left (rsq_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans hx
  refine (Extendable.isotopy (F := alexander F) ha h ?_ ?_ ?_ ?_).congr ?_
  · intro t ht x hx
    refine alexander_av (region_limited_pair ha h ht hx) fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    exact (c _ (shrink hs (shrink ht hx))).av
  · intro t ht x hx
    have w := c _ (shrink ht hx)
    rw [jac, alexander_d w.diff, ← jac, w.jac_eq]
    exact above_one
  · intro t ht
    rw [alexander]
    split_ifs with n
    · exact (bijective_of_jac (c0.jac_eq.symm ▸ one_ne_zero)).1.injOn
    · intro x hx y hy e
      have m := sub_left_inj.mp (smul_right_injective _ (inv_ne_zero n) (add_right_cancel e))
      exact smul_right_injective _ n (inj (shrink ht hx) (shrink ht hy) m)
  · rw [alexander, ite_eq_left rfl]
    refine extendable_linear ha h _ (fun x hx => ?_) c0.jac_eq
    simpa only [cdir_apply] using (((AvMapAt.const 0).prod .id).thenAv (c0.av.map.tangent hx))
  · intro x _
    simp [alexander]

/-- An ordinary-scale area embedding defined around a closed disk has a compact
area-preserving extension. -/
theorem extend (ha : Fat a) (h : Fat (b-a)) (inj : InjOn F (region b))
    (c : ∀ x ∈ region b, Chart F x 1) :
    ∃ H, Nice H ∧ (∀ x, jac H x = 1) ∧ EqOn H F (region a) := by
  obtain ⟨m, l, h₁, h₂⟩ := split ha h
  obtain ⟨G, g, e⟩ := extendable l h₂ inj c
  -- Precompose by the inverse of the density map for jac G.
  let W := Density.map (jac G)
  have w := Density.avr (Density.regular_jac g.reg) (fun _ hx => jac_av (g.av hx).map)
    (fun x => (g.above x).pos) (fun x => (g.above x).fat)
  let H := G ∘ invFun W
  have eq : (fun x => H (W x)) = G :=
    funext fun x => congrArg G (leftInverse_invFun w.bij.injective x)
  have r : Regular H := g.reg.after w.inv_regular
  have j (x : Plane) : jac H x = 1 := by
    obtain ⟨y, rfl⟩ := w.bij.surjective x
    apply mul_right_cancel₀ (b := jac W y) (by rw [w.jac_eq]; exact (g.above y).pos.ne')
    rw [← jac_comp r.atPoint.diff w.regular_map.atPoint.diff, eq, w.jac_eq, one_mul]
  have ev (x) (hx : W x = x) : H x = G x := by simpa [hx] using congrFun eq x
  refine ⟨H, ⟨?_, fun x hx => ⟨g.av.comp w.inv_avr hx, (j x).symm ▸ above_one⟩⟩, j, ?_⟩
  · obtain ⟨d, ld, s⟩ := g.small
    refine ⟨2*d, (limited_ofNat _).mul ld, fun x hx => ?_⟩
    have out y (hy : rsq x ≤ rsq y) : G y = y := by
      have hxy : rad x ≤ rad y :=
        le_of_sq_le_sq (by simpa [sq_rad]) (rad_nonneg _)
      exact s y (by linarith only [hx, cmag_le_rad x, hxy, rad_le_cmag y])
    exact (ev x (Density.map_outer_jac g.reg out)).trans (out x le_rfl)
  · have jt y (hy : y ∈ region a) : jac G y = 1 :=
      ((c y (region_mono (sub_pos.mp h.pos).le hy)).congr (g := G)
        (eventually_of_mem (region_neighbor ha.limited h₁ hy) (fun _ hz => e hz))).jac_eq
    exact fun x hx => (ev x (Density.map_inner fun y hy => jt y (hy.trans hx))).trans
      (e (region_mono (sub_pos.mp h₁.pos).le hx))

end HarmonicTransfer.FoldingLayer.Meander

end

end OAI.MathematicalPhysics.NavierStokes
