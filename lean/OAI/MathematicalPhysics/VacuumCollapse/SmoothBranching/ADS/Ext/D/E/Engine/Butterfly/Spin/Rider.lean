module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Butterfly.Spin.Inflate

/-!
# The rider argument

The key step proving `ButterflyTheory.rider`, giving multilinearity even
under tablet sums. Auxiliary algebras can detect identities among the
mixed coefficients.

Pick a distinguished slot `j` and compare its directions:

* a whole tablet of candidates;
* plus one special candidate, to which we attach a “rider” that it is
  the sum with given weights.

Our algebra lives on knobs plus one spectator; using a wire on that
spectator we have a probe for each candidate. Impose:

* squarefree coefficients omitting `j` agree across probes;
* coefficients containing `j` obey the rider relation.

This is **multiplicative** because that slot occurs only once!
Moreover the algebra is stable in the required sense, since it is
defined by normal linear equations (derivatives and integrals).

So feed in our candidates painted on the wire. `option_bill` means we
don't just have componentwise membership in the algebra; we can exhibit
tensor membership. Thus a spark returns an element of the same algebra
and the rider comes out on its coefficients too.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Butterfly.Spin

set_option autoImplicit false
noncomputable section

open ZoomCalc
open scoped ZoomCalc.Tablet

variable [Zoom] {T R : Type} [Reps T R] [Tabular T]

/-! ## Rider algebra -/

variable {σ : Type} [Finite σ]

open scoped Classical

def weighted (c : T → KC) (F : Option T → KC) :=
  ∫ᶻ t, c t * F (some t) ∂tabZ T

theorem weighted_mul (c : T → KC) (a : KC) (F : Option T → KC) :
    weighted c (fun t => a * F t) = a * weighted c F := by
  unfold weighted
  apply Eq.trans _ (map_integralZ _ _ (LinearMap.mul K KC a)).symm
  exact tabInt_congr fun t => mul_left_comm ..

def Rule (j : σ) (c : T → KC) (S : Finset σ) (F : Option T → KC) : Prop :=
  if j ∈ S then F none = weighted c F else ∀ t, F none = F t

section
variable {j : σ} {c : T → KC} {A B S : Finset σ} {F G : Option T → KC}

omit [Finite σ]

theorem Rule.zero : Rule j c S (fun _ => 0) := by
  simp [Rule, weighted, integralZ_zero]

theorem Rule.mul_right {A : Finset σ} (hf : Rule j c S F)
    (hg : ∀ t, G none = G t) (ha : j ∈ A ↔ j ∈ S) :
    Rule j c A (fun t => G t * F t) := by
  have : G = fun _ => G none := funext fun _ => (hg _).symm
  rw [this]
  unfold Rule at *
  simp only [ha]
  split at hf
  · rw [ite_eq_left ‹_›, weighted_mul, hf]
  · rw [ite_eq_right ‹_›]
    intro t
    rw [hf t]

theorem Rule.mul (hf : Rule j c A F) (hg : Rule j c (S \ A) G) (ha : A ⊆ S) :
    Rule j c S (fun t => F t * G t) := by
  by_cases hj : j ∈ A
  · simp_rw [mul_comm (F _)]
    exact hf.mul_right (by simpa [Rule, hj] using hg) (iff_of_true (ha hj) hj)
  · exact hg.mul_right (by simpa [Rule, hj] using hf) (by simp [hj])

theorem Rule.sum {ι : Type} {s : Finset ι} {F : ι → Option T → KC}
    (h : ∀ k ∈ s, Rule j c S (F k)) :
    Rule j c S (fun t => ∑ k ∈ s, F k t) := by
  by_cases hj : j ∈ S
  · simp only [Rule, ite_eq_left hj, weighted] at h ⊢
    simp_rw [Finset.mul_sum, integralZ_sum]
    exact Finset.sum_congr rfl h
  · simp only [Rule, ite_eq_right hj] at h ⊢
    exact fun t => Finset.sum_congr rfl fun k hk => h k hk t

end

variable (w : Wire (Option T)) (j : σ) (c : T → KC)

def probe (S : Finset σ) (g : Aug σ → KC) (t : Option T) : KC :=
  mixed S (fun z => g (pack (w.mark t) z))

def AlgebraOn : Space (Aug σ) :=
  fun g => Puff _ g ∧ ∀ S, Rule j c S (probe w S g)

section
variable [HullTheory] [ArcTheory]

/-! ### Normal probe equations -/

theorem normal_iter (n : ℕ) (v : Fin n → Aux σ) :
    Hull.NormalOn (Puff σ).unit (fun f b x => iterZ n (f b) x v) := by
  have s := (puff_full (ρ := σ) le_rfl).stable
  induction n with
  | zero => simpa only [iterZ_zero] using Hull.isNormal_id.on s
  | succ n ih =>
    simp only [iterZ_succ']
    have d := Hull.Stable.normalOn_difZ s (v (Fin.last _)) (w := 0)
      (fun _ h _ => h)
    exact (ih _).comp d fun f h =>
      ⟨d.good h (), fun x =>
        (show Puff σ (f ()) from h).hol x |>.hol_difZ_const (.disc ..) _⟩

omit [Finite σ] [HullTheory] [ArcTheory] [Tabular T] in
theorem probe_iter (S : Finset σ) (g : Aug σ → KC) (t : Option T) :
    probe w S g t =
      iterZ S.card g (pack (w.mark t) 0)
        (fun m => pack 0 (unit (S.equivFin.symm m).val)) := by
  rw [probe, mixed, variation_eq]
  apply iterZ_change
  intros
  funext m
  cases m <;> simp [pack]

omit [Tabular T] in
theorem normal_probe (S : Finset σ) (t : Option T) :
    Hull.NormalOn (Puff (Option σ)).unit (fun f b (_ : K) => probe w S (f b) t) := by
  simp only [probe_iter]
  exact (normal_iter ..).then (Hull.normal_pull id (fun _ => .const _))

variable [GenericTheory]

theorem normal_weighted (hc : Lifts c) (S : Finset σ) :
    Hull.NormalOn (Puff (Option σ)).unit
      (fun f b (_ : K) => weighted c (probe w S (f b))) := by
  simp only [weighted, probe_iter]
  refine (normal_iter ..).then (Hull.normal_kernel (tabZ T) id
    (k := fun _ _ => c) (u := fun _ _ t => pack (w.mark (some t)) 0) ?_ ?_)
  · exact fun _ => LiftsOn.id.snd.post hc
  · exact fun _ => (pack_lifts (LiftsOn.id.snd.opt_some.post w.lifts) (.const _)).mono
      (Set.subset_univ _)

omit [Finite σ] [HullTheory] [ArcTheory] [GenericTheory] in
theorem eq_const (f : Unit → Aug σ → KC) (A B : (Aug σ → KC) → KC) :
    ((fun b (_ : K) => A (f b)) = (fun b _ => B (f b))) ↔ A (f ()) = B (f ()) :=
  ⟨fun h => congrFun (congrFun h ()) 0, fun h => funext fun () => funext fun _ => h⟩

theorem stable (hc : Lifts c) : (AlgebraOn w j c).Stable := by
  have s : Hull.Stable (Puff (Option σ)).unit := (puff_full le_rfl).stable
  refine s.forall_of_and (fun S => ?_)
  by_cases hj : j ∈ S
  · simp only [Rule, ite_eq_left hj]
    exact (s.comap_eq (normal_probe w S none) (normal_weighted w c hc S)).congr
      fun f => and_congr_right fun _ => eq_const f (fun g => probe w S g none)
        (fun g => weighted c (probe w S g))
  · simp only [Rule, ite_eq_right hj]
    refine s.forall_of_and (fun t => ?_)
    exact (s.comap_eq (normal_probe w S none) (normal_probe w S t)).congr
      fun f => and_congr_right fun _ =>
        eq_const f (fun g => probe w S g none) (fun g => probe w S g t)

omit [HullTheory] [GenericTheory] in
theorem hol_pack {f : Aug σ → KC} (hf : Puff _ f) (y) :
    HolAt (fun z => f (pack y z)) 0 := by
  refine HolAt.comp (f := pack y) ⟨_, hf.hol _⟩ ⟨0, ?_⟩
  intro _ hg _
  rintro (_|a)
  · exact .const _
  · exact hg.apply a

/-- Fullness: the product rule is what makes this work. -/
theorem full (hc : Lifts c) {b} (hb : 0 ≤ b) : (AlgebraOn w j c).Full b where
  stable := stable w j c hc
  width hf := (puff_full hb).width hf.1
  one := by
    refine ⟨(puff_full hb).one, fun S => ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | h
    · simp [Rule, probe]
    have hh : probe w S 1 = fun _ => 0 := funext fun _ => mixed_const h _
    rw [hh]
    exact .zero
  mul {f g} hf hg := by
    refine ⟨puff_mul hf.1 hg.1, fun S => ?_⟩
    have hh : probe w S (f * g) =
        fun t => ∑ A ∈ S.powerset, probe w A f t * probe w (S \ A) g t :=
      funext fun _ => mixed_mul (hol_pack hf.1 _) (hol_pack hg.1 _) _
    rw [hh]
    exact Rule.sum (F := fun A t => probe w A f t * probe w (S \ A) g t)
      fun A hA => (hf.2 A).mul (hg.2 _) (Finset.mem_powerset.mp hA)

end

/-! ## Inputs belonging to the algebra -/

variable [ArcTheory] [HullTheory] [ElemTheory]

omit [HullTheory] [ElemTheory] in
theorem by_probe (m : σ) {g} (hp : Puff (Option σ) g) (B : Option T → KC)
    (hg : ∀ t z, High 0 z → g (pack (w.mark t) z) = z m • B t)
    (hr : Rule j c {m} B) :
    AlgebraOn w j c g := by
  refine ⟨hp, fun S => ?_⟩
  have e : probe w S g = fun t => slot 0 (fun k => if k = m then B t else 0) S := by
    let := Fintype.ofFinite σ
    funext t
    rw [← mixed_affine]
    refine mixed_congr ?_ S
    filter_upwards [disc_mem_nhdsZ 0] with z hz
    simpa [affine_eq, smul_ite] using hg t z (by simpa [disc] using hz)
  rw [e]
  rcases lt_trichotomy S.card 1 with h | h | h
  · have := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h)
    subst S
    simp only [slot_empty]
    exact .zero
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    simp only [slot_singleton]
    by_cases ha : a = m
    · subst a
      simpa
    · simp only [ite_eq_right ha]
      exact .zero
  · simp only [slot_large _ _ h]
    exact .zero

omit [HullTheory] in
theorem button_other (m : σ) (hne : m ≠ j) :
    AlgebraOn w j c (fun z => (buttons z m : KC)) := by
  refine by_probe w j c m (puff_clip (some m)) (fun _ => 1) ?_ ?_
  · intro t z hz
    change (clip (z m) : KC) = _
    rw [clip_id (hz.apply m)]
    simp [Algebra.smul_def]
  · simp [Rule, hne.symm]

def control (z : Aug σ) (t : T) : KC :=
  buttons z j • ((w.dye (z none) (some t) : KC) + w.dye (z none) none • c t)

variable [GenericTheory]

theorem control_in (t : T) : AlgebraOn w j c (fun z => control w j c z t) := by
  let B (s : Option T) :=
    (w.dye (w.mark s) (some t) : KC) + w.dye (w.mark s) none • c t
  have hb : Rule j c {j} B := by
    rw [Rule, ite_eq_left (Finset.mem_singleton_self _), weighted, tabInt_single t]
    · simp [B, w.dye_mark]
    · intro s hs
      simp [B, w.dye_mark, hs]
  refine by_probe w j c j ?_ B ?_ hb
  · simp only [control, Algebra.smul_def, KC.algebraMap_apply]
    have hp := puff_full (ρ := Option σ) le_rfl
    exact hp.mul (puff_clip _) (stable_add hp.stable
      (puff_tent ..) (hp.mul (puff_tent ..) (full_const hp _)))
  · intro s z hz
    rw [control, buttons_pack, clips_id hz]
    rfl

omit [Finite σ] [ArcTheory] [HullTheory] [ElemTheory] [GenericTheory] [Tabular T] in
theorem control_lifts (hc : Lifts c) : Lifts (Function.uncurry (control w j c)) :=
  ((LiftsOn.id.fst.apply (some j)).post lifts_clip).smul
    ((((LiftsOn.id.fst.apply none).sub (LiftsOn.id.snd.opt_some.post w.lifts)).post
      lifts_tent).ofK.add
      ((((LiftsOn.id.fst.apply none).sub (.const _)).post lifts_tent).smul
        (LiftsOn.id.snd.post hc)))

/-! ## Application -/

variable [DecidableEq σ] {i : Type} [Finite i] {h : Hearth i} {f : Furnace i} {l : Load}
variable [Axis.Theory] {r : Fuel i → KC} {k : Fuel i}
variable {j c}

theorem rider_paid (hr : Spark h f l r) (hl : h.Lit f l)
    {v : σ → Fuel i} {S : Finset σ} {u : T → Fuel i}
    (hk : h.Paid f l k) (hv : ∀ m, h.Fits f l (v m)) (hj : j ∈ S)
    (hu : ∀ t, h.Fits f l (u t)) (hjnt : Fuel.Joint u)
    (hc : Lifts c) (he : v j = Fuel.blend c u) :
    variation r k v S =
      ∫ᶻ t, c t * variation r k (Function.update v j (u t)) S ∂tabZ T := by
  obtain ⟨w⟩ := wire (Option T)
  have hP := full w j c hc hl.valid.pos.le
  let U : Option T → Fuel i := fun
    | none => v j
    | some t => u t
  let V (z : Aug σ) := Function.update v j (w.paint U (z none))
  let g z := affine k (V z) (buttons z)
  have hV z m : h.Fits f l (V z m) := by
    by_cases hm : m = j
    · subst m
      simpa [V] using w.paint_fits U hl (fun | none => hv j | some t => hu t) (z none)
    · simpa [V, hm] using hv m
  have hg : Fire h f l (AlgebraOn w j c) g := by
    refine affine_fire hl hP (fun _ => hk) (Weft.paid hl hP hk) hV buttons_price ?_
    intro m
    by_cases hm : m = j
    · subst m
      simp only [V, Function.update_self, w.option_bill U c he, blend_left]
      exact Weft.fabric_blend hl hP (fun t => (hu t).wild) hjnt
        (control_in w j c) (control_lifts w j c hc)
    · simp only [V, Function.update_of_ne hm]
      exact Weft.wild hl hP (hv m).wild (button_other w j c m hm)
  have p : probe w S (fun z => r (g z)) =
      fun t => variation r k (Function.update v j (U t)) S := by
    funext t
    rw [variation_eq_mixed]
    refine mixed_congr ?_ S
    filter_upwards [disc_mem_nhdsZ 0] with z hz
    dsimp only [g, V]
    rw [buttons_pack, clips_id (by simpa [disc] using hz)]
    simp only [pack, w.paint_mark]
  have h := (hr.glow hg).2 S
  rw [p, Rule, ite_eq_left hj, weighted] at h
  simpa [U] using h

public theorem rider (hr : Spark h f l r) (hl : h.Lit f l)
    {v : σ → Fuel i} {S : Finset σ} {u : T → Fuel i}
    (hk : h.Paid f l k) (hv : ∀ m, h.Wild (v m)) (hj : j ∈ S)
    (hu : h.Gang u) (hc : Lifts c) (he : v j = Fuel.blend c u) :
    variation r k v S =
      ∫ᶻ t, c t * variation r k (Function.update v j (u t)) S ∂tabZ T := by
  obtain ⟨b, hb, hd⟩ := ((hl.scale_all hv).and (hl.scale_family hu.wild hu.bound)).exists
  let a := ∏ _m ∈ S, mon (-b)
  have scale {y : σ → Fuel i} (hy : ∀ m, h.Fits f l (mon b • y m)) :
      variation r k y S = a • variation r k (fun m => mon b • y m) S := by
    simpa only [smul_smul, ← mon_add, neg_add_cancel, mon_zero, one_smul] using
      variation_rescale ⟨_, hol hl hr hk hy⟩ (fun _ => mon (-b)) S
  rw [scale hb, rider_paid hr hl hk hb hj hd (hu.joint.real_smul _) hc
    (by rw [he, blend_right]), ← integralZ_smul]
  refine tabInt_congr fun t => ?_
  let y := Function.update v j (u t)
  have hy (m) : h.Fits f l (mon b • y m) := by
    by_cases hm : m = j
    · subst m; simpa [y] using hd t
    · simpa [y, hm] using hb m
  have e : Function.update (fun m => mon b • v m) j (mon b • u t) =
      fun m => mon b • y m := by
    funext m
    by_cases hm : m = j <;> simp [y, hm]
  rw [e, ← mul_smul_comm, ← scale hy]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Butterfly.Spin
