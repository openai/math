module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Tame representatives and jets; drawing symbols locally

`DrawsAt f g a` bundles the hypotheses on a neighbourhood to apply
derivative transfer; this file does not yet need a transfer theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

open Ultra Filter Topology

variable [Zoom]

section Tame

variable {A B R S T : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T]
  {g g' : Hy (R → S)} {U : Set A} {a : A}

omit [Zoom] in
private theorem exists_std_of_le {n : ℕ} {k : Hy ℕ} (h : Ev (k ≤ n)) :
    ∃ i : ℕ, Ev (k = i) := by
  induction n with
  | zero => exact ⟨0, h.mono fun h => Nat.eq_zero_of_le_zero h⟩
  | succ n ih =>
    rcases ev_or.mp (h.mono fun h => h.eq_or_lt) with h | h
    · exact ⟨_, h⟩
    exact ih (h.mono Nat.le_of_lt_succ)

omit [Zoom] in
theorem allJetAt_iff {b : Budget} {M : Hy ℝ} {x : Hy R} :
    AllJetAt b M g x ↔ ∀ n : ℕ, Ev (ContDiffAt ℝ n g x) ∧
      ‖iteratedFDeriv ℝ n g x‖ ≲[b] M := by
  refine ⟨fun h n => ⟨(h n).cd, (h n).iter (.of_forall le_rfl)⟩,
    fun h n => JetAt.of_iter (h n).1 fun _ hk => ?_⟩
  obtain ⟨i, hi⟩ := exists_std_of_le hk
  refine .trans (.of_abs_le ?_) (h i).2
  filter_upwards [hi] with _ eq
  rw [eq]

theorem tameZ_iff : TameZ g U ↔ ∀ ⦃a⦄, a ∈ U → ∀ ⦃x : Hy R⦄, Reads a x → AllJetAt wide 1 g x :=
  ⟨fun h _ ha _ hx => allJetAt_iff.mpr (h ha hx), fun h _ ha _ hx => allJetAt_iff.mp (h ha hx)⟩

namespace TameZ

theorem jet {x : Hy R} (hg : TameZ g U) (ha : a ∈ U) (hx : Reads a x) :
    AllJetAt wide 1 g x :=
  tameZ_iff.mp hg ha hx

theorem const {c : Hy S} (hc : Moderate ‖c‖) : TameZ (fun _ => c) U :=
  tameZ_iff.mpr fun _ _ _ _ => .const hc

theorem add (hg : TameZ g U) (hg' : TameZ g' U) : TameZ (fun x => g x + g' x) U :=
  tameZ_iff.mpr fun _ ha _ hx => (hg.jet ha hx).add (hg'.jet ha hx)

theorem neg (hg : TameZ g U) : TameZ (fun x => -g x) U :=
  tameZ_iff.mpr fun _ ha _ hx => (hg.jet ha hx).neg

theorem sub (hg : TameZ g U) (hg' : TameZ g' U) : TameZ (fun x => g x - g' x) U :=
  tameZ_iff.mpr fun _ ha _ hx => (hg.jet ha hx).sub (hg'.jet ha hx)

theorem smul {c : Hy (R → ℝ)} (hc : TameZ c U) (hg : TameZ g U) :
    TameZ (fun x => c x • g x) U :=
  tameZ_iff.mpr fun _ ha _ hx => by
    simpa only [mul_one] using (hc.jet ha hx).smul (hg.jet ha hx)

theorem comp [Reps B S] {f : A → B} {V : Set B} {d : Hy (S → T)}
    (hd : TameZ d V) (hg : TameZ g U) (hf : ModelsOn f g U) (hm : Set.MapsTo f U V) :
    TameZ (fun x => d (g x)) U :=
  tameZ_iff.mpr fun _ ha _ hx => (hg.jet ha hx).comp_left (hd.jet (hm ha) (hf ha hx))

protected theorem fderiv (hg : TameZ g U) : TameZ (fderiv ℝ g) U :=
  tameZ_iff.mpr fun _ ha _ hx => (hg.jet ha hx).fderiv

end TameZ
end Tame

section Draws

variable {A B R S : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S]
  [Prices A] {g g' : Hy (R → S)} {f f' : A → B} {U : Set A} {a : A}

section
variable [Sub A]

/-- The symbol `f` is drawn by the raw function `g` locally at `a`: there it
models `f`, is smooth and has derivatives of moderate growth. -/
@[expose]
def DrawsAt (f : A → B) (g : Hy (R → S)) (a : A) : Prop :=
  ∃ U, NearZ a U ∧ ModelsOn f g U ∧ TameZ g U

theorem ModelsOn.drawsAt (h : ModelsOn f g U) (t : TameZ g U) (ha : NearZ a U) :
    DrawsAt f g a :=
  ⟨_, ha, h, t⟩

theorem drawsAt_iff :
    DrawsAt f g a ↔ ∀ᶠ b in nhdsZ a, ∀ ⦃x : Hy R⦄, Reads b x →
      Reads (f b) (g x) ∧ AllJetAt wide 1 g x := by
  constructor
  · rintro ⟨U, h, m, t⟩
    filter_upwards [mem_nhdsZ.mpr h] with b hb
    exact fun _ hx => ⟨m hb hx, t.jet hb hx⟩
  · intro h
    exact ⟨_, mem_nhdsZ.mp h, fun _ hb _ hx => (hb hx).1,
      tameZ_iff.mpr fun _ hb _ hx => (hb hx).2⟩

theorem DrawsAt.congr (h : DrawsAt f g a) (he : f' =ᶠ[nhdsZ a] f) :
    DrawsAt f' g a := by
  apply drawsAt_iff.mpr
  filter_upwards [drawsAt_iff.mp h, he] with _ h e
  rwa [e]

end

variable [AddCommGroup A] [PriceGroup A] {x : Hy R}

theorem DrawsAt.reads (h : DrawsAt f g a) (hx : Reads a x) : Reads (f a) (g x) :=
  let ⟨_, ha, m, _⟩ := h
  m ha.mem hx

theorem DrawsAt.jet (h : DrawsAt f g a) (hx : Reads a x) : AllJetAt wide 1 g x :=
  let ⟨_, ha, _, t⟩ := h
  t.jet ha.mem hx

theorem DrawsAt.eventually (h : DrawsAt f g a) : ∀ᶠ b in nhdsZ a, DrawsAt f g b := by
  obtain ⟨_, ⟨p, hp⟩, m, t⟩ := h
  filter_upwards [mem_nhdsZ.mpr (.disc p a)] with _ hb
  exact m.drawsAt t ⟨p, by rwa [disc_eq hb]⟩

theorem modelsOn_of_drawsAt (h : ∀ a ∈ U, DrawsAt f g a) : ModelsOn f g U :=
  fun _ ha _ hx => (h _ ha).reads hx

theorem tameZ_of_drawsAt (h : ∀ a ∈ U, DrawsAt f g a) : TameZ g U :=
  tameZ_iff.mpr fun _ ha _ hx => (h _ ha).jet hx

end Draws

/-! ## Underspill at a reading and continuity -/

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
  {U : Set A} {a : A} {x : Hy R}

/-- An internal test passing at every representative in fact passes
everywhere on some ball of nonflat radius. -/
theorem Reads.underspill (hx : Reads a x) (P : Hy (R → Prop))
    (h : ∀ ⦃y : Hy R⦄, Reads a y → Ev (P y)) :
    ∃ p : ℝ, Ev (∀ z, ‖z-x‖ ≤ stepR p → P z) := by
  by_contra! hn
  obtain ⟨n, hn, he⟩ := overspill (fun n => ¬ ∀ z, ‖z-x‖ ≤ stepR n → P z)
    (fun _ => ev_not.mpr (hn _))
  apply ev_not.mp he
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy =>
    h (hx.of_flat_norm (ZoomCalc.flat_iff.mpr fun p => ?_))
  obtain ⟨m, hm⟩ := exists_nat_gt p
  filter_upwards [hy, near_atTop.mp hn m, Zoom.huge.one_lt] with _ hy hmn hbig
  rw [abs_norm]
  exact hy.trans_lt <| Real.rpow_lt_rpow_of_exponent_lt hbig
    (neg_lt_neg (hm.trans_le (Nat.cast_le.mpr hmn)))

theorem Reads.norm_lt_stepR {p : ℝ} (hx : Reads a x) (h : High p a) :
    Ev (‖x‖ < stepR p) :=
  let ⟨_, hp, hq⟩ := h
  hx.price_norm_raw_iff.mp hq p hp

theorem eventually_nearZ_of_reads (P : Hy (R → Prop))
    (h : ∀ ⦃y : Hy R⦄, Reads a y → Ev (P y)) :
    ∀ᶠ b in nhdsZ a, ∀ ⦃y : Hy R⦄, Reads b y → Ev (∀ᶠ z in 𝓝 y, P z) := by
  obtain ⟨p, hp⟩ := (Reads.rep a).underspill P h
  filter_upwards [mem_nhdsZ.mpr (.disc p a)] with b hb y hy
  filter_upwards [hp, (hy.sub (.rep a)).norm_lt_stepR hb] with _ hp hy
  filter_upwards [((continuousAt_id.sub continuousAt_const).norm.eventually (gt_mem_nhds hy))]
    with _ hz using hp _ hz.le

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] {g g' : Hy (R → S)}

theorem TameZ.congr (h : TameZ g U)
    (he : ∀ ⦃a⦄, a ∈ U → ∀ ⦃x : Hy R⦄, Reads a x → Ev (g' x = g x)) :
    TameZ g' U := by
  refine tameZ_iff.mpr fun a ha _ hx => (h.jet ha hx).congr ?_
  exact (mem_nhdsZ.mp (eventually_nearZ_of_reads (fun x => g' x = g x) (he ha))).mem hx

variable {B : Type} [Reps B S] {f : A → B}

/-- For the raw part, exact agreement at every representative of the
single basepoint suffices. -/
theorem DrawsAt.congr_raw (h : DrawsAt f g a)
    (he : ∀ ⦃x : Hy R⦄, Reads a x → Ev (g' x = g x)) :
    DrawsAt f g' a := by
  apply drawsAt_iff.mpr
  filter_upwards [drawsAt_iff.mp h, eventually_nearZ_of_reads (fun x => g' x = g x) he]
    with _ hd he _ hx
  exact ⟨(hd hx).1.congr ((he hx).mono fun h => h.self_of_nhds.symm),
    (hd hx).2.congr (he hx)⟩

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [RepsCart B S]

/-- Every liftable symbol is continuous on its domain. -/
theorem LiftsOn.preimage_near {V : Set B} (h : LiftsOn f U) (ha : a ∈ U) (hv : NearZ (f a) V) :
    ∀ᶠ b in nhdsZ a, b ∈ U → f b ∈ V := by
  obtain ⟨g, m⟩ := h
  obtain ⟨p, hp⟩ := hv
  have hx := m ha (.rep a)
  have hn := eventually_nearZ_of_reads (fun x => ‖g x - g (rep a)‖ < stepR (p+1))
    (fun _ hy => ((m ha hy).sub hx).norm_lt_stepR (by rw [sub_self]; exact .zero))
  filter_upwards [hn] with b h hb
  refine hp ⟨p+1, lt_add_one p, ((m hb (.rep b)).sub hx).price_norm_raw_iff.mpr fun q hq => ?_⟩
  filter_upwards [h (.rep b), stepR_lt hq] with _ h hq using h.self_of_nhds.trans hq

theorem LiftsOn.tendsto (h : LiftsOn f U) (ha : NearZ a U) :
    Tendsto f (nhdsZ a) (nhdsZ (f a)) := by
  intro V hv
  change ∀ᶠ b in nhdsZ a, f b ∈ V
  filter_upwards [h.preimage_near ha.mem hv, mem_nhdsZ.mpr ha] with _ h hb using h hb

theorem DrawsAt.tendsto (h : DrawsAt f g a) : Tendsto f (nhdsZ a) (nhdsZ (f a)) :=
  let ⟨_, ha, m, _⟩ := h
  LiftsOn.tendsto ⟨_, m⟩ ha

theorem DrawsAt.comp {C T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [Reps C T]
    {d : B → C} {e : Hy (S → T)}
    (hd : DrawsAt d e (f a)) (h : DrawsAt f g a) :
    DrawsAt (fun x => d (f x)) (fun x => e (g x)) a := by
  apply drawsAt_iff.mpr
  filter_upwards [h.tendsto.eventually (drawsAt_iff.mp hd), drawsAt_iff.mp h] with _ hd hf _ hx
  exact ⟨(hd (hf hx).1).1, (hf hx).2.comp_left (hd (hf hx).1).2⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
