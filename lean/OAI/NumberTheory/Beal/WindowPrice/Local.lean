module

public import OAI.NumberTheory.Beal.WindowPrice.Sees

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

namespace WindowPrice.Win
open Filter

variable [L.WindowLaws] {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable (w : Win K A) {D E : Band} {h s h' s' : ℝ}

theorem read_mono_band (le : D ≤ E) (ht : ∀ r ∈ D, h + s/r ≤ h' + s'/r) :
    w.read L D h s ≤ w.read L E h' s' := by
  refine Probe.read_mono w.glob_typed <| L.view_mono (D.window_lid ..).toRadial
    (E.window_lid ..).toRadial fun r hr => ?_
  by_cases hd : r ∈ D
  · rw [D.lid_of_mem _ _ _ hd, E.lid_of_mem _ _ _ (le hd)]
    exact max_le_max_left _ (ht _ hd)
  · rw [D.lid_of_notMem _ _ _ hd]
    exact (E.window_lid ..).le hr

theorem read_mono_top (ht : ∀ r ∈ D, h + s/r ≤ h' + s'/r) :
    w.read L D h s ≤ w.read L D h' s' :=
  w.read_mono_band L le_rfl ht

theorem read_mono (hh : h ≤ h') (hs : s ≤ s') :
    w.read L D h s ≤ w.read L D h' s' :=
  w.read_mono_top L fun _ hr =>
    add_le_add hh (div_le_div_of_nonneg_right hs (D.mem_pos hr).le)

theorem read_le_exact {d} (ht : ∀ r ∈ D, h + s/r ≤ d) :
    w.read L D h s ≤ Read.tapMod w.cut d 0 w.x := by
  refine Read.le_iff.mpr fun W x h => ?_
  obtain ⟨ha, he⟩ := (World.sees_tapMod w.typed).mp h
  refine sees_read.mpr ⟨ha, .of_exact he (D.window_lid ..).toRadial fun r _ => ?_⟩
  by_cases hd : r ∈ D
  · rw [D.lid_of_mem _ _ _ hd]
    exact max_le_max_left _ (ht _ hd)
  · rw [D.lid_of_notMem _ _ _ hd]
    exact le_max_left ..

theorem read_le_tap_top {d} (ht : ∀ r ∈ D, h + s/r ≤ d) :
    w.read L D h s ≤ Read.tap (up d) (fun _ => w.x) :=
  (w.read_le_exact L ht).trans (Read.tapMod_le_tap w.typed)

theorem read_le_tap (hs : s ≤ 0) :
    w.read L D h s ≤ Read.tap (up h) (fun _ => w.x) :=
  w.read_le_tap_top L fun _ hr =>
    add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs (D.mem_pos hr).le)

theorem read_bot (ht : ∀ r ∈ D, h + s/r ≤ 0) : w.read L D h s = ⊥ :=
  le_bot_iff.mp <| by simpa using w.read_le_tap_top L ht

theorem read_bot_of_nonpos (hh : h ≤ 0) (hs : s ≤ 0) : w.read L D h s = ⊥ :=
  w.read_bot L fun _ hr =>
    add_nonpos hh (div_nonpos_of_nonpos_of_nonneg hs (D.mem_pos hr).le)

@[simp] theorem read_zero : w.read L D 0 0 = ⊥ := w.read_bot_of_nonpos L le_rfl le_rfl

open MeasureTheory

/-- Capacity bound. Excess height is bounded by `a + b/r` over this band. -/
theorem read_ub_excess {a b : ℝ} (h₀ : ∀ r ∈ D, 0 ≤ a + b/r)
    (ht : ∀ r ∈ D, h + s/r ≤ (h' + s'/r) + (a + b/r)) :
    (w.read L D h s).UB (w.read L D h' s')
      (Asymptotic.const L.U (w.cut.J.mass * (D.len * a + b * D.width))) := by
  refine (Probe.read_ub w.glob_typed _ _).weaken ?_
  let f := D.lid 0 h s
  let g := D.lid 0 h' s'
  have hf : Window 0 f := D.window_lid ..
  have hg : Window 0 g := D.window_lid ..
  have hi : Integrable (fun r => max (f r - g r) 0) logHaar := by
    have hf' : Integrable f logHaar := by simpa using hf.logIntegrable
    have hg' : Integrable g logHaar := by simpa using hg.logIntegrable
    exact (hf'.sub hg').sup (integrable_zero ..)
  rw [L.view_defect hf.toRadial hg.toRadial hi, Shape.card_id, Nat.cast_one, one_mul,
    Asymptotic.const_le]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  rw [show D.len * a + b * D.width = ∫ r, D.lid 0 a b r - 0 ∂logHaar by
    rw [D.integral_lid _ _ _ h₀, sub_zero]]
  refine integral_mono hi (D.window_lid ..).logIntegrable fun r => ?_
  by_cases hr : r ∈ D
  · simp only [f, g, sub_zero, D.lid_of_mem _ _ _ hr]
    rw [max_eq_right (h₀ _ hr)]
    exact max_le (sub_le_iff_le_add'.mpr (max_le
        (add_nonneg (le_max_left ..) (h₀ _ hr))
        ((ht _ hr).trans (add_le_add_left (le_max_right ..) _))))
      (h₀ _ hr)
  · simp [f, g, D.lid_of_notMem _ _ _ hr]

theorem read_ub_top {a : ℝ} (ha : 0 ≤ a)
    (ht : ∀ r ∈ D, h + s/r ≤ (h' + s'/r) + a) :
    (w.read L D h s).UB (w.read L D h' s')
      (Asymptotic.const L.U (w.cut.J.mass * D.len * a)) := by
  rw [mul_assoc, ← add_zero (D.len * a), ← zero_mul D.width]
  exact w.read_ub_excess L (by simpa using fun _ _ => ha) (by simpa)

theorem read_ub (hh : h' ≤ h) :
    (w.read L D h s).UB (w.read L D h' s)
      (Asymptotic.const L.U (w.cut.J.mass * D.len * (h-h'))) :=
  w.read_ub_top L (sub_nonneg.mpr hh) (fun _ _ => (by ring : _ = _).le)

theorem read_ub_bot (hh : 0 ≤ h) (hs : 0 ≤ s) :
    (w.read L D h s).UB ⊥
      (Asymptotic.const L.U (w.cut.J.mass * (D.len * h + s * D.width))) := by
  rw [← w.read_zero L (D := D)]
  exact w.read_ub_excess L (fun _ hr => add_nonneg hh (div_nonneg hs (D.mem_pos hr).le))
    (by simp)

theorem interp_read_top {t H S : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hle : ∀ r ∈ D, H + S/r ≤ (1-t) * (h + s/r) + t * (h' + s'/r)) :
    Read.Interp t (w.read L D h s) (w.read L D h' s') (w.read L D H S) := by
  refine L.interp_view (D.window_lid ..).toRadial (D.window_lid ..).toRadial
    (D.window_lid ..).toRadial ht ?_ w.glob_typed
  intro r _
  by_cases hr : r ∈ D
  · simp only [D.lid_of_mem _ _ _ hr]
    have ht' : 0 ≤ 1-t := sub_nonneg.mpr ht.2
    exact max_le
      (add_nonneg (mul_nonneg ht' (le_max_left ..)) (mul_nonneg ht.1 (le_max_left ..)))
      ((hle r hr).trans (add_le_add
        (mul_le_mul_of_nonneg_left (le_max_right ..) ht')
        (mul_le_mul_of_nonneg_left (le_max_right ..) ht.1)))
  · simp [D.lid_of_notMem _ _ _ hr]

theorem interp_read {t H : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hle : H ≤ (1-t)*h + t*h') :
    Read.Interp t (w.read L D h s) (w.read L D h' s) (w.read L D H s) :=
  w.interp_read_top L ht fun _ _ => (add_le_add_left hle _).trans_eq (by ring)

end WindowPrice.Win

theorem ScaledModel.view_shift_lid [L.WindowLaws] {t : ℝ} (ht : 0 ≤ t)
    (c : Cut) (S : Shape) (D : Band) (h s : ℝ) :
    (L.view c S 0 (D.lid 0 h s)).shift (up t) =
      L.view c S 0 (D.lid 0 (h+t) s) ⊔ Probe.tap (up t) := by
  have e : (fun r => D.lid 0 h s r + t) =
      (fun r => max t (D.lid 0 (h+t) s r)) := by
    funext r
    by_cases hr : r ∈ D
    · simp only [D.lid_of_mem _ _ _ hr, ← max_add_add_right, zero_add,
        ← max_assoc, max_eq_left ht]
      rw [add_right_comm]
    · simp [D.lid_of_notMem _ _ _ hr, ht]
  rw [L.view_shift (D.window_lid ..).toRadial, zero_add, e,
    ← L.view_raise (D.window_lid ..).toRadial ht]

namespace WindowPrice
open Filter

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

theorem Win.raise_read [L.WindowLaws] (w : Win K A) {D : Band} {h s t : ℝ} (ht : 0 ≤ t) :
    (w.read L D h s).raise t = Read.raise ⊥ t ⊔ w.read L D (h+t) s := by
  refine Read.ext fun W x ha => ?_
  unfold read
  rw [World.sees_raise ht, World.sees_read w.glob_typed, World.sees_sup,
    World.sees_raise ht, World.sees_bot, World.sees_read w.glob_typed]
  apply and_congr_right
  intro hx
  rw [← World.has_shift (a := up t), World.shift_shift, neg_add_cancel, World.shift_zero,
    L.view_shift_lid ht, World.has_sup, World.has_tap]
  have hd : W.At (up t) x := by simpa [World.shift_at] using hx.zero
  exact ⟨fun h => ⟨ha, h.1⟩, fun h => ⟨h.2, ha.typed w.glob_typed, hd.map (fun j => L.glob j ∘ w.x)⟩⟩

theorem Tap.read_mono (t : Tap K A) {h h' : ℝ} (hh : h ≤ h') :
    t.read L h ≤ t.read L h' :=
  Read.tapMod_mono t.typed hh

theorem Tap.read_bot (t : Tap K A) {h : ℝ} (hh : h ≤ 0) :
    t.read L h = ⊥ :=
  Read.tapMod_nonpos t.typed hh

@[simp] theorem Tap.read_zero (t : Tap K A) : t.read L 0 = ⊥ :=
  t.read_bot L le_rfl

theorem Tap.read_le_tap (t : Tap K A) (h : ℝ) :
    t.read L h ≤ Read.tap (up h) (fun _ => t.x) :=
  Read.tapMod_le_tap t.typed

theorem Tap.raise_read (x : Tap K A) {h t : ℝ} (ht : 0 ≤ t) :
    (x.read L h).raise t = Read.raise ⊥ t ⊔ x.read L (h+t) :=
  Read.raise_tapMod x.typed ht

variable {Y : Type} [Finite Y] [Nonempty Y] {E : Env Y} {f : Y → X} (hf : E.Local A f)

theorem Tap.read_pull (t : Tap K A) (h : ℝ) :
    (t.pull hf).read L h = (t.read L h).comap (fun _ => f) :=
  (Read.comap_tapMod hf t.typed).symm

theorem Win.read_pull (w : Win K A) (D : Band) (h s : ℝ) :
    (w.pull hf).read L D h s = (w.read L D h s).comap (fun _ => f) :=
  (Read.comap_read (.of_forall fun _ => hf) w.glob_typed _).symm

theorem Cmd.read_pull (c : Cmd K A) (h : ℝ) :
    (c.pull hf).read L h = (c.read L h).comap (fun _ => f) := by
  cases c with
  | tap t => exact t.read_pull ..
  | win w D => exact w.read_pull ..

theorem Test.read_pull (t : Test K A) :
    (t.pull hf).read L = (t.read L).comap (fun _ => f) := by
  induction t using Test.induct with
  | zero =>
    rw [map_zero, read_zero, read_zero, Read.comap_bot (.of_forall fun _ => hf)]
  | run => rw [pull_run, read_run, read_run, Cmd.read_pull]
  | add a b ha hb =>
    rw [map_add, read_add, ha, hb, read_add, Read.comap_sup (.of_forall fun _ => hf)]

theorem Tap.interp_read (x : Tap K A) {t h h' H : ℝ} (hle : H ≤ (1-t)*h + t*h') :
    Read.Interp t (x.read L h) (x.read L h') (x.read L H) :=
  (Read.interp_tapMod x.typed rfl).mono le_rfl le_rfl (x.read_mono L hle)

variable [L.WindowLaws]

theorem Cmd.read_mono (c : Cmd K A) {h h' : ℝ} (hh : h ≤ h') :
    c.read L h ≤ c.read L h' := by
  cases c with
  | tap x => exact x.read_mono L hh
  | win w D => exact w.read_mono L hh le_rfl

theorem Cmd.interp_read (c : Cmd K A) {t h h' H : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hle : H ≤ (1-t)*h + t*h') :
    Read.Interp t (c.read L h) (c.read L h') (c.read L H) := by
  cases c with
  | tap x => exact x.interp_read L hle
  | win w D => exact w.interp_read L ht hle

theorem Cmd.raise_read (c : Cmd K A) {h t : ℝ} (ht : 0 ≤ t) :
    (c.read L h).raise t = Read.raise ⊥ t ⊔ c.read L (h+t) := by
  cases c with
  | tap x => exact x.raise_read L ht
  | win w D => exact w.raise_read L ht

end WindowPrice
end OAI.NumberTheory.Beal
