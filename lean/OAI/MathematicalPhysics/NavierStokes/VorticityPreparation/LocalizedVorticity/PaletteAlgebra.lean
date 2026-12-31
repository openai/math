module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.TilePassenger
import OAI.Analysis.Analytic.BanachSpace.Holo.HolomorphicFamilies

/-!
# Palette algebra; generating shadows
-/

open OAI.Analysis.Analytic.BanachSpace OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LocalizedVorticity

open SDK
open scoped FastNormed FastVector Finance

/-!
## Transport by palettes

`Palette.Source.checked` is the generator principle in `Palette`. Replay
at a boosted mark but with dark signals scaled down to compensate.
The simultaneous disk (`ray`) from auxiliary play to replay accounts
for dependence on weather, mark, and signal all at once; the
target is very near the disk center, so Schwarz suffices.
Thus we only need signal calibration and emission prediction on
the dark slice, at the given anchors themselves; through the tested
tube we only need holomorphic valid play within a high sup budget.
-/

section

theorem SDK.TestVF.disk_bound {F : ℂ → VF} {B} (h : TestVF .hol F)
    (hb : ∀ z ∈ disk, SupLe (F z) B) {z} (hz : z ∈ disk) :
    SupLe (F z - F 0) (2 * B * ‖z‖) := by
  intro x
  have he := Holo.dist_le zero_lt_one (TestVF.hol_iff.mp h x) (fun _ hu => hb _ hu x) hz
  rwa [div_one, dist_zero_right, dist_eq_norm] at he

namespace Palette

variable {ι κ : Type}

def upper (c : Caps) (d : ι → Bool) (x : ι → VF) (i : ι) : VF :=
  mark d (boost c) i • x i

variable {c : Caps} {S : MotionSchedule} {A : Board ι} {B : Board κ} {P : Palette ι κ}
variable {d : ι → Bool} {d' : κ → Bool} {dom : Env → (ι → VF) → ℂ → Prop} {g : ℝ}

theorem lower_eq (x : ι → VF) (i : ι) :
    lower c d x i = (mark d (boost c) i)⁻¹ • x i := by
  unfold lower mark
  split
  · rw [← Complex.ofReal_inv]
    exact (Complex.coe_smul _ _).symm
  · rw [inv_one, one_smul]

theorem lower_has {x} (h : A.Has x) : A.Has (lower c d x) :=
  fun i => lower_eq x i ▸ (h i).smul _

theorem upper_has {x} (h : A.Has x) : A.Has (upper c d x) :=
  fun i => (h i).smul _

theorem test_lower {m} {x : ℂ → ι → VF} {i} (h : TestVF m (fun z => x z i)) :
    TestVF m (fun z => lower c d (x z) i) := by
  unfold lower
  split
  · exact h.rsmul _
  exact h

theorem test_mark {m} {s} (h : Test m s) (i : ι) :
    Test m (fun z => mark d (s z) i) := by
  unfold mark
  split
  · exact h
  exact Test.one

theorem test_upper {m} {x : ℂ → ι → VF} {i} (h : TestVF m (fun z => x z i)) :
    TestVF m (fun z => upper c d (x z) i) :=
  h.smul (test_mark (Test.real _) i)

namespace Works

theorem restrict (h : P.Works c S A B d d' dom g) {dom'}
    (hf : ∀ ⦃e x s⦄, dom' e x s → dom e x s) :
    P.Works c S A B d d' dom' g :=
  ⟨h.le, h.gain, fun he => h.has (hf he), fun he => h.stamp (hf he),
    fun hr => h.test fun z hz => hf (hr z hz)⟩

variable [c.Funds]

theorem mono (h : P.Works c S A B d d' dom g) {g'} (hg : g ≤ g') :
    P.Works c S A B d d' dom g' where
  le := h.le
  gain := h.gain.trans hg
  has := h.has
  stamp he := (h.stamp he).mono hg
  test := h.test

theorem seq {T} {τ : Type} {C : Board τ} {R : Palette κ τ} {d'' dom' g'}
    (h : P.Works c S A B d d' dom g) (k : R.Works c T B C d' d'' dom' g')
    (he : S.b = T.a) (hm : ∀ ⦃e x s⦄, dom e x s → dom' e (P.out e x s) s) :
    (P.seq S.b R).Works c (S.seq T) A C d d'' dom (g * g') where
  le := h.le.trans (he.le.trans k.le)
  gain := one_le_mul_of_one_le_of_one_le h.gain k.gain
  has hw := k.has (hm hw)
  stamp hw := (h.stamp hw).seq (k.stamp (hm hw)) he
  test hw ee xx ss := by
    obtain ⟨hu, hy⟩ := h.test hw (ee.mono (MotionSchedule.left_subset he k.le)) xx ss
    obtain ⟨hv, hz⟩ := k.test (fun z hz => hm (hw z hz))
      (ee.mono (MotionSchedule.right_subset he h.le)) hy ss
    refine ⟨fun t ht => ?_, hz⟩
    rcases lt_or_ge t S.b with lt | ge
    · exact (hu t ⟨ht.1, lt.le⟩).congr fun _ _ => ite_eq_left lt
    · exact (hv t ⟨he.ge.trans ge, ht.2⟩).congr fun _ _ => ite_eq_right ge.not_gt

end Works

variable [c.Funds]

theorem mark_boost (i : ι) : ‖mark d (boost c) i‖ ∈ Set.Icc 1 (boost c) := by
  unfold mark
  split
  · rw [Complex.norm_real, Real.norm_of_nonneg (by pay)]
    exact ⟨by finance, le_rfl⟩
  rw [norm_one]
  exact ⟨le_rfl, by finance⟩

theorem mark_boost_ne (i : ι) : mark d (boost c) i ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (mark_boost i).1)

theorem upper_lower (x : ι → VF) : upper c d (lower c d x) = x := by
  funext i
  rw [upper, lower_eq, smul_smul, mul_inv_cancel₀ (mark_boost_ne _), one_smul]

theorem lower_near {x y : ι → VF} {t i} (h : SupLe (x i - y i) t) :
    SupLe (lower c d x i - lower c d y i) t := by
  rw [lower_eq, lower_eq, ← smul_sub]
  refine (h.smul _).mono ?_
  rw [norm_inv]
  exact mul_le_of_le_one_left h.nonneg (inv_le_one_of_one_le₀ (mark_boost i).1)

theorem upper_near {x y : ι → VF} {t i} (h : SupLe (x i - y i) t) :
    SupLe (upper c d x i - upper c d y i) (boost c * t) := by
  rw [upper, upper, ← smul_sub]
  exact (h.smul _).mono (mul_le_mul_of_nonneg_right (mark_boost i).2 h.nonneg)

omit [c.Funds] in
theorem weight_upper (x : ι → VF) :
    A.weight c (upper c d x) = A.load c (mark d (boost c)) x :=
  A.weight_scale ..

theorem load_lower (x : ι → VF) :
    A.load c (mark d (boost c)) (lower c d x) = A.weight c x := by
  rw [← weight_upper, upper_lower]

open Replay

variable {e e' : Env} {x f : ι → VF} {t : ℝ}

/-- Put center at z=0 and target replay at z=u700*t, along one complex line:
interpolate weather bias, payload difference and mark simultaneously. -/
private theorem ray (hx : A.Has x) (h : Admits c S A e x (c.u 900) t e' f)
    (d : ι → Bool) :
    ∃ (a : ℂ) (E : ℂ → Env) (F : ℂ → ι → VF) (s : ℂ → ℂ),
      a ∈ disk ∧ ‖a‖ = c.u 700 * t ∧
      E 0 = e ∧ F 0 = lower c d x ∧ s 0 = 0 ∧
      E a = e' ∧ F a = lower c d f ∧ s a = boost c ∧
      TestEnv .hol S.I E ∧ (∀ i, TestVF .hol (fun z => F z i)) ∧ Test .hol s ∧
      ∀ z ∈ disk, Tube c S A d e x (E z) (F z) (s z) := by
  obtain ⟨a, w, ha1, ha, hw, hw0, hwa, cost⟩ :=
    SDK.dilate_test (η := c.u 700 * t) (by finance [h.floor]) (by finance [h.floor, h.cap])
  let E z := e.line e' (w z)
  have he0 : E 0 = e := by unfold E; rw [hw0, Env.line_zero]
  have hea : E a = e' := by unfold E; rw [hwa, Env.line_one h.bias.ν]
  have testE : TestEnv .hol S.I E :=
    TestEnv.hol_const.line TestEnv.hol_const hw
  let X := lower c d x
  let Y := lower c d f
  refine ⟨a, E, fun z i => X i + w z • (Y i - X i), fun z => w z * boost c,
    ha1, ha, he0, ?_, ?_, hea, ?_, ?_, testE, ?_, hw.mul (Test.real _), ?_⟩
  · simp [hw0, X]
  · simp [hw0]
  · simp [hwa, Y]
  · simp [hwa]
  · exact fun _ => TestVF.hol_const.add (TestVF.hol_const.smul hw)
  intro z hz
  have tiny : ‖w z‖ * t ≤ c.high⁻¹ := by finance [cost z hz, h.floor]
  refine ⟨?_, fun i => ?_, fun i => ?_, ?_⟩
  · exact (h.bias.line (by pay) _).relax tiny
  · have hX : A.Has X := lower_has hx
    have hY : A.Has Y := lower_has h.has
    exact (hX i).add (((hY i).sub (hX i)).smul _)
  · rw [add_sub_cancel_left]
    exact ((lower_near (h.near i)).smul _).mono tiny
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by pay)]
    finance [cost z hz, h.floor]

namespace Source

variable {y : κ → VF} {J : ℝ → VF}

theorem tube (h : P.Source c S A B d d' e x y J g)
    (hw : Admits c S A e x (c.u 900) t e' f) :
    Tube c S A d e x e' (lower c d f) (boost c) := by
  obtain ⟨a, _, _, _, ha, _, _, _, _, he, hf, hb, _, _, _, ht⟩ := ray h.has hw d
  rw [← he, ← hf, ← hb]
  exact ht a ha

/-- Replay at boosted mark, with lowered inputs. -/
theorem checked (h : P.Source c S A B d d' e x y J g) {tag : Tag κ}
    (htag : ∀ ⦃e' f⦄, Tube c S A d e x e' f (boost c) →
      tag e' (P.record e' f (boost c)) (upper c d' (P.out e' f (boost c)))) :
    Shadow c S A B e x y J (c.u 900) g tag := by
  refine ⟨h.works.le, by finance, h.works.gain, ⟨{
    record := fun e' f => P.record e' (lower c d f) (boost c)
    out := fun e' f => upper c d' (P.out e' (lower c d f) (boost c))
  }, ?_, ?_⟩⟩
  swap
  · intro t e' f hw he hf
    obtain ⟨hk, ho⟩ := h.works.test (fun z hz => h.tube (hw z hz)) he
      (fun i => test_lower (hf i)) (Test.real _)
    exact ⟨fun t ht => TestVF.hol_iff.mp (hk t ht), fun i => test_upper (ho i)⟩
  intro t e' f hw
  have ht := h.tube hw
  obtain ⟨a, E, F, s, ha, han, he0, hf0, hs0, hea, hfa, hsa, he, hf, hs, hr⟩ :=
    ray h.has hw d
  obtain ⟨hk, ho⟩ := h.works.test hr he hf hs
  dsimp only
  refine ⟨upper_has (h.works.has ht), ?_, ?_, ?_, htag ht⟩
  · intro i
    have hδ := (ho i).disk_bound (fun z hz => h.bound (hr z hz) i) ha
    simp only [hea, hfa, hsa, he0, hf0, hs0, han] at hδ
    have hy := upper_near (d := d') (c := c) (hδ.trans (h.out i))
    rw [upper_lower] at hy
    exact hy.mono (by finance [hw.floor])
  · intro t' ht'
    have htI : t' ∈ S.I := ⟨ht'.1, ht'.2.le⟩
    have hδ := (hk t' htI).disk_bound (fun z hz => (h.works.stamp (hr z hz)).bound t' htI) ha
    simp only [hea, hfa, hsa, he0, hf0, hs0, han] at hδ
    exact (hδ.trans (h.post t' ht')).mono (by dsimp [Caps.wallet]; finance [hw.floor])
  · rw [weight_upper, ← load_lower (d := d)]
    exact h.works.stamp ht

theorem shadow (h : P.Source c S A B d d' e x y J g) :
    Shadow c S A B e x y J (c.u 900) g :=
  h.checked fun _ _ _ => trivial

end Source
end Palette

end

/-!
## Tile generating a shadow at its exact output

Use a palette with any choice of dark buses. Assuming safe firing
and output bounds on the tube, we get a shadow at the **exact**
tile result on original inputs: when the dark buses are passive, input
lowering scales those outputs accordingly and leaves the other outputs
unchanged.

Also dark and bright specializations `Tile.Ready.dark_shadow`,
`Tile.Ready.bright_shadow`.
-/

section

variable {ι κ σ : Type} {c : Caps} {T : Tile ι κ σ}
  {e e' : Env} {x y : ι → VF}

namespace Palette.Tube

variable {S : MotionSchedule} {A : Board ι} {d : ι → Bool} {s : ℂ}

theorem center (he : e.Regular c.toRoom S.I) (hx : A.Has x) :
    Tube c S A d e x e (lower c d x) 0 where
  bias := he.self (by pay [])
  has := lower_has hx
  near i := by rw [sub_self]; exact SupLe.zero.mono (by pay [])
  cap := by rw [norm_zero]; pay []

theorem bright_bound (h : Tube c S A d e x e' y s) {i M}
    (hi : d i = false) (hx : SupLe (x i) M) :
    SupLe (y i) (c.high⁻¹ + M) := by
  have m : SupLe (lower c d x i) M := by simpa [lower, hi]
  simpa only [sub_add_cancel] using (h.near i).add m

theorem dark_bound (h : Tube c S A d e x e' y s) {i M}
    (hi : d i = true) (hx : SupLe (x i) M) :
    SupLe (y i) (c.high⁻¹ + (boost c)⁻¹ * M) := by
  have m : SupLe (lower c d x i) ((boost c)⁻¹ * M) := by
    rw [lower, ite_eq_left hi]
    simpa only [abs_of_pos (by pay [] : 0 < (boost c)⁻¹)] using hx.rsmul (boost c)⁻¹
  simpa only [sub_add_cancel] using (h.near i).add m

end Palette.Tube

open Palette

namespace Tile
variable {d : σ → Bool}

theorem lower_dark (T : Tile ι κ σ) (c : Caps) (d x) :
    T.inp c (lower c (d ∘ T.src) x) (mark d 0) = T.inp c x (mark d 0) := by
  refine T.inp_lit c fun i hi => ?_
  have hf : d (T.src i) ≠ true := fun h => hi (by simp [mark, h])
  exact ite_eq_right hf

variable [c.Funds] [KernelTheory] [Chamber.ViscousTheory] [Finite ι]

theorem Safe.lower (h : T.Safe c e (Palette.lower c (d ∘ T.src) x) (mark d 0))
    (r : T.Ready c) (hx : T.A.Has x) :
    (T.palette c d).out e (Palette.lower c (d ∘ T.src) x) 0 =
      Palette.lower c (d ∘ T.dst) (T.out c e x (mark d 0)) := by
  change T.out c e _ (mark d 0) = _
  have hp := h.fired.passenger r h.calm
  rw [lower_dark] at hp
  funext j
  rw [out_pull, lower_dark, lower_eq, out_pull]
  refine hp.bus_smul hx _ (fun i hi => ?_)
  rw [lower_eq]
  change (mark d (boost c) (T.src i))⁻¹ • _ = (mark d (boost c) (T.dst j))⁻¹ • _
  rw [hi]

namespace Ready

variable [Finite κ] [Finite σ]

theorem source (r : T.Ready c) (kit : c.Kiln)
    (he : e.Regular c.toRoom T.score.I) (hx : T.A.Has x)
    (h : ∀ e' y s, Tube c T.score T.A (d ∘ T.src) e x e' y s →
      T.Safe c e' y (mark d s) ∧ ∀ j, SupLe (T.out c e' y (mark d s) j) c.high) :
    Source c T.score T.A T.B (d ∘ T.src) (d ∘ T.dst) e x
      (T.out c e x (mark d 0)) (T.emit c e x (mark d 0)) (c.u 35000) (T.palette c d) where
  has := hx
  works := kit.palette r fun a b s t => (h a b s t).1
  bound t := (h _ _ _ t).2
  out i := by
    rw [(h _ _ _ (Tube.center he hx)).1.lower r hx, sub_self]
    exact SupLe.zero.mono (by pay [])
  post t ht := by
    change SupLe (T.emit _ _ _ _ _ - _) _
    rw [T.emit_congr c e (T.lower_dark ..), sub_self]
    exact SupLe.zero.mono (by pay [])

theorem dark_shadow {tag : Tag κ} (r : T.Ready c) (kit : c.Kiln)
    (he : e.Regular c.toRoom T.score.I) (hx : T.A.Has x) (hb : ∀ i, SupLe (x i) (boost c))
    (h : ∀ e' y s, e.Nudge c.toRoom T.score.I c.high⁻¹ e' →
      T.A.Has y → (∀ i, SupLe (y i) 2) → ‖s‖ ≤ c.Q / c.high →
      (T.Safe c e' y (fun _ => s) ∧ ∀ j, SupLe (T.out c e' y (fun _ => s) j) c.high) ∧
        ∀ y', tag e' (T.emit c e' y (fun _ => s)) y') :
    Shadow c T.score T.A T.B e x (T.dark c e x) 0 (c.u 900) (c.u 35000) tag := by
  have sf : T.Safe c e 0 0 := (h e 0 0 (he.self (by pay [])) .zero
    (fun _ => SupLe.zero.mono (by pay [])) (by rw [norm_zero]; pay [])).1.1
  rw [← out_dark]
  refine Shadow.congr (J := T.emit c e x 0) ?_ (fun _ ht =>
    (sf.fired.emit_dark r sf.calm x (Set.Ico_subset_Icc_self ht)).symm)
  have tube := fun w f s (t : Tube c T.score T.A (fun _ => true) e x w f s) =>
    h w f s t.bias t.has (fun i => (t.dark_bound rfl (hb i)).mono (by pay [])) t.cap
  exact (r.source (d := fun _ => true) kit he hx (fun _ _ _ t => (tube _ _ _ t).1)).checked
    fun _ _ t => (tube _ _ _ t).2 _

theorem bright_shadow (r : T.Ready c) (kit : c.Kiln)
    (he : e.Regular c.toRoom T.score.I) (hx : T.A.Has x) {M : ℝ} (hb : ∀ i, SupLe (x i) M)
    (h : ∀ e' y, e.Nudge c.toRoom T.score.I c.high⁻¹ e' →
      T.A.Has y → (∀ i, SupLe (y i) (c.high⁻¹ + M)) →
      T.Safe c e' y 1 ∧ ∀ j, SupLe (T.out c e' y 1 j) c.high) :
    Shadow c T.score T.A T.B e x (T.out c e x 1) (T.emit c e x 1) (c.u 900) (c.u 35000) := by
  refine (r.source (d := fun _ => false) kit he hx ?_).shadow
  intro w f s t
  exact h w f t.bias t.has fun i => t.bright_bound rfl (hb i)

end Ready
end Tile

end

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
