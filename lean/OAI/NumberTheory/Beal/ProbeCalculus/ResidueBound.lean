module

public import OAI.NumberTheory.Beal.SectorTap.Basic
import OAI.NumberTheory.Beal.Cone.Geometry

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus

open Probe Cone Real NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}

section

variable {X Y : ι → Type}
  [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
  [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
  {I J : Sector} {W : World L}
  {p a : Plane}

/-- Pulling with a sector-local floor: sufficiency (when the
corresponding exterior floor is supplied everywhere). -/
lemma World.has_focus_pull_of (h : J ≤ I) (f : ∀ i, X i →+ Y i)
    {Q : Probe L J Y} {x : W.Val X}
    (hf : W.Has (tap p : Probe L I X) x)
    (hx : W.Has (mask J p a : Probe L I X) x)
    (hy : W.Has (Q.focus I p) (fun i w => f i (x i w))) :
    W.Has ((Q.pull a f).focus I p) x := by
  refine (World.has_sup.mpr ⟨hx, (World.has_pull (f := f)).mpr ⟨hf, hy⟩⟩).mono ?_
  rw [focus_le_iff h (le_sup_of_le_right (tap_le_pull ..)), res_sup _ _ h,
      res_mask _ _ h, res_pull _ _ _ h, res_focus _ _ h]
  refine Probe.le_iff.mpr ?_
  intro W z hz
  obtain ⟨h₁, h₂⟩ := World.has_sup.mp hz
  exact World.has_pull.mpr ⟨h₁, (World.has_pull.mp h₂).2⟩

variable {b : Plane}
  {Z : ι → Type} [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)] {A : ∀ i, Env (Z i)}
  {g : ∀ i, Z i → X i}

open Filter

/-- Upgrade ambient-sector floor to a ceiling. If an auxiliary
quotient of the signal is already read by a probe `Q` in the interval,
then the cost is reduced by the capacity of `Q`. -/
lemma Probe.mask_upgrade (h : J ≤ I) (hg : ∀ᶠ i in u, (A i).Typed I (g i))
    (hab : ∀ r ∈ J, temp r a ≤ temp r b)
    (f : ∀ i, X i →+ Y i) (hf : ∀ᶠ i in u, Function.Surjective (f i))
    {Q : Probe L J Y} (h₀ : tap a ≤ Q) (h₁ : Q ≤ tap b) :
    ((mask (I := I) J 0 b).read g : Read L A).UB
      ((mask (I := I) J 0 a).read g ⊔
       (Q.focus I 0).read (fun i z => f i (g i z)))
      ((tap b : Probe L J X).cap a - Q.cap a) := by
  have hle : Q.pull a f ≤ tap b := by
    apply (pull_mono _ h₁).trans
    exact sup_le_iff.mp (by rw [← pull_raise _ _ hab, pull_tap]) |>.1
  have hu := read_ub hg (mask J 0 b) ((Q.pull a f).focus I 0)
  rw [← cap_pull_of_surjective f Q h₀ hf, cap, cap, sub_sub_sub_cancel_right]
  rw [mask, defect_focus _ _ _ h, defect_of_ge hle] at hu
  refine hu.mono le_rfl (Read.le_iff.mpr fun W z => ?_)
  rw [World.sees_sup, World.sees_read hg, World.sees_read hg,
    World.sees_read (by exact hg.mono fun i hi => hi.post _)]
  rintro ⟨⟨ha, hx⟩, -, hy⟩
  exact ⟨ha, World.has_focus_pull_of h f
    (World.has_tap.mpr ⟨hx.typed, ha.zero.map _⟩) hx hy⟩

end

variable {K : Type} [Field K] [NumberField K]
  {c : Cut} {Z : Type} [Finite Z] [Nonempty Z] {A : Env Z}
  {g : Z → 𝓞 K} {a b : ℝ} {M m : ℕ}

open Module

lemma Probe.cap_modO (I : Sector) (M : ℕ) [NeZero M] (a b : ℝ) :
    (Probe.tap (up b) : Probe L I (fun _ => ModO K M)).cap (up a) =
      Asymptotic.const u (I.mass * (b - a) * (finrank ℚ K * log M)) := by
  rw [cap, len_tap, len_tap, Asymptotic.mk_const, Asymptotic.mk_const, ← map_sub,
      ModO.card, Nat.cast_pow, Real.log_pow, I.dot_up, I.dot_up]
  congr 1
  ring

open Read (tapMod) in
/-- Cost to upgrade residue height, given auxiliary quotient precision. -/
lemma Read.tapMod_upgrade_probe (hg : A.Typed c.I g) (hab : a ≤ b)
    (hM : M ≠ 0) (hm : m ∣ M) [NeZero m]
    {Q : Probe L c.J (fun _ => ModO K m)}
    (h₀ : Probe.tap (up a) ≤ Q) (h₁ : Q ≤ Probe.tap (up b)) :
    (tapMod c b M g : Read L (fun _ => A)).UB
      (tapMod c a M g ⊔ (Q.focus c.I 0).read (fun _ z => modO m (g z)))
      (Asymptotic.const u (c.J.mass * (b - a) * (finrank ℚ K * log M)) - Q.cap (up a)) := by
  let : NeZero M := ⟨hM⟩
  have hk (y : ModO K m) : M • y = 0 := by
    obtain ⟨k, ek⟩ := hm
    rw [ek, mul_smul, ModO.smul_self]
  let f := ModO.liftAdd (modO m).toAddMonoidHom hk
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := modO_surjective y
    exact ⟨modO M x, ModO.liftAdd_modO ..⟩
  rw [Read.tapMod_ne_zero, Read.tapMod_ne_zero]
  simpa only [cap_modO, f, Function.comp_apply, ModO.liftAdd_modO] using!
    (mask_upgrade (A := fun _ => A) c.le
      (.of_forall fun _ => hg.post (modO M)) (by simp [hab])
      (fun _ => f) (.of_forall fun _ => hs) h₀ h₁)

namespace Read

/-- Cost of raising residue height when a coarser precision is supplied. -/
lemma tapMod_upgrade (hg : A.Typed c.I g) (hab : a ≤ b) (hM : M ≠ 0) (hm : m ∣ M) :
    (tapMod c b M g : Read L (fun _ => A)).UB
      (tapMod c a M g ⊔ tapMod c b m g)
      (Asymptotic.const u (c.J.mass * (b - a) * (finrank ℚ K * (log M - log m)))) := by
  let : NeZero m := ⟨ne_zero_of_dvd_ne_zero hM hm⟩
  rw [mul_sub _ (log M), mul_sub, map_sub, tapMod_ne_zero c b m, ← cap_modO c.J m]
  exact tapMod_upgrade_probe hg hab hM hm (Probe.tap_mono (by simp [hab])) le_rfl

/-- Cost of raising residue height. -/
lemma tapMod_grow (hg : A.Typed c.I g) (hab : a ≤ b) (hM : M ≠ 0) :
    (tapMod c b M g : Read L (fun _ => A)).UB
      (tapMod c a M g)
      (Asymptotic.const u (c.J.mass * (b - a) * (finrank ℚ K * log M))) := by
  let : NeZero M := ⟨hM⟩
  have h := tapMod_upgrade_probe (L := L) hg hab hM dvd_rfl le_rfl
    (Probe.tap_mono (by simp [hab]))
  rw [cap_modO, sub_self, mul_zero, zero_mul, map_zero, sub_zero,
      ← mask, ← tapMod_ne_zero, sup_idem] at h
  exact h

end Read

end OAI.NumberTheory.Beal.ProbeCalculus
