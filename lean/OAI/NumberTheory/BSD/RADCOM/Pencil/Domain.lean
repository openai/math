module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

/-!
# Width domains
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open HMat Filter

variable {S U : Finset ℕ} {D E : Set (HMat ℕ)} {u v w d : HMat ℕ}

@[simp] theorem mem_all : u ∈ all S ↔ u.Width S := Iff.rfl

theorem Widths.subset_all (h : Widths S D) : D ⊆ all S := fun _ => h.width

theorem Widths.of_subset (h : Widths S D) (hs : E ⊆ D) : Widths S E :=
  ⟨fun he => h.width (hs he)⟩

theorem Widths.mono (h : Widths S D) (hs : S ⊆ U) : Widths U D :=
  ⟨fun hu => (h.width hu).mono hs⟩

theorem mem_hull : v ∈ hull S D ↔ v.Width S ∧ ∃ u ∈ D, u ≤ v := Iff.rfl

@[simp] theorem hull_empty (S : Finset ℕ) : hull S ∅ = ∅ := by
  ext; simp [mem_hull]

theorem hull_mono (S : Finset ℕ) (h : D ⊆ E) : hull S D ⊆ hull S E := by
  rintro v ⟨hv,u,hu,h'⟩
  exact ⟨hv,u,h hu,h'⟩

theorem Widths.subset_hull (h : Widths S D) : D ⊆ hull S D :=
  fun u hu => ⟨h.width hu,u,hu,le_rfl⟩

theorem Domain.hull_subset (h : Domain S D) (he : E ⊆ D) : hull S E ⊆ D := by
  rintro v ⟨hv,u,hu,h'⟩
  exact h.upper (he hu) hv h'

theorem Domain.hull_eq (h : Domain S D) : hull S D = D :=
  Set.Subset.antisymm (h.hull_subset (fun _ => _root_.id)) h.subset_hull

theorem Domain.add (h : Domain S D) (hu : u ∈ D) (hd : d.Width S) (hd₀ : 0 ≤ d) :
    u+d ∈ D :=
  h.upper hu ((h.width hu).add hd) (le_add_of_nonneg_right hd₀)

theorem Domain.add_step (h : Domain S D) (hu : u ∈ D) (hd : d.On S) (hs : d.Step) :
    u+d ∈ D := h.add hu (hs.width hd) hs.nonneg

theorem Domain.add_diag (h : Domain S D) (hu : u ∈ D) {q : ℚ} (hq : 0 ≤ q) :
    u + q • diagId S ∈ D :=
  h.add hu ((Width.diagId S).rat_smul q) (smul_nonneg hq (diagId_nonneg _))

theorem Domain.grid (h : Domain S D) : Grid S D where
  width := h.width
  lower := h.lower
  step {_ i} hu hi {_} hq := h.add hu
    (((Width.diagId {i}).mono (Finset.singleton_subset_iff.mpr hi)).rat_smul _)
    (smul_nonneg hq (diagId_nonneg _))

theorem domain_all (S : Finset ℕ) : Domain S (all S) where
  width hu := hu
  upper _ hv _ := hv
  lower hu := ⟨1, one_pos, Width.sub hu ((Width.diagId S).rat_smul _)⟩

theorem domain_empty (S : Finset ℕ) : Domain S ∅ where
  width hu := hu.elim
  upper hu := hu.elim
  lower hu := hu.elim

theorem Grid.hull (h : Grid S D) : Domain S (Pen.hull S D) where
  width hu := hu.1
  upper := by
    rintro _ _ ⟨_,u,hu,h'⟩ hv h''
    exact ⟨hv,u,hu,h'.trans h''⟩
  lower := by
    rintro v ⟨hv,u,hu,h'⟩
    obtain ⟨q,hq,hq'⟩ := h.lower hu
    exact ⟨q,hq,hv.sub ((Width.diagId _).rat_smul _),_,hq',sub_le_sub h' le_rfl⟩

theorem Grid.add_diag_subset (h : Grid S D) (hu : u ∈ D) (hU : U ⊆ S) {q : ℚ} (hq : 0 ≤ q) :
    u + q • diagId U ∈ D := by
  induction U using Finset.induction_on with
  | empty => simpa using hu
  | @insert i U hi ih =>
    obtain ⟨hiS,hUS⟩ := Finset.insert_subset_iff.mp hU
    have hd : Disjoint U ({i} : Finset ℕ) := Finset.disjoint_singleton_right.mpr hi
    rw [← Finset.union_singleton, diagId_union hd, smul_add, ← add_assoc]
    exact h.step (ih hUS) hiS hq

theorem Grid.add_diag (h : Grid S D) (hu : u ∈ D) {q : ℚ} (hq : 0 ≤ q) :
    u + q • diagId S ∈ D := h.add_diag_subset hu (Finset.Subset.refl S) hq

theorem Grid.sub_diag_of_le (h : Grid S D) {q r : ℚ} (hu : u - q • diagId S ∈ D)
    (hr : r ≤ q) : u - r • diagId S ∈ D := by
  convert h.add_diag hu (sub_nonneg.mpr hr) using 1
  rw [sub_smul]
  abel

theorem Grid.inter (h : Grid S D) (h' : Grid S E) : Grid S (D ∩ E) where
  width hu := h.width hu.1
  step hu hi _ hq := ⟨h.step hu.1 hi hq, h'.step hu.2 hi hq⟩
  lower hu := by
    obtain ⟨q,hq,hq'⟩ := h.lower hu.1
    obtain ⟨r,hr,hr'⟩ := h'.lower hu.2
    exact ⟨min q r, lt_min hq hr,
      h.sub_diag_of_le hq' (min_le_left ..), h'.sub_diag_of_le hr' (min_le_right ..)⟩

theorem Domain.inter (h : Domain S D) (h' : Domain S E) : Domain S (D ∩ E) :=
  { h.grid.inter h'.grid with
    upper hu hv huv := ⟨h.upper hu.1 hv huv, h'.upper hu.2 hv huv⟩ }

/-! ## Cofinality -/

theorem bound_diag (hu : u.On S) :
    ∃ q : ℚ, 0 < q ∧ u ≤ q • diagId S := by
  obtain ⟨q,hq⟩ := exists_rat_gt ‖u‖
  refine ⟨q, by exact_mod_cast lt_of_le_of_lt (norm_nonneg _) hq, ?_⟩
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact hu.le_norm_smul_diagId.trans (smul_le_smul_of_nonneg_right hq.le (diagId_nonneg _))

theorem eventually_le_diag (hu : u.On S) :
    ∀ᶠ q : ℚ in atTop, u ≤ q • diagId S := by
  obtain ⟨q,_,huq⟩ := bound_diag hu
  exact (eventually_ge_atTop q).mono fun _ h =>
    huq.trans (smul_le_smul_of_nonneg_right h (diagId_nonneg _))

theorem Cofinal.nonempty (h : Cofinal S D) : D.Nonempty := by
  obtain ⟨_,hv,_⟩ := h 0 .zero
  exact ⟨_,hv⟩

theorem Cofinal.mono (h : Cofinal S D) (hs : D ⊆ E) : Cofinal S E := by
  intro u hu
  obtain ⟨v,hv,h'⟩ := h u hu
  exact ⟨v,hs hv,h'⟩

theorem Cofinal.upper (h : Cofinal S D) (hu : u.On S) (hv : v.On S) :
    ∃ w ∈ D, w.Width S ∧ u ≤ w ∧ v ≤ w := by
  obtain ⟨q,hq,hq'⟩ := ((eventually_le_diag hu).and (eventually_le_diag hv)).exists
  obtain ⟨w,hw,hw',hle⟩ := h _ ((Width.diagId S).rat_smul q)
  exact ⟨w,hw,hw',hq.trans hle,hq'.trans hle⟩

theorem cofinal_all (S : Finset ℕ) : Cofinal S (all S) :=
  fun u hu => ⟨u,hu,hu,le_rfl⟩

theorem Grid.cofinal (h : Grid S D) (hne : D.Nonempty) : Cofinal S D := by
  intro u hu
  obtain ⟨w,hw⟩ := hne
  obtain ⟨q,hq,hq'⟩ := bound_diag (hu.sub (h.width hw)).on
  have hw' := h.add_diag hw hq.le
  refine ⟨_, hw', h.width hw', ?_⟩
  rw [add_comm]
  exact sub_le_iff_le_add.mp hq'

theorem Domain.cofinal (h : Domain S D) (hne : D.Nonempty) : Cofinal S D :=
  h.grid.cofinal hne

theorem Grid.exists_upper (h : Grid S D) (hu : u ∈ D) (hv : v ∈ D) :
    ∃ w ∈ D, u ≤ w ∧ v ≤ w := by
  obtain ⟨w,hw,-,hub⟩ := (h.cofinal ⟨_,hu⟩).upper (h.width hu).on (h.width hv).on
  exact ⟨w,hw,hub⟩

theorem Domain.exists_upper (h : Domain S D) (hu : u ∈ D) (hv : v ∈ D) :
    ∃ w ∈ D, u ≤ w ∧ v ≤ w := h.grid.exists_upper hu hv

theorem Domain.eventually_diag (h : Domain S D) (hne : D.Nonempty) :
    ∀ᶠ q : ℚ in atTop, q • diagId S ∈ D := by
  obtain ⟨w,hw⟩ := hne
  exact (eventually_le_diag (h.width hw).on).mono fun _ hq =>
    h.upper hw ((Width.diagId S).rat_smul _) hq

theorem cofinal_of_eventually_diag (h : ∀ᶠ q : ℚ in atTop, q • diagId S ∈ D) :
    Cofinal S D := by
  intro u hu
  obtain ⟨q,hq,hle⟩ := (h.and (eventually_le_diag hu.on)).exists
  exact ⟨_,hq,(Width.diagId S).rat_smul _,hle⟩

theorem Domain.inter_cofinal (h : Domain S D) (hne : D.Nonempty) (he : Cofinal S E) :
    Cofinal S (D ∩ E) := by
  intro u hu
  obtain ⟨w,hw⟩ := hne
  obtain ⟨v,hv,hv',huv,hwv⟩ := he.upper hu.on (h.width hw).on
  exact ⟨v,⟨h.upper hw hv' hwv,hv⟩,hv',huv⟩

theorem Cofinal.inter_domain (h : Cofinal S D) (he : Domain S E) (hne : E.Nonempty) :
    Cofinal S (D ∩ E) := by
  rw [Set.inter_comm]
  exact he.inter_cofinal hne h

theorem Domain.inter_nonempty (h : Domain S D) (he : Domain S E)
    (hd' : D.Nonempty) (he' : E.Nonempty) :
    (D ∩ E).Nonempty :=
  (h.inter_cofinal hd' (he.cofinal he')).nonempty

/-! ## Propagation by steps -/

section
variable [Steps] {P : HMat ℕ → Prop}

/-- Walk from one width up to another. The step rule goes from the
middle to the end of a pencil progression; we can stay in the interval
for these endpoints. -/
theorem Domain.walk_between (h : Domain S D) (hu : u ∈ D) (hv : v ∈ D) (hle : u ≤ v)
    (base : P u)
    (step : ∀ w ∈ D, ∀ d : HMat ℕ, d.On S → d.Step → u ≤ w+d → w+d+d ≤ v →
      P (w+d) → P (w+d+d)) : P v := by
  obtain ⟨q,hq,hl⟩ := h.lower hu
  apply Steps.walk (h.width hu) (h.width hv) hle hq base
  intro a d ha hon hs hd ha' hb hP
  have hw : a - d ∈ D :=
    h.upper hl (ha.sub (hs.width hon)) (sub_le_sub ha' hd)
  have hh := step (a-d) hw d hon hs
  rw [sub_add_cancel] at hh
  exact hh ha' hb hP

theorem Domain.walk (h : Domain S D) (hu : u ∈ D) (hv : v ∈ D) (hle : u ≤ v)
    (base : P u)
    (step : ∀ w ∈ D, ∀ d : HMat ℕ, d.On S → d.Step → P (w+d) → P (w+d+d)) : P v :=
  h.walk_between hu hv hle base (fun w hw d hon hs _ _ => step w hw d hon hs)

theorem Domain.walk_down (h : Domain S D) (hu : u ∈ D) (hv : v ∈ D) (hle : u ≤ v)
    (base : P v)
    (step : ∀ w ∈ D, ∀ d : HMat ℕ, d.On S → d.Step → P (w+d) → P w) : P u :=
  h.walk (P := fun a => P a → P u) hu hv hle _root_.id
    (fun _ hw _ hon hs ih hw' => ih (step _ (h.add_step hw hon hs) _ hon hs hw')) base

/-- Propagate from any starting point to the whole domain. -/
theorem Domain.propagate (h : Domain S D) (hu : u ∈ D) (base : P u)
    (up : ∀ w ∈ D, ∀ d : HMat ℕ, d.On S → d.Step → P (w+d) → P (w+d+d))
    (down : ∀ w ∈ D, ∀ d : HMat ℕ, d.On S → d.Step → P (w+d) → P w) :
    ∀ v ∈ D, P v := by
  intro v hv
  obtain ⟨a,ha,hua,hva⟩ := h.exists_upper hu hv
  exact h.walk_down hv ha hva (h.walk hu ha hua base up) down

theorem Grid.propagate_hull (h : Grid S D) (base : ∀ w ∈ D, P w)
    (step : ∀ w ∈ Pen.hull S D, ∀ d : HMat ℕ,
      d.On S → d.Step → P (w+d) → P (w+d+d)) :
    ∀ w ∈ Pen.hull S D, P w := by
  intro w hw
  obtain ⟨u,hu,hle⟩ := hw.2
  exact h.hull.walk (h.subset_hull hu) hw hle (base u hu) step

end

/-! ## Affine substitutions -/

/-- Around any point of a domain we may subtract a small multiple of any width. -/
theorem Domain.lower_ray (h : Domain S D) (hu : u ∈ D) (hd : d.Width S) :
    ∃ q : ℚ, 0 < q ∧ u - q • d ∈ D := by
  obtain ⟨q,hq,hl⟩ := h.lower hu
  obtain ⟨r,hr,hrd⟩ := bound_diag hd.on
  have hs := div_pos hq hr
  refine ⟨_,hs,h.upper hl ((h.width hu).sub (hd.rat_smul _)) (sub_le_sub le_rfl ?_)⟩
  have ht := smul_le_smul_of_nonneg_left hrd hs.le
  rwa [smul_smul, div_mul_cancel₀ _ hr.ne'] at ht

theorem Domain.preimage (h : Domain U D) (f : HMat ℕ →+ HMat ℕ) (b : HMat ℕ)
    (hf : ∀ {u}, u.Width S → (f u).Width U) (hm : Monotone f) :
    Domain S {u | u.Width S ∧ f u + b ∈ D} where
  width hu := hu.1
  upper {u v} hu hv hle := by
    have hb : b.Width U := by
      simpa using (h.width hu.2).sub (hf hu.1)
    exact ⟨hv,h.upper hu.2 ((hf hv).add hb) (add_le_add (hm hle) le_rfl)⟩
  lower {u} hu := by
    obtain ⟨q,hq,hq'⟩ := h.lower_ray hu.2 (hf (.diagId S))
    refine ⟨q,hq,hu.1.sub ((Width.diagId S).rat_smul q),?_⟩
    rwa [map_sub, map_rat_smul, sub_add_eq_add_sub]

theorem Domain.slice (h : Domain U D) (hSU : S ⊆ U) (b : HMat ℕ) :
    Domain S {u | u.Width S ∧ u + b ∈ D} :=
  h.preimage (AddMonoidHom.id _) b (fun hu => hu.mono hSU) (fun _ _ hle => hle)

/-- A compatible width substitution from S to U. -/
structure FitsPull (S U : Finset ℕ) (P : QMat ℕ ℕ) : Prop where
  allowed : P.Allowed
  width {u : HMat ℕ} : u.Width S → (u.pull P).Width U

variable {P : QMat ℕ ℕ}

theorem FitsPull.of_cols (ha : P.Allowed) (hc : P.Cols U) :
    FitsPull S U P :=
  ⟨ha, fun hu => hu.allowed.pull_width ha hc⟩

theorem Domain.pull (h : Domain U D) (hp : FitsPull S U P) (b : HMat ℕ) :
    Domain S {u | u.Width S ∧ u.pull P + b ∈ D} :=
  h.preimage (pullL P).toLinearMap.toAddMonoidHom b hp.width (pull_mono P)

end OAI.NumberTheory.BSD.RADCOM.Pen
