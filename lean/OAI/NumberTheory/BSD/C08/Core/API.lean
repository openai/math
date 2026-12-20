module

public import OAI.NumberTheory.BSD.C08.Core.Defs
public import OAI.NumberTheory.BSD.C03.Slope.Conv
import OAI.NumberTheory.ShaFiniteness.Flags.Sub

@[expose] public section
noncomputable section

open Filter Topology OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD

namespace Rot

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {G : PhaseGroup}

structure CoreLaws (R : Rot V G) : Prop where
  len {B f} : R.CoreFamily B f → ∀ z, HeckeWeil.AR.len (f z) = HeckeWeil.AR.len (f 1)
  inf {B f g} : R.CoreFamily B f → R.CoreFamily B g →
    R.CoreFamily B (fun z => f z ⊓ g z)
  sup {B f g} : R.CoreFamily B f → R.CoreFamily B g →
    R.CoreFamily B (fun z => f z ⊔ g z)
  map {B D f} (a : B ⟶ᵦ D) : R.CoreFamily B f → D.Neutral →
    R.CoreFamily D (fun z => a.fiber.map (f z))
  comap {B D g} (a : B ⟶ᵦ D) : R.CoreFamily D g → B.Neutral →
    R.CoreFamily B (fun z => a.fiber.comap (g z))
  tens [A.Conv] {B D f g} : R.CoreFamily B f → R.CoreFamily D g →
    R.CoreFamily (B ⊗ᵦ D) (fun z => f z ⊗ₛ g z)
  good_tens {B D : A.Bundle} {X Y} : B.Good X → D.Good Y →
    (B ⊗ᵦ D).Good (X ⊗ₛ Y)
  clear {B X} : R.CoreFamily B (fun _ => X) ↔ B.Clear X
  of_approx {B f} :
    (∀ ε > 0, ∃ g, R.CoreFamily B g ∧ ∀ z, dist (f z) (g z) ≤ ε) → R.CoreFamily B f
  tends_gap {B f Y} : R.CoreFamily B f → B.Visible Y → ∀ u,
    Tendsto (fun n => gap Y (f (u * τ n))) Rot.up (𝓝 (⨆ z, gap Y (f z)))

end Rot

class CoreAPI : Prop where
  laws {A : AC} [A.Tensor] {pr : Set Nat.Primes}
      {V : PlaceEnv A pr} {G : PhaseGroup} (R : Rot V G) [R.EqDist] : R.CoreLaws

namespace Rot

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} [R.EqDist]
  {B D : A.Bundle} {X Y : B.Cut}

variable [CoreAPI]

namespace CoreFamily
variable {f g : Z G → B.Cut}

theorem len_eq (hf : R.CoreFamily B f) (z) : len (f z) = len (f 1) :=
  (CoreAPI.laws R).len hf _

theorem inf (hf : R.CoreFamily B f) (hg : R.CoreFamily B g) :
    R.CoreFamily B (fun z => f z ⊓ g z) :=
  (CoreAPI.laws R).inf hf hg

theorem sup (hf : R.CoreFamily B f) (hg : R.CoreFamily B g) :
    R.CoreFamily B (fun z => f z ⊔ g z) :=
  (CoreAPI.laws R).sup hf hg

theorem of_approx
    (h : ∀ ε > 0, ∃ g, R.CoreFamily B g ∧ ∀ z, dist (f z) (g z) ≤ ε) :
    R.CoreFamily B f :=
  (CoreAPI.laws R).of_approx h

theorem gap_eq (hf : R.CoreFamily B f) (hg : R.CoreFamily B g) (z) :
    gap (f z) (g z) = gap (f 1) (g 1) := by
  rw [HeckeWeil.AR.gap_eq, HeckeWeil.AR.gap_eq, hf.len_eq z, (hf.inf hg).len_eq z]

theorem dist_eq (hf : R.CoreFamily B f) (hg : R.CoreFamily B g) (z) :
    dist (f z) (g z) = dist (f 1) (g 1) := by
  simp only [dist_eq_d1, d1_eq, hf.gap_eq hg z, hg.gap_eq hf z]

theorem unique (hf : R.CoreFamily B f) (hg : R.CoreFamily B g) (h : f 1 = g 1) : f = g := by
  funext z
  rw [← dist_eq_zero, hf.dist_eq hg, h, dist_self]

theorem core_tr (hf : R.CoreFamily B f) (h : f 1 = X) :
    R.Core B X ∧ R.tr B X = f := by
  subst X
  have hX := hf.core 1
  exact ⟨hX, hX.family.unique hf (tr_one ..)⟩

theorem tr_eq (hf : R.CoreFamily B f) (z) : R.tr B (f 1) z = f z :=
  congrFun (hf.core_tr rfl).2 z

end CoreFamily

namespace Core

theorem tr_tr (h : R.Core B X) (z w) :
    R.tr B (R.tr B X z) w = R.tr B X (z * w) := by
  simpa only [mul_one] using (h.family.shift z).tr_eq w

theorem len_tr (h : R.Core B X) (z) : len (R.tr B X z) = len X := by
  simpa only [tr_one] using h.family.len_eq z

theorem gap_tr (hx : R.Core B X) (hy : R.Core B Y) (z) :
    gap (R.tr B X z) (R.tr B Y z) = gap X Y := by
  simpa only [tr_one] using hx.family.gap_eq hy.family z

theorem dist_tr (hx : R.Core B X) (hy : R.Core B Y) (z) :
    dist (R.tr B X z) (R.tr B Y z) = dist X Y := by
  simpa only [tr_one] using hx.family.dist_eq hy.family z

theorem tr_le_tr (hx : R.Core B X) (hy : R.Core B Y) (z) :
    R.tr B X z ≤ R.tr B Y z ↔ X ≤ Y := by
  rw [← gap_eq_zero, hx.gap_tr hy, gap_eq_zero]

theorem uniformContinuous (h : R.Core B X) : UniformContinuous (R.tr B X) := by
  refine Metric.uniformContinuous_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp
    (h.continuous.continuousAt (x := 1)) ε hε
  refine ⟨δ, hδ, fun {z w} hzw => ?_⟩
  rw [← (h.tr z).dist_tr (h.tr w) w⁻¹, h.tr_tr, h.tr_tr, mul_inv_cancel]
  apply hd
  rwa [← dist_mul_right _ _ w, inv_mul_cancel_right, one_mul]

theorem tendsto_gap (hx : R.Core B X) (hy : B.Visible Y) (u) :
    Tendsto (fun n => gap Y (R.tr B X (u * τ n))) Rot.up
      (𝓝 (⨆ z, gap Y (R.tr B X z))) :=
  (CoreAPI.laws R).tends_gap hx.family hy u

end Core

theorem const_family_iff :
    R.CoreFamily B (fun _ => X) ↔ B.Clear X :=
  (CoreAPI.laws R).clear

theorem Core.clear_iff (h : R.Core B X) : B.Clear X ↔ ∀ z, R.tr B X z = X := by
  rw [← const_family_iff (R := R)]
  refine ⟨fun h' => h'.tr_eq, fun h' => ?_⟩
  rw [← funext h']
  exact h.family

section
variable (R)

theorem core_clear (h : B.Clear X) : R.Core B X :=
  (const_family_iff.mpr h).core 1

theorem code_clear (h : B.Clear X) : R.Code B X :=
  ⟨(B.deg_ne_bot X).mp (by rw [h.2]; exact WithBot.coe_ne_bot), R.core_clear h⟩

theorem tr_clear (h : B.Clear X) (z) : R.tr B X z = X :=
  (R.core_clear h).clear_iff.mp h z

theorem code_bot (h : B.Neutral) : R.Code B ⊥ :=
  R.code_clear ⟨h, B.deg_bot⟩

theorem code_top (h : B.Neutral) : R.Code B ⊤ :=
  R.code_clear ⟨h, by simp [h.1]⟩

theorem core_bot (h : B.Neutral) : R.Core B ⊥ := (R.code_bot h).core

theorem core_top (h : B.Neutral) : R.Core B ⊤ := (R.code_top h).core

theorem tr_bot (h : B.Neutral) (z) : R.tr B ⊥ z = ⊥ :=
  R.tr_clear ⟨h, B.deg_bot⟩ z

theorem tr_top (h : B.Neutral) (z) : R.tr B ⊤ z = ⊤ :=
  R.tr_clear ⟨h, by simp [h.1]⟩ z

end

theorem Core.inf (hx : R.Core B X) (hy : R.Core B Y) : R.Core B (X ⊓ Y) := by
  simpa only [tr_one] using (hx.family.inf hy.family).core 1

theorem Code.inf (hx : R.Code B X) (hy : R.Code B Y) : R.Code B (X ⊓ Y) :=
  ⟨hx.good.inf hy.good, hx.core.inf hy.core⟩

theorem Core.tr_inf (hx : R.Core B X) (hy : R.Core B Y) (z) :
    R.tr B (X ⊓ Y) z = R.tr B X z ⊓ R.tr B Y z := by
  simpa only [tr_one] using (hx.family.inf hy.family).tr_eq z

theorem Core.sup (hx : R.Core B X) (hy : R.Core B Y) : R.Core B (X ⊔ Y) := by
  simpa only [tr_one] using (hx.family.sup hy.family).core 1

theorem Code.sup (hx : R.Code B X) (hy : R.Code B Y) : R.Code B (X ⊔ Y) :=
  ⟨hx.good.sup hy.good, hx.core.sup hy.core⟩

theorem Core.tr_sup (hx : R.Core B X) (hy : R.Core B Y) (z) :
    R.tr B (X ⊔ Y) z = R.tr B X z ⊔ R.tr B Y z := by
  simpa only [tr_one] using (hx.family.sup hy.family).tr_eq z

theorem CoreFamily.map {f} (hf : R.CoreFamily B f) (a : B ⟶ᵦ D) (hD : D.Neutral) :
    R.CoreFamily D (fun z => a.fiber.map (f z)) :=
  (CoreAPI.laws R).map a hf hD

theorem Core.map (hx : R.Core B X) (a : B ⟶ᵦ D) (hD : D.Neutral) :
    R.Core D (a.fiber.map X) := by
  simpa only [tr_one] using (hx.family.map a hD).core 1

theorem CoreFamily.comap {f} (hf : R.CoreFamily B f) (a : D ⟶ᵦ B) (hD : D.Neutral) :
    R.CoreFamily D (fun z => a.fiber.comap (f z)) :=
  (CoreAPI.laws R).comap a hf hD

theorem Core.comap (hx : R.Core B X) (a : D ⟶ᵦ B) (hD : D.Neutral) :
    R.Core D (a.fiber.comap X) := by
  simpa only [tr_one] using (hx.family.comap a hD).core 1

theorem Code.map (hx : R.Code B X) (a : B ⟶ᵦ D) (hD : D.Neutral) :
    R.Code D (a.fiber.map X) :=
  ⟨hx.good.map a, hx.core.map a hD⟩

theorem Core.tr_map (hx : R.Core B X) (a : B ⟶ᵦ D) (hD : D.Neutral) (z) :
    R.tr D (a.fiber.map X) z = a.fiber.map (R.tr B X z) := by
  simpa only [tr_one] using (hx.family.map a hD).tr_eq z

theorem Code.comap (hx : R.Code B X) (a : D ⟶ᵦ B) (hD : D.Neutral) :
    R.Code D (a.fiber.comap X) :=
  ⟨hx.good.comap a, hx.core.comap a hD⟩

theorem Core.tr_comap (hx : R.Core B X) (a : D ⟶ᵦ B) (hD : D.Neutral) (z) :
    R.tr D (a.fiber.comap X) z = a.fiber.comap (R.tr B X z) := by
  simpa only [tr_one] using (hx.family.comap a hD).tr_eq z

section
variable [A.Conv] {W : D.Cut}

theorem CoreFamily.tens {f g} (hf : R.CoreFamily B f) (hg : R.CoreFamily D g) :
    R.CoreFamily (B ⊗ᵦ D) (fun z => f z ⊗ₛ g z) :=
  (CoreAPI.laws R).tens hf hg

theorem Core.tens (hx : R.Core B X) (hw : R.Core D W) : R.Core (B ⊗ᵦ D) (X ⊗ₛ W) := by
  simpa only [tr_one] using (hx.family.tens hw.family).core 1

theorem Code.tens (hx : R.Code B X) (hw : R.Code D W) : R.Code (B ⊗ᵦ D) (X ⊗ₛ W) :=
  ⟨(CoreAPI.laws R).good_tens hx.good hw.good, hx.core.tens hw.core⟩

theorem Core.tr_tens (hx : R.Core B X) (hw : R.Core D W) (z) :
    R.tr (B ⊗ᵦ D) (X ⊗ₛ W) z = R.tr B X z ⊗ₛ R.tr D W z := by
  simpa only [tr_one] using (hx.family.tens hw.family).tr_eq z

theorem Core.cross (hx : R.Core B X) (hw : R.Core D W) : R.Core (B ⊗ᵦ D) (X.cross W) :=
  (hx.tens (R.core_top hw.neutral)).sup ((R.core_top hx.neutral).tens hw)

theorem Code.cross (hx : R.Code B X) (hw : R.Code D W) : R.Code (B ⊗ᵦ D) (X.cross W) :=
  (hx.tens (R.code_top hw.neutral)).sup ((R.code_top hx.neutral).tens hw)

theorem Core.tr_cross (hx : R.Core B X) (hw : R.Core D W) (z) :
    R.tr (B ⊗ᵦ D) (X.cross W) z = (R.tr B X z).cross (R.tr D W z) := by
  have ht := R.core_top hx.neutral
  have hu := R.core_top hw.neutral
  unfold ShaFiniteness.Stage.Obj.Cut.cross
  rw [(hx.tens hu).tr_sup (ht.tens hw), hx.tr_tens hu, ht.tr_tens hw,
    R.tr_top hx.neutral, R.tr_top hw.neutral]

end

theorem isClosed_core (R : Rot V G) [R.EqDist] (B : A.Bundle) :
    IsClosed {X | R.Core B X} := by
  apply isClosed_of_closure_subset
  intro X hX
  obtain ⟨x, hx, hxt⟩ := mem_closure_iff_seq_limit.mp hX
  change ∀ n, R.Core B (x n) at hx
  have hc := Metric.cauchySeq_iff.mp hxt.cauchySeq
  have hc' (z : Z G) : CauchySeq (fun n => R.tr B (x n) z) := by
    refine Metric.cauchySeq_iff.mpr (fun ε hε => ?_)
    obtain ⟨n, hn⟩ := hc ε hε
    exact ⟨n, fun m hm k hk => ((hx m).dist_tr (hx k) z).trans_lt (hn m hm k hk)⟩
  choose f hf using fun z => cauchySeq_tendsto_of_complete (hc' z)
  refine ⟨f, CoreFamily.of_approx ?_, tendsto_nhds_unique (hf 1) (by simpa using hxt)⟩
  intro ε hε
  obtain ⟨n, hn⟩ := hc ε hε
  refine ⟨_, (hx n).family, fun z => ?_⟩
  exact le_of_tendsto ((hf z).dist tendsto_const_nhds) <|
    (eventually_ge_atTop n).mono fun m hm => ((hx m).dist_tr (hx n) z).trans_le
      (hn m hm n le_rfl).le

theorem Core.tendsto_tr {ι : Type*} {l : Filter ι} {x : ι → B.Cut}
    (hX : R.Core B X) (hx : ∀ᶠ i in l, R.Core B (x i))
    (ht : Tendsto x l (𝓝 X)) (z) :
    Tendsto (fun i => R.tr B (x i) z) l (𝓝 (R.tr B X z)) := by
  rw [tendsto_iff_dist_tendsto_zero] at ht ⊢
  exact ht.congr' (hx.mono fun i hi => (hi.dist_tr hX z).symm)

section
variable {ι : Type*} (h : B.Neutral) {x : ι → B.Cut}
include h

theorem Core.finset_inf (s : Finset ι) (hx : ∀ i ∈ s, R.Core B (x i)) :
    R.Core B (s.inf x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact R.core_top h
  | @insert i s hi ih =>
    rw [Finset.inf_insert]
    exact (hx i (Finset.mem_insert_self ..)).inf (ih fun j hj => hx j (Finset.mem_insert_of_mem hj))

theorem tr_finset_inf (s : Finset ι) (hx : ∀ i ∈ s, R.Core B (x i)) (z) :
    R.tr B (s.inf x) z = s.inf fun i => R.tr B (x i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact R.tr_top h z
  | @insert i s hi ih =>
    have hx' : ∀ j ∈ s, R.Core B (x j) := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    rw [Finset.inf_insert, Finset.inf_insert,
      (hx i (Finset.mem_insert_self ..)).tr_inf (Core.finset_inf h s hx'), ih hx']

theorem Core.iInf (hx : ∀ i, R.Core B (x i)) : R.Core B (⨅ i, x i) :=
  (R.isClosed_core B).mem_of_tendsto (ShaFiniteness.tendsto_finset_inf x)
    (.of_forall fun s => Core.finset_inf h s fun i _ => hx i)

theorem tr_iInf (hx : ∀ i, R.Core B (x i)) (z) :
    R.tr B (⨅ i, x i) z = ⨅ i, R.tr B (x i) z :=
  tendsto_nhds_unique
    (((Core.iInf h hx).tendsto_tr
      (.of_forall fun s => Core.finset_inf h s fun i _ => hx i)
      (ShaFiniteness.tendsto_finset_inf x) z).congr fun s => tr_finset_inf h s (fun i _ => hx i) z)
    (ShaFiniteness.tendsto_finset_inf _)

theorem Core.finset_sup (s : Finset ι) (hx : ∀ i ∈ s, R.Core B (x i)) :
    R.Core B (s.sup x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact R.core_bot h
  | @insert i s hi ih =>
    rw [Finset.sup_insert]
    exact (hx i (Finset.mem_insert_self ..)).sup (ih fun j hj => hx j (Finset.mem_insert_of_mem hj))

theorem tr_finset_sup (s : Finset ι) (hx : ∀ i ∈ s, R.Core B (x i)) (z) :
    R.tr B (s.sup x) z = s.sup fun i => R.tr B (x i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact R.tr_bot h z
  | @insert i s hi ih =>
    have hx' : ∀ j ∈ s, R.Core B (x j) := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    rw [Finset.sup_insert, Finset.sup_insert,
      (hx i (Finset.mem_insert_self ..)).tr_sup (Core.finset_sup h s hx'), ih hx']

theorem Core.iSup (hx : ∀ i, R.Core B (x i)) : R.Core B (⨆ i, x i) :=
  (R.isClosed_core B).mem_of_tendsto (ShaFiniteness.tendsto_finset_sup x)
    (.of_forall fun s => Core.finset_sup h s fun i _ => hx i)

theorem tr_iSup (hx : ∀ i, R.Core B (x i)) (z) :
    R.tr B (⨆ i, x i) z = ⨆ i, R.tr B (x i) z :=
  tendsto_nhds_unique
    (((Core.iSup h hx).tendsto_tr
      (.of_forall fun s => Core.finset_sup h s fun i _ => hx i)
      (ShaFiniteness.tendsto_finset_sup x) z).congr fun s => tr_finset_sup h s (fun i _ => hx i) z)
    (ShaFiniteness.tendsto_finset_sup _)

end

end Rot
end OAI.NumberTheory.BSD
