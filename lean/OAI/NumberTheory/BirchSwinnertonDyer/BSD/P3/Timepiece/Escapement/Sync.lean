module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Inert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.FobWet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Solo

/-!
# Synchronized ideals

Defined by generators on sectors with a uniform incidence bound, so that
they have naturality even when spectator axes are loose. The sector meant
here is a measurable phase event on each of two live axes.
The cost and comparison theorems (Manual) will use all axes live.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter MeasureTheory
open scoped ENNReal

namespace BSD.P3.Timepiece.Escapement
open P2
variable {p : Nat.Primes}

open SharedCat _root_.CategoryTheory CategoryTheory Limits
open scoped Cut

variable {I : Type}

namespace State

variable (s : State p I) (i j : I)

open scoped Classical

/-- Shift the seam. Used on a live pair. -/
def bend (E : Seam) : State p I where
  rim := s.rim
  seam := s.seam + if s.Live i ∧ s.Live j then SeamTuple.pair i j E else 0
  good k h l := by
    split
    · next h' =>
        have hk : k ≠ i := by rintro rfl; exact h h'.1
        have hk' : k ≠ j := by rintro rfl; exact h h'.2
        simp [s.good k h,SeamTuple.pair_apply,hk,hk']
    · simpa using s.good k h l

@[simp] lemma rim_bend (E) : (s.bend i j E).rim = s.rim := rfl
@[simp] lemma live_bend (E k) : (s.bend i j E).Live k ↔ s.Live k := .rfl
@[simp] lemma allLive_bend (E) : (s.bend i j E).AllLive ↔ s.AllLive := .rfl

lemma seam_bend (E) : (s.bend i j E).seam =
    s.seam + if s.Live i ∧ s.Live j then SeamTuple.pair i j E else 0 := rfl

lemma seam_bend_of_live {i j} (hi : s.Live i) (hj : s.Live j) (E) :
    (s.bend i j E).seam = s.seam + SeamTuple.pair i j E := by
  rw [seam_bend,_root_.ite_eq_left ⟨hi,hj⟩]

@[simp] lemma bend_zero : s.bend i j 0 = s :=
  State.ext rfl (by simp [seam_bend])

lemma bend_add (E F) :
    s.bend i j (E+F) = (s.bend i j E).bend i j F :=
  State.ext rfl (by simp only [seam_bend,live_bend]; split <;> simp [add_assoc])

lemma bend_rev (E) : s.bend i j (rev E) = s.bend j i E :=
  State.ext rfl (by simp [seam_bend,and_comm])

lemma bend_shade [DecidableEq I] (k U E) :
    (s.shade k U).bend i j E = (s.bend i j E).shade k U :=
  State.ext rfl (by simp [seam_bend])

lemma bend_rot (α E) : (s.rot α).bend i j E = (s.bend i j E).rot α := rfl

lemma mono_bend : Monotone (s.bend i j) := by
  intro E F h
  refine ⟨fun _ => le_rfl,?_⟩
  rw [seam_bend,seam_bend]
  split
  · exact add_le_add le_rfl (SeamTuple.pair_mono _ _ h)
  · exact le_rfl

lemma bend_le (E : Cut Seam) : s.bend i j (-E.val) ≤ s :=
  (mono_bend _ _ _ (neg_nonpos.mpr E.2)).trans_eq (bend_zero ..)

lemma bend_mono {s t : State p I} {i j} (hi : s.Live i) (hj : s.Live j) (h : s ≤ t) (E) :
    s.bend i j E ≤ t.bend i j E :=
  ⟨h.rim, by simpa [seam_bend_of_live _ hi hj, seam_bend_of_live _ (hi.mono h) (hj.mono h)]
             using h.seam⟩

lemma tw_bend {i j} (hi : s.Live i) (hj : s.Live j) (E : Cut Seam) :
    s.tw - (s.bend i j (-E.val)).tw = (seamCut i j E).val :=
  Twist.ext (funext fun k => by simp) (by simp [seam_bend_of_live _ hi hj])

end State

/-- An ordinary seam with thickness dominating the desired profile on
all arrows between two sectors. -/
structure Print (X Y : Fob p) (f : Prof p) where
  lx : Set (Phase p)
  ly : Set (Phase p)
  ink : Cut Seam
  mx : MeasurableSet lx
  my : MeasurableSet ly
  compact : ink.val.Compact
  high : ∀ φ ∈ lx, ∀ ψ ∈ ly, ∀ w, outProf f w ≤ strength X Y ink.val φ ψ w

namespace Print

variable [DecidableEq I] {X Y : Fob p} {f : Prof p} (q : Print X Y f)
variable (i j : I) (s : State p I)

/-- Sector piece at the negative seam twist. -/
def light : State p I := ((s.shade i q.lx).shade j q.ly).bend i j (-q.ink.val)

/-- A source giving the same generator, of unchanged depths. -/
def src : State p I := (q.light i j s).restore s

lemma press : q.src i j s ≤ q.light i j s :=
  State.restore_le _ (fun _ => (State.depth_shade_le ..).trans (State.depth_shade_le ..))

lemma beam : q.light i j s ≤ s :=
  (State.bend_le ..).trans ((State.shade_le ..).trans (State.shade_le ..))

lemma step : q.src i j s ≤ s := (q.press ..).trans (q.beam ..)

@[simp] lemma live_light (k) : (q.light i j s).Live k ↔ s.Live k := by simp [light]
@[simp] lemma live_src (k) : (q.src i j s).Live k ↔ s.Live k := q.live_light ..
@[simp] lemma allLive_light : (q.light i j s).AllLive ↔ s.AllLive := by simp [light]
@[simp] lemma allLive_src : (q.src i j s).AllLive ↔ s.AllLive := q.allLive_light ..
@[simp] lemma depth_src (k) : ((q.src i j s).rim k).depth = (s.rim k).depth := rfl

lemma shade_light (k) {U} (hU : MeasurableSet U) :
    (q.light i j s).shade k U = q.light i j (s.shade k U) := by
  rw [light, light, ← State.bend_shade, State.shade_comm _ _ _ q.my hU,
    State.shade_comm _ _ _ q.mx hU]

lemma light_mono {i j} {s t : State p I} (h : s ≤ t) (hi : s.Live i) (hj : s.Live j) :
    q.light i j s ≤ q.light i j t :=
  State.bend_mono (by simpa) (by simpa)
    (State.shade_mono q.my (by simpa) (State.shade_mono q.mx hi h)) _

end Print

namespace Drama
variable {R : Realization} [R.World] {z : ℝ} {c : Nat.Primes} {n : ℕ}
variable [Fintype I] [LinearOrder I]
variable (A : Drama R z c p n) (B : Block z I)
variable {i j : I} {X Y : Fob p} {f : Prof p} {s t u : State p I}

lemma ran_mono (h : s ≤ u) (k : t ≤ u) (g : s ≤ t) :
    imageSubobject (A.arr B h) ≤ imageSubobject (A.arr B k) :=
  by rw [← A.arr_comp B g k]; apply imageSubobject_comp_le

lemma ran_push (h : s ≤ t) (k : t ≤ u) :
    (imageSubobject (A.arr B h)).push (A.arr B k) = imageSubobject (A.arr B (h.trans k)) := by
  rw [← Subobject.image_comp, arr_comp]

/-- Ordinary seam ideal as image in the window. -/
def spec (i j : I) (E : Cut Seam) (s : State p I) : Subobject (A.obj B s) :=
  imageSubobject (A.arr B (s.bend_le i j E))

attribute [local instance_reducible] Drama.obj

lemma spec_ambient (E) (hi : s.Live i) (hj : s.Live j) :
    (A.spec B i j E s).ambient =
      (A.ledger B).ideal s.box s.tw (seamCut i j E) :=
  A.image_arr B (s.bend_le i j E) (fun _ => .rfl) _ (s.tw_bend hi hj E)

lemma spec_push (h : s ≤ t) (hi : s.Live i) (hj : s.Live j) (E) :
    (A.spec B i j E s).push (A.arr B h) ≤ A.spec B i j E t := by
  rw [spec,spec,ran_push]
  exact A.ran_mono B _ _ (State.bend_mono hi hj h _)

/-- Ideal assigned to a synchronized profile, used for effective profiles. -/
def sync (i j : I) (X Y : Fob p) (f : Prof p) (s : State p I) :
    Subobject (A.obj B s) :=
  ⨆ q : Print X Y f, imageSubobject (A.arr B (q.step i j s))

lemma step_le_sync (i j) (q : Print X Y f) (s) :
    imageSubobject (A.arr B (q.step i j s)) ≤ A.sync B i j X Y f s :=
  le_iSup (f := fun q : Print X Y f => imageSubobject (A.arr B (q.step i j s))) q

lemma sync_le {M : Subobject (A.obj B s)}
    (h : ∀ q : Print X Y f, imageSubobject (A.arr B (q.step i j s)) ≤ M) :
    A.sync B i j X Y f s ≤ M :=
  iSup_le h

lemma image_beam (i j) (q : Print X Y f) (s) :
    imageSubobject (A.arr B (q.beam i j s)) = imageSubobject (A.arr B (q.step i j s)) := by
  have : Epi (A.arr B (q.press i j s)) :=
    A.epi_press B _ (fun _ => .rfl) rfl
  rw [← A.arr_comp B (q.press ..) (q.beam ..),Subobject.image_comp_epi]

lemma beam_le_sync (i j) (q : Print X Y f) (s) :
    imageSubobject (A.arr B (q.beam i j s)) ≤ A.sync B i j X Y f s :=
  (A.image_beam B i j q s).trans_le (A.step_le_sync ..)

lemma sync_push (h : s ≤ t) (hi : s.Live i) (hj : s.Live j) (X Y) (f) :
    (A.sync B i j X Y f s).push (A.arr B h) ≤ A.sync B i j X Y f t := by
  rw [sync,Subobject.push_iSup]
  refine iSup_le fun q => ?_
  rw [← image_beam,ran_push]
  exact (A.ran_mono B _ (q.beam ..) (q.light_mono h hi hj)).trans (A.beam_le_sync ..)

lemma sync_anti (i j X Y s) {f g} (h : f ≤ g) :
    A.sync B i j X Y g s ≤ A.sync B i j X Y f s :=
  A.sync_le B fun q =>
    A.step_le_sync B i j
      { q with high := fun _ l _ r w => (outProf_mono h w).trans (q.high _ l _ r w) } s

@[simp] lemma sync_zero (i j X Y s) : A.sync B i j X Y 0 s = ⊤ := by
  let q : Print X Y 0 := ⟨univ,univ,0,.univ,.univ,.zero,by simp⟩
  refine top_unique (le_trans ?_ (A.beam_le_sync B i j q s))
  have : Epi (A.arr B (q.beam i j s)) := A.epi_press B _ (q.live_light i j s)
    (by simp [Print.light,q])
  exact (Subobject.image_eq_top_iff.mpr this).ge

private lemma reverse_le (i j X Y s) {f f' : Prof p} (h : ∀ σ, f' (σ⁻¹) = f σ) :
    A.sync B i j X Y f s ≤ A.sync B j i Y X f' s := by
  apply A.sync_le B
  intro q
  let r : Print Y X f' := {
    lx := q.ly
    ly := q.lx
    ink := revCut q.ink
    mx := q.my
    my := q.mx
    compact := q.compact.transpose
    high := by
      intro ψ hr φ hl w
      by_cases hw : w ∈ inert p
      · let σ : inert p := (⟨w,hw⟩ : inert p)⁻¹
        have : w = (σ⁻¹).val := by simp [σ]
        rw [this,outProf_val,h]
        change f σ ≤ strength Y X q.ink.val.transpose ψ φ σ.val⁻¹
        rw [strength_transpose,inert.deg_val,zpow_zero,one_mul,← outProf_val]
        exact q.high _ hl _ hr _
      · rw [outProf_of_notMem _ hw]
        exact strength_nonneg _ _ (revCut q.ink).2 _ _ _ }
  refine le_trans (A.ran_mono B _ (r.step j i s) (le_of_eq ?_)) (A.step_le_sync ..)
  have seam : -r.ink.val = rev (-q.ink.val) := by simp [r]
  rw [Print.src,Print.src,Print.light,Print.light,seam,State.bend_rev,State.shade_comm _ _ _ q.mx q.my]

lemma sync_reverse (i j X Y s) {f f' : Prof p} (h : ∀ σ, f' (σ⁻¹) = f σ) :
    A.sync B i j X Y f s = A.sync B j i Y X f' s :=
  le_antisymm (A.reverse_le B i j X Y s h)
    (A.reverse_le B j i Y X s fun σ => by simpa using (h σ⁻¹).symm)

end Drama

/-- Effect of deck relabeling and time translation on an incidence inequality. -/
lemma high_transport_iff {f f' : Prof p} (X Y : Fob p) (α : ℝ)
    (d : ℤ) (g h : WeilGroup p) (hg : g.deg = d) (hh : h.deg = d)
    (hf : ∀ σ σ' : inert p, σ'.val = g⁻¹ * σ.val * h →
      f' σ' = (p : ℝ)^d * Real.exp (-α) * f σ)
    (E : Seam) (φ ψ : Phase p) :
    (∀ w, outProf f' w ≤ strength ((X.rot α).shift g) ((Y.rot α).shift h) E φ ψ w) ↔
      (∀ w, outProf f w ≤ strength X Y E (dial α • φ) (dial α • ψ) w) := by
  have eq (w : WeilGroup p) :
      outProf f' w = (p : ℝ)^d * Real.exp (-α) * outProf f (g*w/h) := by
    have e : g*w/h ∈ inert p ↔ w ∈ inert p := by
      simp [inert.mem,div_eq_mul_inv,hg,hh]
    by_cases hw : w ∈ inert p
    · rw [outProf_of_mem _ hw,outProf_of_mem _ (e.mpr hw)]
      apply hf
      simp [div_eq_mul_inv, mul_assoc]
    · rw [outProf_of_notMem _ hw,outProf_of_notMem _ (mt e.mp hw),mul_zero]
  have pos : 0 < (p : ℝ) := by exact_mod_cast p.2.pos
  simp_rw [eq,strength_shift,strength_rot,hg,← mul_assoc,
    mul_le_mul_iff_right₀ (mul_pos (zpow_pos pos _) (Real.exp_pos _))]
  constructor
  · intro H w
    simpa [div_eq_mul_inv,mul_assoc] using H (g⁻¹*w*h)
  · exact fun H _ => H _

namespace Drama
variable {R : Realization} [R.World] {z : ℝ} {c : Nat.Primes} {n : ℕ}
variable [Fintype I] [LinearOrder I]
variable (A : Drama R z c p n) (B : Block z I)

lemma sync_relabel (i j X Y s) {f f' : Prof p}
    (d : ℤ) (g h : WeilGroup p) (hg : g.deg = d) (hh : h.deg = d)
    (hf : ∀ σ σ' : inert p, σ'.val = g⁻¹ * σ.val * h → f' σ' = (p : ℝ)^d * f σ) :
    A.sync B i j X Y f s = A.sync B i j (X.shift g) (Y.shift h) f' s := by
  have e := high_transport_iff (f := f) (f' := f') X Y 0 d g h hg hh (by simpa using hf)
  simp only [Fob.rot_zero,dial_zero,one_smul] at e
  apply le_antisymm
  · exact A.sync_le B fun q => A.step_le_sync B i j
      { q with high := fun _ l _ r => (e ..).mpr (q.high _ l _ r) } s
  · exact A.sync_le B fun q => A.step_le_sync B i j
      { q with high := fun _ l _ r => (e ..).mp (q.high _ l _ r) } s

end Drama

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
