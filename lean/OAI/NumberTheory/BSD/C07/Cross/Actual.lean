module

public import OAI.NumberTheory.BSD.C07.Cross.Spec
public import OAI.NumberTheory.BSD.C07.Profile.API
public import OAI.NumberTheory.BSD.C04.Slot.API

import OAI.NumberTheory.BSD.Cat.Slice
import OAI.NumberTheory.BSD.C03.Place.Spec
import OAI.NumberTheory.BSD.Prob.Label.Basic
import OAI.NumberTheory.BSD.C04.LocalEval.Defs
import OAI.NumberTheory.BSD.C08.Crossing

noncomputable section

set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Cross

inductive Side
| high
| low

open Side

variable {G : PhaseGroup}

/-- A common band and measurable mask in high coordinates. On the low
side we right-translate both down by the inverse rotation step. -/
structure Tile (p : Nat.Primes) (α : Z G) where
  t_eq : α.t = logp p
  I : Band
  U : Set (Z G)
  meas : MeasurableSet U
  sub : U ⊆ I.zone G

namespace Tile

variable {p : Nat.Primes} {α : Z G} (T : Tile p α)

def band : Side → Band
  | high => T.I
  | low => T.I.shift (-logp p)

def box (i : Side) {a : ℝ} (ha : 0 < a) : Box :=
  ⟨T.band i, a, ha⟩

def mask : Side → Set (Z G)
  | high => T.U
  | low => (· * α) ⁻¹' T.U

def profile : Side → ℝ → Profile G
  | high => Profile.box T.U
  | low => fun a => (Profile.box T.U a).tr α⁻¹

theorem mask_meas : ∀ i, MeasurableSet (T.mask i)
  | high => T.meas
  | low => (continuous_mul_const α).measurable T.meas

theorem profile_high {a : ℝ} (ha : 0 < a) :
    T.profile high a = ((T.box high ha).profile G).cut (T.mask high) :=
  ((T.box high ha).cut_profile_of_subset T.meas T.sub).symm

theorem profile_eq (i : Side) {a : ℝ} (ha : 0 < a) :
    T.profile i a = ((T.box i ha).profile G).cut (T.mask i) := by
  cases i with
  | high => exact T.profile_high ha
  | low =>
    have h : ((T.box high ha).profile G).tr α⁻¹ = (T.box low ha).profile G := by
      rw [Box.tr_profile, Z.t_inv, T.t_eq]
      rfl
    change (T.profile high a).tr α⁻¹ = _
    rw [T.profile_high ha, ← h]
    ext z
    rw [Profile.tr_apply, inv_inv, Profile.cut_apply _ _ (T.mask_meas _),
      Profile.cut_apply _ _ (T.mask_meas _)]
    by_cases hz : z * α ∈ T.mask high
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show z ∈ T.mask low from hz),
        Profile.tr_apply, inv_inv]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (show z ∉ T.mask low from hz)]

def step : Side → Side → ℤ
  | low, high => 1
  | high, low => -1
  | _, _ => 0

theorem band_eq (i j : Side) : T.band j = (T.band i).shift (step i j * logp p) := by
  cases i <;> cases j <;> simp [band, step]

theorem mask_pre (i j : Side) : (· * α ^ step i j) ⁻¹' T.mask j = T.mask i := by
  ext
  cases i <;> cases j <;> simp [mask, step]

theorem lower_low :
    logp p * (T.band low).lower = primeMass p * T.I.lower := by
  simp only [band, Band.shift_lower, Real.exp_neg, exp_logp, primeMass, div_eq_mul_inv]
  ac_rfl

theorem upper_low :
    logp p * (T.band low).upper = primeMass p * T.I.upper := by
  simp only [band, Band.shift_upper, Real.exp_neg, exp_logp, primeMass, div_eq_mul_inv]
  ac_rfl

theorem lower_le (i : Side) : (T.band low).lower ≤ (T.band i).lower := by
  cases i with
  | low => exact le_rfl
  | high =>
    rw [band, band, Band.shift_lower]
    exact mul_le_of_le_one_right T.I.lower_pos.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (logp_pos p).le))

theorem cross (i j : Side) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {d : ℝ} (hd : 0 < d) (hle : d ≤ primeMass p * T.I.lower * (a - b)) :
    CrossAt p (step i j) d (T.box i ha) (T.box j hb) := by
  have h : 0 < a - b :=
    pos_of_mul_pos_right (hd.trans_le hle) (mul_pos (primeMass_pos p) T.I.lower_pos).le
  refine ⟨T.band_eq .., sub_pos.mp h, hle.trans ?_⟩
  rw [← T.lower_low]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_min (T.lower_le i) (T.lower_le j)) (logp_pos p).le) h.le

open Filter in
theorem eventually_cross (j : Side) {b : ℝ} (hb : 0 < b) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ a in atTop, ∀ ha : 0 < a, CrossAt p (step low j) d (T.box low ha) (T.box j hb) := by
  filter_upwards [eventually_ge_atTop (d / (primeMass p * T.I.lower) + b)] with a ha ha'
  exact T.cross _ _ ha' hb hd ((div_le_iff₀' (mul_pos (primeMass_pos p) T.I.lower_pos)).mp
    (le_sub_iff_add_le.mpr ha))

end Tile

section
variable {C : Stage} {X : C.Obj} (s : Slice C) [s.Law]

/--
Here X will be a common large ambient slot. A,A' complementary masks; B,B' simultaneous
preimages of masks (resp. complements) in two input slots; L preimage of mask in desired
output slot. Assume all maps transport masks and complements, up to zero evaluated length.
If B ∩ B' ≤ L (from unmasked crossing triangle), then B ≤ L up to zero evaluated length.
-/
private theorem transport_masks (hx : s.ok X) (A A' B B' L : X.Cut)
    (hs : A ⊔ A' = ⊤)
    (h : s.gap A B = 0) (h' : s.gap A' B' = 0)
    (hl : s.gap A L = 0) (hi : B ⊓ B' ≤ L) :
    s.gap B L = 0 := by
  -- A ∨ B = A ∨ ((A ∨ B) ∧ A') by modularity.
  have e : B ≤ A ⊔ ((A ⊔ B) ⊓ A') := by
    intro x xb
    have hx : x ∈ A ⊔ A' := hs.ge Cut.mem_top
    obtain ⟨y, hy, z, hz, rfl⟩ := Cut.mem_sup.mp hx
    refine Cut.mem_sup.mpr ⟨_, hy, _, ⟨?_, hz⟩, rfl⟩
    exact Cut.mem_sup.mpr ⟨-y, A.neg_mem hy, _, xb, neg_add_cancel_left ..⟩
  apply le_antisymm _ (s.gap_nonneg hx ..)
  calc s.gap B L
    _ ≤ s.gap (A ⊔ ((A ⊔ B) ⊓ A')) (L ⊔ L) := s.gap_mono hx e (sup_le le_rfl le_rfl)
    _ ≤ _ := ?_
  apply (s.gap_sup_le hx ..).trans
  rw [hl, zero_add]
  apply (s.gap_anti_right hx _ hi).trans
  apply (s.gap_inf_le hx ..).trans
  rw [s.gap_sup hx, h, h', zero_add]

private theorem gap_inf_zero (hx : s.ok X) {U V W : X.Cut}
    (h : s.gap U V = 0) (h' : s.gap U W = 0) : s.gap U (V ⊓ W) = 0 := by
  apply le_antisymm _ (s.gap_nonneg hx ..)
  simpa only [inf_idem, h, h', zero_add] using s.gap_inf_le hx U U V W

private theorem transport_crossing {Y Z W : C.Obj} (hx : s.ok X)
    (f : X ⟶ₒ Y) (g : X ⟶ₒ Z) (k : X ⟶ₒ W)
    (A A' : X.Cut) (B B' : Y.Cut) (D D' : Z.Cut) (L : W.Cut)
    (ha : A ⊔ A' = ⊤) (hb : B ⊓ B' = ⊥) (hd : D ⊓ D' = ⊥)
    (hf : s.gap (f.map A) B = 0) (hg : s.gap (g.map A) D = 0)
    (hf' : s.gap (f.map A') B' = 0) (hg' : s.gap (g.map A') D' = 0)
    (hk : s.gap (k.map A) L = 0)
    (tri : f.ker ⊓ g.ker ≤ k.ker) :
    s.gap (f.comap B ⊓ g.comap D) (k.comap L) = 0 := by
  rw [s.gap_map hx] at hf hg hf' hg' hk
  apply transport_masks s hx A A' _ _ _ ha
    (gap_inf_zero s hx hf hg) (gap_inf_zero s hx hf' hg') hk
  rw [inf_inf_inf_comm, ← Hom.comap_inf, ← Hom.comap_inf, hb, hd]
  exact tri.trans (k.comap_mono bot_le)

private theorem transport_tape {Y Z W E E' : C.Obj} (he : s.ok E) (hx : s.ok X)
    (ev : E ⟶ₒ X) (π : E ⟶ₒ E')
    (f : X ⟶ₒ Y) (g : X ⟶ₒ Z) (k : X ⟶ₒ W)
    (i : E ⟶ₒ Y) (j : E ⟶ₒ Z) (o : E' ⟶ₒ W)
    (hi : f.comp ev = i) (hj : g.comp ev = j) (ho : k.comp ev = o.comp π)
    {B : Y.Cut} {D : Z.Cut} {L : W.Cut}
    (h : s.gap (f.comap B ⊓ g.comap D) (k.comap L) = 0) :
    s.gap (π.map (i.comap B ⊓ j.comap D)) (o.comap L) = 0 := by
  rw [s.gap_map he, ← Hom.comp_comap, ← ho, ← hi, ← hj]
  rw [Hom.comp_comap, Hom.comp_comap, Hom.comp_comap, ← Hom.comap_inf]
  exact le_antisymm ((s.gap_comap_le he hx ..).trans h.le) (s.gap_nonneg he ..)

end


/-! ## One local evaluation

Fix the context, and abstract the kernel facts needed for the
crossing argument.
-/

structure Ctx (A : AC) [A.Tensor] (pr : Set Nat.Primes) (G : PhaseGroup) where
  V : PlaceEnv A pr
  x : RDiag A pr
  M : Masks x G
  p : pr
  e : (V.place p).Eval
  α : Z G
  w : ℝ

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}

namespace Ctx

variable (c : Ctx A pr G)

abbrev v := c.V.place c.p
abbrev tape (d : ℝ) := c.v.R d (c.x.tape c.w)
abbrev slot (d : ℝ) (B : Box) := c.v.R d (c.x.slot B c.w)
abbrev s := c.e.slice

abbrev N (d : ℝ) (B : Box) (F : Set (Z G)) : (c.slot d B).Cut :=
  c.v.spec d (c.x.slot B c.w) (c.M.mask B c.w F)

abbrev K (d : ℝ) (P : Profile G) : (c.tape d).Cut :=
  c.M.actualKer c.v d c.w P

abbrev sh {d b : ℝ} (h : d ≤ b) : c.tape b ⟶ₒ c.tape d :=
  c.v.shorter h (c.x.tape c.w).obj

abbrev ev (d : ℝ) (B : Box) : c.tape d ⟶ₒ c.slot d B :=
  (c.x.eval B c.w).red c.v d

abbrev X (d : ℝ) (B C : Box) : c.slot d B ⟶ₒ c.slot d C :=
  c.x.cross c.v d B C c.w

theorem tape_ok (d : ℝ) : c.s.ok (c.tape d) := c.v.isLocal_R ..
theorem slot_ok (d : ℝ) (B : Box) : c.s.ok (c.slot d B) := c.v.isLocal_R ..

structure Raw : Prop where
  pre : c.x.Pre c.V
  inf (d : ℝ) (B : Box) {F : Set (Z G)} (h : MeasurableSet F) :
    c.N d B F ⊓ c.N d B Fᶜ = ⊥
  sup (d : ℝ) (B : Box) {F : Set (Z G)} (h : MeasurableSet F) :
    c.N d B F ⊔ c.N d B Fᶜ = ⊤
  align {n : ℤ} {d : ℝ} {B C : Box} (hc : CrossAt c.p n d B C)
      {F : Set (Z G)} (h : MeasurableSet F) :
    c.s.gap ((c.X d B C).map (c.N d B ((· * c.α^n) ⁻¹' F))) (c.N d C F) = 0
  cut (d : ℝ) (B : Box) {F : Set (Z G)} (h : MeasurableSet F) :
    c.K d ((B.profile G).cut F) = (c.ev d B).comap (c.N d B F)
  suffix {d b : ℝ} (h : d ≤ b) (P : Profile G) :
    (c.sh h).map (c.K b P) ≤ c.K d P

theorem gap_zero (U V : (c.tape 0).Cut) : c.s.gap U V = 0 := by
  refine le_antisymm ?_ (c.s.gap_nonneg (c.tape_ok 0) ..)
  apply (c.s.gap_mono (c.tape_ok 0) le_top bot_le).trans
  rw [c.s.gap_of_ge bot_le, c.s.len_top (c.tape_ok 0), c.s.len_bot]
  simp [s, tape]

abbrev shX {d b : ℝ} (h : d ≤ b) (B C : Box) : c.slot b B ⟶ₒ c.slot d C :=
  (c.X d B C).comp (c.v.shorter h (c.x.slot B c.w).obj)

namespace Raw

variable {c} (h : c.Raw) (T : Tile c.p c.α)
include h

theorem K_profile (d : ℝ) (i : Side) {a : ℝ} (ha : 0 < a) :
    c.K d (T.profile i a) =
      (c.ev d (T.box i ha)).comap (c.N d (T.box i ha) (T.mask i)) := by
  rw [T.profile_eq i ha, h.cut _ _ (T.mask_meas i)]

theorem aligned {i j : Side} {d : ℝ} {B C : Box}
    (hc : CrossAt c.p (Tile.step i j) d B C) :
    c.s.gap ((c.X d B C).map (c.N d B (T.mask i))) (c.N d C (T.mask j)) = 0 := by
  rw [← T.mask_pre i j]
  exact h.align hc (T.mask_meas j)

theorem aligned' {i j : Side} {d : ℝ} {B C : Box}
    (hc : CrossAt c.p (Tile.step i j) d B C) :
    c.s.gap ((c.X d B C).map (c.N d B (T.mask i)ᶜ)) (c.N d C (T.mask j)ᶜ) = 0 := by
  rw [← T.mask_pre i j, ← Set.preimage_compl]
  exact h.align hc (T.mask_meas j).compl

variable [SlotAPI]

theorem X_ev {n : ℤ} {d : ℝ} {B C : Box} (hc : CrossAt c.p n d B C) :
    (c.X d B C).comp (c.ev d B) = c.ev d C :=
  (h.pre.hasCross c.p hc.spec).eval _

/-- The single-input crossing. -/
theorem single (i j : Side) {d a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 ≤ d) (hle : d ≤ primeMass c.p * T.I.lower * (a - b)) :
    c.s.gap (c.K d (T.profile i a)) (c.K d (T.profile j b)) = 0 := by
  rcases hd.eq_or_lt with rfl | hd
  · exact c.gap_zero ..
  have hc := T.cross i j ha hb hd hle
  have ok := c.slot_ok d (T.box i ha)
  rw [h.K_profile T d i ha, h.K_profile T d j hb, ← h.X_ev hc, Hom.comp_comap]
  refine le_antisymm ?_ (c.s.gap_nonneg (c.tape_ok d) ..)
  apply (c.s.gap_comap_le (c.tape_ok d) ok ..).trans
  rw [← c.s.gap_map ok]
  exact (h.aligned T hc).le

theorem shX_ev {n : ℤ} {d b : ℝ} {B C : Box} (hc : CrossAt c.p n d B C) (hdb : d ≤ b) :
    (c.shX hdb B C).comp (c.ev b B) = (c.ev d C).comp (c.sh hdb) := by
  rw [shX, Obj.Hom.assoc, ← h.X_ev hc, Obj.Hom.assoc]
  exact congrArg _ (c.v.shorter_natural hdb (c.x.eval B c.w).obj)

omit [SlotAPI] in
theorem sh_aligned {i j : Side} {d b : ℝ} {B C : Box}
    (hc : CrossAt c.p (Tile.step i j) d B C) (hdb : d ≤ b) :
    c.s.gap ((c.shX hdb B C).map (c.N b B (T.mask i))) (c.N d C (T.mask j)) = 0 := by
  rw [shX, Hom.comp_map, N, c.v.shorter_spec]
  exact h.aligned T hc

open Filter

variable [A.TorsionComplete]

/-- Positive input thicknesses: two-band Hermite crossing. -/
theorem positive (j : Side) {a t s b d : ℝ} (ha : 0 < a) (ht : 0 < t) (hs : 0 < s)
    (hd : 0 < d) (hdb : d ≤ b)
    (hlong : primeMass c.p * T.I.upper * (a + t) ≤ b)
    (hshort : d ≤ primeMass c.p * T.I.lower * (a + t - s)) :
    c.s.gap
      ((c.sh hdb).map (c.K b (T.profile high a) ⊓ c.K b (T.profile low t)))
      (c.K d (T.profile j s)) = 0 := by
  have hb := hd.trans_le hdb
  -- A common thicker input slot.
  obtain ⟨u, hu, hl, hr, ho⟩ := ((eventually_gt_atTop 0).and
    ((T.eventually_cross low ht hb).and
    ((T.eventually_cross high ha hb).and (T.eventually_cross j hs hd)))).exists
  specialize hl hu
  specialize hr hu
  specialize ho hu
  let W := T.box low hu
  let L := T.box low ht
  let R := T.box high ha
  let O := T.box j hs
  have tri :
      (c.X b W L).ker ⊓ (c.X b W R).ker ≤ (c.shX hdb W O).ker := by
    rw [← T.upper_low, add_comm a] at hlong
    rw [← T.lower_low, add_comm a] at hshort
    refine h.pre.hermite c.p (B := L) (C := R) ?_ hlong (Z := O) ?_ hshort hdb
      (h.pre.hasCross c.p hl.spec) (h.pre.hasCross c.p hr.spec)
      (h.pre.hasCross c.p ho.spec) c.w
    · change T.I = (T.I.shift (-(logp c.p))).shift (logp c.p)
      rw [Band.shift_shift, neg_add_cancel, Band.shift_zero]
    · change T.band j = T.band low ∨ T.band j = T.band high
      cases j
      · exact .inr rfl
      · exact .inl rfl
  -- Mask it and pull back to the tape.
  rw [h.K_profile T _ high ha, h.K_profile T _ low ht, h.K_profile T _ j hs, inf_comm]
  exact transport_tape c.s (c.tape_ok b) (c.slot_ok b W) (c.ev b W) (c.sh hdb)
    (c.X b W L) (c.X b W R) (c.shX hdb W O)
    (c.ev b L) (c.ev b R) (c.ev d O)
    (h.X_ev hl) (h.X_ev hr) (h.shX_ev ho hdb)
    (transport_crossing c.s (c.slot_ok b W)
      _ _ _ _ _ _ _ _ _ _
      (h.sup b W (T.mask_meas low))
      (h.inf b L (T.mask_meas low)) (h.inf b R (T.mask_meas high))
      (h.aligned T hl) (h.aligned T hr)
      (h.aligned' T hl) (h.aligned' T hr)
      (h.sh_aligned T ho hdb)
      tri)

theorem seed (j : Side) {a t s b d : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hs : 0 < s)
    (hd : 0 < d) (hdb : d ≤ b)
    (hlong : primeMass c.p * T.I.upper * (a + t) ≤ b)
    (hshort : d ≤ primeMass c.p * T.I.lower * (a + t - s)) :
    c.s.gap
      ((c.sh hdb).map (c.K b (T.profile high a) ⊓ c.K b (T.profile low t)))
      (c.K d (T.profile j s)) = 0 := by
  by_cases hp : 0 < a ∧ 0 < t
  · exact h.positive T j hp.1 hp.2 hs hd hdb hlong hshort
  have hsum : 0 < a + t :=
    hs.trans (sub_pos.mp (pos_of_mul_pos_right (hd.trans_le hshort)
      (mul_pos (primeMass_pos _) T.I.lower_pos).le))
  obtain ⟨i, hi⟩ : ∃ i, c.K b (T.profile high a) ⊓ c.K b (T.profile low t) ≤
      c.K b (T.profile i (a+t)) := by
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add]
      exact ⟨low, inf_le_right⟩
    · rw [le_antisymm (not_lt.mp (fun h => hp ⟨ha,h⟩)) ht, add_zero]
      exact ⟨high, inf_le_left⟩
  refine le_antisymm ?_ (c.s.gap_nonneg (c.tape_ok d) ..)
  apply (c.s.gap_mono_left (c.tape_ok d)
    (((c.sh hdb).map_mono hi).trans (h.suffix hdb _)) _).trans
  exact (h.single T i j hsum hs hd.le hshort).le

end Raw

structure Good : Prop extends c.Raw where
  alpha_t : c.α.t = logp c.p
  K_zero (d : ℝ) : c.K d 0 = ⊤
  K_sup (d : ℝ) (P Q : Profile G) : c.K d (P ⊔ Q) = c.K d P ⊓ c.K d Q
  gap_le {d : ℝ} (hd : 0 < d) (P Q : Profile G) :
    c.s.gap (c.K d P) (c.K d Q) ≤ d * c.x.rho * dist P Q

namespace Good

variable {c} (h : c.Good)
include h

theorem K_anti (d : ℝ) : Antitone (c.K d) := by
  intro P Q hpq
  rw [← sup_eq_right.mpr hpq, h.K_sup]
  exact inf_le_left

theorem cont_gap {d : ℝ} (hd : 0 < d) (X : (c.tape d).Cut) :
    Continuous (fun P => c.s.gap X (c.K d P)) := by
  have hl (P Q : Profile G) :
      c.s.gap X (c.K d P) - c.s.gap X (c.K d Q) ≤ d * c.x.rho * dist P Q := by
    rw [dist_comm]
    exact ((sub_le_iff_le_add').mpr (c.s.gap_triangle (c.tape_ok d) ..)).trans
      (h.gap_le hd Q P)
  refine LipschitzWith.continuous (K := ⟨_, mul_nonneg hd.le c.x.rho_nonneg⟩)
    (.of_dist_le_mul fun P Q => ?_)
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨hl _ _, by rw [dist_comm]; exact hl _ _⟩

/-- General-profile Hermite crossing, by localization. -/
theorem cross [SlotAPI] [A.TorsionComplete]
    (P Q S : Profile G) {b d : ℝ} (hd : 0 ≤ d) (hdb : d ≤ b)
    (hc : ∀ z, 0 < S z →
      primeMass c.p * z.freq * (P z + Q z) ≤ b ∧
      d ≤ primeMass c.p * z.freq * (P z + Q z - S z)) :
    c.s.gap ((c.sh hdb).map (c.K b P ⊓ c.K b (Q.tr c.α⁻¹)))
      (c.K d S ⊓ c.K d (S.tr c.α⁻¹)) = 0 := by
  rcases hd.eq_or_lt with rfl | hd
  · exact c.gap_zero ..
  let X := (c.sh hdb).map (c.K b P ⊓ c.K b (Q.tr c.α⁻¹))
  have ok := c.tape_ok d
  let H (U : Profile G) : Prop :=
    c.s.gap X (c.K d U) = 0 ∧ c.s.gap X (c.K d (U.tr c.α⁻¹)) = 0
  suffices hh : H S from gap_inf_zero c.s ok hh.1 hh.2
  have hp := primeMass_pos c.p
  refine Profile.crossing H ?_ ?_ ?_ P Q S (b := b / primeMass c.p)
    (div_nonneg hd.le hp.le) (show (0 : ℝ) < 0.54 by norm_num) zero_lt_one ?_ ?_
  · unfold H
    rw [Profile.tr_zero, h.K_zero, c.s.gap_of_le le_top]
    exact ⟨rfl, rfl⟩
  · intro U V hu hv
    unfold H
    rw [Profile.tr_sup, h.K_sup, h.K_sup]
    exact ⟨gap_inf_zero c.s ok hu.1 hv.1, gap_inf_zero c.s ok hu.2 hv.2⟩
  · have hcl := isClosed_eq (h.cont_gap hd X) (continuous_const (y := 0))
    exact hcl.inter (hcl.preimage (Profile.continuous_tr continuous_id continuous_const))
  · intro z hz
    rw [le_div_iff₀' hp, div_le_iff₀' hp, ← mul_assoc, ← mul_assoc]
    exact hc z hz
  · intro x y a t s ha ht hs hxy hL _ hl hd' U hm _ hu hP hQ _
    let T : Tile c.p c.α :=
      ⟨h.alpha_t, ⟨x, y, hxy, hL.le⟩, U, hm, fun z hz => hu z hz⟩
    have hlong : primeMass c.p * T.I.upper * (a + t) ≤ b := by
      rw [mul_assoc]
      exact (le_div_iff₀' hp).mp hl.le
    have hshort : d ≤ primeMass c.p * T.I.lower * (a + t - s) := by
      rw [mul_assoc]
      exact (div_le_iff₀' hp).mp hd'.le
    have step (j) : c.s.gap X (c.K d (T.profile j s)) = 0 := by
      refine le_antisymm ?_ (c.s.gap_nonneg ok ..)
      refine le_trans ?_ (h.seed T j ha ht hs hd hdb hlong hshort).le
      exact c.s.gap_mono_left ok ((c.sh hdb).map_mono
        (inf_le_inf (h.K_anti b hP) (h.K_anti b (Profile.tr_mono _ hQ)))) _
    exact ⟨step high, step low⟩

end Good
end Ctx

/-! ## Instantiation for masks -/

variable {V : PlaceEnv A pr} {x : RDiag A pr}

abbrev ctx (M : Masks x G) (R : Rot V G) (p : pr) (e : (V.place p).Eval) (w : ℝ) :
    Ctx A pr G :=
  ⟨V, x, M, p, e, R.α p e, w⟩

open Masks

section

variable [A.Ambient] [ActualAPI] [GenericAPI]
variable {R : Rot V G} {M : Masks x G}

theorem raw_ctx (h : M.Raw R) (p : pr) (e : (V.place p).Eval) (w : ℝ) :
    (ctx M R p e w).Raw := by
  have hcomp (d : ℝ) (B : Box) {F : Set (Z G)} (hF : MeasurableSet F) :
      M.specMask (V.place p) d B w Fᶜ = M.specPart (V.place p) d B w F := by
    rw [specMask, mask, (M.label B w).cell_compl hF]
    rfl
  have ha := h.actual p
  refine ⟨h.pre, ?_, ?_, fun hc _ hF => h.align p hc w e hF,
    fun d B _ hF => ha.actualKer_mask d w B hF, fun h => ha.map_shorter_le h w⟩
  · intro d B F hF
    change M.specMask (V.place p) d B w F ⊓ M.specMask (V.place p) d B w Fᶜ = _
    rw [hcomp d B hF, inf_comm]
    exact h.split_spec p B w d F hF
  · intro d B F hF
    change M.specMask (V.place p) d B w F ⊔ M.specMask (V.place p) d B w Fᶜ = _
    rw [hcomp d B hF, sup_comm]
    simpa [specKer, h.slot.slotKer_zero] using ha.split_specKer d B w 0 F

theorem good_ctx [InterpolationAPI] (h : M.Good R) (p : pr) (e : (V.place p).Eval) (w : ℝ) :
    (ctx M R p e w).Good := by
  let c := ctx M R p e w
  have ha := h.actual p
  refine ⟨raw_ctx h.toRaw p e w, R.t_α p e, fun d => ha.actualKer_zero d w,
    fun d => ha.actualKer_sup d w, ?_⟩
  intro d hd P Q
  apply (e.slice.gap_le_d1 (c.tape_ok d) ..).trans
  refine (h.d1_actualKer_le p e d w P Q).trans_eq ?_
  rw [max_eq_left hd.le, ← mul_assoc]

end

public theorem rawCrossing [SlotAPI] [ActualAPI] [GenericAPI] : RawCrossing where
  low_high h p e _ w I U hm hU _ _ ht ha hD hd :=
    (raw_ctx h p e w).single ⟨rfl, I, U, hm, hU⟩ low high ht ha hD hd

public theorem actualCrossing [SlotAPI] [ActualAPI] [GenericAPI] [InterpolationAPI] :
    ActualCrossing where
  actual_cross h p e w P Q S _ _ hD hDB hc :=
    (good_ctx h p e w).cross P Q S hD hDB hc

end OAI.NumberTheory.BSD.Cross
