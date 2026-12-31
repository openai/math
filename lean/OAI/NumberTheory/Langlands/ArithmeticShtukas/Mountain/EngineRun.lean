module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Powered
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Plug
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Beacon

/-!
# Normalization charge, lamp and socket
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open CategoryTheory LatticeModifications.Sweep Detect.Signal

section

-- Charge lemma of Clothes specialized to prices in the family. Same
-- rank induction, stated separately to keep upstream ABI stable.

variable {C : TriCat.{0}}

/-- Dressage only needing rank comparisons at heights u ≥ 1. -/
structure Drapery (P : ℝ → Price C) (F : C ⥤ C) (r : ℝ) : Prop where
  pos : 0 < r
  exact : TriCat.Exact F
  showAt (u) : 1 ≤ u → Show (P u) (P u) F r
  charge {f : C → ℝ} : IsCharge f → ∀ {M : ℝ},
    (∀ X, |f X| ≤ M * (P 1).mass X) → ∀ X, f (F.obj X) = r * f X
  rank (u : ℝ) (hu : 1 ≤ u) (p : ℝ) (b : Bow C) {X Y : C} (f : X ⟶ Y) :
    (P u).rk p (b.act (F.map f)) = r * (P u).rk p (b.act f)


variable {P : ℝ → Price C} {r : ℝ} {F : C ⥤ C}

lemma Scalary.drapery (h : Scalary P F r) : Drapery P F r :=
  ⟨h.pos, h.exact, h.showAt, h.charge, fun _ _ => h.rank _⟩

-- Two small helpers as in Detect.Signal.Bulk (to keep this API lighter).
private lemma act_mul (a b : Bow C) {X Y : C} (f : X ⟶ Y) :
    (a*b).act f = b.act (a.act f) := by
  unfold Bow.act
  simp only [Bow.mul_beta, Bow.mul_A, Functor.comp_map,
    Functor.map_comp, Category.assoc]

private lemma act_id (a : Bow C) (X : C) : a.act (𝟙 X) = a.β.app X := by
  rw [Bow.act, a.A.map_id, Category.id_comp]

private lemma act_dress (a : Bow C) (e : TriCat.Exact F) {X Y : C} (f : X ⟶ Y) :
    (dress a F e).act f = F.map (a.act f) := (F.map_comp ..).symm

/-- Dress each operation and iterate. Every dress costs its scalar. -/
lemma Drapery.rank_pow (h : Drapery P F r)
    (a : Bow C) (u : ℝ) (hu : 1 ≤ u) (p : ℝ) (j : ℕ)
    {X Y : C} (f : X ⟶ Y) :
    (P u).rk p (((dress a F h.exact)^j).act f) =
      r^j * (P u).rk p ((a^j).act f) := by
  induction j generalizing X Y with
  | zero => rw [pow_zero, pow_zero, pow_zero, one_mul]
  | succ j ih =>
    rw [pow_succ' (dress ..), pow_succ' a, pow_succ' r,
      act_mul, act_mul, act_dress, mul_assoc]
    exact (h.rank u hu p _ (a.act f)).trans (congrArg (r * ·) (ih (a.act f)))

lemma Drapery.dress_ρ (h : Drapery P F r)
    (a : Bow C) (u : ℝ) (hu : 1 ≤ u) (j : ℕ) (p : ℝ) (X : C) :
    ρ (P u) (dress a F h.exact) j p X = r^j * ρ (P u) a j p X := by
  unfold ρ
  rw [← act_id, ← act_id, h.rank_pow _ _ hu]

lemma Drapery.obj_ρ (h : Drapery P F r)
    (a : Bow C) (u : ℝ) (hu : 1 ≤ u) (j : ℕ) (p : ℝ) (X : C) :
    ρ (P u) a j p (F.obj X) = r * ρ (P u) a j p X := by
  unfold ρ
  rw [← act_id, ← act_id, ← F.map_id X, h.rank _ hu]

lemma Drapery.beam_iff (h : Drapery P F r)
    {a : Bow C} {G : Detect.Signal.Grid} {f : C → ℝ} {R c l : ℝ} :
    Beam P G (dress a F h.exact) f R c l ↔ BareBeam P G a f r R c l := by
  have key (i : ℕ) j p X := h.dress_ρ a (G.b^i) (one_le_pow₀ G.base.le) j p X
  unfold ρ at key
  simp only [Beam, BareBeam, Estimate, key, zero_mul, add_zero, ρ, mul_assoc]

lemma Drapery.beacon_iff (h : Drapery P F r)
    {a : Bow C} {G : Detect.Signal.Grid} {f : C → ℝ} :
    Beacon P G (dress a F h.exact) f ↔ BareBeacon P G a f r := by
  simp only [Beacon, BareBeacon, h.beam_iff]


end

open UpperHalfPlane

namespace Engine

variable {X : Dial} {a : Bow X.C.triCat} {m : Meter}
  {r α β s : ℝ} (h : Engine X a m r α β s)
  {F : X.C.triCat ⥤ X.C.triCat}

include h

lemma wear : ∃ F, Scalary (heights X) F r :=
  h.pocket.wear _ h.rate

section

variable (w : Drapery (heights X) F r)

lemma drapedPassive (f : X.C.triCat.Obj → ℝ) (fc : IsCharge f)
    {k : ℝ} (hb : ∀ v, |f v| ≤ k * (X.price I).mass v) :
    Passive (dress a F w.exact) f (r*s) := by
  rw [← heights_one] at hb
  obtain ⟨A, d, i⟩ := h.pocket.source
  intro v
  obtain ⟨e⟩ := i v
  change f (F.obj (a.A.obj v)) = _
  rw [w.charge fc hb, fc.iso e, d.charge fc hb, mul_assoc]

lemma drapedLamp {G : Detect.Signal.Grid} {f : X.C.triCat.Obj → ℝ} (fc : IsCharge f)
    {k : ℝ} (hb : ∀ v, |f v| ≤ k * (X.price I).mass v)
    (b : BareBeacon (heights X) G a f r) :
    Lamp (heights X) G (dress a F w.exact) f (r*s) :=
  ⟨fc, w.beacon_iff.mpr b, h.drapedPassive w f fc hb⟩

lemma width_nonneg : 0 ≤ thresholdCost m α β :=
  mul_nonneg (zero_le_one.trans h.ok.2)
    (add_nonneg h.aperture (abs_nonneg _))

lemma drapedDrift {u δ : ℝ} {g : ℕ}
    (hg : m.g ≤ g)
    (hu : 1 ≤ u) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (fits : thresholdCost m α β ≤ δ^g*u)
    (v : X.C.triCat.Obj) :
    Drift (heights X u) (heights X u) 1 δ v ((dress a F w.exact).T.obj v) := by
  have hu0 : 0 < u := by positivity
  have small : m.Small (imag u) α β δ := by
    refine ⟨hδ, hδ', ?_⟩
    rw [imag_im hu0, mul_comm u]
    apply fits.trans
    gcongr
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ' hg
  have c := h.clutch _ _ small v
  have d := w.showAt _ hu
  change Drift _ _ 1 _ v (F.obj (a.T.obj v))
  constructor
  · intro p hv
    exact d.ge.mpr (c.lower hv)
  · intro p hv
    exact d.low.mpr (c.upper hv)
  · rw [one_mul, d.mass]
    exact c.mass
  · rw [Complex.ofReal_one, one_mul, d.z, Complex.real_smul]
    exact c.charge

lemma drapedSocket {g : ℕ} (hg : m.g ≤ g) :
    Socket (heights X) g (dress a F w.exact) (thresholdCost m α β) (r*s) := by
  obtain ⟨A, d, i⟩ := h.pocket.source
  refine {
    nonneg := h.width_nonneg, pos := mul_pos w.pos d.pos,
    src := ?_, loss := ?_, z := ?_, rank := ?_ }
  · intro u hu
    constructor
    · intro p v hv
      rw [sub_zero]
      obtain ⟨e⟩ := i v
      exact (w.showAt _ hu).ge.mpr (fun _ lt => (heights X u).high_iso
        ((d.showAt _ hu).ge.mpr hv lt) e.symm)
    · intro p v hv
      rw [add_zero]
      obtain ⟨e⟩ := i v
      exact (w.showAt _ hu).low.mpr ((heights X u).low_iso
        ((d.showAt _ hu).low.mpr hv) e.symm)
  · intro u δ hu hδ hδ' fits
    have dp := h.drapedDrift w hg hu hδ hδ' fits
    refine ⟨⟨?_, ?_⟩, fun v => ?_⟩
    · intro p v; exact (dp v).lower
    · intro p v; exact (dp v).upper
    · simpa only [one_mul] using (dp v).mass
  · intro u hu v
    obtain ⟨e⟩ := i v
    change (heights X u).Z (F.obj (a.A.obj v)) = _
    rw [(w.showAt _ hu).z, (heights X u).Z_iso e, (d.showAt _ hu).z, smul_smul]
  · intro u hu j _ _ p _ _ v _
    obtain ⟨e⟩ := i v
    change ρ _ _ _ _ (F.obj (a.A.obj v)) = _
    rw [w.obj_ρ _ _ hu, ρ_iso _ _ _ _ e, d.obj_ρ, mul_assoc]

end

variable (w : Scalary (heights X) F r)

lemma passive (f : X.C.triCat.Obj → ℝ) (fc : IsCharge f)
    {k : ℝ} (hb : ∀ v, |f v| ≤ k * (X.price I).mass v) :
    Passive (dress a F w.exact) f (r*s) :=
  h.drapedPassive w.drapery f fc hb

lemma lamp {G : Detect.Signal.Grid} {f : X.C.triCat.Obj → ℝ} (fc : IsCharge f)
    {k : ℝ} (hb : ∀ v, |f v| ≤ k * (X.price I).mass v)
    (b : BareBeacon (heights X) G a f r) :
    Lamp (heights X) G (dress a F w.exact) f (r*s) :=
  h.drapedLamp w.drapery fc hb b

lemma drift {u δ : ℝ} {g : ℕ}
    (hg : m.g ≤ g)
    (hu : 1 ≤ u) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (fits : thresholdCost m α β ≤ δ^g*u)
    (v : X.C.triCat.Obj) :
    Drift (heights X u) (heights X u) 1 δ v ((dress a F w.exact).T.obj v) :=
  h.drapedDrift w.drapery hg hu hδ hδ' fits v

lemma socket {g : ℕ} (hg : m.g ≤ g) :
    Socket (heights X) g (dress a F w.exact) (thresholdCost m α β) (r*s) :=
  h.drapedSocket w.drapery hg

lemma bareBeam {G : Detect.Signal.Grid} {f : X.C.triCat.Obj → ℝ}
    (hg : m.g ≤ G.g) (gp : G.ready (heights X))
    (fc : IsCharge f) {k : ℝ} (hk : 0 < k)
    (hb : ∀ v, |f v| ≤ k * (X.price I).mass v)
    (b : BareBeacon (heights X) G a f r) :
    BareBeam (heights X) G a f r (thresholdCost m α β) (cost G.s * k) (1/8) := by
  obtain ⟨F', w'⟩ := h.wear
  exact w'.beam_iff.mp ((h.lamp w' fc hb b).beam gp (h.socket w' hg) hk (by simpa using hb))

end Engine

/-! ## Extending the illuminated part of a cargo -/

open Filter Topology

namespace Parcel

variable {M : Type} {X Y : Dial} {u : Parcel M X Y} {τ : Task M}
  {G : Detect.Signal.Grid} {m : Meter}

/-- A limit of lit readings is lit, provided approximants are charges
bounded by mass with uniform constant, and calibration is possible. -/
lemma Powered.limit (h : u.Powered τ m) (hg : m.g ≤ G.g)
    (gp : G.ready (heights X))
    {J : Type*} {L : Filter J} [L.NeBot] {g : J → X.C.triCat.Obj → ℝ}
    {f : X.C.triCat.Obj → ℝ} {k : ℝ} (hk : 0 < k)
    (approx : ∀ᶠ i in L, u.Flare G τ (g i) ∧ IsCharge (g i) ∧
      ∀ v, |g i v| ≤ k * (X.price I).mass v)
    (lim : ∀ v, Tendsto (g · v) L (𝓝 (f v))) :
    u.Flare G τ f := by
  intro y b hb
  obtain ⟨s, eng⟩ := h y b hb
  have beams : ∀ᶠ i in L, BareBeam (heights X) G (cashBow τ.mask b)
      (g i) (u τ).rate (thresholdCost m τ.a (y-τ.label)) (cost G.s*k) (1/8) := by
    filter_upwards [approx] with i hi
    exact eng.bareBeam hg gp hi.2.1 hk hi.2.2 (hi.1 y b hb)
  exact ⟨_, _, (BareBeam.limit beams lim).restrict le_rfl (by norm_num)⟩

lemma Powered.closure (h : u.Powered τ m) (hg : m.g ≤ G.g)
    (gp : G.ready (heights X))
    {E : Type*} [TopologicalSpace E] {D : Set E}
    (x : E → X.C.triCat.Obj → ℝ)
    (lit : ∀ w ∈ D, u.Flare G τ (x w))
    (charge : ∀ w ∈ D, IsCharge (x w))
    {C : E → ℝ}
    (bound : ∀ w ∈ D, ∀ v, |x w v| ≤ C w * (X.price I).mass v)
    {w : E} (hw : w ∈ closure D)
    (cx : ∀ v, ContinuousWithinAt (x · v) D w) (cc : ContinuousWithinAt C D w) :
    u.Flare G τ (x w) := by
  have : (𝓝[D] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hw
  obtain ⟨k, hk⟩ := exists_gt (max 0 (C w))
  have p := (le_max_left ..).trans_lt hk
  have q := (le_max_right ..).trans_lt hk
  apply h.limit hg gp p _ cx
  filter_upwards [self_mem_nhdsWithin, cc.eventually (gt_mem_nhds q)] with a ha hc
  exact ⟨lit a ha, charge a ha, fun v => (bound a ha v).trans
    (mul_le_mul_of_nonneg_right (le_of_lt hc) (Price.mass_nonneg ..))⟩

end Parcel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
