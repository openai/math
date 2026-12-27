module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Trill.Trill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Plane.Grid

/-!
# A tariffed prism and the monomial chart
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open SharedCat Common.Hodge Marker Set
open FM
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes} {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {W : Window p C}

open Trill Trill.Ax

structure Triple (W : Window p C) where
  X : Track
  P : Plane W
  sx : X.key ≠ P.x.key
  sy : X.key ≠ P.y.key
  coolX (n) : X.σ p n = cool p n
  coolP : P.Cool
  wide : P.x.A ≤ P.y.A

namespace Triple

variable (D : Triple W)

def tracks : Tracks Ax := vec D.X D.P.x D.P.y

lemma sep : D.tracks.Sep := by
  intro i j
  cases i <;> cases j <;>
    simp [tracks,D.sx,D.sy,D.sx.symm,D.sy.symm,D.P.sep,D.P.sep.symm]

lemma σ (n) : ∀ i, (D.tracks i).σ p n = cool p n
  | χ => D.coolX n
  | τ => D.coolP.x n
  | ζ => D.coolP.y n

abbrev T := D.P.x.A
abbrev Z := D.P.y.A

lemma tpos : 0 < D.T := D.P.x.ori.aperture_pos
lemma zpos : 0 < D.Z := D.P.y.ori.aperture_pos

def rate := D.T / D.Z

lemma rate_pos : 0 < D.rate := div_pos D.tpos D.zpos
lemma rate_le : D.rate ≤ 1 := (div_le_one D.zpos).mpr D.wide
lemma rate_eq : D.rate * D.Z = D.T := div_mul_cancel₀ _ D.zpos.ne'

abbrev Region (p : Nat.Primes) := ℕ → Cp p → Cp p → Cp p → Prop

def zone (U : Region p) : Zone p Ax :=
  fun n => {v | U n (v χ) (v τ) (v ζ)}

def test (U : Region p) := W.cloud D.tracks (zone U)

lemma mono {U V : Region p} (h : ∀ n x t z, V n x t z → U n x t z) (d) :
    D.test U d ≤ D.test V d :=
  W.cloud_mono D.sep (Eventually.of_forall fun _ _ => h _ _ _ _) le_rfl

lemma congr {U V : Region p} (h : ∀ n x t z, U n x t z ↔ V n x t z) (d) :
    D.test U d = D.test V d :=
  W.cloud_congr _ (Eventually.of_forall fun _ => Set.ext fun _ => h ..) d

lemma test_x (u : ℕ → Cp p → Prop) (d) :
    W.cloud (ι := Unit) (fun _ => D.X) (fun n => {x | u n (x ())}) d =
    D.test (fun n x t z => u n x ∧ Bound 0 t ∧ Bound 0 z) d := by
  refine W.cloud_extend D.sep (fun _ => χ) (fun _ _ _ => rfl) rfl
    (Eventually.of_forall fun n v => ?_) d
  simp [zone, Bound.norm, every]

lemma test_plane (U d) :
    D.P.test U d = D.test (fun n x t z => Bound 0 x ∧ U n t z) d := by
  refine W.cloud_extend D.sep (xy τ ζ) ?_ ?_ (Eventually.of_forall fun n v => ?_) d
  · rintro (_|_) (_|_) <;> simp
  · funext i; cases i <;> rfl
  · simp [zone, Plane.zone, Bound.norm, every, and_comm]

def raw (a d e : ℝ) : Region p := fun n x t z =>
  Bound (a * cool p n) x ∧ Bound (d * cool p n) t ∧ Bound (e * cool p n) z

def credit (q c d : ℝ) := D.test (raw (-q) (-1) (-c)) (-d)

variable (G : Graph p) (s b : Center p)

def scale : Scale p Ax := ⟨D.tracks, G.tri s b⟩

def region (a d e : ℝ) : Region p := fun n x t z =>
  Bound (a * cool p n) (x - G.fn n t z) ∧
  Bound (d * cool p n) (t - (b.val n + s.val n * z)) ∧ Bound (e * cool p n) z

lemma ray (a d e r) : (D.scale G s b).ray W ⟨vec a d e, r⟩ =
    D.test (region G s b a d e) r := by
  refine W.cloud_congr _ (Eventually.of_forall fun n => Set.ext fun v =>
    (G.region s b n _ v).trans ?_) r
  have unit (i) : ((D.scale G s b).a i).unit p n (heat p n) = cool p n := D.σ n i
  simp only [Scale.wgt, unit]
  rfl

lemma region_raw {c : ℝ} (hc : c ≤ 1) (n x t z) :
    region G s b (-G.Q) (-1) (-c) n x t z ↔ raw (-G.Q) (-1) (-c) n x t z := by
  simp only [region, raw, neg_one_mul]
  rw [← and_assoc, ← and_assoc]
  refine and_congr_left fun hz => ?_
  have h := (cool_pos p n).le
  have hz' := hz.mono (by simpa using mul_le_mul_of_nonneg_right (neg_le_neg hc) h :
    -cool p n ≤ _)
  rw [(Graph.line _ _ _ (neg_nonpos.mpr h) hz').sub_iff]
  refine and_congr_left fun ht => Bound.sub_iff ?_
  simpa using G.bound n (neg_nonpos.mpr h) ht hz'

private lemma wgt (n w i) :
    ((D.scale G s b).meter n).wgt 1 w i = w i * (cool p n / heat p n) := by
  rw [Scale.wgt,← D.σ n i]
  change _ * (1 / (D.tracks i).scale p n) = _ * (heat p n / _ / _)
  rw [div_right_comm,div_self (heat_pos ..).ne']

lemma valid (n) {w : Ax → ℝ} (hw : 0 ≤ w)
    (hq : w τ * G.Q ≤ w χ) (hz : w ζ ≤ w τ) :
    ((D.scale G s b).meter n).Valid w := by
  have hn : 0 ≤ cool p n / heat p n := div_nonneg (cool_pos ..).le (heat_pos ..).le
  refine G.valid s b n (fun i => ?_) ?_ ?_
  · rw [wgt]
    exact mul_nonneg (hw i) hn
  · rw [wgt,wgt,mul_right_comm]
    exact mul_le_mul_of_nonneg_right hq hn
  · rw [wgt,wgt]
    exact mul_le_mul_of_nonneg_right hz hn

def tariff (q : ℝ) : Clip Ax := ⟨vec (-q) (-1) (-D.rate), -D.T⟩

lemma holds_tariff (q v) : (D.tariff q).holds v ↔
    q * v χ + v τ + D.rate * v ζ ≤ D.T := by
  simp [Clip.holds, tariff, dot, ← neg_add, -neg_add_rev]

lemma curb {q : ℝ} (hq : 0 ≤ q) {v : Ax → ℝ} (hv : 0 ≤ v)
    (h : q * v χ + v τ + D.rate * v ζ ≤ D.T) : v τ ≤ D.T ∧ v ζ ≤ D.Z := by
  have h1 : 0 ≤ q * v χ := mul_nonneg hq (hv _)
  have h2 : 0 ≤ v τ := hv _
  have h3 := mul_nonneg D.rate_pos.le (hv ζ)
  constructor
  · linarith
  refine (mul_le_mul_iff_right₀ D.rate_pos).mp ?_
  rw [D.rate_eq]
  linarith

lemma fits : (D.scale G s b).Fits (Clip.cut [D.tariff G.Q]) := by
  refine Eventually.of_forall fun n => Meter.fits_of_valid _ ?_
  intro i
  by_cases hi : i = χ
  · subst i
    exact .inl (D.valid _ _ _ _ (by simp) (by simp) (by simp))
  refine .inr ⟨vec G.Q 1 D.rate, D.valid _ _ _ _ ?_ (by simp) D.rate_le, ?_⟩
  · exact every.mpr ⟨Nat.cast_nonneg _, zero_le_one, D.rate_pos.le⟩
  intro x hx _ y hy he
  rw [dot,dot,one_mul,one_mul] at he
  obtain ⟨ht,hz⟩ := D.curb (Nat.cast_nonneg _) hy
    (he.trans ((D.holds_tariff ..).mp (hx _ (by simp))))
  cases i; exact (hi rfl).elim; exact ht; exact hz

def prism := D.credit G.Q D.rate D.T

def chart : Chart W Ax :=
  ⟨D.scale G s b, D.sep, D.tariff G.Q,
    fun h => neg_ne_zero.mpr one_ne_zero (congrFun h τ),
    D.fits G s b, D.prism G,
    (D.ray ..).trans (D.congr (region_raw _ _ _ D.rate_le) _)⟩

lemma fits_blank : (D.scale (.blank p) 0 0).Fits univ :=
  Eventually.of_forall fun n => Meter.fits_of_valid _ (fun _ => .inl (Graph.valid_blank n _))

def full : Chart W Ax :=
  ⟨D.scale (.blank p) 0 0, D.sep, ⟨vec 1 0 0, 0⟩, fun h => one_ne_zero (congrFun h χ),
    D.fits_blank.mono (subset_univ _), ⊤,
    Scale.ray_full _ _ D.sep D.fits_blank (by
      intro v hv
      simpa [Clip.holds,dot] using hv.1 χ)⟩

end Triple

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
