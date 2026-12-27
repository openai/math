module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Unary

/-! # Planes and triangular charts

A plane is a pair of distinct tracks X,Y, on a window. A test is a valuation challenge
on a region in Cp². We construct charts:

* `rect S R`, whole plane with independent rods on X, Y.
* `Valid.tent ...`, a bow on X with rod on Y, on the simplex mX + Y ≤ M.
  For validity the bow terms have to respect this weighted degree. Also
  M must not exceed aperture in Y.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Marker

variable {p : Nat.Primes}

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]

structure Plane (W : Window p C) where
  x : Track
  y : Track
  sep : x.key ≠ y.key

namespace Plane

variable {W : Window p C} (P : Plane W)

def swap : Plane W := ⟨P.y,P.x,P.sep.symm⟩

abbrev padX := W.pad P.x
abbrev padY := W.pad P.y


def tracks : Tracks Bool := xy P.x P.y

lemma tracks_sep : P.tracks.Sep := by
  intro i j h
  cases i <;> cases j
  · rfl
  · exact False.elim (P.sep h)
  · exact False.elim (P.sep h.symm)
  · rfl

abbrev Region (p : Nat.Primes) := ℕ → Cp p → Cp p → Prop

def zone (U : Region p) : Zone p Bool :=
  fun n => {x | U n (x false) (x true)}

def test (U : Region p) := W.cloud P.tracks (zone U)


lemma test_mono {U V : Region p} (h : ∀ᶠ n in atTop, ∀ x y, V n x y → U n x y)
    {a b} (hb : b ≤ a) :
    P.test U a ≤ P.test V b :=
  W.cloud_mono P.tracks_sep (h.mono fun _ hn _ => hn _ _) hb

lemma test_anti (U) : Antitone (P.test U) :=
  fun _ _ h => P.test_mono (Eventually.of_forall fun _ _ _ => id) h

lemma test_congr {U V : Region p} (h : ∀ᶠ n in atTop, ∀ x y, U n x y ↔ V n x y) (a) :
    P.test U a = P.test V a :=
  W.cloud_congr P.tracks (h.mono fun _ hn => Set.ext fun _ => hn _ _) a

lemma test_swap (U a) : P.swap.test U a = P.test (fun n x y => U n y x) a :=
  W.cloud_reindex P.tracks_sep (Equiv.swap false true) (by funext i; cases i <;> rfl)
    (Eventually.of_forall fun _ _ => Iff.rfl) a

lemma test_x (u : ℕ → Cp p → Prop) (d) :
    W.cloud (ι := Unit) (fun _ => P.x) (fun n => {x | u n (x ())}) d =
    P.test (fun n x y => u n x ∧ Bound 0 y) d := by
  refine W.cloud_extend P.tracks_sep (fun _ => false) (fun _ _ _ => rfl) rfl
    (Eventually.of_forall fun n x => ?_) d
  simp [zone, Bound.norm]


lemma test_y (u : ℕ → Cp p → Prop) (d) :
    W.cloud (ι := Unit) (fun _ => P.y) (fun n => {y | u n (y ())}) d =
    P.test (fun n x y => Bound 0 x ∧ u n y) d := by
  refine W.cloud_extend P.tracks_sep (fun _ => true) (fun _ _ _ => rfl) rfl
    (Eventually.of_forall fun n x => ?_) d
  simp [zone, Bound.norm,and_comm]

lemma test_stable {t : Track} (hx : t.key ≠ P.x.key) (hy : t.key ≠ P.y.key) (U d) :
    (W.pad t).Stable (P.test U d) :=
  W.cloud_stable P.tracks_sep (fun | false => hx | true => hy) _ _

def raw (u v : ℝ) : Region p :=
  fun n x y => Bound (u * P.x.σ p n) x ∧ Bound (v * P.y.σ p n) y

/-- Weighted total degree. -/
def total (m d : ℝ) := P.test (P.raw (-m) (-1)) (-d)

/-- Weighted order at zero. -/
def initial (m : ℝ) := P.test (P.raw m 1)

lemma total_mono (m) : Monotone (P.total m) :=
  fun _ _ h => P.test_anti _ (neg_le_neg h)

lemma initial_anti (m) : Antitone (P.initial m) := P.test_anti _

lemma total_swap (d) : P.swap.total 1 d = P.total 1 d :=
  (P.test_swap _ _).trans (P.test_congr (Eventually.of_forall fun _ _ _ => and_comm) _)

lemma initial_swap (d) : P.swap.initial 1 d = P.initial 1 d :=
  (P.test_swap _ _).trans (P.test_congr (Eventually.of_forall fun _ _ _ => and_comm) _)


variable (B : Bow p) (R : Rod p)

def scale : Scale p Bool := ⟨P.tracks,B.tri R⟩

def region (u v : ℝ) : Region p :=
  fun n x y =>
    Bound (u * P.x.σ p n * B.d n) (B.apply n x y) ∧
    Bound (v * P.y.σ p n * R.d n) (R.apply n y)

lemma mem_zone (u v n x) :
    x ∈ (P.scale B R).zone (xy u v) n ↔ P.region B R u v n (x false) (x true) := by
  refine (B.region R n _ _).trans ?_
  rw [Scale.wgt,Scale.wgt]
  rfl

lemma ray (u v d) :
    (P.scale B R).ray W ⟨xy u v,d⟩ = P.test (P.region B R u v) d :=
  W.cloud_congr _ (Eventually.of_forall fun _ => Set.ext (P.mem_zone B R u v _)) d

lemma valid_at (n) {w : Bool → ℝ} (hw : 0 ≤ w)
    (he : w true * P.y.σ p n * B.e ≤ w false * P.x.σ p n * B.d n) :
    ((P.scale B R).meter n).Valid w := by
  refine B.valid R n (fun i => ?_) ?_
  · rw [Scale.wgt]
    exact mul_nonneg (hw _) (div_nonneg zero_le_one (Track.scale_pos ..).le)
  rw [Scale.wgt,Scale.wgt]
  apply (mul_le_mul_iff_right₀ (heat_pos p n)).mp
  change _ * (_ * P.y.unit p n 1 * _) ≤ _ * (_ * P.x.unit p n 1 * _)
  unfold Track.σ Track.unit at *
  convert he using 1 <;> ring

lemma valid_x (n) : ((P.scale B R).meter n).Valid (Pi.single false 1) := by
  apply valid_at
  · simp
  simp [P.x.σ_pos]


structure Valid (m : ℝ) : Prop where
  nonneg : 0 ≤ m
  scales (n : ℕ) : P.y.σ p n * B.e ≤ m * P.x.σ p n * B.d n

lemma fits_rod (S : Rod p) : (P.scale (.rod S) R).Fits univ :=
  Eventually.of_forall fun n => Meter.fits_of_valid _ (fun
    | false => .inl (P.valid_x _ _ _)
    | true => .inl (P.valid_at _ _ n (by simp) (by simp [Bow.e])))

lemma valid_rod (S : Rod p) {m} (hm : 0 ≤ m) : P.Valid (.rod S) m :=
  ⟨hm, fun n => by
    simp [Bow.e]
    exact mul_nonneg (mul_nonneg hm (P.x.σ_pos p n).le) (by positivity)⟩

/-- Data to form a chart with basis bow B and rod R. -/
structure Lens where
  e : Clip Bool
  ew : e.w ≠ 0
  fits : (P.scale B R).Fits (Clip.cut [e])
  frame : Subobject W.room
  scene : (P.scale B R).ray W e = frame

def Lens.chart {P : Plane W} {B R} (c : P.Lens B R) : Chart W Bool :=
  ⟨P.scale B R, P.tracks_sep, c.e, c.ew, c.fits, c.frame, c.scene⟩

lemma dot_xy (u v) (x : Bool → ℝ) :
    xy u v ⬝ᵥ x = u * x false + v * x true := by
  simp [dotProduct, add_comm]


variable {R}

def rect (S R : Rod p) : P.Lens (.rod S) R where
  e := ⟨xy 1 0,0⟩
  ew := fun h => one_ne_zero (congrFun h false)
  fits := (P.fits_rod _ _).mono (subset_univ _)
  frame := ⊤
  scene := Scale.ray_full _ _ P.tracks_sep (P.fits_rod _ _) (by
    intro x hx
    simp [Clip.holds,dot_xy]
    exact hx.1 false)

def roof (m M : ℝ) : Clip Bool := ⟨xy (-m) (-1), -M⟩

lemma holds_roof (m M x) :
    (roof m M).holds x ↔ m * x false + x true ≤ M := by
  simp [Clip.holds, roof, dot_xy, ← neg_add,-neg_add_rev]

namespace Valid

variable {P : Plane W} {B : Bow p} {m : ℝ} (h : P.Valid B m)
include h

lemma region_iff (R) (n x y) :
    P.region B R (-m) (-1) n x y ↔ P.raw (-m) (-1) n x y := by
  unfold region raw
  rw [R.big n (mul_nonpos_of_nonpos_of_nonneg (by simp) (P.y.σ_pos p n).le)]
  refine and_congr_left (fun hy => B.big n ?_ ?_ x hy)
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.nonneg) (P.x.σ_pos p n).le
  simpa using h.scales n

lemma ray_roof (R M) :
    (P.scale B R).ray W (roof m M) = P.total m M :=
  (P.ray ..).trans (P.test_congr (Eventually.of_forall (h.region_iff _)) _)


lemma fits (R) {M} (hM : M ≤ P.y.A) :
    (P.scale B R).Fits (Clip.cut [roof m M]) := by
  refine Eventually.of_forall fun n => Meter.fits_of_valid _ ?_
  rintro (_|_)
  · exact .inl (P.valid_x _ _ _)
  refine .inr ⟨xy m 1,P.valid_at _ _ _ ?_ ?_,?_⟩
  · rintro (_|_)
    · exact h.nonneg
    · exact zero_le_one
  · simpa using h.scales n
  intro x hx _ y hy he
  rw [dot_xy,dot_xy,one_mul,one_mul] at he
  exact (le_add_of_nonneg_left (mul_nonneg h.nonneg (hy false))).trans (he.trans
    (((holds_roof ..).mp (hx _ (by simp))).trans hM))

def tent (R) {M} (hM : M ≤ P.y.A) : P.Lens B R where
  e := roof m M
  ew := fun h => (neg_ne_zero.mpr one_ne_zero) (congrFun h true)
  fits := h.fits R hM
  frame := P.total m M
  scene := h.ray_roof R M

end Valid

namespace Lens

variable {P : Plane W} {B : Bow p} (c : P.Lens B R)

lemma mem_domain (x) : x ∈ c.chart.domain ↔
    ((0 ≤ x false ∧ 0 ≤ x true) ∧ (x false ≤ P.x.A ∧ x true ≤ P.y.A)) ∧ c.e.holds x := by
  refine and_congr_left (fun _ => and_congr ?_ ?_)
  · exact ⟨fun h => ⟨h false,h true⟩, fun h => fun | false => h.1 | true => h.2⟩
  · exact ⟨fun h => ⟨h false,h true⟩, fun h => fun | false => h.1 | true => h.2⟩


lemma test (u v d) :
    c.chart.Face (P.test (P.region B R u v) d) (fun x => d ≤ u * x false + v * x true) := by
  rw [← P.ray]
  exact (c.chart.face_ray _).congr (by simp [Clip.holds,dot_xy])

lemma test_as (U u v d)
    (h : ∀ᶠ n in atTop, ∀ x y, U n x y ↔ P.region B R u v n x y) :
    c.chart.Face (P.test U d) (fun x => d ≤ u * x false + v * x true) := by
  rw [P.test_congr h]
  exact c.test ..

lemma total {m} (h : P.Valid B m) (d) :
    c.chart.Face (P.total m d) (fun x => m * x false + x true ≤ d) := by
  rw [← h.ray_roof R]
  exact (c.chart.face_ray _).congr (fun x _ => holds_roof ..)

lemma cloud {U d} {f} {Q} (hf : f ∈ c.frame) (hp : c.chart.Forces f Q)
    (h : ∀ᶠ n in atTop, ∃ r ≥ 0, ∀ x y, U n x y →
      Bound 0 x ∧ Bound 0 y ∧
      ∃ u ≤ r, ∃ v ≤ r, P.region B R u v n x y ∧
        ∀ z ∈ c.chart.domain, Q z → d ≤ u * z false + v * z true) :
    f ∈ P.test U d := by
  refine hp.cloud hf ?_
  filter_upwards [h] with n hn
  obtain ⟨r,hr,h⟩ := hn
  refine ⟨fun _ => r, fun _ => hr, ?_,?_⟩
  · intro y hy
    obtain ⟨hx,hy,_⟩ := h _ _ hy
    exact fun | false => Bound.norm.mp hx | true => Bound.norm.mp hy
  intro y hy
  obtain ⟨_,_,u,hu,v,hv,hy,hb⟩ := h _ _ hy
  exact ⟨xy u v,(fun | false => hu | true => hv), (P.mem_zone ..).mpr hy, by simpa [dot_xy]⟩

end Lens

variable {P B} {m M : ℝ}

lemma Valid.domain (h : P.Valid B m) (hM : M ≤ P.y.A) (x) :
    x ∈ (h.tent R hM).chart.domain ↔
      ((0 ≤ x false ∧ 0 ≤ x true) ∧ (x false ≤ P.x.A ∧ x true ≤ P.y.A)) ∧
      m * x false + x true ≤ M := by
  rw [Lens.mem_domain]
  exact and_congr_right fun _ => holds_roof ..

lemma rect_domain {S} (x) :
    x ∈ (P.rect S R).chart.domain ↔
      (0 ≤ x false ∧ 0 ≤ x true) ∧ (x false ≤ P.x.A ∧ x true ≤ P.y.A) := by
  rw [Lens.mem_domain]
  refine and_iff_left_of_imp fun h => ?_
  simpa [rect,Clip.holds,dot_xy] using h.1.1

end Plane
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
