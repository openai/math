module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.OnePlace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cruise
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.Atlantic

/-!
# Pressure: joint propagation estimates on Atlantic arrows

Zero-delay estimates (arithmetic, L regime), also allowing an extra
depth displacement as needed for digits. A common geometric rate
budget of at most exp-linear growth in a second parameter, and
tameness and charge bounds in an ordinary parameter.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth CategoryTheory Filter Topology

universe v₀ u₀
variable {I J : Type}

/-- The standard budget. -/
def rate (v c : ℝ) : ℝ := Real.exp (c * (1 + |v|))

lemma rate_pos (v c) : 0 < rate v c := Real.exp_pos _

lemma rate_one_le (v) {c} (h : 0 ≤ c) : 1 ≤ rate v c :=
  Real.one_le_exp (by positivity)

lemma rate_mono (v) {c d} (h : c ≤ d) : rate v c ≤ rate v d :=
  Real.exp_le_exp.mpr (by gcongr)

lemma rate_mul (v c d) : rate v c * rate v d = rate v (c + d) := by
  rw [rate, rate, rate, add_mul, Real.exp_add]

/-- Delay-zero label, at given geometric parameter and constant. -/
def beam (v c : ℝ) : Label := .single 0 (rate v c) (rate_pos v c)

@[simp] lemma beam_a (v c) : (beam v c).a = 0 := rfl
@[simp] lemma beam_b (v c) : (beam v c).b = 0 := rfl
@[simp] lemma beam_K (v c) : (beam v c).K = rate v c := rfl

@[simp] lemma beam_s (v c y) : (beam v c).s y = y := by simp [beam]
lemma beam_phi (v c x y) :
    (beam v c).phi x y = -(max (x-y) 0 / rate v c) := by simp [Label.phi]

lemma beam_mono (v) {c d} (h : c ≤ d) : beam v c ≤ beam v d :=
  ⟨le_rfl, le_rfl, rate_mono v h⟩

lemma beam_cruise (v : I → ℝ) (c : ℝ) :
    Cruise v 0 0 (fun i => beam (v i) c) :=
  Cruise.envelope_cruise v (fun _ => le_rfl) c

lemma rate_expLin (v : I → ℝ) (c : ℝ) :
    ExpLin v (fun i => rate (v i) c) :=
  (beam_cruise v c).budget

lemma le_rate {v f : I → ℝ} (h : ExpLin v f) :
    ∃ c, 0 ≤ c ∧ ∀ i, f i ≤ rate (v i) c :=
  let ⟨_,e,b⟩ := h.bound
  ⟨_, e, fun _ => (le_abs_self _).trans (b _)⟩

lemma beam_regular {u v : I → ℝ} (h : Poly u v) (c : ℝ) :
    Regular u (fun i => beam (v i) c) :=
  Cruise.envelope_regular (.const ..) (.const ..) h (fun _ => le_rfl) c

lemma beam_rregular (u : I → ℝ) (c : ℝ) :
    RRegular u (fun i => beam (ell (u i)) c) :=
  ⟨beam_regular (Poly.refl u).moderate.ell _, .const _ (Real.exp (-0)),
    .const _ (Real.exp 0), (beam_cruise _ c).budget_poly⟩

variable {C : Type u₀} [Category.{v₀} C] [Preadditive C] [RankCat C]

section

/-- RWt, regime L, allowing extra displacement. -/
structure Shift (T : TameSys C) (u : I → ℝ) (l : I → Label) (m : I → ℝ)
    {X Y : I → DSeq C} (F : ∀ i, Mat (X i) (Y i)) : Prop where
  source : RTame T u X
  target : RTame T u Y
  entries : T.GoodMap (Entry.param u) (fun e : MEntry X Y => F e.i e.y e.x)
  charge : Charged (Entry.param u) (fun e => m e.i / (l e.i).K + (l e.i).phi e.dx e.dy)
    (fun e : MEntry X Y => F e.i e.y e.x)

namespace Shift

variable {T : TameSys C} {u m : I → ℝ} {l : I → Label} {X Y : I → DSeq C}
    {F : ∀ i, Mat (X i) (Y i)}

lemma rwt (h : Shift T u l 0 F) : RWt T .L u l F :=
  ⟨h.source,h.target,h.entries,h.charge.of_le fun _ => by simp⟩

lemma zero_iff : Shift T u l 0 F ↔ RWt T .L u l F :=
  ⟨rwt,fun h => ⟨h.source,h.target,h.entries,h.charge.of_le fun _ => by simp⟩⟩

lemma swell {v : I → ℝ} {c d : ℝ} (e : c ≤ d)
    (h : Shift T u (fun i => beam (v i) c) m F) :
    Shift T u (fun i => beam (v i) d) m F := by
  obtain ⟨p,q⟩ := h.charge
  refine { h with charge := ⟨p,fun x t ht hr => ?_⟩ }
  specialize q x t ht hr
  simp only [beam_phi,beam_K, ← neg_div, ← add_div] at q ⊢
  rw [div_le_iff₀ (rate_pos ..)] at q
  rw [div_le_iff₀ (rate_pos ..)]
  exact q.trans (mul_le_mul_of_nonneg_left (rate_mono _ e) (p.nonneg _))

lemma rwt_of_const {m₀ : ℝ} {l₀ : Label}
    (h : Shift T u (fun _ => l₀) (fun _ => m₀) F) :
    RWt T .L u (fun _ => l₀) F := by
  obtain ⟨p,q⟩ := h.charge
  refine ⟨h.source,h.target,h.entries,p + .const (m₀ / l₀.K),fun x t ht hr => ?_⟩
  specialize q x t ht hr
  rw [Growth.add_apply,Growth.const_apply]
  linarith [le_abs_self (m₀ / l₀.K)]

end Shift
end

variable {V : Type} {o : V} {h : V → ℝ}
    {T : TameSys C} [T.Law] [T.RankComplete] {P : Pack C} [T.Packs P]

/-- A zero-delay propagation estimate with explicit constant. -/
structure Gauge (u v m : I → ℝ) (c : ℝ)
    {A B : I → Atlantic o h T P} (f : ∀ i, A i ⟶ B i) : Prop where
  nonneg : 0 ≤ c
  shiftTest {J : Type} (s : J → I) {w : J → ℝ} (small : Poly w (fun j => u (s j)))
    {p : J → V} (hp : Moderate w (fun j => h (p j))) :
    Shift T w (fun j => beam (v (s j)) c) (fun j => m (s j))
      (fun j => ((f (s j)).localMap (p j)).mat)
  allows (i : I) (p) (hp : p ≠ o) (k : ℝ) :
    ((f i).finiteMap p hp).Allows k (k - rate (v i) c)

/-- Pressure bound on local action, parameters
* `u` ordinary
* `v` geometric (rate budget exp-linear)
* `m` extra depth displacement (usually 0)
-/
def Pressure (u v m : I → ℝ)
    {A B : I → Atlantic o h T P} (f : ∀ i, A i ⟶ B i) : Prop :=
  ∃ c, Gauge u v m c f

variable {u v m : I → ℝ} {c : ℝ}
    {A B : I → Atlantic o h T P} {f : ∀ i, A i ⟶ B i} {p : I → V}

namespace Gauge

lemma shift (g : Gauge u v m c f) (hp : Moderate u (fun i => h (p i))) :
    Shift T u (fun i => beam (v i) c) m (fun i => ((f i).localMap (p i)).mat) :=
  g.shiftTest id (.refl _) hp

lemma rwt (g : Gauge u v 0 c f) (hp : Moderate u (fun i => h (p i))) :
    RWt T .L u (fun i => beam (v i) c) (fun i => ((f i).localMap (p i)).mat) :=
  (g.shift hp).rwt

lemma reindex (g : Gauge u v m c f) (s : J → I) :
    Gauge (fun j => u (s j)) (fun j => v (s j)) (fun j => m (s j)) c (fun j => f (s j)) :=
  ⟨g.nonneg, fun t => g.shiftTest (s ∘ t), fun _ => g.allows _⟩

lemma larger (g : Gauge u v m c f) {w : I → ℝ} (e : Poly w u) :
    Gauge w v m c f :=
  ⟨g.nonneg, fun {_} s {_} h {_} hp => g.shiftTest s ((e.comp s).mono h) hp, g.allows⟩

lemma mono (g : Gauge u v m c f) {d : ℝ} (e : c ≤ d) :
    Gauge u v m d f :=
  ⟨g.nonneg.trans e,fun {_} s {_} h {_} hp => (g.shiftTest s h hp).swell e,
    fun i p hp k => (g.allows i p hp k).mono le_rfl
      (sub_le_sub_left (rate_mono _ e) _)⟩

end Gauge

namespace Pressure

lemma reindex (g : Pressure u v m f) (s : J → I) :
    Pressure (fun j => u (s j)) (fun j => v (s j)) (fun j => m (s j)) (fun j => f (s j)) :=
  let ⟨_,g⟩ := g; ⟨_, g.reindex s⟩

lemma larger (g : Pressure u v m f) {w : I → ℝ} (e : Poly w u) :
    Pressure w v m f :=
  let ⟨_,g⟩ := g; ⟨_, g.larger e⟩

end Pressure

variable [T.AllObj] [T.AllMap]
open Depth.RankCat
variable {A₀ B₀ : Atlantic o h T P} {g : I → (A₀ ⟶ B₀)}

/-- With constant parameters, local propagation estimates give uniformity
(under a common finite-place condition). -/
lemma Pressure.uniform (k : Pressure 0 0 0 g) (s : Finset V)
    (strict : ∀ i, ∀ p ∉ s, ∀ hp : p ≠ o, ((g i).finiteMap p hp).Fits 1) :
    Atlantic.Uniform g := by
  obtain ⟨c,hc⟩ := k
  refine ⟨fun _ => ⟨beam 0 c, hc.rwt (.const ..)⟩, ?_⟩
  filter_upwards [eventually_ge_atTop s] with t ht
  intro hs i
  exact Atlantic.Hom.preserves hs (fun p np hp => (strict i p (fun h => np (ht h)) hp).refl _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays
