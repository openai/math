module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineEngineAD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Canvas responses, including to radial rescaling

Reflecting proof, ADS hcell. If a map on canvases preserves
finite-jet bounds then its derivative along radial scaling also
preserves finite-jet bounds (stepping down one regularity level).
This applies to the orbital estimates too via differentiation of
tests. Combining with the propagation of longitude BV,
we incur no additional losses in longitude scale. Then apply to
ordinary longitude perturbations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow

section
open ZoomCalc Ultra

open Pack

variable [Zoom]

def snip (f : K → Orbital) (x : Y) := difZ (fun t => f t x) 0 1

theorem dp_cut (f : K × Y → KC) (x) :
    difZ f (0, x) (1, 0) = snip (Function.curry f) x := by
  rw [← difZ_line]
  simp [snip, Function.curry]

theorem dp_lat (f : K × Y → KC) (t x v) :
    difZ f (t, x) (0, v) = difZ (fun z => f (t, z)) x v :=
  difZ_line.symm.trans ((congrArg (difZ · 0 1) (by simp)).trans difZ_line)

variable {f : K → Orbital} {n : ℕ} {M : K}

theorem cap_test0 (h : FogCap haze n M f) (x) :
    Fog haze n M (fun t => f t x) := by
  simpa using h.fog 0 0 x Fin.elim0 (by simp)

variable [GenericTheory]

structure Pulse (a : K → K) : Prop where
  map : Set.MapsTo a delta delta
  fog {n : ℕ} : Fog haze n 1 a

theorem Pulse.const {a} (h : a ∈ delta) : Pulse (fun _ => a) :=
  ⟨fun _ _ => h, .constK (by kgrow [mem_delta.mp h])⟩

variable [ArcTheory]

theorem Pulse.id : Pulse (fun t => t) := ⟨fun _ h => h, .id⟩

theorem Pulse.line (a : ℝ) : Pulse (fun t => K.real a * t) :=
  ⟨fun _ => Ray.rm a, by
    rw [← one_mul (1:K)]
    exact (Fog.constK (.real a)).mul .id⟩

theorem docile {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {g : K → K → A}
    (h : ∀ {a b}, Pulse a → Pulse b →
      Fog haze (n+1) M (fun t => g (a t) (b t))) :
    Fog haze n M (fun t => difZ (g t) 0 1) :=
  fog_partial ⟨fun ht => ((h (.const ht) .id).down (Nat.zero_le _)).up (wisp_le haze),
    fun hu => (h .id (.const hu)).arc⟩
    (fun a => h .id (.line a))

variable [RibbonTheory]

omit [GenericTheory] in
theorem snip_swap (r : Arc f) (b : ∀ t ∈ delta, Band 0 (f t)) (v x) :
    snip (fun t y => difZ (f t) y v) x = difZ (snip f) x v := by
  have h : HolAt (Function.uncurry f) (0, x) := by
    refine ⟨0, fun g a d => ?_⟩
    rw [disc_prod] at d
    have w : Set.MapsTo (fun t => (g t).1) delta delta := fun t s =>
      mem_delta.mpr (by simpa using mem_disc.mp (d s).1)
    refine arc_eval_web (p := 0) (u := fun t _ => f (g t).1)
      (fun t s => .const (b (g t).1 (w s)))
      (fun _ y => (r y).comp a.fst w)
      (.const 0) (fun _ _ => by simp) a.snd ?_
    intro t s
    simpa using (mem_disc.mp (d s).2).sub (mem_disc.mp (d zero_mem_delta).2)
  have k := h.difZ_comm (1, 0) (0, v)
  rw [dp_cut, dp_lat] at k
  simpa [dp_lat, dp_cut, Function.curry, snip] using! k

variable [IntegrationTheory]

theorem snip_iter (h : FogCap haze n M f) (k x) (v : Fin k → Y)
    (s : ∀ i, Cart.size (v i) ≤ 1) :
    snip (fun t y => iterZ k (f t) y v) x = iterZ k (snip f) x v := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [iterZ_succ]
    rw [snip_swap]
    · rw [funext (fun x => ih x (fun i => v i.succ) (fun _ => s _))]
    · exact fun x => (h.fog 0 k x _ (fun _ => s _)).arc
    · exact fun _ a => (h.cap a).band.iterZ ..

theorem docile_cap {g : K → K → Orbital}
    (h : ∀ {a b}, Pulse a → Pulse b →
      FogCap haze (n+1) M (fun t => g (a t) (b t))) :
    FogCap haze n M (fun t => snip (g t)) := by
  have vert {t} (ht : t ∈ delta) : FogCap haze (n+1) M (g t) :=
    h (.const ht) .id
  have obs (m k : ℕ) (x : Y) (v : Fin k → Y) (s : ∀ i, Cart.size (v i) ≤ 1) :
      Fog haze n (M / (1 + Cart.size x)^m) (fun t => iterZ k (snip (g t)) x v) :=
    (docile (g := fun t u => iterZ k (g t u) x v)
      (fun a b => (h a b).fog m k x v s)).congr
        (fun _ ht => snip_iter (vert ht) k x v s)
  refine ⟨fun {t} ht => ⟨?_, ?_⟩, obs⟩
  · exact (web_deriv_arc (p := 0) (u := fun s _ => g t s)
      (fun _ a => .const ((vert ht).cap a).band)
      (fun _ x => (cap_test0 (vert ht) x).arc) zero_mem_delta).band 0
  · intro m k x v s
    kgrow [(obs m k x v s).bound ht]

end

/-! ### Responses on canvases -/

section
open ZoomCalc Ultra Pack

variable [Request] [Design] [Block]

def puff (V : Wire) (t : K) : Wire := (1+t) • V

abbrev CV := Canvas

structure Streamer (n : ℕ) (T : K → Wire) : Prop where
  atD {t : K} : t ∈ delta → CV (T t)
  fog (φ) : Fog haze n 1 (fun t => T t φ)

structure Soft (V : Wire) : Prop extends Canvas V where
  curve : bend V ≲ₖ[haze] 1

/-- A longitude response to canvas data, taking controlled
jets of order `m` to jets of order `n` and size `M`. Also
commutes with longitude shift and works in families. -/
structure Scent (m n : ℕ) (M : K) (f : Wire → Wire) : Prop where
  slide {V} : CV V → ∀ t φ, f (slide V t) φ = f V (φ+t)
  joint {P R : Type} [Reps P R] {S : Set P} {T : P → Wire} :
    (∀ t ∈ S, CV (T t)) → LiftsOn (Function.uncurry T) (S ×ˢ Set.univ) → ∀ φ,
      LiftsOn (fun t => f (T t) φ) S
  fog {T} : Streamer m T → ∀ φ, Fog haze n M (fun t => f (T t) φ)

/-- Like `Scent`, with output also depending on a transverse
variable. -/
structure Whiff (m n : ℕ) (M : K) (f : Wire → Pattern KC) : Prop where
  slide {V} : CV V → ∀ t φ, f (slide V t) φ = f V (φ+t)
  joint {P R : Type} [Reps P R] {S : Set P} {T : P → Wire} :
    (∀ t ∈ S, CV (T t)) → LiftsOn (Function.uncurry T) (S ×ˢ Set.univ) → ∀ φ,
      LiftsOn (fun t => f (T t.1) φ t.2) (S ×ˢ Set.univ)
  fog {T} : Streamer m T → ∀ φ, FogCap haze n M (fun t => f (T t) φ)

variable {V W : Wire} {m n : ℕ}

theorem CV.bolt (v : CV V) : Bolt (1-a₀) haze 1 V :=
  ⟨v.ribbon, v.half, v.size⟩

theorem Bolt.cv (v : Bolt (1-a₀) haze 1 V) : CV V :=
  ⟨v.ribbon, v.half, v.val⟩

theorem CV.add (v : CV V) (w : CV W) : CV (V+W) :=
  (v.bolt.add w.bolt).cv

theorem CV.shift (v : CV V) (t) : CV (slide V t) :=
  (v.bolt.slide' t).cv

theorem CV.puff' (v : CV V) {t} (h : t ∈ delta) : CV (puff V t) :=
  (v.bolt.small (by kgrow [mem_delta.mp h])).cv

theorem Soft.bolt (v : Soft V) : Bolt (1-a₀) haze 1 V := CV.bolt v.toCanvas

theorem puff_joint {P R : Type} [Reps P R] {S : Set P} {T : P → Wire}
    (l : LiftsOn (Function.uncurry T) (S ×ˢ Set.univ)) :
    LiftsOn (Function.uncurry (fun x : P × K => puff (T x.1) x.2))
      ((S ×ˢ delta) ×ˢ Set.univ) :=
  ((LiftsOn.const 1).add LiftsOn.id.fst.snd).mul
    (l.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ h => ⟨h.1.1, h.2⟩))

theorem near_delta : ∀ᶠ x in nhdsZ (0:K), x ∈ delta :=
  (LimZ.id.high 0).mono (fun _ h => mem_delta.mpr (by simpa using h))

variable [GenericTheory] [ArcTheory]

namespace Streamer
variable {T : K → Wire}

theorem line (v : CV V) (w : CV W) : Streamer n (fun t => V + t • W) :=
  ⟨fun h => v.add (w.bolt.small (by kgrow [mem_delta.mp h])).cv,
    fun φ => (Fog.constK (v.size φ)).add (by
      simpa using Fog.id.mul (Fog.constK (n := n) (w.size φ)))⟩

omit [ArcTheory] in
theorem const (v : CV V) : Streamer n (fun _ => V) :=
  ⟨fun _ => v, fun φ => .constK (v.size φ)⟩

theorem comp (h : Streamer n T) {a} (g : Pulse a) : Streamer n (fun t => T (a t)) :=
  ⟨fun s => h.atD (g.map s), fun φ => (h.fog φ).comp g.fog g.map⟩

theorem puff' (h : Streamer n T) {a} (g : Pulse a) :
    Streamer n (fun t => puff (T t) (a t)) :=
  ⟨fun s => (h.atD s).puff' (g.map s),
    fun φ => by simpa using! ((Fog.one.add g.fog).mul (h.fog φ))⟩

end Streamer

variable {M : K} {f : Wire → Wire} {u : Wire → Pattern KC}

def gust (f : Wire → Wire) (V : Wire) (φ) :=
  difZ (fun t => f (puff V t) φ) 0 1

def draft (u : Wire → Pattern KC) (V : Wire) (φ) :=
  snip (fun t => u (puff V t) φ)

theorem Scent.arc (s : Scent m n M f) (v : CV V) (φ) :
    Arc (fun t => f (puff V t) φ) :=
  (s.fog ((Streamer.const v).puff' .id) φ).arc

theorem Whiff.arc (s : Whiff m n M u) (v : CV V) (φ z) :
    Arc (fun t => u (puff V t) φ z) :=
  (cap_test0 (s.fog ((Streamer.const v).puff' .id) φ) z).arc

variable [TransferTheory] [FilterTheory]

omit [GenericTheory] in
theorem lift_der {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B]
    {P R : Type} [Reps P R] {S : Set P} {T : P → K → A}
    (l : LiftsOn (Function.uncurry T) (S ×ˢ delta)) (a : ∀ x ∈ S, Arc (T x)) :
    LiftsOn (fun x => difZ (T x) 0 1) S := by
  have e : disc 0 (0:K) = delta := by ext; simp [mem_disc, mem_delta]
  refine LiftsOn.difZ_family (r := 0) ?_ ?_ (.const _) (.const _)
  · rw [e]; exact l
  · intro x h; rw [e]; exact (a x h).hol

theorem Scent.gust' (s : Scent m (n+1) M f) :
    Scent m n M (gust f) where
  slide v t φ := difZ_congr (near_delta.mono fun _ h =>
    s.slide (v.puff' h) t φ) 1
  joint v l φ := lift_der
    (s.joint (fun _ h => (v _ h.1).puff' h.2) (puff_joint l) φ)
    (fun _ a => s.arc (v _ a) _)
  fog r φ := docile (fun a b => s.fog ((r.comp a).puff' b) φ)

variable [RibbonTheory] [IntegrationTheory]

theorem Whiff.draft' (s : Whiff m (n+1) M u) :
    Whiff m n M (draft u) where
  slide v t φ := funext fun z => difZ_congr (near_delta.mono fun _ h =>
    congrFun (s.slide (v.puff' h) t φ) z) 1
  joint v l φ := lift_der
    ((s.joint (fun _ h => (v _ h.1).puff' h.2) (puff_joint l) φ).comp
      ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).pair LiftsOn.id.fst.snd)
      (fun _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩))
    (fun _ a => s.arc (v _ a.1) _ _)
  fog r φ := docile_cap (fun a b => s.fog ((r.comp a).puff' b) φ)

variable [ElemTheory] {q : ℝ}

omit [TransferTheory] [FilterTheory] in
theorem Scent.fret (s : Scent m n M f) (i : 2 ≤ n) (v : Soft V)
    (r : Ribbon q (f V)) : Fret haze 2 M (f V) := by
  have a : Air (1-a₀) haze M (fun W => f W 0) := by
    refine ⟨?_, fun h k => (s.fog (.line h.cv k.cv) 0).down i⟩
    intro _ l h
    exact s.joint (fun x _ => (h x).cv) (l.restrict _) 0
  exact a.sound v.bolt v.curve r (fun φ => by rw [s.slide v.toCanvas, zero_add])

theorem Whiff.brook (s : Whiff m n M u) (i : 2 ≤ n) (v : Soft V)
    (w : Web q 0 0 (u V)) : Brook q haze 2 M (u V) := by
  refine brook_air (fun W => u W 0) v.bolt v.curve ?_ ?_ w (fun φ => by
    rw [s.slide v.toCanvas, zero_add])
  · intro _ l h
    simpa using! s.joint (S := Set.univ) (fun x _ => (h x).cv) (l.restrict _) 0
  · intro _ _ h k
    have g := s.fog (.line h.cv k.cv) 0
    exact ⟨g.cap, fun _ _ _ _ d => (g.fog _ _ _ _ d).down i⟩

end

/-!
# Propagation through the ordinary principal stage

Reflecting proof, ADS hcell. Use staging of longitude rolls to
control differences from a uniform reel and response to radial
scaling of the input canvas.
-/

section
open ZoomCalc Ultra

open Hart Reel

section
variable [Zoom] {b : Budget} {p : ℝ} {n : ℕ}

theorem Spool.const {c} (a : 0 < c) (t : c ≐ₖ[b] 1) :
    Spool p b n (fun _ => c) :=
  ⟨.const c, fun _ => a, fun _ => t.2, .const t.1⟩

theorem Spool.vary [GenericTheory] [IntegrationTheory] {u v} {M : K}
    (h : Spool p b n u) (r : Ribbon p v) (l : M ≺ₖ[b] 1) (f : Fret b n M (v - u)) :
    Spool p b n v := by
  have s φ : v φ - u φ ≺ₖ[b] u φ := (f.val φ).trans_strict (l.trans_bound (h.lower φ))
  refine ⟨r, ?_, ?_, ?_⟩
  · intro φ; kgrow [s φ, h.pos φ]
  · intro φ; kgrow [s φ, h.lower φ]
  · simpa using h.fret.add (f.mono l.bound)

end

section
variable [Zoom] [GenericAPI.SizeTheory]

theorem size_duo (x : K × K) : Cart.size x = max |x.1| |x.2| := by
  apply le_antisymm
  · refine Cart.size_le_iff.mpr ⟨(abs_nonneg _).trans (le_max_left ..), ?_⟩
    rintro (_|_)
    · exact le_max_left _ _
    · exact le_max_right _ _
  · have a := Cart.abs_coord_le_size x (Sum.inl ())
    have b := Cart.abs_coord_le_size x (Sum.inr ())
    exact max_le a b

variable [ArcTheory] {b : Budget} {n : ℕ} {M : K} {g : K → K × K}

theorem fog_first (h : Fog b n M g) : Fog b n M (fun t => (g t).1) := by
  refine h.linear (.fst ..) (fun x e => ?_)
  rw [Cart.size_k, LinearMap.fst_apply]
  rw [size_duo] at e
  exact (KBound.of_le (abs_nonneg _) (le_max_left ..)).trans e

theorem fog_last (h : Fog b n M g) : Fog b n M (fun t => (g t).2) := by
  refine h.linear (.snd ..) (fun x e => ?_)
  rw [Cart.size_k, LinearMap.snd_apply]
  rw [size_duo] at e
  exact (KBound.of_le (abs_nonneg _) (le_max_right ..)).trans e

end

variable [Request] [Design] [Block] [Selection]
  {p : Reel} {V : Wire} {i : Species}

def token (p : Reel) (i : Species) (x : Modulation) : Wire :=
  fun φ => p.mass i / 2 * (1 + (x i φ).1)

/-- Squared dilation factor (using satellite coordinates on the satellite). -/
def bell (i : Species) (x : Modulation) : Wire :=
  fun φ => rounded i * (1 + (x i φ).2)

theorem token0 (p : Reel) (i φ) : token p i 0 φ = p.mass i / 2 := by simp [token]

theorem bell0 (i φ) : bell i 0 φ = rounded i := by simp [bell]

theorem rounded_sat : rounded .sat ≐ₖ 1 := by
  have t : Selection.freq 1 .sat = 1 := by simp [Selection.freq, Kit.freq, Kit.aim]
  have r := rounded_sub .sat
  rw [t] at r
  kgrow [r]

variable [Loom] [Limit] [Hart.Theory]

theorem m_eq (a : p.used i) (V j) :
    (p.base V).m (col i) j = token p i (p.roll V) := by
  unfold base; dsimp only; rw [wire_col a]; rfl

theorem f_eq (a : p.used i) (V j) :
    (p.base V).f (col i) j = (p.pair (p.roll V)).f i := by
  unfold base; dsimp only; rw [wire_col a]

theorem u_eq (a : p.used i) (V j) :
    (p.base V).u (col i) j = p.U (p.roll V) i := by
  unfold base; dsimp only; rw [wire_col a]

theorem wide_f (a : i ∈ active false) (V j) :
    (p.base V).f (col i) j = bell i (p.roll V) := by
  rw [f_eq (used p a)]
  funext φ
  simp [pair, bell, freq, active_ns a]

theorem thin_f (a : p.ts ≠ 0) (V j) :
    p.ts^2 • (p.base V).f 0 j = bell .sat (p.roll V) := by
  rw [show (0:Clr) = col .sat from rfl, f_eq (Or.inr a)]
  funext φ
  simp only [Pi.smul_apply, smul_eq_mul, pair, freq, ghost, bell, ite_eq_right a, ite_true]
  rw [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 a)]

/-- Modulated-minus-uniform response. -/
def croon (p : Reel) {E : Type} [Sub E] (g : Modulation → E) (V : Wire) :=
  g (p.roll V) - g 0

variable [Stages]

namespace Good
open scoped KArith
variable (h : Good p)
include h

theorem rounded_ok (i) : rounded i ≐ₖ[haze] 1 := by
  by_cases e : i = .sat
  · rw [e]; kgrow [rounded_sat]
  simpa only [freq, ite_eq_right e] using h.freq_ok (Finset.mem_erase.mpr ⟨e, Finset.mem_univ _⟩)

theorem rolled (v : CV V) : (p.roll V).Valid :=
  (Stages.roll h v).valid

theorem rolled_slide (v : CV V) (t) :
    p.roll (slide V t) = (p.roll V).shift t :=
  (Stages.roll h v).shift t

theorem roll_joint {P R : Type} [Reps P R] {S : Set P} {T : P → Wire}
    (v : ∀ t ∈ S, CV (T t)) (l : LiftsOn (Function.uncurry T) (S ×ˢ Set.univ)) (i) :
    LiftsOn (Function.uncurry (fun t => p.roll (T t) i)) (S ×ˢ Set.univ) :=
  Stages.roll_joint (.const p) l (fun _ _ => h) v i

theorem layer {P R : Type} [Reps P R] {S : Set P} {T : P → Wire}
    (v : ∀ t ∈ S, CV (T t)) (l : LiftsOn (Function.uncurry T) (S ×ˢ Set.univ)) (i φ) :
    LiftsOn (fun t => p.roll (T t) i φ) S :=
  by
    have a : LiftsOn (fun t => (t, φ)) S := LiftsOn.id.pair (.const _)
    have t := (h.roll_joint v l i).comp a (fun _ ht => ⟨ht, trivial⟩)
    exact t

variable [GenericTheory] {n : ℕ} {T : K → Wire}

theorem roll_fog (v : Streamer n T) : RollFog n (fun _ => p) T :=
  Stages.roll_fog (h.const_sweep n) (fun _ => v.atD) v.fog

variable [ArcTheory]

theorem croon_token (i n) : Scent n n p.k⁻¹ (croon p (token p i)) where
  slide v t φ := by simp [croon, h.rolled_slide v, token, Modulation.shift]
  joint v l φ := ((LiftsOn.const _).mul ((LiftsOn.const _).add
    (h.layer v l i φ).fst)).sub (.const _)
  fog v φ :=
    ((((fog_first ((h.roll_fog v).roll i φ)).const_smul (p.mass i / 2)).mono
      (by kgrow [h.mass_ok i])).congr (fun t _ => by simp [croon, token]; karith))

theorem croon_bell (i n) : Scent n n p.k⁻¹ (croon p (bell i)) where
  slide v t φ := by simp [croon, h.rolled_slide v, bell, Modulation.shift]
  joint v l φ := ((LiftsOn.const _).mul ((LiftsOn.const _).add
    (h.layer v l i φ).snd)).sub (.const _)
  fog v φ :=
    ((((fog_last ((h.roll_fog v).roll i φ)).const_smul (rounded i)).mono
      (by kgrow [h.rounded_ok i])).congr (fun t _ => by simp [croon, bell]; karith))

omit [ArcTheory] in
theorem croon_U (i n) :
    Whiff n n p.k⁻¹ (croon p (fun x => p.U x i)) where
  slide v t φ := by
    obtain ⟨_, u⟩ := h.uniform
    simp only [croon, h.rolled_slide v, Pi.sub_apply,
      (Stages.rates h (h.rolled v)).U_shift, u.const i φ, u.const i (φ+t)]
  joint v l φ :=
    ((Stages.rates_joint (.const p) (h.roll_joint v l) (fun _ _ => h)
      (fun _ t => h.rolled (v _ t))).U i |>.comp
        (LiftsOn.id.fst.pair ((LiftsOn.const φ).pair LiftsOn.id.snd))
        (fun _ x => ⟨x.1, trivial⟩)).sub
      (((LiftsOn.const φ).pair LiftsOn.id.snd).post ((h.branch valid0).lifts i (present_false i)))
  fog v φ := (h.roll_fog v).U i φ

omit [ArcTheory] in
theorem rate_fog (v : Streamer n T) :
    RatesFog n (fun _ => p) (fun t => p.roll (T t)) :=
  Stages.rates_fog (fun _ _ => h) (fun _ x => h.rolled (v.atD x))
    (fun _ _ => rfl) (.constK h.j_small.bound) (.constK (by kgrow [h.z_small]))
    (fun i φ => ((h.roll_fog v).roll i φ).mono (by kgrow [h.k_large]))

omit [ArcTheory] in
theorem leaf_arc (v : Streamer n T) : Arc (fun t => p.base (T t)) := by
  have r := h.roll_fog v
  have g := h.rate_fog v
  have f (i φ) : Arc (fun t => (p.pair (p.roll (T t))).f i φ) :=
    (Arc.const (p.freq i)).mul ((Arc.const 1).add (r.roll i φ).arc.snd)
  have through {E : Type} [Arcs E] {x : K → Species → E} {b : E}
      (e : Arc (fun _ : K => b)) (a : ∀ i, Arc (fun t => x t i)) :
      Arc (fun t => p.wire b (x t)) := by
    intro c
    by_cases d : p.Active c
    · simpa only [Reel.wire, ite_eq_left d] using a (shade c)
    · simpa only [Reel.wire, ite_eq_right d] using e
  unfold Reel.base
  rw [Vars.arc_iff]
  dsimp only
  refine ⟨?_, through (.const _) (fun i _ => f i), ?_, ?_, ?_, .const _, .const _⟩
  · exact through (.const _) (fun i _ φ => (Arc.const (p.mass i / 2)).mul
      ((Arc.const 1).add (r.roll i φ).arc.fst))
  · exact through (.const _) (fun i _ φ z => (cap_test0 (g.U i φ) z).arc)
  · exact through (.const _) (fun i => ((Arc.const p.σ).mul
      ((Arc.const (-i.σ * p.k)).add (((v.fog 0).arc.add (g.finite i 0).arc).sub
        r.offset.arc))).mul (f i 0))
  · exact (Arc.const p.σ).mul ((Arc.const (p.Λ/2)).add r.offset.arc)

theorem leaf_price (v : CV V) : Price (-10) (p.base V) := by
  have r := h.roll_fog (Streamer.const (n := 0) v)
  have g := h.rate_fog (Streamer.const (n := 0) v)
  have fre (i) : Price (-1) (p.freq i) := by
    by_cases e : i = .sat
    · rw [e]
      kgrow [(Stages.tuned h).sat_hi, h.freq_pos .sat]
    kgrow [h.freq_ok (Finset.mem_erase.mpr ⟨e, Finset.mem_univ _⟩)]
  have f (i φ) : Price (-1) ((p.pair (p.roll V)).f i φ) := by
    have t := (fog_last (r.roll i φ)).zero_val
    change Price _ (p.freq i * (1 + (p.roll V i φ).2))
    kgrow [fre i, t, h.k_large]
  have through {E : Type} [Prices E] {x : Species → E} {b : E}
      (e : Price (-10) b) (a : ∀ i, Price (-10) (x i)) :
      Price (-10) (p.wire b x) := by
    intro c; unfold Reel.wire; split; exact a _; exact e
  unfold Reel.base
  rw [Vars.price_iff]
  dsimp only
  refine ⟨through .zero ?_, through .zero ?_, through .zero ?_, through .zero ?_, ?_, .zero, .zero⟩
  · intro i _ φ
    kgrow [h.mass_ok i, (fog_first (r.roll i φ)).zero_val, h.k_large]
  · intro i _ φ; exact (f i φ).mono (by norm_num)
  · intro i _ φ z
    apply Cart.price_size.mp
    kgrow [(cap_test0 (g.U i φ) z).bound zero_mem_delta]
  · intro i
    unfold Reel.h
    kgrow [h.sig_ok, h.k_price, sign_abs i, v.size 0, (g.finite i 0).zero_val,
      r.offset.zero_val, f i 0]
  · kgrow [h.sig_ok, h.Λ_same, r.offset.zero_val]

theorem sky_d (v : CV V) :
    HasDifZ (fun t => p.base (puff V t)) 0 1 (p.skySlope V) := by
  have a : Engine.ArcBall (Wallet.cash Vars) (-10) (fun t => p.base (puff V t)) :=
    ⟨h.leaf_arc ((Streamer.const (n := 0) v).puff' .id),
      fun _ d => h.leaf_price (v.puff' d)⟩
  exact a.hasDifZ zero_mem_delta

theorem skym (v : CV V) (c j φ) :
    HasDifZ (fun t => (p.base (puff V t)).m c j φ) 0 1 ((p.skySlope V).m c j φ) :=
  (((Vars.eye_m.hasDifZ (h.sky_d v)).apply c).apply j).apply φ

theorem skyf (v : CV V) (c j φ) :
    HasDifZ (fun t => (p.base (puff V t)).f c j φ) 0 1 ((p.skySlope V).f c j φ) :=
  (((Vars.eye_f.hasDifZ (h.sky_d v)).apply c).apply j).apply φ

theorem skyu (v : CV V) (c j φ z) :
    HasDifZ (fun t => (p.base (puff V t)).u c j φ z) 0 1 ((p.skySlope V).u c j φ z) :=
  ((((Vars.eye_u.hasDifZ (h.sky_d v)).apply c).apply j).apply φ).apply z

section
variable (v : CV V) (a : i ∈ active false) (j : Fin 2)
include v a

theorem sky_token : (p.skySlope V).m (col i) j = gust (croon p (token p i)) V := by
  funext φ
  have t := h.skym v (col i) j φ
  simp only [m_eq (used p a)] at t
  exact ((t.sub (.const _)).congr_value (sub_zero _)).difZ.symm

theorem sky_bell : (p.skySlope V).f (col i) j = gust (croon p (bell i)) V := by
  funext φ
  have t := h.skyf v (col i) j φ
  simp only [wide_f a] at t
  exact ((t.sub (.const _)).congr_value (sub_zero _)).difZ.symm

theorem sky_U :
    (p.skySlope V).u (col i) j = draft (croon p (fun x => p.U x i)) V := by
  funext φ z
  have t := h.skyu v (col i) j φ z
  simp only [u_eq (used p a)] at t
  exact ((t.sub (.const _)).congr_value (sub_zero _)).difZ.symm

end

variable [RibbonTheory]

theorem sky_band (v : CV V) (c) : BandOK (p.skySlope V) c (1-a₀) 0 := by
  have b {t} (d : t ∈ delta) := (Stages.base h (v.puff' d)).band c
  have r := h.leaf_arc ((Streamer.const (n := 0) v).puff' .id)
  rw [Vars.arc_iff] at r
  constructor
  · intro j
    rw [funext (fun φ => (h.skym v c j φ).difZ.symm)]
    exact ribbon_deriv_arc (fun _ d => (b d).m j) (r.1 c j) zero_mem_delta
  · intro j
    rw [funext (fun φ => (h.skyf v c j φ).difZ.symm)]
    exact ribbon_deriv_arc (fun _ d => (b d).f j) (r.2.1 c j) zero_mem_delta
  · intro j
    rw [funext (fun φ => funext (fun z => (h.skyu v c j φ z).difZ.symm))]
    exact web_deriv_arc (fun _ d => (b d).u j) (r.2.2.1 c j) zero_mem_delta

end Good

end

/-! ### Summary in the profile norms -/

open ZoomCalc Ultra Hart Reel

variable [Request] [Design]

theorem mar_valid : 0 ≤ mar := by unfold mar; price []

theorem mar_ribbon : 1-a₀ ≤ mar := by unfold mar; price []

variable [Block] [Selection] [Limit] [Hart.Theory]

/-- Full BV and orbital estimates at one species, in natural
coordinates. -/
structure Upright (p : Reel) (x : Modulation) (i : Species) : Prop where
  m : Spool mar haze 2 (token p i x)
  f : Spool mar haze 2 (bell i x)
  orb : Brook mar haze 2 1 (p.U x i)
  unit (φ) : (Pack.kip2 (p.U x i φ) (p.U x i φ)).re = 1

structure Kin (M : K) (p : Reel) (x : Modulation) (q : Reel) (y : Modulation) (i : Species) :
    Prop where
  left : Upright p x i
  right : Upright q y i
  dm : Fret haze 2 M (token p i x - token q i y)
  df : Fret haze 2 M (bell i x - bell i y)
  du : Brook mar haze 2 M (p.U x i - q.U y i)

variable [Loom]

/-- Corresponding variation bounds; `v` stands for the usable
orbital variation, possibly not yet projected. -/
structure Flutter (z : Vars) (i : Species) (j : Fin 2) (v : Pattern KC) (n : ℕ) (M : K) :
    Prop where
  m : WireOK mar haze n M (z.m (col i) j)
  f : WireOK mar haze n M (z.f (col i) j)
  orb : Brook mar haze n M v

variable [Stages] [GenericTheory] {p q : Reel} {M : K}

theorem Good.flat (h : Good p) (i) : Upright p 0 i := by
  obtain ⟨_, u⟩ := h.uniform
  have b := h.branch valid0
  constructor
  · rw [funext (token0 p i)]
    exact .const (by kgrow [h.mass_pos i]) (by kgrow [h.mass_ok i])
  · rw [funext (bell0 i)]
    exact .const (rounded_pos i) (h.rounded_ok i)
  · rw [funext (u.const i)]
    exact (Brook.flat (b.tame i (present_false i) 0)).larger (Budget.base_le _)
  · intro φ; rw [(b.station i (present_false i) φ).1, KC.one_re]

theorem TwinReel.flat (t : TwinReel M p q) (i) : Kin M p 0 q 0 i where
  left := t.left.flat _
  right := t.right.flat _
  dm := by
    rw [funext (token0 p i), funext (token0 q i)]
    apply Fret.const
    change p.mass i / 2 - q.mass i / 2 ≲ₖ[haze] _
    rw [← sub_div]
    kgrow [t.mass_sub i]
  df := by rw [sub_self]; exact .zero
  du := by
    obtain ⟨_, u⟩ := t.left.uniform
    obtain ⟨_, w⟩ := t.right.uniform
    rw [funext (u.const i), funext (w.const i)]
    exact Brook.flat (t.state i 0)

namespace Good
variable [ArcTheory] [IntegrationTheory] [RibbonTheory] [ElemTheory]
  [TransferTheory] [FilterTheory]
  (h : Good p) {V : Wire} (v : Soft V) {i : Species}
include h v

theorem kin (a : p.used i) : Kin p.k⁻¹ p (p.roll V) p 0 i := by
  have w := h.flat i
  have b := (Stages.base h v.toCanvas).band (col i)
  have m : Ribbon mar (token p i (p.roll V)) := by
    rw [← m_eq a V 0]; exact (b.m 0).mono mar_ribbon
  have f : Ribbon mar (bell i (p.roll V)) := by
    by_cases e : i = .sat
    · subst i
      rw [← thin_f (a.resolve_left (by simp)) V 0]
      exact (Ribbon.const _).mul ((b.f 0).mono mar_ribbon)
    · rw [← wide_f (Finset.mem_erase.mpr ⟨e, Finset.mem_univ _⟩) V 0]
      exact (b.f 0).mono mar_ribbon
  have r : Web mar 0 0 (p.U (p.roll V) i) := by
    rw [← u_eq a V 0]
    exact (b.u 0).mono mar_ribbon le_rfl le_rfl
  have dm := (h.croon_token i 2).fret le_rfl v (m.sub w.m.ribbon)
  have df := (h.croon_bell i 2).fret le_rfl v (f.sub w.f.ribbon)
  have du : Brook mar haze 2 p.k⁻¹ (p.U (p.roll V) i - p.U 0 i) :=
    (h.croon_U i 2).brook le_rfl v (r.sub w.orb.web)
  have l : p.k⁻¹ ≺ₖ[haze] 1 := by kgrow [h.k_large]
  refine ⟨⟨w.m.vary m l dm, w.f.vary f l df, ?_, ?_⟩, w, dm, df, du⟩
  · simpa using w.orb.add (du.mono l.bound)
  · intro φ; rw [((h.branch (h.rolled v.toCanvas)).station
      i (present_false i) φ).1, KC.one_re]

theorem sky (a : i ∈ active false) (j : Fin 2) :
    Flutter (p.skySlope V) i j ((p.skySlope V).u (col i) j) 2 p.k⁻¹ := by
  have b := h.sky_band v.toCanvas (col i)
  refine ⟨⟨(b.m j).mono mar_ribbon, ?_⟩, ⟨(b.f j).mono mar_ribbon, ?_⟩, ?_⟩
  · rw [h.sky_token v.toCanvas a]
    exact (h.croon_token i 3).gust'.fret le_rfl v (h.sky_token v.toCanvas a j ▸ b.m j)
  · rw [h.sky_bell v.toCanvas a]
    exact (h.croon_bell i 3).gust'.fret le_rfl v (h.sky_bell v.toCanvas a j ▸ b.f j)
  · rw [h.sky_U v.toCanvas a]
    apply (h.croon_U i 3).draft'.brook le_rfl v
    rw [← h.sky_U v.toCanvas a j]
    exact (b.u j).mono mar_ribbon le_rfl le_rfl

end Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens
