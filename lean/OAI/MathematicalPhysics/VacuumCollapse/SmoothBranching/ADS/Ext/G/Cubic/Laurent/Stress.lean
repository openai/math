module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.Pitch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Silk.API

/-!
# Laurent orders of wall data and waves

* `StressTheory`: the TT stress data start at order −4. The
  calculation of their leading coefficient uses the principal
  symbol of the hard TT potential operator.

* `GradeTheory`: under the magnification near the wall, the induced
  metric waves start at order 2 * number of leaves. For the hard
  waves this includes agreement between packets at this leading
  order (with phases rebased). This is for the **split**
  fields, not just their sums. The proof uses a singular internal
  boost, Cauchy uniqueness in the limit and frequency separation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

namespace Packet

variable [Zoom] {d : Day} (p : Packet d)

def τ (i : Fin 3) (j : K) (x : KV 4) : Sq 4 KC :=
  tint (fun f => Wall.stress d.seed.drum 0 f x) (p.pot i j)

def initial (i : Fin 3) (j : K) (x : KV 4) : Paint KC :=
  tint (fun f => d.seed.drum.initial 0 f x) (p.pot i j)

def covector (s : Bool) (x : KV 4) : KV 4 :=
  fun k => difZ (p.U s) x (Pi.single k 1)

def hook (i : Fin 3) (s : Bool) (x : KV 4) : Sq 4 K :=
  (2 * K.pi * lambda i)^3 •
    Silk.symbol d.seed.drum x (p.covector s x) (d.booth.silk p.m i x)

include p in
theorem drum_framed : d.seed.drum.Framed := by
  have g := p.sound.good
  have h : Low 0 (1/2 : K) := by
    simpa [← one_add_one_eq_two] using (ExactPrice.real (c := 1/2) (by norm_num)).low
  have e : ExactPrice 0 d.seed.rate :=
    ⟨g.frugal.data 4, h.of_abs_le
      (le_trans (by norm_num) (g.ticks.rate_mem.1.trans (le_abs_self _)))⟩
  have u : Price 0 d.seed.rate⁻¹ := by simpa using e.inv.price
  exact ⟨e.ne_zero, e.price, u, g.frugal.data 5⟩

theorem Twins.hook {p q : Packet d} (h : p.Twins q) : p.hook = q.hook := by
  unfold Packet.hook covector
  rw [h.silk, h.U]

end Packet

class StressTheory : Prop where
  stress [Zoom] {d : Day} (p : Packet d) (i s) :
    Shows p.S p.yard.pad (-4)
      (amp (fun j x => p.legPhase i s j (atWall x)) (fun j x => p.τ i j (atWall x)))
      (fun x => Tint.wash (p.hook i s (atWall x)))
  initial [Zoom] {d : Day} (p : Packet d) (i s) :
    Sings p.S p.yard.pad (-4)
      (fun j x => p.legPhase i s j (atWall x))
      (fun j x => p.initial i j (atWall x))

class GradeTheory : Prop where
  metric [Zoom] {d : Day} (p : Packet d) {x} (hx : z x = 0) (w : Word) :
    Grade p.S x (2 * w.len) (p.phase w) (fun j => (p.reply w j).m)
  same [Zoom] {d : Day} (p : Packet d) {x} (hx : z x = 0) (w : Word) (hw : w ≠ .soft) :
    ∃ g, ∀ q, p.Twins q →
      Shows q.S lensMesh.pad (2 * w.len) (rebase q.S x (q.phase w) (fun j => (q.reply w j).m)) g

end
end

/-!
# Laurent order of stress data

For one letter of the triad, calculate the stress tensor (and initial
datum) at the wall using a stencil. Each derivative on the potential
costs up to two orders in the dilation parameter, with principal part
phase differentiation. Thus total order −4 with principal part given
by the hard symbol, since the potential comes with two powers of the
parameter.

We use a trick: write the potential on the wall using a phase of one
chosen leg. Instead of evaluating the stress tensor on the input as
given, we can extend this wall restriction smoothly our own way:
just evaluate the leg phase in the bulk. The stress tensor ignores
this change of extension.

Provides `StressTheory`.
-/

noncomputable section

open scoped Extensions.Matrix

open ZoomCalc

open scoped Matrix FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastAdd

variable [Zoom]

namespace Packet

variable {d : Day} (p : Packet d)

open Silk
open Tint (re im wash)

/-! ## The extension -/

def silk (i : Fin 3) (x : KV 4) := d.booth.silk p.m i (atWall x)

def extension (i : Fin 3) (s : Bool) (j : K) (x : KV 4) : Potential KC :=
  (0, (KC.I * (p.S.a j : KC)^2 * KC.wave (p.legPhase i s j x)) • wash (p.silk i x))

variable {x : KV 4}

theorem yard_around (hx : x ∈ Yard) : x ∈ Around :=
  (price_z_yard hx).high wallFee_pos

theorem of_velvet [Catalyst.Theory] {A R : Type} [Prices A] [Arcs A] [Reps A R]
    {f : KV 4 → A} (h : Velvet f) :
    Fringe p.yard.pad 0 f :=
  .mesh (h.lift.mono (fun _ => yard_around)) (fun _ hx => h.price (yard_around hx))
    (fun _ hx => (h.hol (yard_around hx)).mono (fun _ hy =>
      mem_disc.mpr (hy.1.mono p.rate_pos.le)))

variable [Clef] {j : K}

local notation "shows" => Shows p.S p.yard.pad
local notation "D" => d.seed.drum
variable (i : Fin 3) (s : Bool)

theorem pot_eq [SpoolTheory] (hj : j ∈ p.S.set) (hx : x ∈ Yard) :
    p.pot i j x = p.extension i s j (atWall x) := by
  rw [p.pitch.wall_pot hj hx i s, extension, silk, wall_fixed (wall_land hx)]

theorem shows_hard :
    shows 2 (amp (p.legPhase i s) (fun j x => (p.extension i s j x).2))
      (fun x => KC.I • wash (p.silk i x)) := by
  have a := Shows.a (S := p.S) (P := p.yard.pad)
  refine (((Shows.const KC.I).mul (a.ofK.pow 2)).smul
    (Shows.fixed (p.pitch.silk i)).wash).congr (fun j _ x _ => ?_) (fun x _ => ?_)
  · simp only [amp, extension, ← mul_smul, mul_comm (KC.wave (-_)), mul_assoc, ← KC.wave_add]
    simp [silk]
  · simp [silk]

theorem sings_extension :
    Sings p.S p.yard.pad 2 (p.legPhase i s) (p.extension i s) :=
  Sings.pair Sings.zero (p.shows_hard i s).order

variable [Catalyst.Theory]

local notation "φ" => p.legPhase i s

theorem leg_shows : shows (-2) φ (p.A i s) :=
  (p.phase_tempo_yard (.leg i s)).shows

variable [ArcTheory] [SpoolTheory] [ElemTheory]

theorem hol_extension (hj : j ∈ p.S.set) (hx : x ∈ Yard) :
    HolAt (p.extension i s j) x :=
  (p.sings_extension i s).holAt p.wideYard.cozy (p.leg_shows i s).order hj hx

theorem hol_pot (hj : j ∈ p.S.set) (hx : x ∈ Yard) :
    HolAt (p.pot i j) x :=
  have h := (p.sings_extension i true).comp p.map_wall
  (h.congr (fun _ h₁ _ h₂ => (p.pot_eq i true h₁ h₂).symm)).holAt
    p.wideYard.cozy ((p.leg_shows i true).order.comp p.map_wall) hj hx

/-! ## Word calculation -/

def freq (i : Fin 3) : K := 2 * K.pi * lambda i

omit [ElemTheory] in
theorem dA_dir (hx : x ∈ Yard) (v : KV 4) :
    difZ (p.A i s) x v = lambda i * (v ⬝ᵥ p.covector s x) := by
  have g := (p.pitch.U s).holAt p.wideIce.cozy (p.yard_le.1 hx)
  have t := ((HasDifZ.const (lambda i)).mul (g.hasDifZ v)).difZ
  rw [zero_mul, zero_add] at t
  refine t.trans (congrArg _ ?_)
  have e : v = ∑ k, v k • Pi.single k 1 := by ext; simp [Pi.single_apply]
  conv_lhs => rw [e, g.difZ_dir_sum]; arg 2; ext k; rw [g.difZ_dir_smul]
  rfl

variable [Drums.FrameTheory]

theorem shows_letter (a : Letter) {m : ℤ} {f : K → KV 4 → KC} {g : KV 4 → KC}
    (h : shows m (amp φ f) g) :
    shows (m-2) (amp φ (fun j => a.D D (f j)))
      (fun x => KC.I * freq i * (a.dir D x ⬝ᵥ p.covector s x) * g x) := by
  have hφ := p.leg_shows i s
  have c := p.wideYard.cozy
  have v := Shows.fixed (S := p.S) (p.of_velvet (a.velvet p.drum_framed))
  have b := ((Shows.const (KC.I * (2 * K.pi : KC))).mul (hφ.diff_var v c).ofK).smul h
  rw [show (0 : ℤ) + (-2+0) + m = m-2 by omega] at b
  refine (b.add ((h.diff_var v c).order.lower (by omega))).congr
    (fun j hj x hx => (Sings.diff_eq h.order c hφ.order hj hx (a.dir D x)).symm) (fun x hx => ?_)
  rw [p.dA_dir i s hx]
  simp [freq, mul_assoc]

theorem shows_word {f : K → KV 4 → KC} {g : KV 4 → K}
    (h : shows 2 (amp φ f) (fun x => KC.I * g x)) (l : List Letter) :
    shows (2-2*l.length) (amp φ (fun j => word D l (f j)))
      (fun x => (KC.I * freq i)^l.length * KC.I *
        ((l.map (fun a => a.dir D x ⬝ᵥ p.covector s x)).prod * g x : K)) := by
  induction l with
  | nil => simpa [word_nil] using h
  | cons a l ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one,
      show (2:ℤ)-2*((l.length:ℤ)+1) = 2-2*l.length-2 by ring]
    refine (p.shows_letter i s a ih).congr_right (fun x _ => ?_)
    simp [pow_succ]
    ring

def top (o : Stroke) (x : KV 4) :=
  if o.order = 4 then o.symbol D x (p.covector s x) (p.silk i x) else 0

theorem shows_stroke (o : Stroke) (ho : o.order ≤ 4) :
    shows (-4) (amp φ (fun j => o.eval D 0 (p.extension i s j)))
      (fun x => ((freq i)^3 * p.top i s o x : K)) := by
  by_cases h : ∃ u v, o.leaf = .hard u v
  · obtain ⟨u,v,e⟩ := h
    have h1 : shows 2 (amp φ (fun j x => o.leaf.read 0 (p.extension i s j x)))
        (fun x => KC.I * (o.leaf.read 0 (0, p.silk i x))) := by
      rw [e]
      refine ((p.shows_hard i s).entry u v).congr_right (fun x _ => ?_)
      rw [Matrix.smul_apply, smul_eq_mul, Leaf.read]
      congr 1
      apply KC.ext
      · change re (wash (p.silk i x)) u v = _; simp
      · change im (wash (p.silk i x)) u v = _; simp
    have h := p.shows_word i s h1 o.letters
    have oe : o.order = o.letters.length + 1 := by simp [Stroke.order, e, Leaf.weight]
    rcases ho.lt_or_eq with hlt | heq
    · exact (h.order.lower (by omega)).congr_right fun x _ => by simp [top, hlt.ne]
    · have l : o.letters.length = 3 := by omega
      rw [l] at h
      refine h.congr_right (fun x _ => ?_)
      rw [top, ite_eq_left heq]
      have i4 : KC.I^3 * KC.I = 1 := by rw [← pow_succ, show 3+1 = 2*2 by rfl, pow_mul, KC.I_sq]; ring
      rw [mul_pow, mul_right_comm _ _ KC.I, i4, one_mul]
      rw [KC.ofK_mul ((freq i)^3), KC.ofK_pow]
      rfl
  · have h1 (j x) : o.leaf.read 0 (p.extension i s j x) = 0 := by
      cases e : o.leaf <;> try rfl
      exact False.elim (h ⟨_,_,e⟩)
    have h2 (x) : o.leaf.read 0 (0,p.silk i x) = 0 := by
      cases e : o.leaf <;> try rfl
      exact False.elim (h ⟨_,_,e⟩)
    refine Shows.zero.congr (fun j _ x hx => ?_) (fun x _ => by simp [top, Stroke.symbol, h2])
    have w : word D o.letters (fun _ => (0:KC)) x = 0 := by
      simpa using word.smul p.drum_framed (yard_around hx) (HolAt.const (0:KC)) o.letters 0
    simp [amp, Stroke.eval, h1, w]

/-! ## Assembling the stencil -/

section

variable {A B A₀ B₀ : Type}
  [Prices A] [Arcs A] [AddCommGroup A] [Module K A] [Cart A]
  [Prices B] [Arcs B] [AddCommGroup B] [Module K B] [Cart B]
  [Reps A A₀] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
  [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
  [Tint B A] [Hue A B] [Tint.Plus B A] [Tint.Via K B A]
  [Module KC B] [SMulCommClass K KC B] [IsScalarTower K KC B] [PriceSMul KC B]
  [Tint.Turns B A]
  {op : Charges K → (KV 4 → Potential K) → KV 4 → A} {st : Stencil A}

theorem stencil (h : st.Realizes D op) :
    shows (-4)
      (amp (fun j x => φ j (atWall x))
        (fun j x => tint (fun f => op 0 f (atWall x)) (p.pot i j)))
      (fun x => wash (freq i^3 • st.symbol D 4 (atWall x)
        (p.covector s (atWall x)) (d.booth.silk p.m i (atWall x)))) := by
  have t := Shows.sum (s := Finset.univ) fun k _ =>
    (p.shows_stroke i s _ (h.order k)).smul (Shows.fixed (p.of_velvet (h.cheap k).toVelvet)).wash
  refine (t.comp p.map_wall).congr (fun j hj x hx => ?_) (fun x hx => ?_)
  · have hz := wall_land hx
    have hw := yard_wall hz
    have a := yard_around hw
    have hp := p.hol_pot i hj hw
    have he := p.hol_extension i s hj hw
    have eq (y) (e : z y = z (atWall x)) :
        p.pot i j y = p.extension i s j y := by
      rw [p.pot_eq i s hj (yard_wall (e.trans hz)), wall_fixed (e.trans hz)]
    have key : tint (fun f => op 0 f (atWall x)) (p.pot i j) =
        tint (fun f => op 0 f (atWall x)) (p.extension i s j) := by
      have u := hp.linear (Tint.axes K (Potential KC)).toLinearMap
      have v := he.linear (Tint.axes K (Potential KC)).toLinearMap
      unfold tint
      exact congrArg₂ Tint.pack
        (h.congr a u.fst v.fst (.of_forall fun y e => congrArg re (eq y e)) 0)
        (h.congr a u.snd v.snd (.of_forall fun y e => congrArg im (eq y e)) 0)
    simp only [amp, key, h.expand_tint a he, smul_eq_mul, mul_smul, Finset.smul_sum]
  · apply Tint.ext
    · rw [Tint.re_wash]
      refine (map_sum (Tint.reAdd (Z := B)) _ _).trans ?_
      simp [Stencil.symbol, Finset.smul_sum, Tint.reAdd, Tint.re_cmul, top, silk,
        wall_fixed (wall_land hx), mul_smul]
    · rw [Tint.im_wash]
      refine (map_sum (Tint.imAdd (Z := B)) _ _).trans ?_
      simp [Tint.imAdd, Tint.im_cmul, -KC.ofK_mul]

end
end Packet

public section
omit [Zoom] in
theorem makeStress [Silk.Ward] [Clef] [Catalyst.Theory] [SpoolTheory] [Drums.FrameTheory]
    [ElemTheory] [ArcTheory] : StressTheory where
  stress p i s := by
    obtain ⟨_, h, eq⟩ := Silk.Ward.stress p.drum_framed
    refine (p.stencil i s h).congr_right (fun x hx => ?_)
    rw [eq _ (Silk.around_of_wall (wall_land hx))]
    rfl
  initial p i s := by
    obtain ⟨_, h, _⟩ := Silk.Ward.initial p.drum_framed
    exact (p.stencil i s h).order

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Cubic.Laurent.makeStress

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent
