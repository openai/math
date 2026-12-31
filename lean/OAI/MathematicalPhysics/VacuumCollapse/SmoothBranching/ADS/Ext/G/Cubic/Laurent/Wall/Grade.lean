module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.Stress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.MerTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.Wall.Variation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoPorchTheory

/-!
# Wall grade of a packet

We apply the boosted order bootstrap, inductively on word length,
at a fixed wall site. A step treats all splits of a fixed interaction
(e.g., leaf 0 and leaf 2, with four leg combinations). These have
different normal frequencies, and we have Cauchy data for their sum.
Lower length words determine the sources.

The phase used to rebase at the site doesn't depend on the split;
it adds under composition. Thus for the full interaction we don't
take phase zero even on the soft sector, but also there use the sum
of the three leaf phases. This makes rebasing compatible with all
products and sums involved.

Provides `GradeTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.Wall

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped Extensions.Matrix

open ZoomCalc
open scoped Matrix FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastAdd ZoomCalc.Fast.Table ZoomCalc.Fast

/-! ## Interactions and splits -/

inductive Part
  | one (i : Fin 3)
  | two (i : Fin 3)
  | all

namespace Part

abbrev Full := Option (Fin 3 × Bool)

def Split : Part → Type
  | .one .. => Bool
  | .two .. => Bool × Bool
  | .all => Full

instance : (c : Part) → Fintype c.Split
  | .one .. => inferInstanceAs (Fintype Bool)
  | .two .. => inferInstanceAs (Fintype (Bool × Bool))
  | .all => inferInstanceAs (Fintype Full)

def word : (c : Part) → c.Split → Word
  | .one i => .leg i
  | .two i => fun (s, t) => .pair i s t
  | .all => fun
    | some (i, s) => .mixed i s
    | none => .soft

def len : Part → ℕ
  | .one .. => 1
  | .two .. => 2
  | .all => 3

def get : Word → Part
  | .leg i _ => .one i
  | .pair i .. => .two i
  | .mixed .. | .soft => .all

theorem spec : ∀ (c : Part) (d : c.Split),
    get (c.word d) = c ∧ (c.word d).len = c.len
  | .one _, _ => ⟨rfl, rfl⟩
  | .two _, _ => ⟨rfl, rfl⟩
  | .all, none | .all, some _ => ⟨rfl, rfl⟩

theorem cover : ∀ w, ∃ c : Part, ∃ d, c.word d = w
  | .leg i s => ⟨.one i, s, rfl⟩
  | .pair i s t => ⟨.two i, (s, t), rfl⟩
  | .mixed i s => ⟨.all, some (i, s), rfl⟩
  | .soft => ⟨.all, none, rfl⟩

end Part

namespace Site

variable [Zoom] {d : Day} (s : Site d) (p : Packet d)

/-! ## Rebasing cues -/

def leaf (i : Fin 3) : Cue :=
  fun j => KC.wave (-p.legPhase i true j s.x)

def cue : Part → Cue
  | .one i => s.leaf p i
  | .two i => s.leaf p (i+1) * s.leaf p (i+2)
  | .all => s.leaf p 0 * s.leaf p 1 * s.leaf p 2

theorem cue_assoc (i : Fin 3) :
    s.cue p (.one i) * s.cue p (.two i) = s.cue p .all := by
  let f := s.leaf p
  fin_cases i
  · exact (mul_assoc (f 0) (f 1) (f 2)).symm
  · exact (mul_assoc (f 1) (f 2) (f 0)).symm.trans
      ((mul_comm _ _).trans (mul_assoc ..).symm)
  · exact mul_comm (f 2) (f 0 * f 1)

section
variable [Catalyst.Theory] {j : K}

theorem cue_all :
    s.cue p .all j = KC.wave (-p.total true s.x) := by
  rw [← p.sum_legPhase true j, Fin.sum_univ_three]
  simp only [neg_add, KC.wave_add]
  rfl

variable [Clef]

theorem cue_hard (w : Word) (hw : w ≠ .soft) (hj : j ∈ p.S.set) :
    s.cue p (Part.get w) j = KC.wave (-p.phase w j s.x) := by
  cases w with
  | leg i b =>
    change _ = KC.wave (-p.legPhase i b j s.x)
    rw [p.pitch.wall_leg hj s.wall i b true]; rfl
  | pair i b b' =>
    rw [p.wall_pair hj s.wall i b b' true true]
    unfold Packet.phase Word.phase
    rw [neg_add, KC.wave_add]
    rfl
  | mixed i b =>
    rw [p.wall_mixed hj s.wall i b true]
    exact s.cue_all p
  | soft => contradiction
end

/-! ## Aperture test

If a hard field can contribute in the zoom, then its window hits
the site (variation of q is small compared with pitch). At the site
both legs have the same q, and switching pencils is also cheap.
So we're either in aperture on both legs, or all hard fields are zero.
-/

theorem yard : s.x ∈ Yard := yard_wall s.wall

theorem ice : s.x ∈ p.ice.s := p.yard_le.1 s.yard

theorem zoom_mem [SpoolTheory] [Catalyst.Theory] {j ξ}
    (hj : j ∈ p.S.set) (hξ : ξ ∈ lensMesh.s) :
    zoom p.S s.x j ξ ∈ Yard :=
  p.wideYard.zoom_mem s.yard hj hξ

def Bright :=
  ∀ b, d.booth.Opal p.m.chord (3/4) (p.pen.q b s.x)

section
open AxK

theorem q_same (b b') :
    p.pen.q b s.x = p.pen.q b' s.x := by
  have hw : srad s.x = K.pi / 2 := (sub_eq_zero.mp s.wall).symm
  have e := (p.sound.fleet.score p.tilt).wall
  exact congrFun ((sub_eq_zero.mp (e b s.x hw)).trans
    (sub_eq_zero.mp (e b' s.x hw)).symm) 0

variable [PorchTheory]

local notation "δ" => (1/100:ℝ)

theorem q_high {j ξ} (hj : j ∈ p.S.set) (hξ : ξ ∈ lensMesh.s) (b) :
    High 0 (d.pencil.q b (zoom p.S s.x j ξ) - p.pen.q b s.x) := by
  have h : zoom p.S s.x j ξ ∈ disc δ s.x := by
    rw [zoom, disc, Set.mem_ofPred_eq, add_sub_cancel_left]
    have u : Price 0 (p.S.a j ^ 2) := ((p.S.a_price hj).price.pow 2).mono (by norm_num)
    exact (u.smul_high (lens_high hξ)).mono (zero_add _).ge
  have e := (s.sound.ground.report.chart .flat b).discQ s.x (by norm_num) h
  have v := (p.sound.fleet.near p.tilt).Q b s.x
  rw [← sub_sub_sub_cancel_right _ _ (d.pencil.q b s.x)]
  exact ((High.apply e 0).mono (by norm_num)).sub ((v.apply 0).high (by norm_num))

variable [Bell.WindowTheory]

theorem bright {j ξ} (hj : j ∈ p.S.set) (hξ : ξ ∈ lensMesh.s)
    (w : Word) (hw : w ≠ .soft) (h : p.lit w (zoom p.S s.x j ξ)) :
    s.Bright p := by
  obtain ⟨b, hb⟩ : w.legs.Nonempty := by cases w <;> simp_all [Word.legs]
  have g := p.sound.ground
  have win := Bell.WindowTheory.rules g.ticks
  intro c
  rw [s.q_same p c b]
  refine (win.opal_stable _ _ ?_).mp (win.opal_mono (by norm_num) (h b hb))
  rw [div_eq_mul_inv]
  exact ((s.q_high p hj hξ b).mul_price g.frugal.pitch).mono (zero_add _).ge

/-- Derivative of ray phase in the normal direction on a window. -/
def hit (b : Bool) := p.pen.dq b s.x ⬝ᵥ (-dr s.x)

variable [SpoolTheory] [Catalyst.Theory]

theorem jump (h : s.Bright p) : s.hit p true ≠ s.hit p false := by
  have g := p.sound.ground
  have win := Bell.WindowTheory.rules g.ticks
  have close (b) : d.booth.Close d.ret (p.pen.q b s.x) := by
    have e := win.opal_near (d' := 1) (by norm_num) (h b)
    exact win.close ((win.ring.mp p.slot.chord).1) e (by linarith [p.ret_mem.2])
  have dom := ice_disc_dom g.ticks g.frugal p.ret_mem (s.ice p) p.ret_mem.2 (a := s.x)
    (by simp [disc])
  have r := g.report.cross dom (close true) (close false)
  rw [Ne, ← sub_eq_zero, hit, hit, ← sub_dotProduct, dotProduct_neg,
    neg_eq_zero, dotProduct_comm]
  exact r.jump.ne_zero

end

/-! ## Gaps between splits -/

theorem abs_lambda : Function.Injective (fun i => |lambda i|) := by
  have e : 1 < K.sqrt 2 := by
    nlinarith [K.sq_sqrt (by norm_num : (0:K) ≤ 2), K.sqrt_nonneg 2]
  have h : 0 < K.sqrt 2 := zero_lt_one.trans e
  apply StrictMono.injective
  rw [Fin.strictMono_iff_lt_succ]
  intro i; fin_cases i
  · change |(1:K)| < |K.sqrt 2|
    rwa [abs_one, abs_of_pos h]
  · change |K.sqrt 2| < |-(1 + K.sqrt 2)|
    rw [abs_of_pos h, abs_neg, abs_of_pos (add_pos zero_lt_one h)]
    exact lt_add_of_pos_left _ zero_lt_one

theorem two_gap {X Y : K} {f : Bool → K} (hx : X ≠ 0) (hy : Y ≠ 0)
    (ne : |X| ≠ |Y|) (hf : Function.Injective f) :
    Function.Injective (fun st : Bool × Bool => X * f st.1 + Y * f st.2) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ (h : X * f a + Y * f b = X * f a' + Y * f b')
  by_cases ha : a = a'
  · subst a'
    exact Prod.ext rfl (hf (mul_left_cancel₀ hy (add_left_cancel h)))
  by_cases hb : b = b'
  · subst b'
    exact Prod.ext (hf (mul_left_cancel₀ hx (add_right_cancel h))) rfl
  have flip (c c' : Bool) (hc : c ≠ c') : |f c - f c'| = |f true - f false| := by
    cases c <;> cases c' <;> try contradiction
    · exact abs_sub_comm ..
    · rfl
  have e : X * (f a - f a') = Y * (f b' - f b) := by
    rw [mul_sub, mul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm ..))
  have k := congrArg abs e
  rw [abs_mul, abs_mul, flip a a' ha, flip b' b (Ne.symm hb)] at k
  exact absurd (mul_right_cancel₀ (abs_ne_zero.mpr (sub_ne_zero.mpr
    (hf.ne (by decide)))) k) ne

section
variable [Catalyst.Theory]

theorem lambda_ne (i) : lambda i ≠ 0 :=
  (Catalyst.Theory.triad.lambda_price i).ne_zero

def allFreq (f : Bool → K) : Part.Full → K
  | none => 0
  | some (i, b) => lambda i * (f b - f (!b))

theorem all_gap {f : Bool → K} (hf : Function.Injective f) :
    Function.Injective (allFreq f) := by
  have d (b) : f b - f (!b) ≠ 0 := sub_ne_zero.mpr (hf.ne (by cases b <;> decide))
  have nz (i b) := mul_ne_zero (lambda_ne i) (d b)
  rintro (_ | ⟨i, a⟩) (_ | ⟨j, b⟩) h
  · rfl
  · exact absurd h.symm (nz _ _)
  · exact absurd h (nz _ _)
  · have r (c) : |f c - f (!c)| = |f true - f false| := by
      cases c; exact abs_sub_comm ..; rfl
    rw [allFreq, allFreq] at h
    have e := congrArg abs h
    rw [abs_mul, abs_mul, r a, r b] at e
    obtain rfl := abs_lambda (mul_right_cancel₀ (abs_ne_zero.mpr (d true)) e)
    have k := mul_left_cancel₀ (lambda_ne i) h
    have : a = b := by
      apply hf
      cases a <;> cases b <;> simp at k ⊢ <;> linarith only [k]
    rw [this]

def hits (f : Bool → K) : (c : Part) → c.Split → K
  | .one i => fun b => lambda i * f b
  | .two i => fun (a, b) => lambda (i+1) * f a + lambda (i+2) * f b
  | .all => allFreq f

theorem hits_gap {f : Bool → K} (ne : f true ≠ f false) (c : Part) :
    Function.Injective (hits f c) := by
  have h : Function.Injective f := by
    rintro (_|_) (_|_) e
    · rfl
    · exact absurd e ne.symm
    · exact absurd e ne
    · rfl
  cases c with
  | one i => exact fun _ _ v => h (mul_left_cancel₀ (lambda_ne i) v)
  | two i =>
    exact two_gap (lambda_ne _) (lambda_ne _)
      (abs_lambda.ne (fun e => (by decide : (1:Fin 3) ≠ 2) (add_left_cancel e))) h
  | all => exact all_gap h

variable [Clef] [ArcTheory] [SpoolTheory]

open AxK
theorem hits_eq (h : s.Bright p) (c : Part) (a : c.Split) :
    difZ (p.principal (c.word a)) s.x (-dr s.x) = hits (s.hit p) c a := by
  have e (i b) : HasDifZ (p.A i b) s.x (-dr s.x) (lambda i * s.hit p b) := by
    rw [hit, ← p.dA i b (s.ice p) (h b)]
    exact ((p.fringe_A i b).holAt p.wideIce.cozy (s.ice p)).hasDifZ _
  cases c with
  | one i => exact (e i a).difZ
  | two i => exact ((e _ a.1).add (e _ a.2)).difZ
  | all =>
    rw [p.principal_fold]
    rcases a with _ | ⟨i, b⟩
    · exact difZ_const ..
    · change _ = lambda i * (_ - _)
      rw [mul_sub]
      exact ((e i b).sub (e i (!b))).difZ

end

def alive (c : Part) : Set c.Split :=
  {a | s.Bright p ∨ c.word a = .soft}

open AxK in
def freq (c : Part) (a : c.Split) : KC :=
  s.pitch (p.principal (c.word a)) (-dr s.x)

theorem bright_twins {p q : Packet d} (h : p.Twins q) :
    s.Bright p ↔ s.Bright q := by
  unfold Bright
  rw [h.chord, h.pen]

omit [Zoom] in
theorem both_soft {c : Part} {a b : c.Split}
    (ha : c.word a = .soft) (hb : c.word b = .soft) : a = b := by
  cases c
  · contradiction
  · contradiction
  · cases a <;> cases b <;> first | rfl | contradiction

theorem gap [Clef] [ArcTheory] [SpoolTheory] [Catalyst.Theory] [Bell.WindowTheory]
    [PorchTheory] (c : Part) :
    Set.InjOn (s.freq p c) (s.alive p c) := by
  intro a ha b hb eqn
  by_cases h : s.Bright p
  · apply hits_gap (s.jump p h) c
    rw [← s.hits_eq p h, ← s.hits_eq p h]
    have nz : (K.pi : KC) ≠ 0 := by exact_mod_cast K.pi_pos.ne'
    exact KC.ofK_injective (mul_left_cancel₀
      (mul_ne_zero KC.I_ne_zero (mul_ne_zero (by norm_num) nz)) eqn)
  · exact both_soft (ha.resolve_left h) (hb.resolve_left h)

/-! ## Boundary data -/

def u (w : Word) (j : K) : FieldC := (p.reply w j).y

def m (w : Word) (j : K) := (p.reply w j).m

theorem clean [SpoolTheory] [Catalyst.Theory] (w : Word) :
    s.Clean p.S (u p w) :=
  fun _ hj _ hξ => p.hol_y hj w (s.zoom_mem p hj hξ)

def v : Part → K → FieldC
  | .one i => fun j x => tint (d.seed.drum.slope x) (p.τ i j (atWall x))
  | _ => fun _ _ => 0

theorem collapse (c : Part) (j) (hj : j ∈ p.S.set) (x) (hx : z x = 0) :
    ∑ a, Cache.traceZ (u p (c.word a) j) x = (0, v p c j x) := by
  have h := p.book j hj
  cases c with
  | one i =>
    simp only [v, wall_fixed hx, Packet.τ, tint, Tint.re_pack, Tint.im_pack]
    change ∑ a : Bool, _ = _
    rw [Fintype.sum_bool]
    exact (h.first i).collapse _ hx
  | two i =>
    change ∑ a : Bool × Bool, _ = _
    rw [Fintype.sum_prod_type]
    exact h.collapsePair i _ hx
  | all =>
    change ∑ a : Option (Fin 3 × Bool), _ = _
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    exact h.collapse _ hx

section

variable [Drums.FrameTheory]

/-- Target Neumann coefficient. -/
def target : Part → FieldC
  | .one i => fun ξ => s.send 0 ξ
      (KC.wave (difZ (fun x => p.A i true (atWall x)) s.x ξ) •
        Tint.wash (p.hook i true (atWall s.x)))
  | _ => fun _ => 0

theorem target_twins {p q : Packet d} (h : p.Twins q) (c : Part) :
    s.target p c = s.target q c := by
  cases c with
  | one i => rw [target, target, h.A, h.hook]
  | two | all => rfl

theorem data [StressTheory] [Drums.Theory] [Clef] [ArcTheory] [ElemTheory]
    [SpoolTheory] [Catalyst.Theory] (c : Part) :
    Shows p.S lensMesh.pad (2 * c.len)
      (s.momentum p.S (s.cue p c) (v p c)) (s.target p c) := by
  cases c with
  | one i =>
    have g := (p.phase_tempo_yard (.leg i true)).comp p.map_wall
    change Tempo _ _ (fun j x => p.legPhase i true j (atWall x)) _ at g
    have e := (StressTheory.stress p i true).lens_rebase p.wideYard s.yard g
    unfold rebase at e
    -- Only in the input, replace the phase at atWall s.x.
    rw [target, v]
    refine s.momentum_stress (e.congr_left ?_)
    intro j hj ξ hξ
    simp only [wall_fixed s.wall]
    rfl
  | two | all => exact s.momentum_zero ..

end

/-! ## Sources

The same sums of variations are used for raw fields at samples
and for the boosted leading coefficients.
-/

section

variable (B : Word → Word → Readout KC)
  (T : Word → Word → Word → Readout KC)

def triple (σ : Fin 3 → Bool) :=
  T (.leg 0 (σ 0)) (.leg 1 (σ 1)) (.leg 2 (σ 2)) +
    ∑ i, B (.leg i (σ i)) (.pair i (σ (i+1)) (σ (i+2)))

def source : Word → Readout KC
  | .leg .. => 0
  | .pair i b c => B (.leg (i+1) b) (.leg (i+2) c)
  | .mixed i b => triple B T (Probe.Triad.split i b)
  | .soft => ∑ b, triple B T (fun _ => b)

end

def B (j x a b) := raw2 d x (u p a j) (u p b j)
def T (j x a b c) := raw3 d x (u p a j) (u p b j) (u p c j)

def forcing (w : Word) (j : K) : Score :=
  fun x => source (B p j x) (T p j x) w

theorem forced (w : Word) {j x} (hj : j ∈ p.S.set) (hx : x ∈ Yard) :
    raw1 d x (u p w j) + forcing p w j x = (0, m p w j x) := by
  have h := p.rows hj w
  refine Prod.ext (Eq.trans ?_ (h.wave x hx)) (Eq.trans ?_ (h.fabric x hx))
  all_goals
    cases w <;>
      simp only [forcing, source, triple, add_zero, Prod.fst_add, Prod.snd_add,
        Prod.fst_sum, Prod.snd_sum] <;> rfl

variable [Drums.FrameTheory]

abbrev Cast := Word → FieldC

abbrev Got (w : Word) :=
  s.Shot p.S (2 * w.len) (s.cue p (Part.get w)) (u p w)

def bil (A : Cast) (ξ a b) := s.signal2 (A a) (A b) ξ
def tri (A : Cast) (ξ a b c) := s.signal3 (A a) (A b) (A c) ξ

def script (A : Cast) (w : Word) : Score :=
  fun ξ => source (s.bil A ξ) (s.tri A ξ) w

section

variable [Catalyst.Theory] [SpoolTheory] [ArcTheory] [Drums.Theory] (A : Cast)

theorem reads_triple (got : ∀ a : Word, a.len < 3 → s.Got p a (A a)) (σ) :
    s.Read p.S 6 (s.cue p .all)
      (fun j x => triple (B p j x) (T p j x) σ)
      (fun ξ => triple (s.bil A ξ) (s.tri A ξ) σ) := by
  have h (i) := got (.leg i (σ i)) (by simp [Word.len])
  have k (i) := got (.pair i (σ (i+1)) (σ (i+2))) (by simp [Word.len])
  apply Read.add
  · exact s.read3 (s.clean p _) (h 0) (s.clean p _) (h 1) (s.clean p _) (h 2)
  · refine Read.sum ?_
    intro i
    rw [← s.cue_assoc p i]
    exact s.read2 (s.clean p _) (h i) (s.clean p _) (k i)

theorem reads (w : Word) (got : ∀ a : Word, a.len < w.len → s.Got p a (A a)) :
    s.Read p.S (2 * w.len) (s.cue p (Part.get w)) (forcing p w) (s.script A w) := by
  cases w with
  | leg => exact Read.zero
  | pair i b c =>
    exact s.read2
      (s.clean p _) (got (.leg (i+1) b) (by simp [Word.len]))
      (s.clean p _) (got (.leg (i+2) c) (by simp [Word.len]))
  | mixed i b => exact s.reads_triple p A got (Probe.Triad.split i b)
  | soft =>
    unfold script forcing
    simp only [source]
    refine Read.sum ?_
    exact fun b => s.reads_triple p A got (fun _ => b)

end

/-! ## Trials -/

variable [Catalyst.Theory] [SpoolTheory] [ArcTheory] [Clef] [ElemTheory] [MerTheory]

theorem stages (w : Word) :
    (∃ n, Order p.S lensMesh.pad n (s.boosted p.S (s.cue p (Part.get w)) (u p w))) ∧
    ∀ n a, s.Shot p.S n (s.cue p (Part.get w)) (u p w) a → ∀ v,
      Tone lensMesh.s v (s.pitch (p.principal w) v) a := by
  have h : Sings p.S p.yard.pad (-100) (p.phase w) (u p w) := p.mer.sings_y w
  have r := s.spectrum (s.cue p (Part.get w))
    p.wideYard s.yard (p.phase_tempo_yard w) h
  refine And.imp (fun a => ⟨_, a⟩) id (r ?_)
  by_cases hw : w = .soft
  · subst w
    exact ⟨KC.wave (-p.total true s.x), fun _ _ => (s.cue_all p).trans
      (by simp [Packet.phase, Word.phase])⟩
  · exact ⟨1, fun _ hj => by rw [mul_one, s.cue_hard p w hw hj]⟩

variable [Bell.WindowTheory] [PorchTheory] [Drums.Theory] [StressTheory]

theorem trial (A : Cast) (c : Part)
    (got : ∀ w : Word, w.len < c.len → s.Got p w (A w)) :
    s.Trial p.S (2 * c.len) (s.alive p c) (s.freq p c)
      (s.script A ∘ c.word) (s.target p c)
      (s.cue p c) (u p ∘ c.word) (m p ∘ c.word) where
  gap := s.gap p c
  clean i := s.clean p (c.word i)
  start := by
    choose l hl using fun i => (s.stages p (c.word i)).1
    obtain ⟨k, hk⟩ := (Set.finite_range l).bddBelow
    refine ⟨k, fun i => ?_⟩
    have h := (hl i).mono (hk (Set.mem_range_self i))
    rw [(c.spec i).1] at h
    exact h
  tone i := by
    have h := (s.stages p (c.word i)).2
    rw [(c.spec i).1] at h
    exact fun n a e => h n a e _
  dead i hi j hj ξ hξ := by
    refine congrArg Prod.fst (p.dark_wall hj (w := c.word i) (s.zoom_mem p hj hξ) ?_)
    intro h
    exact hi (.inl (s.bright p hj hξ _ (fun e => hi (.inr e)) h))
  source i := by
    have r := s.reads p A (c.word i)
    rw [(c.spec i).2, (c.spec i).1] at r
    exact ⟨_, r got, fun _ hj _ hξ => forced p _ hj (s.zoom_mem p hj hξ)⟩
  data := ⟨_, s.data p c, collapse p c⟩

/-! ## Simultaneous induction for twins -/

def Metric (w : Word) :=
  Shows p.S lensMesh.pad (2 * w.len) (fun j ξ =>
    s.cue p (Part.get w) j • m p w j (zoom p.S s.x j ξ))

def Done (w : Word) :=
  ∃ a g, ∀ q, p.Twins q → s.Got q w a ∧ s.Metric q w g

theorem step (c : Part) (i : c.Split)
    (ih : ∀ w : Word, w.len < c.len → s.Done p w) :
    s.Done p (c.word i) := by
  have short (w : Word) : ∃ a, ∀ q, p.Twins q → w.len < c.len → s.Got q w a := by
    by_cases hw : w.len < c.len
    · obtain ⟨a, _, h⟩ := ih w hw
      exact ⟨a, fun q t _ => (h q t).1⟩
    · exact ⟨0, fun _ _ h => (hw h).elim⟩
  choose A hA using short
  have tr (q) (hq : p.Twins q) := s.trial q A c (fun w => hA w q hq)
  obtain ⟨a, h⟩ := (tr p ⟨rfl, rfl, rfl, rfl⟩).exists_limit
  refine ⟨a i, fun ξ => (s.signal1 (a i) ξ + s.script A (c.word i) ξ).2, ?_⟩
  intro q hq
  unfold Got Metric
  rw [(c.spec i).1, (c.spec i).2]
  refine (tr q hq).attains ?_ i
  rw [← s.target_twins hq]
  unfold alive freq
  rw [← s.bright_twins hq, ← hq.principal]
  exact h

theorem done (w : Word) : s.Done p w := by
  induction h : w.len using Nat.strong_induction_on generalizing w with
  | h n ih =>
    obtain ⟨c, i, rfl⟩ := Part.cover w
    rw [(c.spec i).2] at h
    subst n
    exact s.step p c i (fun w hw => ih _ hw w rfl)

/-! ## Returning to packet phases -/

theorem same (w : Word) (hw : w ≠ .soft) :
    ∃ g, ∀ q, p.Twins q →
      Shows q.S lensMesh.pad (2 * w.len) (rebase q.S s.x (q.phase w) (m q w)) g := by
  obtain ⟨_, g, h⟩ := s.done p w
  refine ⟨g, fun q hq => Shows.congr_left (h q hq).2 ?_⟩
  intro j hj ξ _
  rw [s.cue_hard q w hw hj]
  rfl

theorem grade (w : Word) :
    Grade p.S s.x (2 * w.len) (p.phase w) (m p w) := by
  have ht : p.Twins p := ⟨rfl, rfl, rfl, rfl⟩
  by_cases hw : w ≠ .soft
  · obtain ⟨_, h⟩ := s.same p w hw
    exact (h p ht).order
  obtain rfl := not_ne_iff.mp hw
  obtain ⟨_, _, h⟩ := s.done p .soft
  have e := (Order.const (KC.wave (p.total true s.x))).smul (Shows.order (h p ht).2)
  rw [zero_add] at e
  apply e.congr
  intro j hj ξ _
  rw [Part.get, s.cue_all, smul_smul, ← KC.wave_add, add_neg_cancel]
  simp [rebase, Packet.phase, Word.phase]

end Site

public section

theorem makeGrade [Catalyst.Theory] [SpoolTheory] [ArcTheory] [ElemTheory]
    [Bell.WindowTheory] [PorchTheory] [Drums.Theory] [Drums.FrameTheory]
    [Clef] [StressTheory] [MerTheory] : GradeTheory where
  metric p _ hx := Site.grade ⟨_, hx, p.sound, p.drum_framed⟩ p
  same p _ hx := Site.same ⟨_, hx, p.sound, p.drum_framed⟩ p

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Cubic.Laurent.Wall.makeGrade

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.Wall
