module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps.Cuts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.PulseProps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Adia
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Strip passages with a marked launch

Caps for the spherical anchor (SB Io1.2). Here is the kind of adiabatic
passage we use (`Bridge`). Two strips with common spacelike seam; a shot
is realized in a late part, with seam joining specified interior points
(e.g., midpoints). The early end is suitable for joining a static exterior.

We prove two normalization principles. First, by advancing a bridge, we
can arrange for its marked launch as early as desired. Second, we have
control of the early end: positive finite mass (if launch occupied)
and isotropic radius tending to infinity. Both are important when we
eventually arrange a Cartesian Cauchy surface with a prescribed cylindrical
disk at one end and Schwarzschild at the other.

We construct such bridges from the adiabatic theorem. To move the seam
to the marked point, widen one of the strips in its exactly self-similar
end. See `Bridge.exists_marked`.

Then we continue cylinder disks into the strips, for the actual
construction of the anchored solution. See `Disks.Valid` for our hypotheses
on the disks, `Disks.Valid.exists_start` for the result.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped RealArith

section

open DeckStat Filter Set
open Real (exp)
open scoped Topology ContDiff FastInstances FastInstances.Normed

def sides {α : Type} (I E : α) : Side → α
  | .past => I
  | .future => E

@[simp] lemma sides_past {α : Type} (I E : α) : sides I E .past = I := rfl

@[simp] lemma sides_future {α : Type} (I E : α) : sides I E .future = E := rfl

/-- One inward cut in a normalized strip. -/
structure Cut.Inward (J : Cut) (p : Pulse) (n : ℕ) (t : ℝ) : Prop where
  cd_s : ContDiffAt ℝ n J.s t
  cd_y : ContDiffAt ℝ n J.y t
  slope : 0 < deriv J.s t
  pos : 0 < J.d p t

/-- Matching inward cuts given in normalized expressions, at one point. -/
structure Cut.Meet (J : Cut) (p : Pulse) (K : Cut) (q : Pulse) (n : ℕ) (t : ℝ) : Prop where
  left : J.Inward p n t
  right : K.Inward q n t
  forward : J.Match p.physical K q.physical t
  backward : K.Match q.physical J p.physical t

/-- Specify a launch in the self-similar stage, through radial patches
(`profile` on `window`) meeting at marks (`u` past, `v` future) with shift
`w` between self-similar times. -/
structure Marks where
  profile : Side → Radial
  window : Side → Set ℝ
  u : ℝ
  v : ℝ
  w : ℝ

def markShot (g : Shot) (u : ℝ) : Marks :=
  ⟨sides g.I g.E, sides (Iic u) (Icc g.h (g.Y - u)), u, g.Y - u, g.w u⟩

structure Bridge where
  W : Side → Strip
  cut : Side → Cut

namespace Bridge

variable (b : Bridge)

abbrev field (i : Side) := (b.W i).p.physical
abbrev atCut (i : Side) (t : ℝ) := (b.cut i).coords t
abbrev endMass (i : Side) (t : ℝ) := schwarzMass (b.field i) (b.atCut i t)

/-- The seam runs in both strips. -/
structure Runs (n : ℕ) (a : ℝ) : Prop where
  strip (i) : ∀ᶠ s in atBot, (b.W i).Good n (sides 0 a i) s
  meets (t) : (b.cut .past).Meet (b.W .past).p (b.cut .future) (b.W .future).p n t
  covers (i t) : (b.W i).covers (sides 0 a i) (b.atCut i t)
  tendsto (i) : Tendsto (b.cut i).s atBot atBot
  edge (i) : ∀ᶠ t in atBot, (b.cut i).y t = (b.W i).edge ((b.cut i).s t)

/-- A late realization. `S` is a late time threshold for each chart;
`c` is the offset for the seam parameter relative to past chart time. -/
structure Launch (a : ℝ) (g : Marks) (S c : ℝ) : Prop where
  offset {s} : S ≤ s →
    b.atCut .past (s + c) = (s, g.u) ∧ b.atCut .future (s + c) = (s - g.w, g.v)
  same (i) {s y} : S ≤ s → y ∈ g.window i →
    (b.W i).covers (sides 0 a i) (s,y) ∧ (b.W i).p.Agree (g.profile i).pulse (s,y)

namespace Runs

variable {b : Bridge} {n : ℕ} {a : ℝ} (h : b.Runs n a)
include h

lemma inward (i t) : (b.cut i).Inward (b.W i).p n t := by
  cases i
  · exact (h.meets t).left
  · exact (h.meets t).right

lemma matching (i t) :
    (b.cut i).Match (b.field i) (b.cut (other i)) (b.field (other i)) t := by
  cases i
  · exact (h.meets t).forward
  · exact (h.meets t).backward

lemma point (hn : n ≠ 0) (i t) : (b.cut i).Point (b.field i) n t := by
  have z := h.inward i t
  obtain ⟨_, g⟩ := (h.strip i).exists
  obtain ⟨p, q⟩ := (g.physical hn (h.covers i t)).self_of_nhds
  exact ⟨z.cd_s, z.cd_y, z.pos, p, q⟩

lemma early (i) :
    ∀ᶠ t in atBot, (b.W i).Good n (sides 0 a i) ((b.cut i).s t) :=
  (h.tendsto i).eventually (h.strip i)

/-! ### Mass and radius at the early end -/

lemma small (i) {D : ℝ} (d : 0 < D) :
    ∀ᶠ t in atBot, (b.field i).R (b.atCut i t) < D := by
  obtain ⟨S, g⟩ := (h.strip i).exists
  obtain ⟨_, _, _, M, e⟩ := g.early
  have lim : Tendsto (fun t => exp ((b.cut i).s t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (h.tendsto i)
  filter_upwards [(h.tendsto i).eventually (eventually_le_atBot S), h.edge i,
    lim.eventually (gt_mem_nhds (div_pos d e.big))] with t st y he
  have m : (b.cut i).y t ∈ Icc (b.W i).left ((b.W i).edge ((b.cut i).s t)) :=
    y.symm ▸ ⟨(g.width _).le, le_rfl⟩
  exact (mul_le_mul_of_nonneg_left (e.bounds st m).2.2.2.1.2 (Real.exp_pos _).le).trans_lt
    ((lt_div_iff₀ e.big).mp he)

variable (hn : n ≠ 0)
include hn

lemma antitone (i) : Antitone (b.endMass i) :=
  antitone_of_deriv_nonpos
    (fun t => (h.point hn i t).cd_mass.differentiableAt (by exact_mod_cast hn))
    (fun t => (h.point hn i t).inward hn (h.inward i t).slope)

lemma constant (i) : ∃ m, ∀ᶠ t in atBot, b.endMass i t = m := by
  have : ∀ᶠ t in atBot, HasDerivAt (b.endMass i) 0 t := by
    filter_upwards [h.early i, h.edge i] with t g y
    refine (hasDerivAt_const _ (b.endMass i t)).congr_of_eventuallyEq
      ((h.point hn i t).cd.continuousAt.eventually
        (constant_mass hn (((g.physical hn (h.covers i t)).mono fun _ => And.left).and ?_)))
    obtain ⟨_, _, _, _, e⟩ := g.early
    unfold atCut Cut.coords
    rw [y]
    exact e.endpoint.mono fun _ hz _ => by simp only [Pulse.physical, hz, mul_zero]
  obtain ⟨T, d⟩ := eventually_atBot.mp this
  refine ⟨b.endMass i T, (eventually_le_atBot T).mono fun t ht => (same_of_deriv_zero ?_).symm⟩
  rw [uIcc_of_le ht]
  exact fun x hx => d x hx.2

lemma mass (i t) : b.endMass i t = b.endMass .past t := by
  cases i
  · rfl
  · exact (h.point hn _ t).mass (h.meets t).backward (h.meets t).forward

lemma positive {t v} (y : -4 < (b.cut .past).y t)
    (f : (b.field .past).f (b.atCut .past t) v ≠ 0) :
    0 < b.endMass .past t := by
  obtain ⟨_, g⟩ := (h.strip .past).exists
  let s := (b.cut .past).s t
  have a : (b.field .past).A (s, -4) = 1 := by
    exact (g.core rfl s _ (g.left_past rfl).ge).A_eq.trans
      (Pulse.flat_A (by dsimp; norm_num))
  have e : schwarzMass (b.field .past) (s, -4) = 0 := by simp [schwarzMass, a]
  refine e.symm.trans_lt (mass_strict hn y (fun x hx => ?_) f)
  exact (g.physical hn ⟨hx.2.trans (h.covers .past t).1,
    fun l => (lt_irrefl _ l).elim⟩).self_of_nhds

end Runs

structure End (n : ℕ) (a t L m : ℝ) : Prop where
  pos : 0 < m
  outer : 20000 * m < L
  strip (i) : (b.W i).Good n (sides 0 a i) ((b.cut i).s t)
  edge (i) : (b.cut i).y t = (b.W i).edge ((b.cut i).s t)
  mass (i) : b.endMass i t = m
  isotropic (i) : (b.field i).R (b.atCut i t) = (Static.Raw.areal m L)⁻¹

open Static.Raw in
lemma Runs.exists_end {b : Bridge} {n : ℕ} {a : ℝ} (h : b.Runs n a) (hn : n ≠ 0) {t₀}
    (p : 0 < b.endMass .past t₀) (T L₀ : ℝ) :
    ∃ t < T, ∃ L > L₀, ∃ m, b.End n a t L m := by
  obtain ⟨m, e⟩ := h.constant hn .past
  have mp : 0 < m := by
    obtain ⟨t, he, ht⟩ := (e.and (eventually_le_atBot t₀)).exists
    exact he ▸ p.trans_le (h.antitone hn .past ht)
  obtain ⟨u, hu⟩ := exists_gt (max L₀ (20000 * m))
  obtain ⟨l, q⟩ := max_lt_iff.mp hu
  have up : 0 < u := by rarith [mp, q]
  have ge x (hx : 0 < x) : x ≤ areal m x :=
    le_mul_of_one_le_right hx.le (one_le_pow₀
      (le_add_of_nonneg_right (div_pos mp (mul_pos zero_lt_two hx)).le))
  have big := up.trans_le (ge u up)
  have ev : ∀ᶠ t in atBot, ∀ i,
      (b.W i).Good n (sides 0 a i) ((b.cut i).s t) ∧
      (b.cut i).y t = (b.W i).edge ((b.cut i).s t) := by
    filter_upwards [h.early .past, h.edge .past, h.early .future, h.edge .future] with t g y g' y' i
    cases i
    · exact ⟨g, y⟩
    · exact ⟨g', y'⟩
  obtain ⟨t, ht, str, he, sm⟩ := ((eventually_lt_atBot T).and
    (ev.and (e.and (h.small .past (inv_pos.mpr big))))).exists
  let v := ((b.field .past).R (b.atCut .past t))⁻¹
  have vp := (h.point hn .past t).positive.R_pos
  have lv : areal m u ≤ v := (lt_inv_comm₀ big vp).mpr sm |>.le
  have uv := (ge u up).trans lv
  obtain ⟨L, hL, eq⟩ := intermediate_value_Icc (f := areal m) uv
    (continuousOn_id.mul ((continuousOn_const.add
      (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        (fun x hx => (mul_pos zero_lt_two (up.trans_le hx.1)).ne'))).pow 2))
    ⟨lv, ge _ (up.trans_le uv)⟩
  refine ⟨_, ht, L, l.trans_le hL.1, m, mp, q.trans_le hL.1,
    fun i => (str i).1, fun i => (str i).2, fun i => (h.mass hn i t).trans he, ?_⟩
  intro i
  rw [eq, show v = _⁻¹ from rfl, inv_inv]
  cases i
  · rfl
  · exact (h.meets t).backward.area

end Bridge

/-! ## Advancing -/

def shift (d : ℝ) (z : ℝ × ℝ) := (z.1 + d, z.2)

def advance (p : Pulse) (d : ℝ) : Pulse :=
  ⟨p.q ∘ shift d, p.k ∘ shift d, p.R ∘ shift d, p.l ∘ shift d, p.P ∘ shift d,
   fun zu => p.gas (shift d zu.1, zu.2)⟩

def Cut.advance (J : Cut) (d : ℝ) : Cut := ⟨fun t => J.s t - d, J.y⟩

def Strip.advance (W : Strip) (d : ℝ) : Strip :=
  ⟨Caps.advance W.p d, W.left, fun s => W.edge (s+d)⟩

def Bridge.advance (b : Bridge) (d : ℝ) : Bridge :=
  ⟨fun i => (b.W i).advance d, fun i => (b.cut i).advance d⟩

namespace Advance

variable {d : ℝ} {p : Pulse} {z : ℝ × ℝ} {n : ℕ}

lemma cd : ContDiffAt ℝ n (shift d) z :=
  (contDiffAt_fst.add contDiffAt_const).prodMk contDiffAt_snd

lemma cont : ContinuousAt (shift d) z := (cd (n := 0)).continuousAt

lemma regular (h : p.Regular n (shift d z)) : (advance p d).Regular n z where
  cd_q := h.cd_q.comp z cd
  cd_k := h.cd_k.comp z cd
  cd_R := h.cd_R.comp z cd
  cd_gas u := by
    have hc : ContDiffAt ℝ n (fun v => (shift d v.1, v.2)) (z,u) :=
      (cd.comp _ contDiffAt_fst).prodMk contDiffAt_snd
    exact (h.cd_gas u).comp (f := fun v => (shift d v.1, v.2)) (z,u) hc
  support := h.support.imp fun _ => cont.eventually
  cd_l := h.cd_l.comp z cd
  cd_P := h.cd_P.comp z cd

private lemma diff (f : ℝ × ℝ → ℝ) :
    fderiv ℝ (f ∘ shift d) z = fderiv ℝ f (shift d z) := by
  rw [show shift d = fun z => z + (d,0) from funext fun _ =>
    Prod.ext rfl (add_zero _).symm]
  exact fderiv_comp_add_right _

lemma dy (f : ℝ × ℝ → ℝ) :
    Pulse.dy (f ∘ shift d) z = Pulse.dy f (shift d z) :=
  congrArg (· (0,1)) (diff f)

private lemma K (p : Pulse) (f : ℝ × ℝ → ℝ) :
    (advance p d).K (f ∘ shift d) z = p.K f (shift d z) :=
  by rw [Pulse.K, diff]; rfl

private lemma gas (p : Pulse) (u) :
    fderiv ℝ (advance p d).gas (z,u) = fderiv ℝ p.gas (shift d z,u) := by
  have e v : (shift d v.1, v.2) = (v : (ℝ × ℝ) × ℝ) + ((d,0),0) :=
    Prod.ext (Prod.ext rfl (add_zero _).symm) (add_zero _).symm
  rw [show (advance p d).gas = _ from funext fun v => congrArg p.gas (e v),
    fderiv_comp_add_right, ← e]

lemma solves (h : p.Solves 1 (shift d z)) : (advance p d).Solves 1 z where
  dy_q := (dy _).trans h.dy_q
  dy_k := (dy _).trans h.dy_k
  dy_R := (dy _).trans h.dy_R
  dy_l := (dy _).trans h.dy_l
  dy_P := (dy _).trans h.dy_P
  transport u := by rw [gas]; exact h.transport u
  K_R := (K _ _).trans h.K_R
  K_l := (K _ _).trans h.K_l
  K_P := (K _ _).trans h.K_P

lemma same : (advance p d).Same p z (shift d z) := ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩

lemma agrees {r : Radial} (h : p.Agree r.pulse (shift d z)) :
    (advance p d).Agree r.pulse z := by
  exact (cont.eventually h).mono fun y e => same.trans (e.trans ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩)

lemma early {W : Strip} {S l r c M : ℝ} (h : W.Early (S+d) l r c M) :
    (W.advance d).Early S l r c M where
  left_lt := h.left_lt
  gap := h.gap
  buffer := by
    obtain ⟨b,gt,low⟩ := h.buffer
    exact ⟨b,gt,fun _ hs => low _ (add_le_add_left hs d)⟩
  rate := h.rate
  big := h.big
  expansion hs := h.expansion (add_le_add_left hs d)
  low_sign hs := h.low_sign (add_le_add_left hs d)
  high_sign hs := h.high_sign (add_le_add_left hs d)
  gas hs := h.gas (add_le_add_left hs d)
  bounds {s y} hs hy := by
    have e : Pulse.dy (W.advance d).p.k (s,y) = Pulse.dy W.p.k (s+d,y) := dy _
    rw [e]
    exact h.bounds (add_le_add_left hs d) hy
  endpoint := (cont (z := (S,W.edge (S+d))) (d := d)).eventually h.endpoint

lemma strip {W : Strip} {S a : ℝ} (h : W.Good n a (S+d)) :
    (W.advance d).Good n a S where
  cd_edge := h.cd_edge.comp (contDiff_id.add contDiff_const)
  bounded := h.bounded.imp fun _ g s => g (s+d)
  width s := h.width (s+d)
  left_sign s := h.left_sign (s+d)
  edge_sign s := (deriv_comp_add_const _ d s).trans_lt (h.edge_sign _)
  left_past := h.left_past
  core ha s y hy := same.trans ((h.core ha (s+d) y hy).trans ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩)
  solves {z} c := ((cont (d := d)).eventually (h.solves (t := shift d z) c)).mono
    fun _ hz => ⟨regular hz.1, solves hz.2.1, hz.2.2.congr same⟩
  early := by
    obtain ⟨_, _, _, _, e⟩ := h.early
    exact ⟨_, _, _, _, early e⟩

variable {J K : Cut} {q : Pulse} {t : ℝ}

lemma coords (J : Cut) (d t) :
    shift d ((J.advance d).coords t) = J.coords t :=
  Prod.ext (sub_add_cancel _ _) rfl

lemma cut : (advance p d).Same p ((J.advance d).coords t) (J.coords t) :=
  (coords J d t) ▸ same

lemma slope (J : Cut) (d) : deriv (J.advance d).s = deriv J.s :=
  funext fun _ => deriv_sub_const _

lemma length (J : Cut) (p : Pulse) (d) :
    (J.advance d).d (advance p d).physical = J.d p.physical := by
  change (J.advance d).d (advance p d) = J.d p
  funext t
  rw [Cut.d, slope, cut.q_eq]
  rfl

lemma gain (J : Cut) (p : Pulse) (d t) :
    (J.advance d).gain (advance p d).physical t = J.gain p.physical t := by
  change (J.advance d).gain (advance p d) t = J.gain p t
  rw [Cut.gain, slope, cut.k_eq]
  rfl

lemma area (J : Cut) (p : Pulse) (d t) :
    (advance p d).physical.R ((J.advance d).coords t) =
      p.physical.R (J.coords t) / exp d := by
  simp only [Pulse.physical, cut.R_eq]
  change exp (_ - d) * _ = _
  rw [Real.exp_sub, div_mul_eq_mul_div]
  rfl

lemma f (J : Cut) (p : Pulse) (d t z) :
    (advance p d).physical.f ((J.advance d).coords t) z =
      exp d * p.physical.f (J.coords t) z := by
  rw [Pulse.physical_f, Pulse.physical_f, cut.f_eq, ← mul_assoc, ← Real.exp_add]
  exact congrArg (fun u => exp u * _) (neg_sub _ _)

variable (d)

lemma inward (h : J.Inward p n t) :
    (J.advance d).Inward (advance p d) n t where
  cd_s := h.cd_s.sub contDiffAt_const
  cd_y := h.cd_y
  slope := by rw [slope]; exact h.slope
  pos := h.pos.trans_eq (congrFun (length J p d) t).symm

lemma matching (h : J.Match p.physical K q.physical t) :
    (J.advance d).Match (advance p d).physical (K.advance d) (advance q d).physical t where
  d_eq := by rw [length, length, h.d_eq]
  area := by rw [area, area, h.area]
  gain := by rw [gain, gain, length, h.gain]
  expansion := by
    rw [slope, slope, length]
    simp only [Pulse.physical, cut.P_eq, cut.l_eq]
    exact h.expansion
  gas z hz := by rw [f, f, slope, slope, length, h.gas z hz]

lemma meet (h : J.Meet p K q n t) :
    (J.advance d).Meet (advance p d) (K.advance d) (advance q d) n t :=
  ⟨inward d h.left, inward d h.right, matching d h.forward, matching d h.backward⟩

variable {b : Bridge} {a : ℝ}

lemma runs (h : b.Runs n a) : (b.advance d).Runs n a where
  strip i := ((tendsto_atBot_add_const_right _ d tendsto_id).eventually (h.strip i)).mono
    fun _ => strip
  meets t := meet d (h.meets t)
  covers i t := by
    change (b.W i).covers _ (shift d (((b.cut i).advance d).coords t))
    rw [coords]
    exact h.covers i t
  tendsto i := tendsto_atBot_add_const_right _ (-d) (h.tendsto i)
  edge i := by simpa [Bridge.advance, Cut.advance, Strip.advance] using h.edge i

lemma launch {g : Marks} {S S' c} (h : b.Launch a g S c) (e : S ≤ S' + d) :
    (b.advance d).Launch a g S' (d+c) where
  offset {s} hs := by
    let f (z : ℝ × ℝ) := (z.1 - d, z.2)
    obtain ⟨l,r⟩ := h.offset (e.trans (add_le_add_left hs d))
    rw [← add_assoc]
    change f (b.atCut _ _) = _ ∧ f (b.atCut _ _) = _
    rw [l, r]
    exact ⟨Prod.ext (add_sub_cancel_right ..) rfl,
      Prod.ext (by dsimp [f]; rarith) rfl⟩
  same i _ _ hs hy := (h.same i (e.trans (add_le_add_left hs d)) hy).imp id agrees

end Advance

/-! ## Matching calculus -/

namespace Cut

variable {J K : Cut} {p q : Pulse} {t : ℝ} {n : ℕ}

/-- Verify meeting using normalized fields. -/
lemma meet (left : J.Inward p n t) (right : K.Inward q n t)
    (eq : J.d p =ᶠ[𝓝 t] K.d q)
    (g : J.gain p t + K.gain q t = deriv (J.d p) t / J.d p t)
    (r : q.R (K.coords t) = exp (J.s t - K.s t) * p.R (J.coords t))
    (l : J.d p t * q.l (K.coords t) =
      deriv J.s t * deriv K.s t * p.P (J.coords t))
    (e : deriv J.s t * deriv K.s t * q.P (K.coords t) =
      J.d p t * p.l (J.coords t))
    (f : ∀ z, 0 < z →
      q.f (K.coords t) (2 * J.d p t / (deriv J.s t * deriv K.s t * z)) =
        exp (K.s t - J.s t) * p.f (J.coords t) z) :
    J.Meet p K q n t := by
  have d := eq.eq_of_nhds
  have r' : p.physical.R (J.coords t) = q.physical.R (K.coords t) := by
    change exp (J.s t) * _ = exp (K.s t) * _
    rw [r, ← mul_assoc, ← Real.exp_add, add_sub_cancel]
  have f' z (hz : 0 < z) :
      p.physical.f (J.coords t) z =
        q.physical.f (K.coords t) (2 * J.d p t / (deriv J.s t * deriv K.s t * z)) := by
    rw [Pulse.physical_f, Pulse.physical_f, f _ hz, ← mul_assoc, ← Real.exp_add]
    congr 2
    dsimp [coords]
    rarith
  rw [mul_comm (deriv J.s t), d] at e
  refine ⟨left, right, ⟨d, r', g, l.symm, f'⟩, d.symm, r'.symm, ?_, e, ?_⟩
  · rw [add_comm, eq.deriv_eq, d] at g
    exact g
  · intro z hz
    change _ = p.physical.f _ (2 * K.d q t / _)
    rw [← d, mul_comm (deriv K.s t), f' _
      (div_pos (mul_pos zero_lt_two left.pos) (mul_pos (mul_pos left.slope right.slope) hz))]
    congr 1
    field_simp [left.pos.ne', left.slope.ne', right.slope.ne']

/-- Same shot in opposite charts along the seam. We assume a valid inward
cut in E; the corresponding I cut will then be inward automatically. -/
structure Both (J : Cut) (p : Pulse) (K : Cut) (q : Pulse) (g : Shot) (t : ℝ) : Prop where
  lo : g.c < J.y t
  hi : J.y t < g.Y - g.h
  s : J.s t = K.s t + g.w (J.y t)
  y : J.y t = g.Y - K.y t
  left : p.Same g.I.pulse (J.coords t) (J.coords t)
  right : q.Same g.E.pulse (K.coords t) (K.coords t)

namespace Both

variable {g : Shot} {lo : ℝ} (G : g.Frozen lo)

section

variable (b : J.Both p K q g t)
include b

lemma qI : p.q (J.coords t) = g.I.q (J.y t) := b.left.q_eq

include G

lemma pos : 0 < g.I.q (J.y t) := G.qI_pos _ b.lo b.hi

lemma matching : g.Match (J.y t) (K.y t) := by
  rw [show K.y t = g.Y - J.y t by rw [b.y, sub_sub_cancel]]
  exact G.matching _ b.lo b.hi

lemma qE : q.q (K.coords t) = g.I.q (J.y t) :=
  b.right.q_eq.trans (b.matching G).q

lemma k : q.k (K.coords t) = -g.I.k (J.y t) :=
  b.right.k_eq.trans (b.matching G).k

lemma area : q.R (K.coords t) = exp (J.s t - K.s t) * p.R (J.coords t) := by
  rw [b.left.R_eq, b.right.R_eq, b.s, add_sub_cancel_left]
  exact (b.matching G).R

lemma l : g.I.q (J.y t) * q.l (K.coords t) = p.P (J.coords t) := by
  rw [b.left.P_eq, b.right.l_eq]
  change _ * g.E.l (K.y t) = _
  rw [(b.matching G).l, mul_div_cancel₀ _ (b.pos G).ne']
  rfl

lemma P : q.P (K.coords t) = g.I.q (J.y t) * p.l (J.coords t) := by
  rw [b.left.l_eq, b.right.P_eq]
  change g.E.P (K.y t) = _ * g.I.l (J.y t)
  rw [Radial.P, (b.matching G).q, (b.matching G).l, mul_div_cancel₀ _ (b.pos G).ne',
    Radial.P, sub_sub_cancel]

lemma f (z) (hz : 0 < z) :
    q.f (K.coords t) (2 * g.I.q (J.y t) / z) =
      exp (K.s t - J.s t) * p.f (J.coords t) z := by
  have ke : g.E.FrozenAt (K.coords t).2 := G.frozenE (K.y t)
    (by rarith [G.lo_lt, b.hi, b.y]) (by rarith [b.y, b.lo])
  have ji : g.I.FrozenAt (J.coords t).2 := G.frozenI _ b.hi
  rw [b.left.f_eq, b.right.f_eq, ke.pulse_f, ji.pulse_f, b.s, sub_add_eq_sub_sub,
    sub_self, zero_sub]
  exact (b.matching G).f z hz

end

end Both

namespace Reunion

variable {g : Shot} (h : ∀ᶠ u in 𝓝 t, J.Both p K q g u)
include h

lemma y : J.y =ᶠ[𝓝 t] fun u => g.Y - K.y u :=
  h.mono fun _ => Both.y

lemma s : J.s =ᶠ[𝓝 t] K.s + g.w ∘ J.y :=
  h.mono fun _ => Both.s

lemma dy : deriv J.y t = -deriv K.y t :=
  (y h).deriv_eq.trans (deriv_const_sub _)

variable {lo : ℝ} (G : g.Frozen lo)
include G

section
variable (ds : DifferentiableAt ℝ K.s t) (dk : DifferentiableAt ℝ K.y t)
include ds dk

lemma slope : deriv J.y t = (deriv J.s t - deriv K.s t) * g.I.q (J.y t) := by
  have dj := (dk.const_sub _).congr_of_eventuallyEq (y h)
  have b := h.self_of_nhds
  have d := ds.hasDerivAt.add ((b.matching G).dw.comp t dj.hasDerivAt)
  rw [(s h).deriv_eq, d.deriv, add_sub_cancel_left]
  field_simp [(b.pos G).ne']

lemma length :
    J.d p t = deriv J.s t * deriv K.s t * g.I.q (J.y t) ∧ J.d p t = K.d q t := by
  have b := h.self_of_nhds
  rw [d, d, b.qI, b.qE G, ← neg_eq_iff_eq_neg.mpr (dy h), slope h G ds dk]
  constructor <;> rarith

end

lemma meet (hn : 2 ≤ n) (right : K.Inward q n t) (cw : ContDiffAt ℝ n g.w (J.y t)) :
    J.Meet p K q n t := by
  have b := h.self_of_nhds
  have n0 : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have aux : (J.d p =ᶠ[𝓝 t] fun u => deriv J.s u * deriv K.s u * g.I.q (J.y u)) ∧
      J.d p =ᶠ[𝓝 t] K.d q := by
    refine eventually_and.mp ?_
    filter_upwards [h.eventually_nhds, right.cd_s.eventually (by simp),
      right.cd_y.eventually (by simp)] with u hu cs cy
    exact length hu G (cs.differentiableAt n0) (cy.differentiableAt n0)
  obtain ⟨L, eq⟩ := aux
  have left : J.Inward p n t := by
    have cy := (contDiffAt_const.sub right.cd_y).congr_of_eventuallyEq (y h)
    have pos := right.pos.trans_eq eq.eq_of_nhds.symm
    refine ⟨(right.cd_s.add (cw.comp t cy)).congr_of_eventuallyEq (s h), cy, ?_, pos⟩
    rw [L.eq_of_nhds, mul_pos_iff_of_pos_right (b.pos G),
      mul_pos_iff_of_pos_right right.slope] at pos
    exact pos
  refine Cut.meet left right eq ?_ (b.area G) ?_ ?_ ?_
  · have le : (1 : ℕ∞ω) + 1 ≤ n := by exact_mod_cast hn
    have j := (cd_deriv left.cd_s le).differentiableAt (by decide)
    have k := (cd_deriv right.cd_s le).differentiableAt (by decide)
    have dq := (G.frozenI _ b.hi).dq.comp t (left.cd_y.differentiableAt n0).hasDerivAt
    have d := (j.hasDerivAt.mul k.hasDerivAt).mul dq
    have k₁ : p.k (J.coords t) = g.I.k (J.y t) := b.left.k_eq
    rw [(d.congr_of_eventuallyEq L).deriv, gain, gain, L.eq_of_nhds, k₁, b.k G,
      slope h G (right.cd_s.differentiableAt n0) (right.cd_y.differentiableAt n0)]
    simp only [Pi.mul_apply, Function.comp_apply]
    field_simp [left.slope.ne', right.slope.ne', (b.pos G).ne']
    rarith
  · rw [L.eq_of_nhds, mul_assoc, b.l G]
  · rw [L.eq_of_nhds, b.P G, ← mul_assoc]
  · intro z hz
    rw [L.eq_of_nhds, ← b.f G z hz]
    congr 1
    field_simp [left.slope.ne', right.slope.ne']

end Reunion

end Cut

/-! ## Building strips from adiabatic legs -/

namespace FromLeg

def Sound (n : ℕ) (p : Pulse) (z : ℝ × ℝ) :=
  p.Regular n z ∧ p.Solves 1 z ∧ p.Positive z

variable {n : ℕ}

lemma Sound.congr {p p' : Pulse} {z} (h : Sound n p z) (e : p'.Agree p z) :
    Sound n p' z :=
  ⟨h.1.congr e, h.2.1.congr e, h.2.2.congr e.same⟩

variable {l : Adia.Leg} (g : l.Good n)
include g

lemma mem {s y} (h : y ∈ Icc l.left (l.edge s)) :
    ∀ᶠ z in 𝓝 (s,y), z.2 ∈ l.seg z.1 := by
  have lo : l.left - l.margin < y := by rarith [h.1, g.margin_pos]
  have hi : y < l.edge s + l.margin := by rarith [h.2, g.margin_pos]
  filter_upwards [continuousAt_snd.eventually (lt_mem_nhds lo),
    continuousAt_snd.eventually_lt
      ((g.cd_edge.continuous.continuousAt.comp continuousAt_fst).add continuousAt_const) hi]
    with z lo hi
  exact ⟨lo.le, hi.le⟩

lemma sound {z : ℝ × ℝ} (h : z.2 ∈ Icc l.left (l.edge z.1)) :
    ∀ᶠ x in 𝓝 z, Sound n l.p x :=
  (mem g h).mono fun _ hx => ⟨g.regular _ _ hx, g.solves _ _ hx, g.positive _ _ hx⟩

lemma bounded {u} (e : ∀ᶠ s in atTop, l.edge s = u) :
    ∃ B, ∀ s, l.edge s < B := by
  obtain ⟨b, _, _, _, _, _, _, _, v⟩ := g.early
  obtain ⟨r, hr⟩ := eventually_atBot.mp v
  obtain ⟨t, ht⟩ := eventually_atTop.mp e
  obtain ⟨a, ha⟩ := (isCompact_Icc (a := r) (b := t)).exists_bound_of_continuousOn
    g.cd_edge.continuous.continuousOn
  obtain ⟨B, hB⟩ := exists_gt (max (max b u) a)
  rw [max_lt_iff, max_lt_iff] at hB
  refine ⟨B, fun s => ?_⟩
  rcases le_total s r with h|h
  · exact (hr s h).1.trans_lt hB.1.1
  rcases le_total t s with k|k
  · exact (ht s k).trans_lt hB.1.2
  exact ((le_abs_self _).trans (ha s ⟨h,k⟩)).trans_lt hB.2

lemma early (p : Pulse) (f : ℝ → ℝ)
    (e : ∀ᶠ s in atBot, f s = l.edge s)
    (a : ∀ s y, y ≤ l.edge s → p.Agree l.p (s,y)) :
    ∀ᶠ S in atBot, ∃ L H c M, (Strip.mk p l.left f).Early S L H c M := by
  obtain ⟨b, L, H, c, lL, LH, Hb, cp, h⟩ := g.early
  obtain ⟨M, mp, bound⟩ := g.bounds
  obtain ⟨T, hr⟩ := eventually_atBot.mp (h.and e)
  filter_upwards [eventually_lt_atBot T] with S hS
  have r {s} (hs : s ≤ S) := (hr s (hs.trans hS.le)).1
  have mem {s y} (hs : s ≤ S) (hy : y ∈ Icc l.left b) :
      ∀ᶠ z in 𝓝 (s,y), z.2 ∈ l.seg z.1 := mem g ((r hs).1.symm ▸ hy)
  have same {s y} (hs : s ≤ S) (hy : y ∈ Icc l.left b) :=
    a s y (hy.2.trans_eq (r hs).1.symm)
  have bb : L < b := LH.trans Hb
  have eq {s} (hs : s ≤ S) : (Strip.mk p l.left f).edge s = b :=
    (hr _ (hs.trans hS.le)).2.trans (r hs).1
  refine ⟨L, H, c, M, lL, LH, ⟨b,Hb,fun _ hs => (eq hs).ge⟩,
    cp, mp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s y hs hy
    have j : y ∈ Icc l.left b := ⟨lL.le.trans hy.1, hy.2.trans Hb.le⟩
    exact (same hs j).same.k_eq.trans_le (((r hs).2 y (mem hs j).self_of_nhds).1 hy)
  · intro s y hs hy
    have j : y ∈ Icc l.left b := ⟨hy.1, hy.2.trans bb.le⟩
    exact (same hs j).same.q_eq.trans_le (((r hs).2 y (mem hs j).self_of_nhds).2.1 hy.2)
  · intro s y hs hy
    rw [eq hs] at hy
    have j : y ∈ Icc l.left b := ⟨(lL.trans LH).le.trans hy.1, hy.2⟩
    exact (((r hs).2 y (mem hs j).self_of_nhds).2.2.1 hy.1).trans_eq
      (same hs j).same.q_eq.symm
  · intro s y u hs hy ne
    rw [eq hs] at hy
    exact ((r hs).2 y (mem hs hy).self_of_nhds).2.2.2 u
      (fun v => ne (((same hs hy).same.gas_eq u).trans v))
  · intro s y hs hy
    rw [eq hs] at hy
    have u := same hs hy
    have v := u.same
    dsimp only
    rw [v.q_eq, v.k_eq, Pulse.dy_congr u.k_eq, v.R_eq, v.l_eq, v.P_eq]
    obtain ⟨q,k,d,w,o,P,g⟩ := bound s y (mem hs hy).self_of_nhds
    exact ⟨q,k,d,w,o,P,g.congr v⟩
  · have j : b ∈ Icc l.left b := ⟨(lL.trans bb).le, le_rfl⟩
    rw [eq le_rfl]
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hS),
      continuousAt_snd.eventually (lt_mem_nhds Hb), same le_rfl j, mem le_rfl j]
      with z lz bz same mem u
    exact (same.gas_eq u).trans (by_contra fun ne =>
      bz.not_ge (((hr _ lz.le).1.2 z.2 mem).2.2.2 u ne).2)

def strip (l : Adia.Leg) : Strip := ⟨l.p,l.left,l.edge⟩

lemma past {u} (late : ∀ᶠ s in atTop, l.edge s = u)
    (left : l.left = -4) (core : ∀ s y, y ≤ -4 → l.p.Same Pulse.flat (s,y) (s,y)) :
    ∀ᶠ S in atBot, (strip l).Good n 0 S := by
  filter_upwards [early g l.p l.edge (Eventually.of_forall fun _ => rfl)
    (fun _ _ _ => Eventually.of_forall (Pulse.Same.refl _))] with S h
  refine ⟨g.cd_edge, bounded g late, g.width, g.left_sign, g.edge_sign,
    fun _ => left, fun _ s y hy => core s y (hy.trans_eq left), ?_, h⟩
  intro t ht
  rcases le_or_gt l.left t.2 with y|y
  · exact sound g ⟨y,ht.1⟩
  rw [left] at y
  have e : l.p.Agree Pulse.flat t :=
    (continuousAt_snd.eventually (gt_mem_nhds y)).mono fun _ z => core _ _ z.le
  filter_upwards [e.eventually_nhds, continuousAt_snd.eventually
    (gt_mem_nhds (y.trans (by norm_num : (-4:ℝ) < 0)))] with z u hz
  have k : Sound n Pulse.flat z := ⟨Pulse.flat_regular hz.ne n,
    Pulse.flat_solves hz.ne, Pulse.flat_positive hz⟩
  exact k.congr u

end FromLeg

/-! ## Moving the seam -/

open FromLeg

structure Passage where
  g : Shot
  A : Adia.Pair
  lo : ℝ
  u : ℝ
  b : ℝ
  S : ℝ
  T : ℝ
  f : ℝ → ℝ

namespace Passage

variable (p : Passage)

abbrev X := p.g.Y - p.u
abbrev Y := p.g.Y - p.b

/-- Move the E edge along `f`, enlarging that strip into an exactly
self-similar region. `S` is a threshold for exact behavior in I and E.
`T`, in E time, allows also I points with radial coordinate from `u` to `Y`.
-/
structure Ready (n : ℕ) : Prop extends p.A.Good n p.g p.lo p.b where
  order : 2 ≤ n
  frozen : p.g.Frozen p.lo
  cd_w {y} : p.g.c < y → y < p.g.Y - p.g.h → ContDiffAt ℝ n p.g.w y
  shot {z : ℝ × ℝ} : p.lo < z.2 → z.2 < p.g.Y - p.g.c → Sound n p.g.E.pulse z
  mark : p.g.c < p.u
  hb : p.g.h < p.b
  bx : p.b < p.X
  exactI {s} : p.S ≤ s →
    p.A.I.edge s = p.Y ∧ p.A.shift s = s - p.g.w p.Y ∧
    ∀ y ≤ p.A.I.edge s + p.A.I.margin, p.A.I.p.Same p.g.I.pulse (s,y) (s,y)
  exactE {s} : p.S ≤ s → ∀ y ∈ p.A.E.seg s, p.A.E.p.Same p.g.E.pulse (s,y) (s,y)
  le : p.S ≤ p.T
  delay : p.A.shift p.S ≤ p.T
  bound {y} : y ∈ Icc p.u p.Y → p.S ≤ p.T + p.g.w y
  cd : ContDiff ℝ n p.f
  range (s) : p.f s ∈ Icc p.b p.X
  stays {s} : s < p.T + 1 → p.f s = p.b
  arrives : ∀ᶠ s in atTop, p.f s = p.X
  slow (s) : deriv p.f s < p.g.E.q (p.f s)

lemma exists_ready [Adia.API] {g : Shot} {n N : ℕ} (hn : 2 ≤ n) (le : n + 10 ≤ N)
    (r : g.Accessible N) {u} (hl : g.c < u) (hu : u < g.Y - g.h) :
    ∃ p : Passage, p.Ready n ∧ p.g = g ∧ p.u = u := by
  obtain ⟨F, lo, r⟩ := r
  have G : g.Frozen lo := r.late 1 le_rfl ▸ r.frozen 1
  have w {y} (yl : g.c < y) (yr : y < g.Y - g.h) : ContDiffAt ℝ n g.w y :=
    ((r.final_high.w _ yl yr).comp y
      (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (by exact_mod_cast (show n ≤ N by omega))
  obtain ⟨b, ⟨A,h⟩, hb, bx⟩ := ((Adia.API.passage le r).and
    (show ∀ᶠ b in 𝓝[>] g.h, g.h < b ∧ b < g.Y-u from Ioo_mem_nhdsGT (by rarith [hu]))).exists
  obtain ⟨S, hS⟩ := eventually_atTop.mp (h.lateI.and h.lateE)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := u) (b := g.Y-b)).exists_bound_of_continuousOn
    (fun y hy => (w (hl.trans_le hy.1)
      (hy.2.trans_lt (sub_lt_sub_left hb _))).continuousAt.continuousWithinAt)
  let T := max (max S (A.shift S)) (S+M)
  have hc : ContinuousOn g.E.q (Icc b (g.Y-u)) :=
    fun x hx => (G.frozenE x (G.lo_lt.trans (hb.trans_le hx.1))
      (hx.2.trans_lt (sub_lt_sub_left hl _))).dq.continuousAt.continuousWithinAt
  obtain ⟨x, hx, min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr bx.le) hc
  obtain ⟨f,cd,range,stays,arrives,d⟩ := slow_transition (T+1) bx.le
    (G.qE_pos x (hb.trans_le hx.1) (hx.2.trans_lt (sub_lt_sub_left hl _)))
  refine ⟨⟨g,A,lo,u,b,S,T,f⟩,
    ⟨h, hn, G, w, ?_, hl, hb, bx, fun e => (hS _ e).1, fun e => (hS _ e).2,
      le_max_of_le_left (le_max_left ..), le_max_of_le_left (le_max_right ..), ?_,
      cd.of_le (WithTop.coe_le_coe.mpr le_top), range, fun e => stays _ e.le, arrives,
      fun s => (d s).trans_le (min (range s))⟩, rfl, rfl⟩
  · intro z l u
    obtain ⟨reg,k⟩ := r.final_high.pulse_E (by omega) G z l u
    exact ⟨reg.mono (by omega), k⟩
  · intro y hy
    change S ≤ T + g.w y
    rarith [(show S+M ≤ T from le_max_right ..), (abs_le.mp (hM y hy)).1]

def select (f : ℝ × ℝ → Pulse) : Pulse :=
  ⟨fun z => (f z).q z, fun z => (f z).k z, fun z => (f z).R z,
    fun z => (f z).l z, fun z => (f z).P z, fun v => (f v.1).gas v⟩

lemma select_same (f : ℝ × ℝ → Pulse) (z) : (select f).Same (f z) z z :=
  ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩

/-- Through the old E edge these are still the old fields; beyond
it, in the enlarged strip, the exact shot. -/
def wide : Pulse :=
  select fun z => if z.2 ≤ p.b + p.A.E.margin then p.A.E.p else p.g.E.pulse

def E : Strip := ⟨p.wide, p.A.E.left, p.f⟩

def K : Cut := ⟨p.A.shift, p.f ∘ p.A.shift⟩

def target (t) := p.g.Y - p.K.y t

/-- I-side path: corrections to the original edge vanish until
the seam starts moving within the exact shot. -/
def J : Cut where
  s t := t + (p.g.w (p.target t) - p.g.w p.Y)
  y t := p.A.I.edge t + (p.target t - p.Y)

def bridge : Bridge :=
  ⟨sides (strip p.A.I) p.E, sides p.J p.K⟩

lemma initial {z : ℝ × ℝ} (hz : z.2 ≤ p.b + p.A.E.margin) :
    p.wide.Same p.A.E.p z z := by
  refine (select_same _ z).trans ?_
  rw [ite_eq_left hz]
  exact Pulse.Same.refl _ _

lemma added {z : ℝ × ℝ} (hz : ¬ z.2 ≤ p.b + p.A.E.margin) :
    p.wide.Same p.g.E.pulse z z := by
  refine (select_same _ z).trans ?_
  rw [ite_eq_right hz]
  exact Pulse.Same.refl _ _

namespace Ready

variable {p} {n : ℕ} (h : p.Ready n) {t : ℝ}
include h

lemma width : p.A.E.left < p.b := h.leftE.2.trans h.hb

lemma old {z : ℝ × ℝ} (y : z.2 ≤ p.b) :
    p.wide.Agree p.A.E.p z := by
  filter_upwards [continuousAt_snd.eventually (gt_mem_nhds
    (y.trans_lt (lt_add_of_pos_right _ h.goodE.margin_pos)))] with t ht
  exact p.initial ht.le

lemma new {z : ℝ × ℝ} (s : p.S < z.1) (y : p.A.E.left ≤ z.2) :
    p.wide.Agree p.g.E.pulse z := by
  have lo : p.A.E.left - p.A.E.margin < z.2 :=
    (sub_lt_self _ h.goodE.margin_pos).trans_le y
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds s),
    continuousAt_snd.eventually (lt_mem_nhds lo)] with v hv vy
  by_cases e : v.2 ≤ p.b + p.A.E.margin
  · exact (p.initial e).trans (h.exactE hv.le _ ⟨vy.le, by rw [h.edgeE]; exact e⟩)
  exact p.added e

lemma exact_I {z : ℝ × ℝ} (s : p.S < z.1) (y : z.2 ≤ p.Y) :
    p.A.I.p.Agree p.g.I.pulse z := by
  have hi := y.trans_lt (lt_add_of_pos_right _ h.goodI.margin_pos)
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds s),
    continuousAt_snd.eventually (gt_mem_nhds hi)] with v hv vy
  exact (h.exactI hv.le).2.2 _ (by rw [(h.exactI hv.le).1]; exact vy.le)

lemma covers_I {s y} (hs : p.S < s) (hy : y ≤ p.Y) : (strip p.A.I).covers 0 (s,y) :=
  ⟨hy.trans_eq (h.exactI hs.le).1.symm, fun l => (lt_irrefl _ l).elim⟩

lemma edge_sign (s) : deriv p.f s < p.wide.q (s,p.f s) := by
  rcases lt_or_ge p.S s with g | g
  · rw [(h.new g (h.width.le.trans (h.range s).1)).same.q_eq]
    exact h.slow s
  · have e : p.f =ᶠ[𝓝 s] p.A.E.edge :=
      (eventually_lt_nhds ((g.trans h.le).trans_lt (lt_add_one _))).mono
        fun _ ht => (h.stays ht).trans (h.edgeE _).symm
    rw [e.deriv_eq, e.eq_of_nhds,
      (h.old (z := (s,p.A.E.edge s)) (h.edgeE s).le).same.q_eq]
    exact h.goodE.edge_sign s

lemma wide_sound {z : ℝ × ℝ} (lo : p.A.E.left ≤ z.2) (hi : z.2 ≤ p.f z.1) :
    ∀ᶠ x in 𝓝 z, Sound n p.wide x := by
  rcases le_or_gt z.2 p.b with l|l
  · have hz : z.2 ∈ Icc p.A.E.left (p.A.E.edge z.1) :=
      ⟨lo, l.trans_eq (h.edgeE _).symm⟩
    filter_upwards [sound h.goodE hz, (h.old l).eventually_nhds] with x g e
    exact g.congr e
  have s : p.S < z.1 := by
    by_contra! g
    exact l.not_ge (hi.trans_eq (h.stays ((g.trans h.le).trans_lt (lt_add_one _))))
  have j : z.2 ∈ Ioo p.lo (p.g.Y - p.g.c) :=
    ⟨(h.frozen.lo_lt.trans h.hb).trans l, hi.trans_lt
      ((h.range _).2.trans_lt (sub_lt_sub_left h.mark _))⟩
  filter_upwards [continuousAt_snd.eventually (isOpen_Ioo.eventually_mem j),
    (h.new s lo).eventually_nhds] with x hx e
  exact (h.shot hx.1 hx.2).congr e

lemma strip_E {a} (ha : 0 < a) : ∀ᶠ S in atBot, p.E.Good n a S := by
  have e : p.f =ᶠ[atBot] p.A.E.edge :=
    (eventually_lt_atBot _).mono fun _ ht => (h.stays ht).trans (h.edgeE _).symm
  filter_upwards [early h.goodE p.wide p.f e fun s y hy =>
    h.old (hy.trans_eq (h.edgeE _))] with S he
  refine ⟨h.cd, ⟨p.X+1, fun s => (h.range s).2.trans_lt (lt_add_one _)⟩,
    fun s => h.width.trans_le (h.range s).1, ?_, h.edge_sign,
    fun z => (ha.ne' z).elim, fun z => (ha.ne' z).elim,
    fun c => h.wide_sound (c.2 ha) c.1, he⟩
  intro s
  exact (h.old (z := (s,p.A.E.left)) h.width.le).same.q_eq.trans_lt (h.goodE.left_sign s)

lemma shift_inc (t) : 0 < deriv p.A.shift t :=
  (h.deriv_shift t).1.trans' (by norm_num)

lemma shift_mono : StrictMono p.A.shift :=
  strictMono_of_deriv_pos h.shift_inc

lemma tends_top : Tendsto p.A.shift atTop atTop :=
  h.shift_mono.monotone.tendsto_atTop_atTop fun b =>
    (h.onto b).imp fun _ e => e.ge

lemma tends_bot : Tendsto p.A.shift atBot atBot :=
  h.shift_mono.monotone.tendsto_atBot_atBot fun b =>
    (h.onto b).imp fun _ e => e.le

lemma inward (t) : p.K.Inward p.wide n t := by
  refine ⟨h.cd_shift.contDiffAt, (h.cd.comp h.cd_shift).contDiffAt, h.shift_inc t, ?_⟩
  have n0 : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := h.order; omega)
  change 0 < deriv p.A.shift t *
    (deriv p.A.shift t * p.wide.q (p.A.shift t,p.f (p.A.shift t)) -
      deriv (p.f ∘ p.A.shift) t)
  rw [deriv_comp _ (h.cd.differentiable n0 _) (h.cd_shift.differentiable n0 _),
    mul_comm (deriv p.f _), ← mul_sub]
  exact mul_pos (h.shift_inc t) (mul_pos (h.shift_inc t) (sub_pos.mpr (h.edge_sign _)))

lemma covered_E (a t) : p.E.covers a (p.K.coords t) :=
  ⟨le_rfl, fun _ => h.width.le.trans (h.range _).1⟩

/-! ### Through unchanged seam -/

lemma ky (early : p.A.shift t < p.T + 1) : p.K.y t = p.b :=
  h.stays early

lemma k_coords (early : p.A.shift t < p.T + 1) :
    p.K.coords t = p.A.onE t :=
  Prod.ext rfl ((h.ky early).trans (h.edgeE _).symm)

lemma wide_same (early : p.A.shift t < p.T + 1) :
    p.wide.Same p.A.E.p (p.K.coords t) (p.A.onE t) := by
  rw [← h.k_coords early]
  exact (h.old (h.ky early).le).same

section
variable (early : p.A.shift t < p.T + 1)
include early

lemma neigh : ∀ᶠ v in 𝓝 t, p.A.shift v < p.T + 1 :=
  h.cd_shift.continuous.continuousAt.eventually (gt_mem_nhds early)

lemma kept : p.J.coords t = p.A.onI t := by
  have tar : p.target t = p.Y := congrArg (p.g.Y - ·) (h.ky early)
  simp [J, tar, Cut.coords, Adia.Pair.onI]

lemma js : p.J.s =ᶠ[𝓝 t] id :=
  (h.neigh early).mono fun _ e => congrArg Prod.fst (h.kept e)

lemma jy : p.J.y =ᶠ[𝓝 t] p.A.I.edge :=
  (h.neigh early).mono fun _ e => congrArg Prod.snd (h.kept e)

lemma deriv_js : deriv p.J.s t = 1 :=
  (h.js early).deriv_eq.trans (deriv_id _)

lemma dj : p.J.d p.A.I.p t = p.A.d t := by
  rw [Cut.d, h.kept early, h.deriv_js early, (h.jy early).deriv_eq, one_mul, one_mul]
  rfl

lemma dk : p.K.d p.wide t = p.A.d t := by
  have e : p.K.y =ᶠ[𝓝 t] fun _ => p.b :=
    (h.neigh early).mono fun _ => h.ky
  rw [Cut.d, e.deriv_eq, deriv_const, sub_zero, ← mul_assoc, ← pow_two,
    (h.wide_same early).q_eq]
  exact (h.seam t).q

lemma covered_old : (strip p.A.I).covers 0 (p.J.coords t) := by
  rw [h.kept early]
  exact ⟨le_rfl, fun l => (lt_irrefl _ l).elim⟩

lemma meet_old : p.J.Meet p.A.I.p p.K p.wide n t := by
  have d : p.J.d p.A.I.p =ᶠ[𝓝 t] p.A.d := (h.neigh early).mono fun _ => h.dj
  have dpos : 0 < p.A.d t := sub_pos.mpr (h.goodI.edge_sign t)
  have ds := h.deriv_js early
  have c := h.kept early
  have s : p.J.s t = t := (h.js early).eq_of_nhds
  have k : p.K.s = p.A.shift := rfl
  have e := h.wide_same early
  have m := h.seam t
  refine Cut.meet
    ⟨contDiffAt_id.congr_of_eventuallyEq (h.js early),
      h.goodI.cd_edge.contDiffAt.congr_of_eventuallyEq (h.jy early),
      ds.symm ▸ one_pos, dpos.trans_eq (h.dj early).symm⟩
    (h.inward t) (d.trans ((h.neigh early).mono fun _ u => (h.dk u).symm)) ?_ ?_ ?_ ?_ ?_
  · have j : deriv p.J.s =ᶠ[𝓝 t] fun _ => 1 := (h.neigh early).mono fun _ => h.deriv_js
    rw [Cut.gain, Cut.gain, j.deriv_eq, deriv_const, ds, c, e.k_eq, k, d.deriv_eq, h.dj early]
    rarith [m.k]
  · rw [e.R_eq, s, c, k, m.R]
  · rw [e.l_eq, c, h.dj early, ds, k, m.l]
    field_simp [dpos.ne']
  · rw [c, e.P_eq, h.dj early, ds, k, m.P]
    field_simp [(h.shift_inc t).ne']
  · intro z hz
    rw [e.f_eq, h.dj early, ds, s, c, k, one_mul, m.f z hz]

end

/-! ### In exact region -/

section

variable (late : p.T < p.A.shift t)
include late

lemma location :
    p.J.y t = p.target t ∧ p.J.s t = p.A.shift t + p.g.w (p.J.y t) := by
  obtain ⟨y,s,_⟩ := h.exactI (h.shift_mono.lt_iff_lt.mp (h.delay.trans_lt late)).le
  simp only [J, y, s, add_sub_cancel, and_self, sub_add_eq_add_sub, add_sub_assoc]

lemma radial : p.J.y t ∈ Icc p.u p.Y := by
  have r := h.range (p.A.shift t)
  rw [(h.location late).1]
  exact ⟨le_sub_comm.mp r.2, sub_le_sub_left r.1 _⟩

lemma late_I : p.S < p.J.s t := by
  rw [(h.location late).2]
  exact (h.bound (h.radial late)).trans_lt (by gcongr)

lemma both : p.J.Both p.A.I.p p.K p.wide p.g t :=
  ⟨h.mark.trans_le (h.radial late).1,
    (h.radial late).2.trans_lt (sub_lt_sub_left h.hb _),
    (h.location late).2, (h.location late).1,
    (h.exact_I (h.late_I late) (h.radial late).2).same,
    (h.new (h.le.trans_lt late) (h.width.le.trans (h.range _).1)).same⟩

lemma covered_new : (strip p.A.I).covers 0 (p.J.coords t) :=
  h.covers_I (h.late_I late) (h.radial late).2

lemma meet_new : p.J.Meet p.A.I.p p.K p.wide n t :=
  Cut.Reunion.meet
    ((h.cd_shift.continuous.continuousAt.eventually (lt_mem_nhds late)).mono fun _ => h.both)
    h.frozen h.order (h.inward t) (h.cd_w (h.both late).lo (h.both late).hi)

end

lemma runs {a} (ha : 0 < a) : p.bridge.Runs n a := by
  have split t : p.A.shift t < p.T + 1 ∨ p.T < p.A.shift t :=
    (lt_or_ge _ _).imp_right ((lt_add_one _).trans_le)
  have ev := h.tends_bot.eventually (eventually_lt_atBot (p.T+1))
  constructor
  · intro i
    cases i
    · exact past h.goodI (h.lateI.mono fun _ => And.left) h.leftI h.core
    · exact h.strip_E ha
  · intro t
    exact (split t).elim h.meet_old h.meet_new
  · intro i t
    cases i
    · exact (split t).elim h.covered_old h.covered_new
    · exact h.covered_E a t
  · intro i
    cases i
    · exact tendsto_id.congr' (ev.mono fun _ e => (h.js e).eq_of_nhds.symm)
    · exact h.tends_bot
  · intro i
    cases i
    · change ∀ᶠ t in atBot, p.J.y t = p.A.I.edge (p.J.s t)
      filter_upwards [ev] with t e
      rw [(h.js e).eq_of_nhds, (h.jy e).eq_of_nhds, id_eq]
    · exact Eventually.of_forall fun _ => rfl

lemma launch (a) : ∃ S c, p.bridge.Launch a (markShot p.g p.u) S c := by
  let c := p.g.w p.Y - p.g.w p.u
  have ev : ∀ᶠ s in atTop,
      p.J.coords (s+c) = (s,p.u) ∧ p.K.coords (s+c) = (s-p.g.w p.u,p.X) := by
    have g : ∀ᶠ t in atTop, p.T < p.A.shift t ∧ p.K.y t = p.X :=
      h.tends_top.eventually ((eventually_gt_atTop p.T).and h.arrives)
    filter_upwards [(tendsto_atTop_add_const_right _ c tendsto_id).eventually
      (h.lateI.and g)] with s hs
    obtain ⟨⟨-,shift,-⟩, late, y⟩ := hs
    have s' : p.A.shift (s+c) = s - p.g.w p.u := by
      dsimp only [c, id_eq] at shift ⊢
      rarith [shift]
    change p.T < p.A.shift (s+c) at late
    change p.K.y (s+c) = _ at y
    have u : p.J.y (s+c) = p.u := by
      rw [(h.location late).1, target, y, sub_sub_cancel]
    have j : p.J.s (s+c) = s := by rw [(h.location late).2, s', u, sub_add_cancel]
    exact ⟨Prod.ext j u, Prod.ext s' y⟩
  obtain ⟨S, e⟩ := eventually_atTop.mp (ev.and ((eventually_gt_atTop p.S).and h.arrives))
  refine ⟨S, c, fun hs => (e _ hs).1, ?_⟩
  rintro (_|_) s y hs hy
  · change y ≤ _ at hy
    have l := (e s hs).2.1
    have r : y ≤ p.Y := hy.trans (lt_sub_comm.mp h.bx).le
    exact ⟨h.covers_I l r, h.exact_I l r⟩
  · obtain ⟨l,r⟩ := (e s hs).2
    have k := h.leftE.2.le.trans hy.1
    exact ⟨⟨hy.2.trans_eq r.symm, fun _ => k⟩, h.new l k⟩

end Ready

end Passage

/-- Produce an adiabatic bridge with marked launch. -/
theorem Bridge.exists_marked [Adia.API] {g : Shot} {n N : ℕ} (hn : 2 ≤ n) (le : n + 10 ≤ N)
    (r : g.Accessible N) {u} (hl : g.c < u) (hu : u < g.Y - g.h)
    {a} (ha : 0 < a) :
    ∃ (b : Bridge) (S c : ℝ), b.Runs n a ∧ b.Launch a (markShot g u) S c := by
  obtain ⟨p, h, rfl, rfl⟩ := Passage.exists_ready hn le r hl hu
  obtain ⟨_, _, launch⟩ := h.launch a
  exact ⟨_, _, _, h.runs ha, launch⟩

end

/-!
# Continuing the disks from the cylinder into the adiabatic strips

For SB Io1.2. Here we isolate what we need geometrically from the cylinder:
disks that merge along the launch slice and can be seen in the radial shot.
From this we construct the inner portions of both caps (the strips and cuts
in them). We choose a marked adiabatic bridge with an exact-shot portion
long enough to contain both disks. We then continue them along the seam into
a very early end, ending where the cap radius parameter matches the
isotropic radius.

See `Disks.Valid` for the hypotheses on the cylinder and
`Disks.Valid.exists_start` for this construction.
-/

open scoped VacuumCollapse.Extensions.Matrix

open Bichar DeckStat Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise FastInstances
  FastInstances.Elementwise

sb_fix_matrix

structure Disks extends Marks where
  B : ℝ
  a : ℝ
  τ : ℝ
  cut : Side → Cut
  P : Side → Panel
  c : Side → ℝ

namespace Disks

variable (d : Disks)

def pulse (i : Side) : Pulse := (d.profile i).pulse

def model : Pair := ⟨d.B, d.a, 0, 0, fun i => ⟨d.pulse i, 0, 0⟩, d.cut⟩

abbrev left := d.model.left
abbrev pat := d.model.pat
abbrev D := d.model.D

def disk (i : Side) := Icc (d.left i) (5 * d.D)

structure Valid (n : ℕ) (zone : Set (V 4)) (g : Met) (b : Glow) : Prop where
  order : 2 ≤ n
  large : 2 < d.B
  radius : d.a ∈ Ico 0 d.B
  upright : d.pat.Upright g
  display : d.model.Display n zone g b d.P d.c
  cd_s (i) {t} : t ∈ d.disk i → ContDiffAt ℝ n (d.cut i).s t
  cd_y (i) {t} : t ∈ d.disk i → 0 < t → ContDiffAt ℝ n (d.cut i).y t
  patch (i) {t} : t ∈ d.disk i → 0 < t → (d.cut i).y t ∈ d.window i
  neg (i) : d.left i = 0 → deriv (d.cut i).s 0 < 0
  center (i) : d.left i = 0 →
    ∀ᶠ z in 𝓝 (0, 0), z.1 < z.2 → (d.cut i).coreY z.1 z.2 ∈ d.window i
  core (i) : d.left i = 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ),
    (d.cut i).y t = (d.cut i).coreY (-t) t
  mem : d.u ∈ d.window .past
  over : -4 < d.u
  bright : ∃ z, 0 < z ∧ (d.profile .past).f d.u z ≠ 0
  merge {t} : 2*d.B < t →
    (d.cut .past).coords t = (d.τ - Real.log t, d.u) ∧
    (d.cut .future).coords t = (d.τ - Real.log t - d.w, d.v)

lemma left_sides (i) : d.left i = sides 0 d.a i := by cases i <;> rfl

variable {d} {n : ℕ} {zone : Set (V 4)} {g : Met} {b : Glow}

namespace Valid
open SmoothBranching.Extensions Sphere.Extensions
variable (h : d.Valid n zone g b)
include h

lemma good : d.pat.Good :=
  ⟨one_pos, by change |(0 : ℝ)| < _*1; norm_num,
    by simpa only [pat, model, Pair.pat, mul_one] using h.large⟩

lemma D_pos : 0 < d.D :=
  mul_pos (by norm_num) (zero_lt_two.trans h.large)

lemma largeD : 2 * d.B < d.D := by
  change _ < 3 * d.B
  rarith [h.large]

lemma left_nonneg (i) : 0 ≤ d.left i := by
  cases i
  · exact le_rfl
  · exact h.radius.1

lemma left_lt (i) : d.left i < d.D := by
  cases i
  · exact h.D_pos
  · exact h.radius.2.trans ((by rarith [h.large] : d.B < 2 * d.B).trans h.largeD)

lemma wide : d.D < 5 * d.D := by rarith [h.D_pos]

lemma outer (i) : 5*d.D ∈ d.disk i :=
  right_mem_Icc.mpr ((h.left_lt i).trans h.wide).le

/-- The disks are spacelike by uprightness, hence also spacelike
in the radial charts. -/
lemma pos (i) {t} (ht : t ∈ d.disk i) (tp : 0 < t) :
    0 < (d.cut i).d (d.pulse i) t := by
  let J := d.cut i
  let u : SO := 1
  let X (r : ℝ) := tx 0 (r • u.ang)
  let v := pack4 (deriv J.s t) (deriv J.y t) 0
  have eq : ∀ᶠ r in 𝓝 t, (d.P i).atFrame (J.coords r) u = i.chart d.pat (X r) :=
    (h.display.slice i ht tp).mono fun _ k => k _ u.rad_ang
  have shows := (h.display.shows i ht tp).self_of_nhds
  have V := shows.view u
  change View (g ((d.P i).atFrame (J.coords t) u)) ((d.P i).frame (J.coords t) u)
    ((d.pulse i).q (J.coords t)) _ _ at V
  rw [eq.self_of_nhds] at V
  have dv : jacmat (i.chart d.pat) (X t) *ᵥ tx 0 u.ang =
      (d.P i).frame (J.coords t) u *ᵥ v := by
    have n0 : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := h.order; omega)
    have q : HasDerivAt (fun r => center4 (J.coords r)) v t :=
      ((h.cd_s i ht).differentiableAt n0).hasDerivAt.pack4
        ((h.cd_y i ht tp).differentiableAt n0).hasDerivAt (hasDerivAt_const ..)
    have a := ((shows.regular u).map.differentiableAt n0).hasFDerivAt.comp_hasDerivAt t q
    have q' : HasDerivAt X (tx 0 u.ang) t := (hasDerivAt_const ..).tx (by
      simpa using (hasDerivAt_id' t).smul_const u.ang)
    rw [Panel.frame, jacmat_mulVec, jacmat_mulVec]
    refine (((i.cd_chart h.good).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t q').unique
      (a.congr_of_eventuallyEq ?_)
    exact eq.mono fun _ e => e.symm.trans (Panel.map_center4 ..).symm
  have tr := i.transfer h.good V.sliced
    (h.upright _ (i.chart_ne h.good _) (i.chart_mem h.good _))
  have ne : tx 0 u.ang ≠ 0 := by
    intro e
    have := congrArg (fun z : SmoothBranching.V 4 => rad (sp z)) e
    simp [u.rad_ang] at this
  have p := tr.chart.bil_pos (by simp) ne
  rw [Side.metric, Coord.pullback, bil_pull, dv, V.toFrameEq.bil_mulVec] at p
  have l := (mul_pos_iff_of_pos_left V.pos).mp p
  rw [bil_baseMat, zero_dotProduct] at l
  change 0 < J.d (d.pulse i) t
  rw [Cut.d]
  rarith [l]

lemma slope_ne (i) {t} (ht : t ∈ d.disk i) :
    deriv (d.cut i).s t ≠ 0 := by
  rcases ((h.left_nonneg i).trans ht.1).eq_or_lt with e | p
  · subst t
    exact (h.neg i (ht.1.antisymm (h.left_nonneg i))).ne
  intro e
  have k := h.pos i ht p
  rw [Cut.d, e, zero_mul] at k
  exact lt_irrefl _ k

lemma slope (i) {t} (ht : t ∈ d.disk i) : deriv (d.cut i).s t < 0 := by
  have slope : HasDerivAt (d.cut i).s (-(5*d.D)⁻¹) (5*d.D) := by
    have log := (Real.hasDerivAt_log (h.D_pos.trans h.wide).ne').const_sub d.τ
    have ev := eventually_gt_nhds (h.largeD.trans h.wide)
    cases i
    · exact log.congr_of_eventuallyEq (ev.mono fun _ e => congrArg Prod.fst (h.merge e).1)
    · exact (log.sub_const _).congr_of_eventuallyEq
        (ev.mono fun _ e => congrArg Prod.fst (h.merge e).2)
  have k : ContinuousOn (deriv (d.cut i).s) (Icc t (5*d.D)) := fun x hx =>
    (cd_deriv (m := 1) (h.cd_s i ⟨ht.1.trans hx.1,hx.2⟩)
      (by exact_mod_cast h.order)).continuousAt.continuousWithinAt
  by_contra! z
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc' ht.2 k
    ⟨slope.deriv.trans_le (neg_nonpos.mpr (inv_nonneg.mpr (h.D_pos.trans h.wide).le)),z⟩
  exact h.slope_ne i ⟨ht.1.trans hx.1,hx.2⟩ e

lemma bound : ∃ S, ∀ i t, t ∈ d.disk i → S < (d.cut i).s t := by
  have ev (i) : ∀ᶠ S in atBot, ∀ t ∈ d.disk i, S < (d.cut i).s t := by
    obtain ⟨_,_,m⟩ := isCompact_Icc.exists_isMinOn ⟨_,h.outer i⟩
      (fun _ ht => (h.cd_s i ht).continuousAt.continuousWithinAt)
    exact (eventually_lt_atBot _).mono fun _ l _ ht => l.trans_le (m ht)
  obtain ⟨S,j,k⟩ := ((ev .past).and (ev .future)).exists
  exact ⟨S, fun i => by cases i; exact j; exact k⟩

end Valid

end Disks

lemma Pair.Shows.transfer {n zone g b i P t} {p q : Pair}
    (h : p.Shows n zone g b i P t)
    (e : (q.W i).p.Same (p.W i).p t t) :
    q.Shows n zone g b i P t := by
  have y : (q.field i).q t = (p.field i).q t := e.q_eq
  have f : (q.field i).f t = (p.field i).f t := by
    funext z
    rw [Pair.field, Pair.field, Pulse.physical_f, Pulse.physical_f, e.f_eq]
  have r : (q.field i).R t = (p.field i).R t := congrArg (_ * ·) e.R_eq
  refine ⟨h.regular, h.mem, ?_, ?_⟩
  · rw [y, r]
    exact h.view
  · rw [y, f]
    exact h.arc

namespace Disks

structure Fit (d : Disks) (n : ℕ) (zone : Set (V 4)) (g : Met) (b : Glow)
    (w : Bridge) (S k : ℝ) : Prop extends d.Valid n zone g b where
  runs : w.Runs n d.a
  launch : w.Launch d.a d.toMarks S k
  lower (i) {t} : t ∈ d.disk i → S < (d.cut i).s t

variable {d : Disks} {n : ℕ} {zone : Set (V 4)} {g : Met} {b : Glow}

namespace Fit

variable {w : Bridge} {S k : ℝ}
variable (h : d.Fit n zone g b w S k)
include h

lemma agrees (i) {t} (ht : t ∈ d.disk i) (pos : 0 < t) :
    (w.W i).covers (d.left i) ((d.cut i).coords t) ∧
    (w.W i).p.Agree (d.pulse i) ((d.cut i).coords t) := by
  rw [d.left_sides]
  exact h.launch.same i (h.lower i ht).le (h.patch i ht pos)

/-- At the marked launch in the past strip there is gas. -/
lemma occupied (s) (hs : S ≤ s) : ∃ z, 0 < z ∧ (w.field .past).f (s,d.u) z ≠ 0 := by
  have e := (h.launch.same .past hs h.mem).2.same
  obtain ⟨z,p,f⟩ := h.bright
  refine ⟨z,p,?_⟩
  rw [Bridge.field, Pulse.physical_f, e.f_eq]
  refine mul_ne_zero (Real.exp_pos _).ne' ?_
  rw [Pulse.f, ite_eq_left p, ← Radial.f_eq_pulse_gas _ _ p]
  exact f

lemma mass : 0 < w.endMass .past (S+k) := by
  obtain ⟨z,_,f⟩ := h.occupied S le_rfl
  rw [← (h.launch.offset le_rfl).1] at f
  refine h.runs.positive (by have := h.order; omega) ?_ f
  exact h.over.trans_eq (congrArg Prod.snd (h.launch.offset le_rfl).1.symm)

end Fit

structure Run (d : Disks) where
  w : Bridge
  S : ℝ
  k : ℝ
  L : ℝ
  m : ℝ
  label : ℝ → ℝ

namespace Run

/-- The label increases in the inward direction. -/
def outward (r : d.Run) (t) := -r.label t

structure Ready (r : d.Run) (n : ℕ) (zone : Set (V 4)) (g : Met) (b : Glow) : Prop
    extends d.Fit n zone g b r.w r.S r.k where
  far : 5*d.D < r.L
  tip : r.w.End n d.a (r.label r.L) r.L r.m
  eq {t} : t ≤ 5*d.D → r.label =ᶠ[𝓝 t] fun x => (d.cut .past).s x + r.k
  increasing {t} : t ∈ Icc d.D r.L → Increasing n r.outward t

lemma exists_ready {w : Bridge} {S k : ℝ} (h : d.Fit n zone g b w S k) :
    ∃ r : d.Run, r.Ready n zone g b := by
  let f x := -((d.cut .past).s x + k)
  have n0 : n ≠ 0 := by have := h.order; omega
  obtain ⟨t,tx,L,Lx,m,e⟩ := h.runs.exists_end n0 h.mass (-f (5*d.D)) (5*d.D)
  let j x := x - (L+t)
  have jL : j L = -t := by unfold j; rarith
  have a {x} (hx : x ∈ d.disk .past) : Increasing n f x :=
    ⟨((h.cd_s _ hx).add contDiffAt_const).neg,
      by unfold f; rw [deriv.fun_neg, deriv_add_const, neg_pos]; exact h.slope _ hx⟩
  have l : Increasing n j L :=
    ⟨contDiffAt_id.sub contDiffAt_const, by unfold j; rw [deriv_sub_const, deriv_id'']; exact one_pos⟩
  obtain ⟨v, left, right, mid⟩ := Increasing.interpolate n0 Lx (a (h.outer _)) l
    (by rw [jL]; rarith [tx])
  refine ⟨⟨w,S,k,L,m,fun x => -v x⟩, h,Lx,?_,?_,?_⟩
  · change w.End n d.a (-v L) L m
    rwa [(right L le_rfl).eq_of_nhds, jL, neg_neg]
  · intro x hx
    exact (left _ hx).mono fun _ ex => (neg_eq_iff_eq_neg.mpr ex)
  · intro x hx
    change Increasing n (fun x => - -v x) x
    simp only [neg_neg]
    rcases le_total (5*d.D) x with p|p
    · exact mid _ ⟨p,hx.2⟩
    · exact (a ⟨(h.left_lt _).le.trans hx.1,p⟩).congr (left _ p)

/-- From cylinder disk over to seam. -/
def cut (r : d.Run) (i : Side) : Cut where
  s t := if t < d.D then (d.cut i).s t else (r.w.cut i).s (r.label t)
  y t := if t < d.D then (d.cut i).y t else (r.w.cut i).y (r.label t)

def pair (r : d.Run) : Pair := ⟨d.B, d.a, r.L, r.m, r.w.W, r.cut⟩

lemma left (r : d.Run) (i) : r.pair.left i = d.left i := by cases i <;> rfl

lemma coords (r : d.Run) (i t) : (r.cut i).coords t =
    if t < d.D then (d.cut i).coords t else r.w.atCut i (r.label t) := by
  simp only [cut, Cut.coords, Bridge.atCut]
  split <;> rfl

namespace Ready

variable {r : d.Run} (h : r.Ready n zone g b)
include h

lemma overlap (i) {t} (l : d.D ≤ t) (u : t ≤ 5*d.D) :
    ∀ᶠ x in 𝓝 t, (d.cut i).coords x = r.w.atCut i (r.label x) := by
  have t0 : t ∈ d.disk .past := ⟨(h.left_lt _).le.trans l, u⟩
  filter_upwards [h.eq u, eventually_gt_nhds (h.largeD.trans_le l),
    (h.cd_s _ t0).continuousAt.eventually (lt_mem_nhds (h.lower _ t0))]
    with x eq hx x0
  obtain ⟨j,k⟩ := h.merge hx
  have s : (d.cut .past).s x = d.τ - Real.log x := congrArg Prod.fst j
  obtain ⟨p,q⟩ := h.launch.offset (x0.trans_eq s).le
  rw [eq,s]
  cases i
  · exact j.trans p.symm
  · exact k.trans q.symm

lemma same (i) {t} (ht : t ≤ 5*d.D) : (r.cut i).coords =ᶠ[𝓝 t] (d.cut i).coords := by
  rcases lt_or_ge t d.D with l|l
  · exact (eventually_lt_nhds l).mono fun _ hx => by rw [coords, ite_eq_left hx]
  · exact (h.overlap i l ht).mono fun _ e => by rw [coords, e, ite_self]

lemma along (i) {t} (ht : d.D ≤ t) : (r.cut i).Along (r.w.cut i) r.label t := by
  have e : ∀ᶠ x in 𝓝 t, (r.cut i).coords x = r.w.atCut i (r.label x) := by
    rcases ht.eq_or_lt with e|l
    · subst t
      filter_upwards [h.overlap i le_rfl h.wide.le] with x e
      rw [coords, e, ite_self]
    · exact (eventually_gt_nhds l).mono fun _ hx => by rw [coords, ite_eq_right hx.not_gt]
  exact ⟨e.mono fun _ => congrArg Prod.fst, e.mono fun _ => congrArg Prod.snd⟩

omit h in
lemma falling {t} (x : Increasing n r.outward t) :
    ContDiffAt ℝ n r.label t ∧ deriv r.label t < 0 :=
  ⟨by simpa [outward] using x.cd.neg, by
    have p := x.pos
    unfold outward at p
    rwa [deriv.fun_neg, neg_pos] at p⟩

lemma n0 : n ≠ 0 := by have := h.order; omega

lemma points (i) {t} (ht : t ∈ Icc (d.left i) r.L) :
    ContDiffAt ℝ n (r.cut i).s t ∧ deriv (r.cut i).s t < 0 ∧
    (0 < t → ContDiffAt ℝ n (r.cut i).y t ∧ 0 < (r.cut i).d (r.w.W i).p t ∧
      (r.w.W i).covers (d.left i) ((r.cut i).coords t)) := by
  rcases le_total d.D t with l|l
  · obtain ⟨cd,neg⟩ := falling (h.increasing ⟨l,ht.2⟩)
    have a := h.along i l
    have p := h.runs.point h.n0 i (r.label t)
    have x := a.point p cd h.order neg.ne
    refine ⟨x.cd_s, ?_, fun _ => ⟨x.cd_y, x.pos, ?_⟩⟩
    · rw [a.slope p cd h.order]
      exact mul_neg_of_pos_of_neg (h.runs.inward _ _).slope neg
    · rw [a.coords, d.left_sides]
      exact h.runs.covers _ _
  have j : t ∈ d.disk i := ⟨ht.1,l.trans h.wide.le⟩
  have s := h.same i j.2
  have es : (r.cut i).s =ᶠ[𝓝 t] (d.cut i).s := s.mono fun _ => congrArg Prod.fst
  have ey : (r.cut i).y =ᶠ[𝓝 t] (d.cut i).y := s.mono fun _ => congrArg Prod.snd
  refine ⟨(h.cd_s i j).congr_of_eventuallyEq es, es.deriv_eq.trans_lt (h.slope i j), fun p => ?_⟩
  obtain ⟨c,e⟩ := h.agrees i j p
  rw [Cut.d, es.deriv_eq, ey.deriv_eq, s.eq_of_nhds, e.same.q_eq]
  exact ⟨(h.cd_y i j p).congr_of_eventuallyEq ey, h.pos i j p, c⟩

lemma gap : d.D < r.L := h.wide.trans h.far

lemma end_s (i) : (r.pair.cut i).s r.pair.L = (r.w.cut i).s (r.label r.L) :=
  (h.along i h.gap.le).s.eq_of_nhds

lemma end_coords (i) : r.pair.tip i = r.w.atCut i (r.label r.L) :=
  (h.along i h.gap.le).coords

lemma cut_good (i) : (r.cut i).Good (r.w.W i) n (d.left i) r.L where
  nonneg := h.left_nonneg i
  gap := (h.left_lt i).trans h.gap
  cd_s j := (h.points i j).1
  cd_y j p := ((h.points i j).2.2 p).1
  neg j := (h.points i j).2.1
  pos j p := ((h.points i j).2.2 p).2.1
  covers j p := ((h.points i j).2.2 p).2.2
  center e := by
    filter_upwards [h.core i e, Ioo_mem_nhdsGT h.D_pos] with t c ht
    simpa [cut,Cut.coreY,Cut.ret,ht.2,(neg_neg_of_pos ht.1).trans h.D_pos] using c
  edge := by
    have a := h.along i h.gap.le
    rw [a.y.eq_of_nhds, a.s.eq_of_nhds]
    exact h.tip.edge i

lemma inner : r.pair.Inner n where
  large := h.large
  radius := h.radius
  mass := h.tip.pos
  wide := h.far
  outer := h.tip.outer
  strip i := by
    rw [h.end_s,left,d.left_sides]
    exact h.tip.strip i
  good i := by rw [left]; exact h.cut_good i
  isotropic i := by rw [h.end_coords]; exact h.tip.isotropic i
  mass_eq i := by rw [h.end_coords]; exact h.tip.mass i
  seam i _ ht := by
    filter_upwards [(h.increasing ht).eventually h.n0, (h.along i ht.1).eventually,
      (h.along (other i) ht.1).eventually] with u x a b
    obtain ⟨cd,neg⟩ := falling x
    exact a.matching (h.runs.point h.n0 _ _) cd h.order neg.ne b
      (h.runs.point h.n0 _ _) (h.runs.matching _ _)

lemma display_pair : r.pair.Display n zone g b d.P d.c where
  slice i t ht pos := by
    rw [left] at ht
    filter_upwards [h.display.slice i ht pos, h.same i ht.2] with u k e
    change ∀ θ, _ → (d.P i).point ((r.cut i).coords u) θ = _
    rw [e]
    exact k
  shows i t ht pos := by
    rw [left] at ht
    have eq : (r.pair.cut i).coords t = _ := (h.same i ht.2).eq_of_nhds
    rw [eq]
    filter_upwards [h.display.shows i ht pos, (h.agrees i ht pos).2] with u k e
    exact k.transfer e
  pos := h.display.pos
  axis i e := h.display.axis i ((r.left i).symm.trans e)
  center i e := by
    rw [left] at e
    have o : (0 : ℝ) ∈ d.disk i := ⟨e.le,(h.D_pos.trans h.wide).le⟩
    have low := (h.cd_s _ o).continuousAt.eventually (lt_mem_nhds (h.lower _ o))
    filter_upwards [h.display.center i e, h.center i e, continuousAt_snd.eventually low,
      continuousAt_snd.eventually (gt_mem_nhds h.D_pos)]
      with z old y l z' zu
    have ss : (r.pair.cut i).s z.2 = (d.cut i).s z.2 := ite_eq_left z'
    have yy : (r.pair.cut i).coreY z.1 z.2 = (d.cut i).coreY z.1 z.2 := by
      simp [Cut.coreY, Cut.ret, pair, cut, z', zu.trans z']
    rw [ss,yy]
    exact ⟨(old zu).1.transfer (h.launch.same i l.le (y zu)).2.same, (old zu).2⟩

lemma starts : r.pair.Starts n zone g b where
  toInner := h.inner
  upright := h.upright
  display := ⟨_,_,h.display_pair⟩
  bright := by
    obtain ⟨t, tl, tu⟩ := exists_between
      (show 3*d.D < 3.5*d.D by norm_num; rarith [h.D_pos])
    have lt : d.D < t := by rarith [tl, h.D_pos]
    have gt : t ≤ 5*d.D := by norm_num at tu; rarith [tu, h.D_pos]
    have y : (d.cut .past).y t = d.u := congrArg Prod.snd (h.merge (h.largeD.trans lt)).1
    obtain ⟨z,p,f⟩ := h.occupied _ (h.lower .past ⟨(h.D_pos.trans lt).le,gt⟩).le
    rw [← y] at f
    refine ⟨t, z, ⟨tl,tu⟩, p, ?_⟩
    have eq : (r.pair.cut .past).coords t = _ := (h.same _ gt).eq_of_nhds
    rw [eq]
    exact f

end Ready

end Run

theorem Valid.exists_start (h : d.Valid n zone g b)
    (r : ∃ (w : Bridge) (S k : ℝ), w.Runs n d.a ∧ w.Launch d.a d.toMarks S k) :
    ∃ p : Pair, p.Starts n zone g b ∧ p.B = d.B ∧ p.a = d.a := by
  obtain ⟨S,low⟩ := h.bound
  obtain ⟨w,T,k,r,l⟩ := r
  have f : d.Fit n zone g b (w.advance (T-S)) S (T-S+k) :=
    ⟨h,Advance.runs _ r,Advance.launch _ l (by rw [add_sub_cancel]),fun i => low i _⟩
  obtain ⟨_,t⟩ := Run.exists_ready f
  exact ⟨_,t.starts,rfl,rfl⟩

end Disks

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps
