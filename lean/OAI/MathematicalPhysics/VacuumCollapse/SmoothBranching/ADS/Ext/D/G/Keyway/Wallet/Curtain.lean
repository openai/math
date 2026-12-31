module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Wallet.Send

/-!
# Curtains

Two kinds of cutting:

* in depth, to discrete stages. Needed for the physical solve;
* to a global signal using plugged gates. This limits the support of
  emitted instructions.

In particular the depth trimming preserves deck agreements and
active weather regularity even though the cabin is not a box.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Wallet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Head Geo DSL Lyre Grade Grade.Therapy
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] [Camera] [Flute] [E.Size]

variable {i : Issue} {o : Clinic i} {t : Order o}

variable (w : Wallet t)

section
omit [Request] [Design] [Forecast] [Camera] [Flute] [E.Size]

/-- Liftability through a plugged gate. We needn't extend the second
factor outside the active signal. -/
theorem plug_real {X R : Type} [Reps X R] {f : X → K} {g : X → KC} {p}
    (hf : Lifts f) (hg : LiftsOn g {x | f x ≠ 0}) (b : ∀ x, f x ≠ 0 → Price p (g x)) :
    Lifts (fun x => f x • g x) := by
  refine LiftsOn.limit fun r => ?_
  let m := mon (r-p)
  have mpos : 0 < m := mon_pos _
  let u x := f x - min (max (f x) (-m)) m
  have uz (x) (h : |f x| < m) : u x = 0 := by
    obtain ⟨l,h⟩ := abs_lt.mp h
    dsimp only [u]
    rw [max_eq_left l.le,min_eq_left h.le,sub_self]
  have hu : Lifts u :=
    .sub hf (.min (.max hf (.const _)) (.const _))
  refine ⟨fun x => u x • g x, ?_, fun x _ => ?_⟩
  · refine LiftsOn.glue₂ (DetectOn.neK hf (.const 0))
      (DetectOn.lt hf.abs (.const m)) ?_ ?_ ?_
    · intro x _
      by_cases h : f x = 0
      · right; rwa [h,abs_zero]
      · exact .inl h
    · exact (hu.mono (Set.subset_univ _)).smul (hg.mono fun _ h => h.2)
    · exact (LiftsOn.const 0).congr fun x h => by rw [uz x h.2, zero_smul]
  · by_cases h : f x = 0
    · dsimp only
      rw [uz x (by rwa [h,abs_zero]),h,sub_self]
      exact Price.zero
    · rw [← sub_smul]
      have em : |u x - f x| ≤ m := by
        dsimp only [u]
        rw [sub_right_comm,sub_self,zero_sub,abs_neg]
        exact abs_le.mpr ⟨le_min (le_max_right _ _) (by linarith),min_le_right _ _⟩
      simpa only [sub_add_cancel] using (Price.of_mon em).smul (b x h)

theorem plug {X R : Type} [Reps X R] {f g : X → KC} {p}
    (hf : Lifts f) (hg : LiftsOn g {x | f x ≠ 0}) (b : ∀ x, f x ≠ 0 → Price p (g x)) :
    Lifts (fun x => f x * g x) := by
  have r (x) : (f x).re ≠ 0 → f x ≠ 0 := fun h e => h (by simp [e])
  have c (x) : (f x).im ≠ 0 → f x ≠ 0 := fun h e => h (by simp [e])
  have l := plug_real hf.re (hg.mono (fun _ => r _)) (fun x h => b x (r x h))
  have k := plug_real hf.im (hg.mono (fun _ => c _)) (fun x h => b x (c x h))
  refine (l.add (k.mul (.const KC.I))).congr fun x _ => ?_
  dsimp only
  rw [KC.smul_def,KC.smul_def,mul_right_comm _ _ KC.I,← add_mul,KC.re_add_im]

end

structure Long : Prop extends w.Awake where
  cabin : w.RailsLong

def pull (T h : K) (a) := K.smoothTransition ((w.depth a - T) / h)

variable {w}

namespace Long

variable (r : w.Long)
include r

theorem low {a} (x : w.Cabin a) :
    Low (Wx.kappa i.y (w.depth a)) (w.depth a) := by
  rcases (Wx.kappa_le i.y (w.depth a)).eq_or_lt with e|h
  · have f : Fuzzy w.dia (w.depth a) :=
      x.floor.trans_left (by linarith only [r.cabin.diameter.1])
    rw [e]
    exact f.low r.cabin.diameter.1.le r.cabin.diameter.2
  exact Wx.low_kappa _ h

theorem lower {A a} (u : w.Wake w.Cabin A a) {v} (hv : v ∈ delta) :
    Fuzzy (w.depth (a 0)) (w.depth (a v)) :=
  (Fuzzy.refl _).perturb_right (r.low (u.all zero_mem_delta))
    ((r.cabin.carries u).drift hv)

theorem pull_lifts (T h) : Lifts (w.pull T h) := by
  unfold pull
  simp only [div_eq_mul_inv]
  exact ((r.level.sub (.const _)).mul (.const _)).smoothTransition

theorem fabric_pull [ElemTheory] {T h : K} (hh : 0 < h)
    {c : ℝ} (hc : 0 < c) (e : K.real c * (T+h) ≤ h) :
    w.Fabric w.Cabin (fun x => w.pull T h (seat x)) where
  lift := (r.pull_lifts T h).comp (seat_lifts.mono (Set.subset_univ _)) (fun _ _ => trivial)
  deck _ p x _ := congrArg (fun d => K.smoothTransition ((d-T)/h)) (p.depth x.pane)
  calm {A a} u := by
    change Arc (fun v => w.pull T h (a v))
    by_cases d : ∀ v ∈ delta, T + h ≤ w.depth (a v)
    · exact (Arc.const 1).congr (fun v hv => (K.smoothTransition.one_of_one_le
        ((le_div_iff₀ hh).mpr (by linarith only [d v hv]))).symm)
    push Not at d
    obtain ⟨v,hv,d⟩ := d
    have b := u.all zero_mem_delta
    have cp : 0 < K.real c := (map_zero _).symm.trans_lt (K.real_strictMono hc)
    have l := ((r.lower u hv).trans_right d.le).mul_left cp.le
    have m := (ExactPrice.real hc.ne').low.mul (r.low b)
    rw [zero_add] at m
    have mh := (l.trans_right e).low (mul_nonneg cp.le
      (r.cabin.place b).depth.le) m
    have k := r.cabin.carries u
    simp only [pull,div_eq_mul_inv]
    refine ((k.depth.sub (.const _)).mul (.const _)).smoothTransition (fun s hs => ?_)
    rw [← sub_mul, sub_sub_sub_cancel_right]
    simpa only [Function.comp_apply, add_neg_cancel] using (k.drift hs).price.mul mh.inv

theorem lift_curtain : Lifts w.curtain :=
  r.pull_lifts _ _

theorem fabric_curtain [ElemTheory] :
    w.Fabric w.Cabin (fun x => w.curtain (seat x)) := by
  have d := r.cabin.diameter.1
  apply r.fabric_pull (c := 1/5) (by positivity) (by norm_num)
  rw [map_div₀, map_one,map_ofNat]
  linarith

end Long

/-! ### Depth schedules -/

/-- Taper through a finite number of steps inside the available
floors. -/
structure Stair where
  s : ℕ → K
  h : K

variable (w)

def openTo (T : K) (a : Coord K) := Fuzzy T (w.depth a)

def bar (b : Stair) (j : ℕ) (a) := w.pull (b.s j) b.h a

structure Schedule (lo hi : K) (n : ℕ) (b : Stair) : Prop where
  base : 3 * w.dia ≤ lo
  mono : Monotone b.s
  low : lo ≤ b.s 0
  high : b.s n ≤ hi
  fabric {j} : j < n → w.Fabric w.Cabin (fun x => w.bar b j (seat x))
  zero {a j} : ¬ w.openTo (b.s j) a → w.bar b j a = 0
  one {a j} : w.openTo (b.s (j+1)) a → w.bar b j a = 1

variable {w}

theorem Long.schedule [ElemTheory] (r : w.Long)
    {lo hi} (f : w.Thresholds lo hi) (n : ℕ) :
    ∃ b, w.Schedule lo hi n b := by
  obtain ⟨c,cp,k⟩ := f.stretch
  let d := c / (2*((n:ℝ)+1))
  have dp : 0 < d := by unfold d; positivity
  let seq (j : ℕ) := 1-c + 2*(j:ℝ)*d
  have m : Monotone seq := by
    intro i j le
    unfold seq
    gcongr
  have step (j : ℕ) : seq j + d < seq (j+1) := by
    unfold seq
    push_cast
    linarith
  have endpt : seq n ≤ 1 := by
    apply (m (Nat.le_succ n)).trans
    have h : d * (2*((n:ℝ)+1)) = c := div_mul_cancel₀ _ (by positivity)
    unfold seq
    push_cast
    linarith
  have high : 0 < hi :=
    lt_of_lt_of_le (mul_pos (by norm_num) r.cabin.diameter.1) (f.need.trans f.less.le)
  have mul (p) (le : p ≤ 1) : K.real p * hi ≤ hi :=
    mul_le_of_le_one_left high.le ((K.real_strictMono.monotone le).trans_eq (map_one _))
  have dpos : 0 < K.real d := (map_zero _).symm.trans_lt (K.real_strictMono dp)
  let b : Stair := ⟨fun j => K.real (seq j)*hi, K.real d*hi⟩
  have p : 0 < b.h := mul_pos dpos high
  have add (j) : b.s j + b.h = K.real (seq j+d)*hi := by rw [map_add,add_mul]
  refine ⟨b,f.need,fun _ _ le => mul_le_mul_of_nonneg_right
    (K.real_strictMono.monotone (m le)) high.le,
    ?_,mul _ endpt,fun {j} hj => ?_,fun {a j} h => ?_,fun {a j} h => ?_⟩
  · change lo ≤ K.real (seq 0)*hi
    rw [show seq 0 = 1-c by simp [seq], map_sub,map_one]
    linarith only [k]
  · apply r.fabric_pull p dp
    rw [add]
    exact mul_le_mul_of_nonneg_left (mul _ ((step j).le.trans
      ((m hj).trans endpt))) dpos.le
  · have l : w.depth a < b.s j := lt_of_not_ge (fun h' => h (.of_le h'))
    exact K.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr l.le) p.le)
  · have l : b.s j + b.h < w.depth a := by
      rw [add]
      exact Fuzzy.coeff_lt h high (step j)
    exact K.smoothTransition.one_of_one_le ((le_div_iff₀ p).mpr (by linarith))

/-! ### Plugging -/

namespace Awake

variable (r : w.Awake)
include r

theorem gleam_lifts : Lifts w.gleam :=
  (((LiftsOn.const _).mul r.lucid.shine).sub (.const _)).smoothTransition

theorem fade_lifts : Lifts w.fade :=
  ((LiftsOn.fst .id).post r.gleam_lifts).mul
    (((LiftsOn.const _).mul r.lucid.canvas).sub (.const _)).smoothTransition

end Awake

variable (w)

def gate (a) := w.fade a * w.curtain a

def trim (f : Accent) (x) := w.gate (seat x) • f x

variable {w}

namespace Long

variable (r : w.Long)
include r

theorem gate_cabin {a} (h : w.gate a ≠ 0) : w.Cabin a :=
  r.cabin.fade h

theorem gate_lifts : Lifts w.gate :=
  r.toAwake.fade_lifts.mul r.lift_curtain

theorem gate_drop {a} (h : w.Drop a) : w.gate a = w.curtain a := by
  rw [gate,(r.flare h).fade,one_mul]

theorem gate_agree {a} (h : w.Cabin a) (d : w.Inked a.1) :
    w.gate a = w.curtain a :=
  r.gate_drop ((r.cabin.place h).drop d)

end Long

namespace Cloth

variable {f : Accent} (h : w.Cloth f) (r : w.Long)
include h r

theorem trim_eq {x} (d : x ∈ chairs w.Cabin) :
    w.trim f x = w.curtain (seat x) • f x := by
  unfold trim
  by_cases p : w.Inked x.1.2
  · rw [r.gate_agree d p]
  · rw [h.off d p,smul_zero,smul_zero]

theorem trim_high {x} (d : x ∈ chairs w.Cabin) (s : w.high (seat x)) :
    w.trim f x = f x := by
  rw [h.trim_eq r d,(r.cabin.place d).curtain s,one_smul]

theorem trim_blank {x} (ne : w.trim f x ≠ 0) : w.Drop (seat x) ∧ w.Cabin (seat x) := by
  have g : w.gate (seat x) ≠ 0 := fun e => ne (by rw [trim,e,zero_smul])
  have d := r.gate_cabin g
  have p : w.Inked x.1.2 := Classical.byContradiction (fun np =>
    ne (by rw [trim,h.off d np,smul_zero]))
  exact ⟨(r.cabin.place d).drop p,d⟩

theorem trim_price {p} (b : ∀ x ∈ chairs w.Cabin, Price p (f x)) (x) :
    Price p (w.trim f x) := by
  by_cases e : w.trim f x = 0
  · rw [e]; exact Price.zero
  have d := (h.trim_blank r e).2
  rw [h.trim_eq r d]
  have g : Price 0 (w.curtain (seat x)) := .smoothTransition _
  simpa only [zero_add] using g.smul (b x d)

theorem trim_lifts {p} (b : ∀ x ∈ chairs w.Cabin, Price p (f x)) : Lifts (w.trim f) :=
  plug_real (seat_lifts.post r.gate_lifts)
    (h.lift.mono (fun _ d => r.gate_cabin d))
    (fun x d => b x (r.gate_cabin d))

variable [ElemTheory]

theorem trimmed : w.Cloth (w.trim f) := by
  let c := fun x : Site => (w.curtain (seat x) : KC)
  have k : w.Fabric w.Cabin c :=
    r.fabric_curtain.map (g := fun x => (x : KC)) (.ofK .id) (fun _ a _ => a.ofK)
  refine (h.act k).congr fun x d => ?_
  rw [h.trim_eq r d,KC.smul_def]
  rfl

theorem trim_signal {p} (b : ∀ x ∈ chairs w.Cabin, Price p (f x)) :
    w.Signal (w.trim f) where
  lift := (h.trim_lifts r b).mono (Set.subset_univ _)
  lifts := h.trim_lifts r b
  off d := Classical.byContradiction (fun ne => d (h.trim_blank r ne).1)
  calm {A a} t := by
    by_cases g : ∃ v ∈ delta, w.Cabin (a v)
    · exact (h.trimmed r).calm ⟨t.trail,fun _ hv => (r.cabin.carry t.trail g).all hv⟩
    exact (Arc.const 0).congr fun v hv => (Classical.byContradiction
      (fun ne => g ⟨v,hv,(h.trim_blank r (x := sit (A v) (a v)) ne).2⟩)).symm
  deck {_ _ _ l _ s} d p _ _ := by
    by_cases e : w.Cabin (l,s)
    · exact (h.trimmed r).deck d p e ((p.cabin s).mp e)
    exact (Classical.byContradiction (fun ne => e (h.trim_blank r ne).2)).trans
      (Classical.byContradiction (fun ne =>
        e ((p.cabin s).mpr (h.trim_blank r ne).2))).symm

end Cloth

/-- Center amplitude gate (no depth trim). -/
def flag (w : Wallet t) (f : Accent) : Page :=
  fun σ l => w.fade (l,0) • f ((σ,l),0)

omit [Camera] in
theorem painted_of_fade {l} (h : w.fade (l,0) ≠ 0) : w.painted l := by
  have ne : w.gleam l ≠ 0 := left_ne_zero_of_mul h
  have g : 0 < 40 * w.wing.shine l - 38 :=
    lt_of_not_ge (fun d => ne (K.smoothTransition.zero_of_nonpos d))
  exact Fuzzy.of_le (by linarith)

namespace Cloth

variable {f : Accent} (h : w.Cloth f) (r : w.Long)
include h r

theorem flag_eq {l} (d : w.Cabin (l,0)) (σ) : w.flag f σ l = f ((σ,l),0) := by
  unfold flag
  by_cases p : w.Inked l
  · rw [(r.flare ((r.cabin.place d).drop p)).fade, one_smul]
  · rw [h.off (x := ((σ,l),0)) d p, smul_zero]

omit h in
theorem flag_cabin {σ l} (ne : w.flag f σ l ≠ 0) : w.Cabin (l,0) :=
  r.cabin.center (painted_of_fade (fun e => ne (by rw [flag,e,zero_smul])))

theorem flag_note (b : ∀ x ∈ chairs w.Cabin, Price 0 (f x)) :
    w.Note (w.flag f) where
  support {σ l} ne := by
    have d := flag_cabin r ne
    rw [h.flag_eq r d] at ne
    exact Classical.byContradiction (fun k => ne (h.off d k))
  lifts := by
    refine plug_real (f := fun x : Label => w.fade (x.2,0)) (g := fun x => f (x,0)) (p := 0)
      (r.toAwake.fade_lifts.comp (.pair (.snd .id) (.const _)) (fun _ _ => trivial))
      (h.lift.comp (.pair .id (.const _)) (fun _ ne => r.cabin.center (painted_of_fade ne)))
      (fun _ ne => b _ (r.cabin.center (painted_of_fade ne)))
  price σ l := by
    by_cases ne : w.flag f σ l = 0
    · rw [ne]; exact Price.zero
    have d := flag_cabin r ne
    rw [h.flag_eq r d]
    exact b _ d
  deck {_ _ _ l _} d p := by
    by_cases e : w.Cabin (l,0)
    · have e' := (p.cabin _).mp e
      rw [h.flag_eq r e,h.flag_eq r e']
      exact h.deck d p e e'
    exact (Classical.byContradiction (fun ne => e (flag_cabin r ne))).trans
      (Classical.byContradiction (fun ne =>
        e ((p.cabin _).mpr (flag_cabin r ne)))).symm
  arc {A l} s := by
    by_cases d : ∃ v ∈ delta, w.painted (l v)
    · obtain ⟨t,b⟩ := r.cabin.slip s d
      exact (h.calm ⟨t,fun _ hv => r.cabin.center (b _ hv)⟩).congr
        (fun _ hv => (h.flag_eq r (r.cabin.center (b _ hv)) _).symm)
    exact (Arc.const 0).congr fun v hv => (Classical.byContradiction
      (fun ne => d ⟨v,hv,(flag_cabin r ne).painted⟩)).symm

end Cloth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Wallet
