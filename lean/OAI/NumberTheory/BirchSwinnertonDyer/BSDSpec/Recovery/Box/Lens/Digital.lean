module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Lens
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Lens.Detect
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel.Run
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Median
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Sinhc

/-!
# Digital one-trace detector
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box

open Real Set Kernel Fan FP Sonar.Blur
open Complex (I)

namespace Lens

theorem veil_bound (b h : ℝ) (hp : 0 < h) (z : ℂ) :
    ‖forth (veil b h) z‖ ≤ exp (h + h * |z.re|) := by
  rw [forth_veil _ hp]
  generalize hk : layers b h = k
  have kp : (0:ℝ) < k := by exact_mod_cast hk ▸ layers_pos b h
  rw [norm_mul,norm_pow,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
  grw [sinhc_mul_le (by positivity), sinhc_mul_le (by positivity), ← Real.exp_nat_mul]
  calc
    _ ≤ exp h * exp (h/2 * |z.re|) * exp (k * (h/(4*k) * |z.re|)) := by
      gcongr; exact le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp h)
    _ ≤ _ := by
      rw [← exp_add, ← exp_add]
      apply exp_le_exp.mpr
      field_simp
      nlinarith [mul_nonneg hp.le (abs_nonneg z.re)]

variable {α : Type} [Code α]

theorem s_mul {z : α → ℂ} {c : α → ℝ} {d h : α → ℕ}
    (hz : AC z) (hc : AR c) (hd : F d) (hh : F h)
    (low : ∀ x, |(z x).re| ≤ d x)
    (step : ∀ x, |c x| ≤ h x) :
    AC (fun x => sinhc (c x * z x)) := by
  refine AF.sinhcC (by fun_prop) (b := fun x => h x * d x) (by fun_prop) fun x => ?_
  simp [abs_mul]
  gcongr
  · exact step x
  · exact low x

theorem ac_veil {z : α → ℂ} {d b h : α → ℕ}
    (hz : AC z) (hd : F d) (hb : F b) (hh : F h)
    (low : ∀ x, |(z x).re| ≤ d x) (hp : ∀ x, (0:ℝ) < h x) :
    AC (fun x => forth (veil (b x) (h x)) (z x)) := by
  let k : α → ℕ := fun x => layers (b x) (h x)
  have hk : F k := by
    have : F (fun x => max 1 (b x * h x / 128)) := by fun_prop
    refine this.congr fun x => ?_
    unfold k layers
    rw [← Nat.mul_cast_floor_div_cancel (n:=128) (by decide),Nat.cast_ofNat,
      div_mul_cancel₀ _ (by norm_num), ← Nat.cast_mul, Nat.floor_natCast]
  simp only [forth_veil _ (hp _)]
  refine AF.mul (AF.mul (by fun_prop) (s_mul hz (by fun_prop) hd hh low ?_))
    (AF.pow (s_mul hz ?_ hd hh low ?_) hk)
  · intro x; rw [abs_of_nonneg (by positivity)]; linarith
  · change AR (fun x => (h x:ℝ) / (4 * k x))
    fun_prop
  · intro x
    rw [abs_of_nonneg (by positivity)]
    have kp : (1:ℝ) ≤ k x := by exact_mod_cast (show 1 ≤ k x from layers_pos ..)
    exact div_le_self (by positivity) (show 1 ≤ 4 * (k x:ℝ) by linarith)

theorem bright_veil {z : α → ℂ} {d b h : α → ℕ}
    (hz : AC z) (hd : F d) (hb : F b) (hh : F h)
    (low : ∀ x, |(z x).re| ≤ d x) (hp : ∀ x, (0:ℝ) < h x) :
    Bright (fun x w => forth (veil (b x) (h x)) (w + z x)) where
  diff x := (diff_forth (veil_cont ..) (veil_cpt (hp x))).comp (by fun_prop)
  bound := by
    refine ⟨fun x => h x + h x * (1+d x), by fun_prop, fun x w hw => ?_⟩
    apply (veil_bound _ _ (hp x) _).trans
    push_cast
    gcongr
    rw [Complex.add_re]
    exact (abs_add_le ..).trans (add_le_add (by linarith) (low x))
  eval ha hv := ac_veil (by fun_prop) (hd.comp ha) (hb.comp ha) (hh.comp ha)
    (fun y => by simpa using low _) (fun _ => hp _)

theorem ac_pulse {z : α → ℂ} {d b h n N : α → ℕ}
    (hz : AC z) (hd : F d) (hb : F b) (hh : F h) (hn : F n) (hN : F N)
    (low : ∀ x, |(z x).re| ≤ d x) (hp : ∀ x, (0:ℝ) < h x) :
    AC (fun x => forth (pulse (b x) (h x) (J (b x) (n x) (N x))) (z x)) := by
  have e := Kernel.fast hb hn hN F.ident (bright_veil hz hd hb hh low hp)
    (by fun_prop : AR (fun _ => 0))
  refine e.congr fun x => ?_
  have mod := Kernel.enhance (b x) (n x) (N x)
  dsimp only
  rw [forth_pulse (hp x) mod, mod.translate (forth _) (z x), Complex.ofReal_zero, mul_zero, zero_add]

structure Easy (l : α → Lens) : Prop where
  y : AR (fun x => (l x).y)
  b : F (fun x => (l x).b)
  d : F (fun x => (l x).d)
  h : F (fun x => (l x).h)
  n : F (fun x => (l x).n)
  N : F (fun x => (l x).N)
  p : F (fun x => (l x).p)
  hp : ∀ x, (0:ℝ) < (l x).h

/-- Matrix entry; indices not checked. -/
def entry (l : Lens) (z : ℂ) (i j : ℕ) : ℂ :=
  l.panel.taper z * ((l.phase * 1) *
    chord l.b l.h (J l.b l.n l.N) (l.t + shift l.b i + -shift l.b j) (l.panel.project z))

theorem entry_eq (l : Lens) (z : ℂ) (i j : Fin l.dim) :
    l.entry z i j = l.panel.sample z i j := rfl

theorem time_bound (l : Lens) (i j : ℕ) :
    |l.t + shift l.b i + -shift l.b j| ≤ (l.n : ℝ) + i * 512 + j * 512 := by
  have t_bound : |l.t| ≤ l.n := by
    unfold t
    by_cases h : l.n = 0
    · simp [h]
    have hn : (1:ℝ) ≤ l.n := by exact_mod_cast (show 1 ≤ l.n from Nat.pos_of_ne_zero h)
    rw [abs_of_nonneg (log_nonneg hn)]
    exact log_le_self (by positivity)
  have sh (k : ℕ) : |shift l.b k| ≤ k * 512 := by
    rw [abs_of_nonneg (shift_nonneg ..), shift]
    by_cases h : l.b = 0
    · simp [h]
    exact div_le_self (by positivity)
      (by exact_mod_cast (show 1 ≤ l.b from Nat.pos_of_ne_zero h))
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add t_bound (sh i))) ?_)
  rw [abs_neg]
  exact sh j

theorem re_bound (l : Lens) (z : ℂ) : |(l.panel.project z).re| ≤ l.d + 1 := by
  change |min (1/2) (max (-(0+(l.d:ℝ))) _)| ≤ (l.d:ℝ) + 1
  rw [abs_le]
  refine ⟨le_min (by linarith) (le_max_of_le_left ?_), min_le_of_left_le ?_⟩ <;> linarith

variable {l : α → Lens}

theorem Easy.ac_entry (e : Easy l)
    {z : α → ℂ} {i j : α → ℕ} (hz : AC z) (hi : F i) (hj : F j) :
    AC (fun x => (l x).entry (z x) (i x) (j x)) := by
  obtain ⟨fy,fb,fd,fh,fn,fN,-,hp⟩ := e
  have ft : AR (fun x => (l x).t) := by unfold t; fun_prop
  have proj : AC (fun x => (l x).panel.project (z x)) := by
    dsimp only [Panel.project,Panel.offset,panel,land]
    fun_prop
  have low : ∀ x, |((l x).panel.project (z x)).re| ≤ ((l x).d + 1 : ℕ) := fun x => by
    push_cast
    exact re_bound ..
  unfold entry chord
  refine AF.mul (AF.ofReal ?_) (AF.mul (AF.mul ?_ (by fun_prop))
    (AF.mul ?_ (ac_pulse proj (by fun_prop) fb fh fn fN low hp)))
  · dsimp only [Panel.taper,Panel.offset,panel,shade]
    fun_prop
  · unfold phase
    exact AF.expC (by fun_prop) (F.const 0) (by simp)
  · refine AF.expC (by fun_prop)
      (b := fun x => ((l x).n + i x * 512 + j x * 512) * ((l x).d + 1)) (by fun_prop) fun x => ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    push_cast
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (time_bound ..) (re_bound ..) (abs_nonneg _) (by positivity)

theorem Easy.comp {γ : Type} [Code γ] (e : Easy l) {a : γ → α} (ha : F a) :
    Easy (fun y => l (a y)) :=
  ⟨e.y.comp ha, e.b.comp ha, e.d.comp ha, e.h.comp ha, e.n.comp ha, e.N.comp ha,
    e.p.comp ha, fun y => e.hp (a y)⟩

def entries (l : Lens) (a : Tape) (i j : ℕ) : ℂ :=
  (a.map (fun zw => (((zw.2 : ℝ) : ℂ)) * l.entry (embed zw.1) i j)).sum

theorem entries_eq (l : Lens) (a : Tape) :
    matN l.dim (l.entries a) = Kernel.measure (observation a) l.panel.sample := by
  ext i j : 2
  rw [matN_apply,entries,measure_apply,observation,List.map_map]
  simp only [Function.comp_def,entry_eq]

theorem Easy.ac_entries (e : Easy l) {i j : α → ℕ} {a : α → Tape}
    (hi : F i) (hj : F j) (ha : F a) :
    AC (fun x => (l x).entries (a x) (i x) (j x)) := by
  unfold entries
  refine AF.sum_map ha (AF.mul (by fun_prop) ?_)
  exact (e.comp F.ident.fst).ac_entry (by fun_prop) (hi.comp F.ident.fst) (hj.comp F.ident.fst)

theorem Easy.ar (e : Easy l) {a : α → Tape} (ha : F a) :
    AR (fun x => (l x).readout (observation (a x))) := by
  simp only [readout,← entries_eq]
  refine AF.mul (AF.div ?_ ?_) (AF.medAt (slots_F e.b e.N)
    ((e.comp F.ident.fst).ac_entries F.ident.snd.fst F.ident.snd.snd (ha.comp F.ident.fst)))
  · have := e.n; fun_prop
  · have := e.p
    refine AF.invR (by fun_prop) (F.const 1) fun x => ?_
    rw [show ulp 1 = 1/2 by norm_num [ulp]]
    exact (le_max_left ..).trans (le_abs_self _)

def unpack (z : Packet) : Lens :=
  ⟨z.1, z.2.1, z.2.2.1, max 1 z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1⟩

def grab (z : Packet) : Tape := z.2.2.2.2.2.2.2

theorem easy : Easy unpack := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,fun x => ?_⟩
  all_goals dsimp only [unpack]
  all_goals first | positivity | with_reducible_and_instances fun_prop

public theorem detectors : Detectors := by
  have e := easy.ar (a := grab) (by unfold grab; with_reducible_and_instances fun_prop)
  obtain ⟨g,hg,approx⟩ := e.approx
  refine ⟨fun z => round (g (z,2)), hg.roundR.comp (by fun_prop), fun l s j q => ?_⟩
  refine ⟨fun o T U h k => (q.exact_read h).symm.trans (q.exact_read k),
    fun _ _ h => q.short h, fun a T y hy ht => ?_⟩
  apply q.rounded ht
  have h := approx (l.pack y a) 2
  have id : unpack (l.pack y a) = l := by simp [unpack, pack, hy, q.h1]
  rw [id, show ulp 2 = 1/4 by norm_num [ulp]] at h
  exact h

end Lens

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box
