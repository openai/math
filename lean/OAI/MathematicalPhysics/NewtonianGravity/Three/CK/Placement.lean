module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CK.SeatBounds
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CK.Route
public import OAI.MathematicalPhysics.NewtonianGravity.Three.StaticNC
import OAI.MathematicalPhysics.NewtonianGravity.Three.Exact
import OAI.MathematicalPhysics.NewtonianGravity.Three.JobNC
import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Bridge
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary

/-!
# Placement estimates and steering slope

* Delivery validity and placement after drain+gateway (§CK).
* Steering shear: coefficient selection and elementary calculations (§CK).
-/

noncomputable section

/-!
## Gateway and placement (§CK)

We drain momentum digits; they end up, reversed, atop the position field.
Thus a change to the yaw field still alters only very late digits, and
coarse prediction of the delivery, even without the digits, uses only
the port and gateway placement. The delivery dilation also uses the gateway.

Here are the placement formulas, strict plan endpoints and delivery validity.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CK.Harbor

open Two Final Filter NC Macro CE CB

variable {D : Dim} {A : Alphabet D.d} {E : Engine A}

@[expose] public section

section
variable (k : Knobs) (n : ℕ)

def bits : ℕ := ⌈0.215 * k.A * n⌉₊
def boost : ℝ := 2 ^ bits k n
def ratio : ℝ := (CD.radix : ℝ) ^ depth k n
def mag : ℝ := boost k n * ratio k n
def cap : ℝ := 1 / (100 * mag k n)

def addr (out : Side) := bif out then span k n / 2 - 1 else span k n / 2
def gate (l : Lab E) (out : Side) : Gateway A := ⟨l.term out, bits k n, 4⟩

def drives {d : ℕ} : CD.Drivers d := fun _ => some true

def front (s : Setting D) : Fin D.d → ℝ :=
  fun i => CD.after k n (depth k n) (layout k n s) drives (.inl i)
end

section
variable (k : Knobs)

def coarse (l : Lab E) (rom n : ℕ) (h : Header D) (out : Side) :=
  l.band out + E.portOffset ((Job.mk n rom h).boot k) ⟨true, addr k n out⟩ (gate k n l out) 0

def rule (l : Lab E) (rom : ℕ) : Rule D where
  coarse := coarse k l rom
  full n s out := coarse k l rom n s.head out + (boost k n)⁻¹ • front k n s

def pier (p : Priv D) : Lift D.d ℂ :=
  CD.drained k p.n (depth k p.n) (layout k p.n p.s) drives

def harbor (l : Lab E) (p : Priv D) (out : Side) : Lift D.d ℂ :=
  mouth E (p.job.boot k) true (addr k p.n out) (gate k p.n l out) ⟨0, pier k p⟩
end

end

variable {k : Knobs} {l : Lab E}
variable {α : Type} {C : Ctx α} {r : NC.Mode} {n : α → ℕ}

section
variable (k) {u : α → Side}

@[nc] public lemma runs_bits (hn : Runs r C n) : Runs r C (fun i => bits k (n i)) := by
  unfold bits
  nc

@[nc] public lemma poly_bits {f : Filter α} {v} (hn : NC.IsPoly f v n) :
    NC.IsPoly f v (fun i => bits k (n i)) := by
  unfold bits
  nc

@[nc] public lemma runs_gate (l : Lab E) (hn : Runs r C n) (hu : Runs r C u) :
    Runs r C (fun i => gate k (n i) l (u i)) := by
  unfold gate
  nc

@[nc] public lemma runs_addr (hn : Runs r C n) (pn : C.Poly n) (hu : Runs r C u) :
    Runs r C (fun i => addr k (n i) (u i)) := by
  unfold addr span
  nc

@[nc] public lemma runs_mag (hn : Runs r C n) (pn : C.Poly n) :
    RunsR r C (fun i => mag k (n i)) := by
  unfold mag boost ratio
  apply RunsQ.runsR
  nc

@[nc] public lemma runs_pier {p : α → Priv D} (hp : Runs r C p)
    (pn : C.Poly (fun i => (p i).n)) :
    RunsLift r C (fun i => pier k (p i)) := by
  unfold pier
  nc

lemma runs_coarse (rom : ℕ) (he : E.Spec) (hl : l.Good k)
    {h : α → Header D} (hn : Runs r C n) (pn : C.Poly n)
    (hh : Runs r C h) (hu : Runs r C u) :
    RunsR r C (fun i => coarse k l rom (n i) (h i) (u i)) := by
  unfold coarse
  nc
  · apply RunsR.pi
    intro b
    apply RunsR.pi
    intro i
    exact (hl.band b i).nc.runsR
  · change C.Poly (fun a => k.width (n a))
    nc
  · change C.Poly (fun _ => 4)
    nc

lemma runs_full (rom : ℕ) (he : E.Spec) (hl : l.Good k)
    {s : α → Setting D} (hn : Runs r C n) (pn : C.Poly n)
    (hs : Runs r C s) (hu : Runs r C u) :
    RunsR r C (fun i => (rule k l rom).full (n i) (s i) (u i)) := by
  simp only [rule]
  refine (runs_coarse k rom he hl hn pn (by nc) hu).add ?_
  apply RunsR.smul
  · apply RunsQ.runsR
    unfold boost
    nc
  · unfold front
    nc
end

section
variable (k) (n : ℕ)

public lemma ratio_pos : 0 < ratio k n :=
  pow_pos (zero_lt_one.trans_le CD.one_le_radix) _

public lemma boost_pos : 0 < boost k n := pow_pos zero_lt_two _

public lemma mag_pos : 0 < mag k n := mul_pos (boost_pos ..) (ratio_pos ..)

public lemma boostWt : Weight (boost k) (0.215 * k.A) :=
  dyadWt _ (by positivity)

public lemma ratioWt : Weight (ratio k) (0.79 * k.A) := depthWt k

public lemma magWt [k.Strong] : Weight (mag k) (1.005 * k.A) := by
  rates scaleL.tendsto [ratioWt k, boostWt k]

lemma front_bound (s : Setting D) : ‖front k n s‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact (CD.after_le k n _ _ _ _).trans (by est [k.tablet_le_one n])

lemma coarse_bound (rom : ℕ) (he : E.Spec) (h : Header D) (out : Side) :
    ‖coarse k l rom n h out - l.band out‖ ≤ (2 ^ k.width n)⁻¹ := by
  have e (g : Gateway A) : g.shift 0 = 0 := by funext i; simp [Gateway.shift]
  rw [coarse, add_sub_cancel_left, Engine.portOffset, e, add_zero]
  exact he.pad _ _ _ _

lemma gap (rom : ℕ) (s : Setting D) (out : Side) :
    ‖(rule k l rom).full n s out - coarse k l rom n s.head out‖ ≤ (boost k n)⁻¹ := by
  simp only [rule, add_sub_cancel_left, norm_smul, norm_inv]
  est [boost_pos k n, front_bound k n s]

lemma front_diff (hr : Room k n) (s t : Setting D) (h0 : s.m0 = t.m0) (h1 : s.m1 = t.m1) :
    ‖front k n s - front k n t‖ ≤
      (1 / (CD.radix : ℝ) ^ trim k n) / ratio k n := by
  have hp : (0 : ℝ) < (CD.radix : ℝ) ^ trim k n :=
    pow_pos (zero_lt_one.trans_le CD.one_le_radix) _
  have hr' := ratio_pos k n
  rw [pi_norm_le_iff_of_nonneg (by est [hp, hr'])]
  intro i
  have cut : CD.cut (trim k n) (layout k n s (.inl i)) =
      CD.cut (trim k n) (layout k n t (.inl i)) :=
    layout_q_stable k n hr s t h0 h1 i
  have le : trim k n ≤ depth k n := by unfold depth; omega
  have bs := CD.center_sub (layout k n s (.inl i)) le
  have bt := CD.center_sub (layout k n t (.inl i)) le
  rw [← CD.center_cut (trim k n), cut, CD.center_cut] at bs
  have eq (u : Setting D) : front k n u i = k.tablet n *
      (CD.revCenter (depth k n) (layout k n u (.inr i)) +
        CD.center (depth k n) (layout k n u (.inl i)) / ratio k n) := rfl
  rw [Pi.sub_apply, eq, eq, layout_p_stable k n hr s t h0 h1]
  est [bs, bt, hp, hr', k.tablet_pos n, k.tablet_le_one n]

end

/-! ### Placement as storage -/

lemma equal_word {x y : ℤ} (h : |(x : ℝ) - y| < 1) : x = y := by
  rw [abs_lt] at h
  norm_cast at h
  omega

lemma stores_header [k.Strong] (rom : ℕ) (hr : CD.Ready E k) (he : E.Spec) (l : Lab E) :
    ∀ᶠ n in atTop, ∀ n' ≥ n, ∀ h h', Header.Fits h n → Header.Fits h' n' →
      (n, h) ≠ (n', h') → ∀ side,
      scaleL n ^ (-0.05 * k.A) ≤ ‖coarse k l rom n h side - coarse k l rom n' h' side‖ := by
  have bound : ∀ᶠ n in atTop,
      ((2 : ℝ) ^ k.width n) ^ E.a * scaleL n ^ (-0.05 * k.A) ≤ 1 / 2 := by
    rates scaleL.tendsto [widthWt k, hr.sep]
  have fits : ∀ᶠ n in atTop, ∀ h : Header D, h.Fits n → ((Job.mk n rom h).boot k).Fits := by
    filter_upwards [Job.eventually_iff.mp (Job.fits_boot D k),
      Header.tendsto_width.eventually (eventually_ge_atTop rom.size)] with n hf hrom
    exact fun h hh => hf _ _ ⟨hh, hrom⟩
  filter_upwards [bound, eventually_forall_ge_atTop.mpr fits,
    k.tendsto_width.eventually (eventually_gt_atTop 0)] with n hb hf hw
  intro n' hn h h' f f' ne side
  by_contra! small
  rw [← pow_mul, mul_comm (k.width n)] at hb
  have e (g : Gateway A) : g.shift 0 = 0 := by funext i; simp [Gateway.shift]
  simp only [coarse, Engine.portOffset, e, add_zero, add_sub_add_left_eq_sub] at small
  have le : k.width n ≤ k.width n' := Nat.ceil_mono (by gcongr)
  have equal := he.pad_data (hf n le_rfl h f) (hf n' hn h' f') hw le
    (g := gate k n l side) (g' := gate k n' l side) rfl
    ((mul_lt_mul_of_pos_left small (by positivity)).trans_le hb)
  exact ne (Prod.ext (congrArg Boot.n equal) (Encode.inj (congrArg Boot.data equal)))

section
open CD

lemma rev_rev {n x} (hx : x.size ≤ b * n) : rev n (rev n x) = x := by
  have step (x i) (hi : i < n) : digit alphabet (rev n x) i = digit alphabet x (n - 1 - i) :=
    digit_big (fun _ _ => digit_lt alphabet_pos ..) hi
  suffices cut n (rev n (rev n x)) = cut n x by
    rwa [cut_eq (rev_size ..), cut_eq hx] at this
  apply eq_mod_of_digits
  intro i hi
  rw [step _ _ hi, step _ _ (by omega), show n - 1 - (n - 1 - i) = i from by omega]

lemma front_separated (n : ℕ) (hr : Room k n) (s t : Setting D)
    (hs : s.Fits k n) (ht : t.Fits k n) (hh : s.head = t.head) (ne : s ≠ t) :
    k.tablet n / (ratio k n) ^ 2 ≤ ‖front k n s - front k n t‖ := by
  by_contra! small
  apply ne
  rw [← recover_layout k _ hr s hs, ← recover_layout k _ hr t ht, hh]
  apply congrArg
  let h := depth k n
  suffices ∀ i, layout k n s (.inl i) = layout k n t (.inl i) ∧
      layout k n s (.inr i) = layout k n t (.inr i) by
    funext a
    exact Sum.rec (fun i => (this i).1) (fun i => (this i).2) a
  intro i
  let two (s : Setting D) := join h (rev h (layout k n s (.inr i))) (layout k n s (.inl i))
  let word (s : Setting D) : ℤ := numer (h + h) (two s)
  have f (s) : front k n s i = k.tablet n * (word s / (ratio k n : ℝ) ^ 2) := by
    change k.tablet n * (revCenter h _ + center h _ / radix ^ h) = _
    rw [revCenter_eq, ← center_join _ _ _ _ (rev_size ..), center_eq, pow_add, sq]
    simp only [word, Int.cast_natCast]
    rfl
  have s' := (norm_le_pi_norm _ i).trans_lt small
  rw [Pi.sub_apply, f, f] at s'
  have e : word s = word t := by
    apply equal_word
    est [s', k.tablet_pos n, ratio_pos k n]
  replace e := congrArg (denumer (h + h)) (Int.ofNat_inj.mp e)
  have size (s) : (two s).size ≤ b * (h + h) := join_size (rev_size ..) (layout_fits k n s _)
  rw [denumer_numer, denumer_numer, cut_eq (size s), cut_eq (size t)] at e
  unfold two at e
  constructor
  · replace e := congrArg (CD.drop h) e
    rwa [drop_join (rev_size ..), drop_join (rev_size ..)] at e
  · replace e := congrArg (cut h) e
    rw [cut_join (rev_size ..), cut_join (rev_size ..)] at e
    replace e := congrArg (rev h) e
    rwa [rev_rev (layout_fits ..), rev_rev (layout_fits ..)] at e

end

public theorem placeSpec [k.Strong] (rom : ℕ) (he : E.Spec) (hl : l.Good k)
    (ready : CD.Ready E k) :
    PlaceSpec k (fun out _ => l.band out) (rule k l rom) where
  stores_header := stores_header rom ready he l
  stores := by
    have h₁ : ∀ᶠ n in atTop,
        scaleL n ^ (-1.8 * k.A) + 2 * (boost k n)⁻¹ ≤ scaleL n ^ (-0.05 * k.A) := by
      rates scaleL.tendsto [boostWt k]
    have h₂ : ∀ᶠ n in atTop,
        scaleL n ^ (-1.8 * k.A) ≤ (boost k n)⁻¹ * (k.tablet n / (ratio k n) ^ 2) := by
      rates scaleL.tendsto [boostWt k, tabletWt k, ratioWt k]
    filter_upwards [h₁, h₂, stores_header rom ready he l, room k] with n far near hdr hr
    intro s t hs ht ne side
    change scaleL n ^ (-1.8 * k.A) ≤ _
    by_cases hh : s.head = t.head
    · simp only [rule, hh, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, norm_inv,
        Real.norm_of_nonneg (boost_pos k n).le]
      exact near.trans (mul_le_mul_of_nonneg_left (front_separated n hr s t hs ht hh ne)
        (inv_nonneg.mpr (boost_pos k n).le))
    · have sep := hdr n le_rfl _ _ hs.head ht.head (by simp [hh]) side
      have tri := dist_triangle4 (coarse k l rom n s.head side) ((rule k l rom).full n s side)
        ((rule k l rom).full n t side) (coarse k l rom n t.head side)
      rw [dist_comm _ ((rule k l rom).full n s side)] at tri
      simp only [dist_eq_norm] at tri
      est [tri, far, sep, gap (l := l) k n rom s side, gap (l := l) k n rom t side]
  close_coarse ε hε := by
    have H : ∀ᶠ n in atTop, ((2 : ℝ) ^ k.width n)⁻¹ ≤ ε := by rates scaleL.tendsto [widthWt k, hε]
    filter_upwards [H] with n h
    exact fun _ _ _ => (coarse_bound k n rom he ..).trans h
  runs_coarse pn hn hh hu := runs_coarse k rom he hl hn pn hh hu
  close_full ε hε := by
    have H : ∀ᶠ n in atTop, (boost k n)⁻¹ + ((2 : ℝ) ^ k.width n)⁻¹ ≤ ε := by
      rates scaleL.tendsto [widthWt k, boostWt k, hε]
    filter_upwards [H] with n h
    intro s _ out
    exact (norm_sub_le_norm_sub_add_norm_sub ..).trans
      ((add_le_add (gap k n rom s out) (coarse_bound k n rom he ..)).trans h)
  error := by
    have H : ∀ᶠ n in atTop, (boost k n)⁻¹ ≤ scaleL n ^ (-0.1 * k.A) := by
      rates scaleL.tendsto [boostWt k]
    filter_upwards [H] with n h
    exact fun s _ out => (gap k n rom s out).trans h
  runs_full pn hn hs hu := runs_full k rom he hl hn pn hs hu
  yaw := by
    have H : ∀ᶠ n in atTop, (boost k n)⁻¹ * ((1 / (CD.radix : ℝ) ^ trim k n) / ratio k n)
        ≤ scaleL n ^ (-1.1 * k.A) := by rates scaleL.tendsto [boostWt k, ratioWt k, trimWt k]
    filter_upwards [H, room k] with n h hr
    intro s t _ _ hh h0 h1 out
    simp only [rule, hh, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, norm_inv,
      Real.norm_of_nonneg (boost_pos k n).le]
    exact (mul_le_mul_of_nonneg_left (front_diff k n hr s t h0 h1)
      (inv_nonneg.mpr (boost_pos k n).le)).trans h

public lemma mag_bound (k : Knobs) [k.Strong] :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop,
      mag k n ∈ Set.Icc (B⁻¹ * scaleL n ^ (1.005 * k.A))
        (B * scaleL n ^ (1.005 * k.A)) := by
  obtain ⟨c, hc, hc'⟩ := (magWt k).theta.1.exists_pos
  obtain ⟨d, hd, hd'⟩ := (magWt k).theta.2.exists_pos
  refine ⟨c + d, add_pos hc hd, ?_⟩
  filter_upwards [hc'.bound, hd'.bound] with n hn hn'
  have e : 0 < scaleL n ^ (1.005 * k.A) := by unfold scaleL; positivity
  constructor
  · est [hc, hd, hn', mag_pos k n]
  · est [hc, hd, hn, e]

/-! ### Delivery formulas -/

section
variable (k) (p : Priv D)

lemma pier_eq :
    pier k p = place (front k p.n p.s) (fun _ => CD.k * depth k p.n) := by
  have v : (fun a =>
      (CD.after k p.n (depth k p.n) (layout k p.n p.s) drives a : ℂ))
      = qvec (front k p.n p.s) := by
    funext a
    cases a
    · rfl
    · exact Complex.ofReal_zero
  rw [pier, CD.drained, v, place]
  congr 1
  simp [Lift.center, qtrans]

variable (l) (out : Side)

lemma harbor_eq :
    harbor k l p out =
      place ((rule k l p.rom).full p.n p.s out + (E.score.origin (l.term out) - l.band out))
        (fun _ => bits k p.n + CD.k * depth k p.n) := by
  rw [harbor, mouth, pier_eq, Engine.port, place_mul]
  apply congrArg₂ place _ rfl
  change E.score.origin (l.term out) +
      E.portOffset (p.job.boot k) ⟨true, addr k p.n out⟩ (gate k p.n l out) 0 +
      (boost k p.n)⁻¹ • front k p.n p.s =
    l.band out +
      E.portOffset (p.job.boot k) ⟨true, addr k p.n out⟩ (gate k p.n l out) 0 +
      (boost k p.n)⁻¹ • front k p.n p.s + (E.score.origin (l.term out) - l.band out)
  abel

lemma place_arr_K {d : ℕ} (v : Fin d → ℝ) (j : Fin d → ℕ) (s x) :
    ((place v j).arr s).K x = 0 := by
  have e (z) : (place v j).realPart.cot z = 0 := by
    have h := (good_place v j).real.rel.cot z
    rw [cot_place] at h
    exact Complex.ofReal_injective (h.symm.trans Complex.ofReal_zero.symm)
  rw [Lift.arr_K, e, mul_zero, neg_zero]

lemma place_arr_f {d : ℕ} (v : Fin d → ℝ) (j : ℕ) (s x) :
    ((place v (fun _ => j)).arr s).f x =
      (((2 : ℝ) ^ j)⁻¹ • x.2.1 + v, ((2 : ℝ) ^ j) • x.2.2) := by
  have h := (good_place v (fun _ => j)).real.rel.f ((pairsPC d).symm x.2)
  rw [Lift.arr_f]
  apply Prod.ext
  · funext i
    have e := congrFun h.symm (.inl i)
    rw [place_f_q] at e
    apply Complex.ofReal_injective
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
    exact e
  · funext i
    have e := congrFun h.symm (.inr i)
    rw [place_f_p] at e
    apply Complex.ofReal_injective
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    exact e

public lemma harbor_arr_K (s x) : ((harbor k l p out).arr s).K x = 0 := by
  rw [harbor_eq, place_arr_K]

lemma ratio_eq (n : ℕ) : (2 : ℝ) ^ (CD.k * depth k n) = ratio k n := by
  rw [ratio, CD.radix, Nat.cast_pow, Nat.cast_ofNat, pow_mul]

public lemma harbor_arr_f (s x) :
    ((harbor k l p out).arr s).f x =
      ((rule k l p.rom).full p.n p.s out + (mag k p.n)⁻¹ • x.2.1 +
        (E.score.origin (l.term out) - l.band out), mag k p.n • x.2.2) := by
  rw [harbor_eq, place_arr_f, pow_add, ratio_eq, ← boost, ← mag, ← add_assoc,
    add_comm (_ • _)]

end

public structure Admissible (k : Knobs) (l : Lab E) (out : Side) (n : ℕ) : Prop where
  thin : cap k n ≤ Paving.wide k n
  fits : (gate k n l out).Fits (CD.fmt E k n)
  valid {p : Priv D} : p.n = n → ∀ z ∈ Bridge.rect (Paving.wide k n) (cap k n),
    z ∈ CD.box k n (fun _ => depth k n) →
      (gate k n l out).Valid (CD.fmt E k n) ((pier k p).f z)

lemma gateFits [k.Strong] (hr : CD.Ready E k) (l : Lab E) (out : Side) :
    ∀ᶠ n in atTop, (gate k n l out).Fits (CD.fmt E k n) := by
  filter_upwards [hr.tabBits 4, CD.width_sq k 1] with n lo hi
  have hlo : k.tabBits n ≤ bits k n := Nat.ceil_mono
    (mul_le_mul_of_nonneg_right (by cost) (Nat.cast_nonneg _))
  have hhi : bits k n ≤ n := Nat.ceil_le.mpr
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (by cost))
  exact ⟨show (CD.fmt E k n).shift ≤ bits k n by omega,
    show bits k n ≤ k.width n ^ 2 by omega, le_rfl,
    show 4 ≤ bits k n by omega⟩

public lemma admissible [k.Strong] (hr : CD.Ready E k) (l : Lab E) (out : Side) :
    ∀ᶠ n in atTop, Admissible k l out n := by
  have hc : ∀ᶠ n in atTop, cap k n ≤ Paving.wide k n := by rates scaleL.tendsto [magWt k]
  filter_upwards [hc, gateFits hr l out, hr.tablet_eps 1] with n hn hf ht
  refine ⟨hn, hf, ?_⟩
  rintro p rfl z hz hbox
  constructor
  · rw [one_mul] at ht
    exact (CD.drained_le k _ _ _ _ hbox).trans ht
  · intro i
    rw [pier_eq, place_f_p, norm_mul, norm_pow, Complex.norm_ofNat, ratio_eq,
      ← mul_assoc]
    change mag k p.n * ‖z (.inr i)‖ ≤ _
    have h := hz.2 i
    rw [cap] at h
    est [mag_pos k p.n, h]

end OAI.MathematicalPhysics.NewtonianGravity.Three.CK.Harbor

/-! ## The slope and linear preconditioner (§CK) -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CK

open Two Final Filter NC CE

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A}

@[expose] public def gain (k : Knobs) (n : ℕ) : ℝ := scaleL n ^ (0.019 * k.A)
@[expose] public def strength (k : Knobs) (n : ℕ) : ℝ := scaleL n ^ (0.0191 * k.A)

namespace Kit

@[expose] public section

variable (t : Kit E)

def unitScale (i : Row D) := t.l.s i.1 (t.ref i)

def Close (m : ℤ) (i : Row D) : Prop :=
  |(m : ℝ) - gain t.k i.1 / t.unitScale i| ≤ 2

lemma tendsto : Tendsto Prod.fst t.ctx.l atTop := Setting.tendsto_ctx ..

lemma scaleTop : Tendsto (fun i => scaleL i.1) t.ctx.l atTop := scaleL.tendsto.comp t.tendsto

variable {t}

lemma Good.lab (h : t.Good) : t.l.Good t.k := h.physical.choose_spec.lab

lemma Good.mass (h : t.Good) : t.l.ref.2 = t.S.w.1 := h.physical.choose_spec.mass

lemma Good.ref (h : t.Good) :
    ∀ᶠ i in t.ctx.l, dist (t.ref i) t.l.ref ≤ scaleL i.1 ^ (-1.0399 * t.k.A) := by
  filter_upwards [Setting.good_ctx t.S t.k] with i hi
  rw [Prod.dist_eq]
  simp only [Kit.ref, Lab.j, dist_self, h.mass]
  exact max_le (dist_nonneg.trans hi.mass) hi.mass

lemma Good.ref_half [t.k.Strong] (h : t.Good) :
    ∀ᶠ i in t.ctx.l, dist (t.ref i) t.l.ref ≤ t.l.rad / 2 := by
  have b : ∀ᶠ i in t.ctx.l, scaleL i.1 ^ (-1.0399 * t.k.A) ≤ t.l.rad / 2 := by
    rates t.scaleTop [h.lab.rad]
  exact (h.ref.and b).mono fun _ e => e.1.trans e.2

lemma Good.scale [t.k.Strong] (h : t.Good) :
    ∀ᶠ i in t.ctx.l, 0 < t.unitScale i ∧ (t.unitScale i)⁻¹ ≤ scaleL i.1 ^ (3 * t.k.b) := by
  obtain ⟨C, axes, hC, hb⟩ := h.lab.bounds
  have b : ∀ᶠ n in atTop, C / (scaleL n ^ (-t.k.b)) ^ 2 ≤ scaleL n ^ (3 * t.k.b) := by
    rates scaleL.tendsto [hC]
  filter_upwards [t.tendsto.eventually hb, h.ref_half, t.tendsto.eventually b] with i hi hr b
  have e : t.ref i ∈ t.l.params := hr.trans (by est [h.lab.rad])
  refine ⟨hi.scale.pos _ e, ((le_abs_self _).trans ?_).trans b⟩
  refine ((hi.scale.scale_inv _ e).norm_le h.lab.rad).trans ?_
  have depth : scaleL i.1 ^ (-t.k.b) ≤ t.l.τ i.1 := hi.scale.depth.1
  have pos : 0 < scaleL i.1 ^ (-t.k.b) := by unfold scaleL; positivity
  est [hC, depth, pos]

@[local nc] lemma runs_n (t : Kit E) : Runs .nc t.ctx Prod.fst := by
  change Runs _ _ t.ctx.n
  nc

@[local nc] lemma poly_n (t : Kit E) : t.ctx.Poly Prod.fst := by
  change t.ctx.Poly t.ctx.n
  nc

@[local nc] lemma runs_setting (t : Kit E) : Runs .nc t.ctx Prod.snd := by
  exact Runs.inp (C := t.ctx)

lemma Good.runs_ref (h : t.Good) : RunsR .nc t.ctx t.ref := by
  obtain ⟨q, e⟩ := h.lab.j_rat
  unfold Kit.ref Setting.mass
  rw [e]
  have hn := t.runs_n
  have hs := t.runs_setting
  apply RunsR.pair
  · nc
  apply RunsR.pair <;> apply RunsQ.runsR <;> nc

lemma Good.coefficient [t.k.Strong] (h : t.Good) :
    ∃ m : Row D → ℤ, Runs .nc t.ctx m ∧ ∀ᶠ i in t.ctx.l, t.Close (m i) i := by
  have hu := runs_scale h.lab (C := t.ctx) t.tendsto h.runs_ref h.ref_half
  have g : Guarded t.ctx (fun i => ‖t.unitScale i‖) := by
    apply Guarded.of_inv
    · exact h.scale.mono fun _ e => by est [e.1]
    · apply (moderate_scaleL (3 * t.k.b)).mono
      filter_upwards [h.scale] with i e
      rw [Real.norm_of_nonneg e.1.le]
      exact e.2
  have a : RunsR .nc t.ctx (fun i => gain t.k i.1) := by
    have hn := t.runs_n
    have pn := t.poly_n
    unfold gain scaleL
    apply RunsR.rpow_const
    · apply RunsQ.runsR
      nc
    · exact (Guarded.const zero_lt_one).mono (.of_forall fun _ => one_le_pow₀ one_le_two)
    · apply RunsQ.runsR
      nc
  obtain ⟨m, hm, e⟩ := (a.div hu g).intNear
  exact ⟨m, hm, e.mono fun _ h => h.trans (by est)⟩

lemma Good.close_bound [t.k.Strong] (h : t.Good) :
    ∀ᶠ i in t.ctx.l, ∀ m, t.Close m i → |(m : ℝ)| ≤ strength t.k i.1 := by
  have b : ∀ᶠ i in t.ctx.l, gain t.k i.1 * scaleL i.1 ^ (3 * t.k.b) + 2 ≤
      strength t.k i.1 := by rates t.scaleTop
  filter_upwards [b, h.scale] with i b hi
  intro m hm
  unfold Close at hm
  have p : 0 < gain t.k i.1 := by unfold gain scaleL; positivity
  est [p, b, hi.1, hi.2, hm]

end

end Kit

/-! ### Linear part -/

variable {d : ℕ} [NeZero d] (a : Fin d)

public lemma shear_degree : (shearShape a).degree = 2 := by
  unfold shearShape
  split <;> rfl

section
variable {K : Type} [RCLike K]

@[expose] public def impulse (z : Pairs d K) : Pairs d K
  | .inl _ => 0
  | .inr i => if i = 0 then z (.inl a) else if i = a then z (.inl 0) else 0

lemma impulse_norm (z : Pairs d K) : ‖impulse a z‖ ≤ ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  rintro (i | i)
  · exact (norm_zero.le.trans (norm_nonneg _))
  · rw [impulse]
    split
    · exact norm_le_pi_norm ..
    · split
      · exact norm_le_pi_norm ..
      · exact norm_zero.le.trans (norm_nonneg _)

lemma shear_X (z : Pairs d K) : (shearShape a).X z = - impulse a z := by
  funext i
  unfold shearShape
  split
  · subst a
    cases i <;>
      simp [Shape.X, Axis.vec, Axis.sign, Pi.single_apply, impulse]
    split_ifs <;> simp
  · rename_i h
    cases i <;>
      simp [Shape.X, Axis.pair, Ne.symm h, Axis.vec, Axis.sign, Pi.single_apply, impulse]
    split_ifs
    · rename_i e f
      exact (h (e.symm.trans f)).elim
    all_goals simp

lemma shear_step (m : K) (z : Pairs d K) :
    (shearShape a).step (-m) z = z + m • impulse a z := by
  rw [Shape.step, shear_X, neg_smul_neg]

end

public lemma shear_bound (m : ℝ) (z : Pairs d ℂ) :
    ‖(shear a m).f z‖ ≤ (1 + |m|) * ‖z‖ := by
  rw [shear, Shape.f_lift, shear_step]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, Complex.norm_real]
  est [impulse_norm a z]

public lemma shear_neg (m : ℝ) : shear a (-m) = (shear a m)⁻¹ := by
  rw [shear, shear, Complex.ofReal_neg, Shape.lift_neg]

public lemma shear_good (m : ℝ) : (shear a m).Good := by
  rw [shear, ← Complex.ofReal_neg]
  exact Lift.Good.shape ..

public lemma shear_realPart (m : ℝ) :
    (shear a m).realPart = (shearShape a).lift (-m) := by
  rw [shear, ← Complex.ofReal_neg]
  exact Lift.realPart_eq (Lift.Rel.shape ..)

def impulseLinear : Pairs d ℝ →ₗ[ℝ] Pairs d ℝ where
  toFun := impulse a
  map_add' x y := by
    funext i
    cases i
    · simp [impulse]
    · simp only [Pi.add_apply, impulse]
      split_ifs <;> simp
  map_smul' m x := by
    funext i
    cases i
    · simp [impulse]
    · simp only [Pi.smul_apply, impulse, RingHom.id_apply]
      split_ifs <;> simp

public def beam : PC d →L[ℝ] PC d :=
  (pairsPC d).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    ((impulseLinear a).mkContinuous 1 (fun z => by
      rw [one_mul]; exact impulse_norm a z)) ∘L
    (pairsPC d).symm.toContinuousLinearEquiv.toContinuousLinearMap

lemma beam_eq (z : PC d) :
    beam a z = pairsPC d (impulse a ((pairsPC d).symm z)) := rfl

public lemma beam_norm : ‖beam a‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [beam_eq, LinearIsometryEquiv.norm_map, one_mul]
  exact (impulse_norm a _).trans ((pairsPC d).symm.norm_map z).le

public lemma beam_fst (z : PC d) : (beam a z).1 = 0 := by funext i; rfl

public lemma beam_snd_zero (z : PC d) : (beam a z).2 0 = z.1 a := by
  change impulse a ((pairsPC d).symm z) (.inr 0) = _
  rw [impulse, ite_eq_left rfl]
  rfl

public lemma shear_arr_f (m : ℝ) (s x) :
    ((shear a m).arr s).f x = x.2 + m • beam a x.2 := by
  rw [Lift.arr_f, shear_realPart, Shape.f_lift, shear_step, map_add, map_smul,
    LinearIsometryEquiv.apply_symm_apply, beam_eq]

public lemma shear_k (m : ℝ) (z) : (shear a m).realPart.k z = 0 := by
  rw [shear_realPart, Shape.k_lift, shearShape]
  split <;> rw [Shape.contact, mul_zero]

end OAI.MathematicalPhysics.NewtonianGravity.Three.CK
