module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Studio
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVacTruncation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Mer.Map

/-!
# Frequencies and symmetries of a waveform

Integer grading of homogeneous pieces (`Chord`). We have projection
onto each frequency (`note`), with unconditional reconstruction and a calculus
for estimating quadratic expressions:
compare the truncation discussion in ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Band

open ZoomCalc
open scoped Matrix ComplexConjugate
open Filter

section

variable [Request] [Design] [Block] [Radii.Spec] [Arts]

namespace R

variable {x y : R} {k l : Note} {p : ℝ}

/-! ## Homogeneous elements -/

/-- Pure frequency. -/
@[tune_grade]
def Chord (k : Note) (x : R) : Prop :=
  ∀ Z ψ, x Z ψ = waveZ (castFreq k) ψ * x Z 0

attribute [tune_norm] add_zero zero_add neg_zero add_neg_cancel neg_add_cancel neg_neg

omit [Arts] in
lemma stationary : Chord 0 x ↔ Still x := by simp [Chord, Still]

namespace Chord

omit [Arts] in
lemma of (h : ∀ Z ∈ collar, ∀ ψ, x Z ψ = waveZ (castFreq k) ψ * x Z 0) :
    Chord k x := by
  intro Z ψ
  by_cases hz : Z ∈ collar
  · exact h Z hz ψ
  · simp [x.off hz]

omit [Arts] in
lemma thin (h : Chord k x) (ne : k ≠ 0) : Thin x := by
  have hk : castFreq k ≠ 0 := (map_ne_zero_iff _ freq_inj).mpr ne
  obtain ⟨ψ,hψ⟩ := exists_waveZ_neg_one hk
  intro Z hz
  have e := h Z ψ
  rw [x.soft hz, hψ, neg_one_mul] at e
  funext φ
  rw [x.soft hz, Pi.zero_apply]
  linear_combination e / 2

@[tune_rule] lemma zero : Chord k 0 := fun _ _ => by simp

@[tune_rule] lemma add (h : Chord k x) (g : Chord k y) : Chord k (x+y) :=
  fun Z ψ => by rw [add_apply, add_apply, mul_add, ← h, ← g]

@[tune_rule] lemma neg (h : Chord k x) : Chord k (-x) :=
  fun Z ψ => by rw [neg_apply, neg_apply, mul_neg, ← h]

@[tune_rule] lemma sub (h : Chord k x) (g : Chord k y) : Chord k (x-y) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

@[tune_rule] lemma sum {ι : Type} {s : Finset ι} {f : ι → R}
    (h : ∀ i ∈ s, Chord k (f i)) : Chord k (∑ i ∈ s, f i) := by
  intro Z ψ; rw [sum_apply, sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi _ _

@[tune_rule] lemma mul (h : Chord k x) (g : Chord l y) : Chord (k+l) (x*y) := by
  intro Z ψ
  rw [mul_apply, mul_apply, map_add, waveZ_add_left, mul_mul_mul_comm, ← h, ← g]

@[tune_rule] lemma cj (h : Chord k x) : Chord (-k) (conj x) := by
  intro Z ψ; rw [conj_apply, conj_apply, map_neg, ← conj_waveZ, ← map_mul, ← h]

@[tune_rule] lemma const (a : KC) : Chord 0 (c a) :=
  of fun Z hz ψ => by simp [hz]

@[tune_rule] lemma real (a : K) : Chord 0 (r a) := const _

@[tune_rule] lemma one : Chord 0 1 := by simpa using const 1

@[tune_rule] lemma ofNat (n : ℕ) [n.AtLeastTwo] : Chord 0 ofNat(n) := by
  simpa only [map_ofNat] using const ofNat(n)

@[tune_rule] lemma half : Chord 0 half := real _

@[tune_rule] lemma smul (h : Chord k x) (a : KC) : Chord k (a • x) := by
  simpa [Algebra.smul_def] using! (const a).mul h

@[tune_rule] lemma smulK (h : Chord k x) (a : K) : Chord k (a • x) :=
  h.smul (KC.ofK a)

@[tune_rule] lemma coord (i) : Chord 0 (coord i) := stationary.mpr (still_coord i)

@[tune_rule] lemma sq : Chord 0 sq := by unfold R.sq; tune_play []

end Chord

/-! ## Frequency projection -/

lemma lifts_band (x : R) (Z) : Lifts (x Z) := (x.trig Z).scalar LinearMap.id

lemma periodic (x : R) (Z) : PeriodicZ (x Z) := (x.trig Z).periodic

variable [FourierTheory]

lemma mode_price (k : Note) (h : Price p x) (Z) : Price p (mode k (x Z)) := by
  intro ψ
  have h := price_fourierCoeffZ ((x.lifts_band Z).mono (Set.subset_univ _))
    (fun ψ _ => h Z ψ) (castFreq k)
  simpa [mode] using (Price.waveZ (castFreq k) ψ).mul h

lemma mode_arc (k : Note) (x : R) {z} (h : Luma.Curve z) (ψ) :
    Arc (fun t => mode k (x (z t)) (ψ - Luma.turn Round.wind (z t))) := by
  let s := fun t => -Luma.turn Round.wind (z t)
  let f := fun t θ => x (z t) (θ + s t)
  have hf (t) : Lifts (f t) :=
    (x.lifts_band _).comp (LiftsOn.id.add (.const _)) (fun _ _ => trivial)
  have pf (t) : PeriodicZ (f t) := by
    intro θ y hy
    unfold f
    rw [add_right_comm, x.periodic _ _ _ hy]
  have a := (arc_iff_fourierCoeffZ (fun t _ => hf t) (fun t _ => pf t)).mp
    (fun θ => by simpa only [f, s, sub_eq_add_neg] using x.curve h θ) _ (freq_int k)
  refine ((Arc.const (waveZ (castFreq k) ψ)).mul a).congr fun t _ => ?_
  dsimp only [f, mode]
  rw [fourierCoeffZ_translate (x.lifts_band _) (x.periodic _) _ (freq_int k),
    smul_eq_mul, ← mul_assoc, ← waveZ_add_right, sub_eq_add_neg]

def project (k : Note) (x : R) : R where
  toFun Z := mode k (x Z)
  form := {
    lifts := by
      have g := liftsOn_fourierCoeffZ (x.form.lifts.mono
        (Set.prod_mono (Set.Subset.refl _) (Set.subset_univ _))) (.const (castFreq k))
      exact ((LiftsOn.const _).pairZ LiftsOn.id.snd).wave.mul
        (g.comp LiftsOn.id.fst fun _ h => h.1)
    reg := {
      trig := fun _ => Arts.mul (Arts.wave k) (Arts.const _)
      soft := by
        intro Z _ ne ψ
        unfold mode
        rw [funext (x.soft ne), fourierCoeffZ_const _ (freq_int k)]
        split <;> simp_all
      arc := fun h _ => mode_arc k x h }
    bounded := (exists_price x).imp fun _ h Z _ => mode_price k h Z }
  off := by
    intro Z hz
    funext ψ; simp [mode, x.off hz]; exact fourierCoeffZ_zero _

/-- Fourier projector. -/
def note (k : Note) : R →ₗ[KC] R where
  toFun := project k
  map_add' x y := by
    ext1 Z _ ψ
    change mode k (fun α => x Z α + y Z α) ψ = mode k (x Z) ψ + mode k (y Z) ψ
    rw [mode, mode, mode, fourierCoeffZ_add, mul_add]
  map_smul' a x := by
    ext1 Z _ ψ
    rw [smul_apply]
    change mode k ((a • x) Z) ψ = a • mode k (x Z) ψ
    rw [mode, mode, funext (smul_apply a x Z), fourierCoeffZ_smul,
      smul_eq_mul, smul_eq_mul, mul_left_comm]

lemma note_apply (k) (x : R) (Z ψ) :
    note k x Z ψ = waveZ (castFreq k) ψ * fourierCoeffZ (x Z) (castFreq k) := rfl

@[tune_rule] lemma price_note (h : Price p x) (k) : Price p (note k x) :=
  mode_price k h

@[tune_rule +contrast] lemma contrast_note (h : Price p (x-y)) (k) :
    Price p (note k x - note k y) := by rw [← map_sub]; exact price_note h k

@[tune_rule] lemma chord_note (k) (x : R) : Chord k (note k x) :=
  fun Z ψ => by simp [note_apply]

@[tune_rule] lemma Thin.note (h : Thin x) (k) : Thin (note k x) := by
  intro Z hz
  funext ψ
  simp [note_apply, h hz]
  exact fourierCoeffZ_zero _

@[tune_rule] lemma arc_note {f : K → R} (h : Arc f) (k) : Arc (fun t => note k (f t)) :=
  fun Z _ =>
    (Arc.const _).mul ((arc_iff_fourierCoeffZ
      (fun t _ => (f t).lifts_band Z) (fun t _ => (f t).periodic Z)).mp (h Z) _ (freq_int k))

lemma cj_note (k) (x : R) : conj (note k x) = note (-k) (conj x) := by
  ext1 Z _ ψ
  rw [conj_apply, note_apply, note_apply, map_mul, conj_waveZ, map_neg, conj_fourierCoeffZ]
  rfl

lemma note_cj (k) (x : R) : note k (conj x) = conj (note (-k) x) := by
  rw [cj_note, neg_neg]

lemma Chord.project (h : Chord k x) (l) :
    note l x = if l = k then x else 0 := by
  ext1 Z _ ψ
  have e : x Z = fun θ => waveZ (castFreq k) θ • x Z 0 := funext (h Z)
  rw [note_apply]
  conv_lhs => rw [e, fourierCoeffZ_waveZ_smul _ (freq_int _) (freq_int _)]
  simp only [freq_inj.eq_iff]
  split
  · subst l; exact (h Z ψ).symm
  · simp

lemma Chord.self (h : Chord k x) : note k x = x := by simp [h.project]
lemma Chord.other (h : Chord k x) (ne : l ≠ k) : note l x = 0 := by simp [h.project, ne]

lemma chord_iff : Chord k x ↔ note k x = x :=
  ⟨Chord.self, fun h => h ▸ chord_note k x⟩

lemma Chord.mul_note (h : Chord k x) (l) (y) :
    note l (x*y) = x * note (l-k) y := by
  ext1 Z _ ψ
  have e : (x*y) Z = fun θ => x Z 0 • (waveZ (castFreq k) θ • y Z θ) :=
    funext fun θ => by
      rw [mul_apply, h Z θ, smul_eq_mul, smul_eq_mul]
      ring
  rw [note_apply, e, fourierCoeffZ_smul, fourierCoeffZ_modulate,
      mul_apply, note_apply, h Z ψ, map_sub, smul_eq_mul]
  conv_lhs =>
    enter [1]
    rw [← sub_add_cancel (castFreq l) (castFreq k), waveZ_add_left]
  ring

lemma Chord.zero_mul_note (h : Chord 0 x) (l) (y) :
    note l (x*y) = x * note l y := by rw [h.mul_note, sub_zero]

/-! ## Reconstruction -/

variable {ι : Type} {m : Filter ι} {f : ι → R}

lemma lim_note (h : LimZ m f x) (k) : LimZ m (fun i => note k (f i)) (note k x) :=
  fun p => (h p).mono fun _ hi => contrast_note hi k

lemma Chord.lim [m.NeBot] (h : LimZ m f x) (g : ∀ᶠ i in m, Chord k (f i)) :
    Chord k x :=
  chord_iff.mpr (((lim_note h k).congr (g.mono fun _ hi => hi.self)).uniq h)

lemma Chord.choir (k) : Choir (Chord k) :=
  ⟨zero, fun h g z => (h.smulK z).add g, fun h g => lim h.limZ (.of_forall g)⟩

variable [IntegrationTheory]

lemma reconstruction (x : R) :
    LimZ atTop (fun s : Finset Note => ∑ k ∈ s, note k x) x := by
  intro p
  obtain ⟨s,hs⟩ := x.form.reg.approx (fun _ => Zone.ring_in) x.form.lifts p
  refine eventually_atTop.mpr ⟨s, fun t ht => Price.sub_symm (price_of fun Z hz ψ => ?_)⟩
  rw [sub_apply, sum_apply]
  exact hs t ht Z hz ψ

lemma fades (x : R) : Fades (fun k => note k x) := by
  intro p
  obtain ⟨s,hs⟩ := eventually_atTop.mp (reconstruction x p)
  have e : ∀ᶠ k in cofinite, k ∉ s := by simp
  apply e.mono
  intro k hk
  have h := (hs (insert k s) (Finset.subset_insert _ _)).sub_trans (hs _ le_rfl).sub_symm
  simpa [hk] using h

lemma price_of_note (h : ∀ k, Price p (note k x)) : Price p x :=
  (reconstruction x).price (.of_forall fun _ => Price.sum fun k _ => h k)

lemma eq_of_note (h : ∀ k, note k x = note k y) : x = y :=
  (reconstruction x).uniq (by simpa only [h] using reconstruction y)

lemma arc_of_note [ArcTheory] {f : K → R} (h : ∀ k, Arc (fun t => note k (f t))) :
    Arc f := by
  obtain ⟨a, g⟩ := exists_seq_tendsto (atTop (α := Finset Note))
  exact ArcLimitZ.arc (s := fun n t => ∑ k ∈ a n, note k (f t))
    (fun _ => Audio.sum fun k _ => h k)
    (fun t _ => (reconstruction (f t)).comp g)

omit [IntegrationTheory] in
lemma select {f : ι → R} (h : LimZ atTop (fun s : Finset ι => ∑ i ∈ s, f i) x)
    {σ : ι → Note} (c : ∀ i, Chord (σ i) (f i)) (inj : Function.Injective σ) (i) :
    note (σ i) x = f i := by
  classical
  refine LimZ.uniq ?_ (LimZ.const _ (l := (atTop : Filter (Finset ι))))
  refine (lim_note h _).congr ((eventually_atTop.mpr ⟨{i}, fun s hs => ?_⟩))
  have hi : i ∈ s := hs (by simp)
  simp [map_sum, (c _).project, inj.eq_iff, hi]

omit [IntegrationTheory] in
lemma absent {f : ι → R} (h : LimZ atTop (fun s : Finset ι => ∑ i ∈ s, f i) x)
    {σ : ι → Note} (c : ∀ i, Chord (σ i) (f i)) (out : ∀ i, k ≠ σ i) :
    note k x = 0 := by
  classical
  refine LimZ.uniq ?_ (LimZ.const _ (l := (atTop : Filter (Finset ι))))
  refine (lim_note h k).congr (.of_forall fun _ => ?_)
  simp [map_sum, (c _).project, out]

omit [Request] [Design] [Block] [Radii.Spec] [Arts] [FourierTheory] [IntegrationTheory] in
lemma through {A B : Type}
    [Prices A] [Prices B] [AddCommGroup A] [AddCommGroup B]
    {x : A} {f : ι → A} (h : LimZ atTop (fun s : Finset ι => ∑ i ∈ s, f i) x)
    {L : A → B} (add : ∀ x y, L (x+y) = L x + L y)
    (a : ℝ) (price : ∀ {p x}, Price p x → Price (p+a) (L x)) :
    LimZ atTop (fun s : Finset ι => ∑ i ∈ s, L (f i)) (L x) := by
  let l : A →+ B := ⟨⟨L, by simpa using (add 0 0).symm⟩, add⟩
  intro p
  refine (h (p-a)).mono fun s hs => ?_
  change Price p ((∑ i ∈ s, l (f i)) - l x)
  rw [← map_sum, ← map_sub]
  simpa only [sub_add_cancel] using! price hs

/-- An additive operator of bounded cost preserving pure frequencies
commutes with projection. -/
lemma commute {L : R → R} (add : ∀ x y, L (x+y) = L x + L y)
    (a : ℝ) (price : ∀ {p x}, Price p x → Price (p+a) (L x))
    (chord : ∀ {l x}, Chord l x → Chord l (L x)) (k) (x) :
    note k (L x) = L (note k x) := by
  have lim := through (reconstruction x) add a price
  exact select lim (fun i => chord (chord_note i x)) Function.injective_id k

end R

/-! ## Tensor version -/

namespace R

variable [FourierTheory] {I J : Type} {p : ℝ}

/-- Matrix projection. -/
def band (k : Note) : Matrix I J R →ₗ[KC] Matrix I J R where
  toFun X := X.map (note k)
  map_add' _ _ := by ext1; simp
  map_smul' _ _ := by ext1; simp

@[simp] lemma band_apply (k) (X : Matrix I J R) (i j) : band k X i j = note k (X i j) := rfl

@[tune_rule] lemma chord_band (k) (X : Matrix I J R) (i j) :
    Chord k (band k X i j) := chord_note _ _

variable {X Y : Matrix I J R}

@[tune_rule] lemma price_band (h : Price p X) (k) : Price p (band k X) :=
  fun i j => price_note (h i j) _

@[tune_rule +contrast] lemma contrast_band (h : Price p (X-Y)) (k) :
    Price p (band k X - band k Y) := by
  rw [← map_sub]; exact price_band h k

@[tune_rule] lemma arc_band {f : K → Matrix I J R} (h : Arc f) (k) :
    Arc (fun t => band k (f t)) :=
  fun i j => arc_note (h i j) k

variable [IntegrationTheory]

lemma price_of_band (h : ∀ k, Price p (band k X)) : Price p X :=
  fun i j => price_of_note fun k => h k i j

lemma eq_of_band (h : ∀ k, band k X = band k Y) : X = Y := by
  ext1 i j
  apply eq_of_note
  intro k
  rw [← band_apply, ← band_apply, h]

variable [Finite I] [Finite J]

lemma fades_band (X : Matrix I J R) : Fades (fun k => band k X) :=
  Fades.pi fun i => Fades.pi fun j => fades (X i j)

lemma rebuild (X : Matrix I J R) :
    LimZ atTop (fun s : Finset Note => ∑ k ∈ s, band k X) X := by
  intro p
  change ∀ᶠ s : Finset Note in atTop, ∀ i j, Price p ((∑ k ∈ s, band k X) i j - X i j)
  exact eventually_all.mpr fun i => eventually_all.mpr fun j => by
    simpa [Matrix.sum_apply] using reconstruction (X i j) p

lemma commute_band {L : Matrix I J R → R}
    (add : ∀ X Y, L (X+Y) = L X + L Y)
    (a : ℝ) (price : ∀ {p X}, Price p X → Price (p+a) (L X))
    (chord : ∀ {k X}, (∀ i j, Chord k (X i j)) → Chord k (L X))
    (k) (X : Matrix I J R) :
    note k (L X) = L (band k X) :=
  select (through (rebuild X) add a price)
    (fun _ => chord (chord_band _ X)) Function.injective_id k

/-- Quadratic convolution estimate. It is enough to pay for
each individual pair of frequencies adding to the target frequency.
-/
lemma convolution {B : Matrix I J R → Matrix I J R → R}
    (left : ∀ X Y Z, B (X+Y) Z = B X Z + B Y Z)
    (right : ∀ X Y Z, B X (Y+Z) = B X Y + B X Z)
    (a : ℝ)
    (price : ∀ {p q X Y}, Price p X → Price q Y → Price (p+q+a) (B X Y))
    (chord : ∀ {k l X Y}, (∀ i j, Chord k (X i j)) → (∀ i j, Chord l (Y i j)) →
      Chord (k+l) (B X Y))
    {k} (pieces : ∀ l m, l+m = k → Price p (B (band l X) (band m Y))) :
    Price p (note k (B X Y)) := by
  obtain ⟨q,hX⟩ := exists_price X
  obtain ⟨r,hY⟩ := exists_price Y
  have h := through (rebuild X) (L := fun x => B x Y)
    (fun x y => left x y Y) (r+a) (fun hx => by simpa [add_assoc] using price hx hY)
  apply (lim_note h k).price

  refine .of_forall fun _ => ?_
  rw [map_sum]
  refine Price.sum fun l _ => ?_
  have g := through (rebuild Y) (right (band l X)) (q+a)
    (fun hy => by rw [← add_assoc, add_comm _ q]; exact price (price_band hX _) hy)
  have e := select g (fun m => chord (chord_band l X) (chord_band m Y))
    (fun _ _ eq => add_left_cancel eq) (k-l)
  have s : l + (k-l) = k := by abel
  rw [s] at e
  rw [e]
  exact pieces _ _ s

end R
end

/-! ## Conjugation and reversal

Echo gradings. We package the two conservation laws of signs together,
as we will sometimes propagate them in the same calculation.
-/

def tone {A : Type} [One A] [Neg A] (b : Bool) : A := if b then -1 else 1

section Tone
variable {A B : Type} [Ring A] [Ring B]

@[simp] lemma tone_false : tone false = (1:A) := rfl
@[simp] lemma tone_true : tone true = -(1:A) := rfl
@[simp] lemma tone_sq (b) : tone b * tone b = (1:A) := by cases b <;> simp
lemma tone_xor (a b) : (tone (a ^^ b) : A) = tone a * tone b := by
  cases a <;> cases b <;> simp

@[simp] lemma map_tone {F : Type} [FunLike F A B] [RingHomClass F A B]
    (f : F) (b) : f (tone b) = tone b := by cases b <;> simp

end Tone

section Flag
variable [Zoom]

@[simp] lemma tone_ofK (b) : KC.ofK (tone b) = tone b := map_tone (algebraMap K KC) b

/-- Conjugation symmetry with sign. -/
@[tune_grade]
def Flag (b : Bool) (z : KC) := z = tone b * conj z

namespace Flag

variable {a b : Bool} {x y : KC}

@[tune_rule] lemma zero : Flag a 0 := by simp [Flag]
@[tune_rule] lemma one : Flag false 1 := by simp [Flag]
@[tune_rule] lemma ofK (z) : Flag false (KC.ofK z) := by simp [Flag]
@[tune_rule] lemma I : Flag true KC.I := by simp [Flag]

@[tune_rule] lemma add (h : Flag a x) (g : Flag a y) : Flag a (x+y) := by
  rw [Flag, map_add, mul_add]; exact congrArg₂ _ h g

@[tune_rule] lemma neg (h : Flag a x) : Flag a (-x) := by
  rw [Flag, map_neg, mul_neg]; exact congrArg _ h

@[tune_rule] lemma sub (h : Flag a x) (g : Flag a y) : Flag a (x-y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

@[tune_rule] lemma mul (h : Flag a x) (g : Flag b y) : Flag (a ^^ b) (x*y) := by
  rw [Flag, map_mul, tone_xor, mul_mul_mul_comm]; exact congrArg₂ _ h g

@[tune_rule] lemma cj (h : Flag a x) : Flag a (conj x) := by
  rw [Flag]; simpa using congrArg conj h

@[tune_rule] lemma sum {ι : Type} {s : Finset ι} {f : ι → KC}
    (h : ∀ i ∈ s, Flag a (f i)) : Flag a (∑ i ∈ s, f i) := by
  rw [Flag, map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl h

lemma plus (h : Flag false x) : conj x = x := by simpa [Flag] using Eq.symm h
lemma minus (h : Flag true x) : conj x = -x := by
  nth_rw 2 [show x = _ from h]; simp

lemma clash (h : Flag false x) (g : Flag true x) : x = 0 := by
  linear_combination (g.minus - h.plus) / 2

@[tune_rule] lemma smul (h : Flag a x) (t : K) : Flag a (t • x) := by
  simpa [Algebra.smul_def] using! (ofK t).mul h

lemma closed {ι : Type} {l : Filter ι} [l.NeBot] {f g : ι → KC}
    (h : LimZ l f x) (k : LimZ l g y)
    (e : ∀ i, f i = tone a * conj (g i)) :
    x = tone a * conj y := by
  refine (h.congr (.of_forall e)).uniq ((LimZ.const _).mul fun p => ?_)
  exact (k p).mono fun i hi => by simpa using hi.conj

lemma choir (a) : Choir (Flag a) :=
  ⟨zero, fun h g t => (h.smul t).add g, fun h => closed h.limZ h.limZ⟩

end Flag
end Flag

variable [Request] [Design] [Block]

open Ell.Mer (swap)

/-- Sign on a spacetime index. `true` is negative. -/
def stripe (r : Bool) (i : Fin 4) : Bool := r && i != 2

/-- Sign on a transverse index. -/
def tint (r : Bool) (a : Fin 2) : Bool := stripe r (a.natAdd 2)

def turnM (r : Bool) (Z : KV 2) := if r then swap Z else Z
def turnP (r : Bool) (ψ : KV 2) := if r then -ψ else ψ

lemma turnM_apply (r) (Z : KV 2) (a) :
    turnM r Z a = tone (tint r a) * Z a := by
  cases r <;> fin_cases a <;> simp [turnM, Ell.Mer.swap, tint, stripe]

@[simp] lemma turn_gap (r) (Z : KV 2) : Luma.gap (turnM r Z) = Luma.gap Z := by
  cases r <;> simp [Luma.gap, dotProduct, turnM, Ell.Mer.swap]

@[simp] lemma turn_collar (r) (Z : KV 2) : turnM r Z ∈ collar ↔ Z ∈ collar := by
  simp [collar]

@[simp] lemma turn_ring (r) (Z : KV 2) : Luma.Ring (turnM r Z) ↔ Luma.Ring Z := by
  simp [Luma.Ring]

omit [Request] [Design] [Block] in
section

@[simp, tune_norm] lemma stripe_false (i) : stripe false i = false := rfl
@[simp, tune_norm] lemma stripe_fiber (r) (i : Fin 2) : stripe r (i.castAdd 2) = r := by
  fin_cases i <;> cases r <;> rfl
@[simp, tune_norm] lemma stripe_mer (r) (a : Fin 2) : stripe r (a.natAdd 2) = tint r a := rfl

@[simp, tune_norm] lemma tint_false (a) : tint false a = false := rfl
@[simp, tune_norm] lemma tint_0 (r) : tint r 0 = false := by cases r <;> rfl
@[simp, tune_norm] lemma tint_1 (r) : tint r 1 = r := by cases r <;> rfl

end

namespace R

variable [Radii.Spec] {x y : R} {v a b : Bool}

/-- A signed reality (`v=false`) or reversal (`v=true`) test. -/
@[tune_grade] def Echo (v b : Bool) (x : R) :=
  ∀ Z ψ, x (turnM v Z) (turnP v ψ) = tone b * conj (x Z ψ)

namespace Echo

lemma of (h : ∀ Z ∈ collar, ∀ ψ,
    x (turnM v Z) (turnP v ψ) = tone b * conj (x Z ψ)) : Echo v b x := by
  intro Z ψ
  by_cases hz : Z ∈ collar
  · exact h Z hz ψ
  · simp [x.off hz, x.off (show turnM v Z ∉ collar by simpa)]

variable [Arts]

lemma real_iff : Echo false false x ↔ conj x = x := by
  constructor
  · intro h
    exact ext fun Z _ ψ => (show Flag false (x Z ψ) from h Z ψ).plus
  · intro h Z ψ
    rw [tone_false, one_mul, ← conj_apply, h]
    rfl

lemma real (h : Echo false false x) : conj x = x := real_iff.mp h

@[tune_rule] lemma zero : Echo v b 0 := fun _ _ => by simp

@[tune_rule] lemma add (h : Echo v b x) (g : Echo v b y) : Echo v b (x+y) := by
  intro Z ψ; rw [add_apply, add_apply, h, g, map_add, mul_add]

@[tune_rule] lemma neg (h : Echo v b x) : Echo v b (-x) := by
  intro Z ψ; rw [neg_apply, neg_apply, h, map_neg, mul_neg]

@[tune_rule] lemma sub (h : Echo v b x) (g : Echo v b y) : Echo v b (x-y) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

@[tune_rule] lemma mul (h : Echo v a x) (g : Echo v b y) : Echo v (a ^^ b) (x*y) := by
  intro Z ψ
  rw [mul_apply, mul_apply, h, g, map_mul, tone_xor, mul_mul_mul_comm]

@[tune_rule] lemma cj (h : Echo v b x) : Echo v b (conj x) := by
  intro Z ψ; rw [conj_apply, conj_apply, h, map_mul, map_tone]

@[tune_rule] lemma const {z} (h : Flag b z) : Echo v b (c z) :=
  of fun Z hz ψ => by simpa [hz, Flag] using h

@[tune_rule] lemma real_const (z) : Echo v false (r z) := const (.ofK z)

@[tune_rule] lemma one : Echo v false 1 := by rw [← map_one c]; exact const .one

@[tune_rule] lemma ofNat (n : ℕ) [n.AtLeastTwo] : Echo v false ofNat(n) := by
  rw [← map_ofNat r]; exact real_const _

@[tune_rule] lemma smul (h : Echo v b x) {z} (g : Flag a z) :
    Echo v (a ^^ b) (z • x) :=
  (const g).mul h

@[tune_rule] lemma smulK (h : Echo v b x) (t : K) : Echo v b (t • x) := by
  simpa using! h.smul (.ofK t)

@[tune_rule] lemma half : Echo v false half := real_const _

@[tune_rule] lemma sum {ι : Type} {s : Finset ι} {f : ι → R}
    (h : ∀ i ∈ s, Echo v b (f i)) : Echo v b (∑ i ∈ s, f i) := by
  intro Z ψ; rw [sum_apply, sum_apply, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi Z ψ

@[tune_rule] lemma coord (a) : Echo v (tint v a) (coord a) := by
  refine of fun Z hz ψ => ?_
  simp [hz, turnM_apply]

@[tune_rule] lemma sq : Echo v false sq := by
  unfold R.sq; tune_play []

lemma lim {ι : Type} {l : Filter ι} [l.NeBot] {f : ι → R}
    (h : LimZ l f x) (g : ∀ i, Echo v b (f i)) : Echo v b x :=
  fun Z ψ => Flag.closed (((lim_eval h).apply _).apply _) (((lim_eval h).apply _).apply _)
    (fun i => g i Z ψ)

lemma choir (v b) : Choir (Echo v b) :=
  ⟨zero, fun h g z => (h.smulK z).add g, fun h => lim h.limZ⟩

variable [FourierTheory]

@[tune_rule] lemma note (h : Echo true b x) (k) : Echo true b (note k x) := by
  intro Z ψ
  let Y := turnM true Z
  have e : (fun θ => x Y (-θ)) = fun θ => (tone b : KC) • conj (x Z θ) := funext (h Z)
  have t := fourierCoeffZ_reflect (x.lifts_band Y) (x.periodic Y) (freq_int k).neg
  rw [e, fourierCoeffZ_smul, ← conj_fourierCoeffZ, neg_neg] at t
  rw [note_apply, note_apply, ← t, map_mul, conj_waveZ, waveZ_neg_left,
    show turnP true ψ = -ψ from rfl, waveZ_neg_right, smul_eq_mul, mul_left_comm]

@[tune_rule] lemma average (h : Echo v b x) : Echo v b (R.note 0 x) := by
  cases v
  · have e : x = (tone b : KC) • conj x := by
      ext1 Z _ ψ
      rw [smul_apply, conj_apply]
      exact h Z ψ
    have g := congrArg (R.note 0) e
    rw [map_smul, note_cj, neg_zero] at g
    intro Z ψ
    nth_rw 1 [g]
    rw [smul_apply, conj_apply]; rfl
  · exact h.note _

@[tune_rule] lemma band {I J : Type} {X : Matrix I J R} {i j}
    (h : Echo true b (X i j)) (k) : Echo true b (band k X i j) := h.note _

@[tune_rule] lemma band_zero {I J : Type} {X : Matrix I J R} {i j}
    (h : Echo v b (X i j)) : Echo v b (R.band 0 X i j) := h.average

end Echo

/-! ## Symmetries of inverses and branches -/

omit [Radii.Spec] in
lemma branch {u v : KC} (hu : High 0 (u-1)) (hv : High 0 (v-1))
    (e : u^2 = v^2) : u = v := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
  · exact h
  · exfalso
    have t : High 0 (2 : KC) := by
      rw [show 2 = -((u-1)+(v-1)) by rw [h]; ring]
      exact (hu.add hv).neg
    have n : Low 0 (2 : KC) := by zprice []
    exact n t

variable [Arts] {Z : KV 2}

lemma Bright.branch (h : Bright x) (hz : Z ∈ collar) (ψ) : High 0 (x Z ψ - 1) :=
  let ⟨_,l,p⟩ := h
  (by simpa [hz] using (p Z ψ).high l)

variable [ArcTheory]

lemma Bright.local_root (hx : Bright x) (hy : Bright y)
    (hz : Z ∈ collar) {ψ θ} (e : x Z ψ = y Z θ) :
    R.root x Z ψ = R.root y Z θ := by
  apply R.branch (hx.root.branch hz _) (hy.root.branch hz _)
  rw [← pow_apply _ _ hz, ← pow_apply _ _ hz, hx.root_sq, hy.root_sq, e]

lemma Still.root (h : Still x) (hx : Bright x) : Still (R.root x) :=
  still_of fun _ hr ψ => hx.local_root hx (Zone.ring_in hr) (h _ ψ)

lemma Echo.root (h : Echo v false x) (hx : Bright x) : Echo v false (R.root x) := by
  refine .of fun Z hz ψ => ?_
  have hz' := (turn_collar v Z).mpr hz
  rw [tone_false, one_mul]
  apply branch (hx.root.branch hz' _) (by simpa using (hx.root.branch hz ψ).conj)
  rw [← map_pow, ← pow_apply _ _ hz, ← pow_apply _ _ hz', hx.root_sq, h, tone_false, one_mul]

lemma Bright.sample_inverse (h : Bright x) (hz : Z ∈ collar) (ψ) :
    Ring.inverse x Z ψ = (x Z ψ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← mul_apply, Ring.inverse_mul_cancel _ h.unit, one_apply hz]

lemma Still.inverse (h : Still x) (hx : Bright x) : Still (Ring.inverse x) := by
  refine still_of fun Z hr ψ => ?_
  rw [hx.sample_inverse (Zone.ring_in hr), hx.sample_inverse (Zone.ring_in hr), h _ ψ]

lemma Echo.inverse (h : Echo v false x) (hx : Bright x) :
    Echo v false (Ring.inverse x) := by
  refine .of fun Z hz ψ => ?_
  rw [hx.sample_inverse ((turn_collar v Z).mpr hz), hx.sample_inverse hz, h, tone_false,
      one_mul, one_mul, map_inv₀]

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Matrix ι ι R}

namespace Poise

lemma inv_map {A : Type} [CommRing A] (p : Poise G) (f : R →+* A) :
    f.mapMatrix G⁻¹ = (f.mapMatrix G)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [← map_mul, Matrix.nonsing_inv_mul _ p.unit, map_one]

end Poise

omit [ArcTheory] in
lemma sample_det (G : Matrix ι ι R) (hz : Z ∈ collar) (ψ) :
    G.det Z ψ = (G.map (fun x => x Z ψ)).det :=
  (sample Z hz ψ).toRingHom.map_det _

lemma Poise.sample_inv (p : Poise G) (hz : Z ∈ collar) (ψ i j) :
    G⁻¹ i j Z ψ = (G.map (fun x => x Z ψ))⁻¹ i j :=
  congrArg (fun M => M i j) (p.inv_map (sample Z hz ψ).toRingHom)

namespace Still

omit [Arts] [Fintype ι] [DecidableEq ι] [ArcTheory] in
private lemma same (h : ∀ i j, Still (G i j)) (Z ψ) :
    G.map (fun x => x Z ψ) = G.map (fun x => x Z 0) :=
  Matrix.ext fun i j => h i j Z ψ

omit [ArcTheory] in
lemma det (h : ∀ i j, Still (G i j)) : Still G.det := by
  refine still_of fun Z hr ψ => ?_
  rw [sample_det _ (Zone.ring_in hr), sample_det _ (Zone.ring_in hr), same h]

lemma inv (h : ∀ i j, Still (G i j)) (p : Poise G) (i j) : Still (G⁻¹ i j) := by
  refine still_of fun Z hr ψ => ?_
  rw [p.sample_inv (Zone.ring_in hr), p.sample_inv (Zone.ring_in hr), same h]

lemma vol (h : ∀ i j, Still (G i j)) (p : Poise G) : Still (R.vol G) :=
  root (fun Z ψ => congrArg Neg.neg (det h Z ψ)) p.det

end Still

namespace Echo

omit [Request] [Design] [Block] [Radii.Spec] [Arts] [ArcTheory] in
lemma signs {A : Type} [CommRing A] {M N : Matrix ι ι A} (s : ι → Bool)
    (h : ∀ i j, M i j = tone (s i ^^ s j) * N i j) :
    M.det = N.det ∧ ∀ i j, M⁻¹ i j = tone (s i ^^ s j) * N⁻¹ i j := by
  let D := Matrix.diagonal (fun i => tone (s i) : ι → A)
  have f (P : Matrix ι ι A) (i j) :
      (D*P*D) i j = tone (s i ^^ s j) * P i j := by
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, tone_xor]
    ring
  have sq : D*D=1 := by simp [D, Matrix.diagonal_mul_diagonal]
  have inv : D⁻¹ = D := Matrix.inv_eq_left_inv sq
  rw [show M = D*N*D from Matrix.ext fun i j => by rw [h, f]]
  constructor
  · rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, sq,
      Matrix.det_one, one_mul]
  · rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv, ← mul_assoc]
    exact f _

omit [ArcTheory] in
lemma det (s : ι → Bool) (h : ∀ i j, Echo v (s i ^^ s j) (G i j)) :
    Echo v false G.det := by
  refine of fun Z hz ψ => ?_
  rw [tone_false, one_mul]
  let f := (sample _ ((turn_collar v Z).mpr hz) (turnP v ψ)).toRingHom
  let g := (starRingEnd KC).comp (sample Z hz ψ).toRingHom
  change f G.det = g G.det
  rw [f.map_det, g.map_det]
  exact (signs s (fun i j => h i j Z ψ)).1

lemma inv (s : ι → Bool) (h : ∀ i j, Echo v (s i ^^ s j) (G i j))
    (p : Poise G) (i j) : Echo v (s i ^^ s j) (G⁻¹ i j) := by
  refine of fun Z hz ψ => ?_
  let f := (sample _ ((turn_collar v Z).mpr hz) (turnP v ψ)).toRingHom
  let g := (starRingEnd KC).comp (sample Z hz ψ).toRingHom
  change f.mapMatrix G⁻¹ i j = tone (s i ^^ s j) * g.mapMatrix G⁻¹ i j
  rw [p.inv_map, p.inv_map]
  exact (signs s (fun i j => h i j Z ψ)).2 i j

lemma vol (s : ι → Bool) (h : ∀ i j, Echo v (s i ^^ s j) (G i j))
    (p : Poise G) : Echo v false (R.vol G) :=
  (det s h).neg.root p.det

end Echo

end R

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac
