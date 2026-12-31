module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.WaveWBaseWardKPrimitive
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.WaveWBaseWardKAlignAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.WaveWBaseWardKAdjustAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.KAPI

/-!
# Gauge variation and normal tiles

## Pullback by an interior change of variables

Algebra of the polynomial slide `y + a X + a² Y`. We expand the pullback of a
single tensor to simplify bookkeeping with many Taylor coefficients.
We work locally in the interior here; in application the slide will be trivial
in a collar.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc Filter
open Ext FG WAction
open Collar (V4 M4 z put tail)
open scoped Matrix

namespace Slide
open Cal

variable [Zoom]
abbrev VF := V4 K → V4 K

def pusher (X Y : VF) (h : Disk K K) (a : K) : Disk K K := pullK (slide X Y a) h
def term (X Y : VF) (n : ℕ) (h : Disk K K) := cf n (pusher X Y h) 0

variable [ZoomTheory] {X Y : VF} {h j : Disk K K} {x : V4 K}

omit [ZoomTheory] in
lemma slide_zero : slide X Y 0 = fun y => y := by funext; simp [slide]

lemma jac_id : Jac (fun x => x) x = 1 := by
  ext i j
  simp [Jac, D_proj, Matrix.one_apply, eq_comm]

lemma pusher_zero : pusher X Y h 0 = h := by
  funext y
  rw [pusher, pullK, slide_zero, jac_id]
  by_cases h : kZ y = 0 <;> simp [slideRatio, h]

lemma term_zero : term X Y 0 h = h := by
  funext y; rw [term, cf, coeffM_zero, pusher_zero]

structure At (X Y : VF) (x : V4 K) : Prop where
  fst : niceV X x
  snd : niceV Y x
  ne : kZ x ≠ 0

namespace At

variable (b : At X Y x)
include b

lemma phi : niceJointV (slide X Y) 0 x := fun i =>
  (((nice_proj i).toJoint).add (niceAt.id.toJoint.mul (b.fst i).toJoint)).add
    ((niceAt.id.toJoint.pow 2).mul (b.snd i).toJoint)

lemma J : niceJointM (fun a => Jac (slide X Y a)) 0 x := fun i j => (b.phi i).diff j

lemma image (m : niceM h x) : niceJointM (fun a y => h (slide X Y a y)) 0 x :=
  fun i j => Spots.nice.compJoint (by rw [slide_zero]; exact m i j) b.phi

lemma tends : Tendsto (fun a => slide X Y a x) (hoodAt 0) (hood x) := by
  simpa [slide_zero] using b.phi.time.tendsto

variable [Collar.Theory]

lemma ratio : niceJoint (fun a => slideRatio (slide X Y a)) 0 x :=
  let nz : ∀ x, nice kZ x := Collar.nice_z
  ((nz _).toJoint.div ((nz _).compJoint b.phi) (by rw [slide_zero]; exact b.ne)).congr
    ((hoodJoint_snd.eventually ((nz _).eventually_ne b.ne)).mono fun _ hy => (ite_eq_right hy).symm)

lemma push (m : niceM h x) : niceJointM (pusher X Y h) 0 x :=
  fun i j => (b.ratio.pow 2).mul (niceJoint_sum (s := Finset.univ) fun k =>
    (niceJoint_sum (s := Finset.univ) fun l => (b.J l i).mul (b.image m l k)).mul (b.J k j))

lemma term_congr (m : niceM h x) (e : h =ᶠ[hood x] j) (n) :
    term X Y n h x = term X Y n j x :=
  coeffM_congr (g := fun a => pusher X Y j a x) (b.push m).time
    ((b.tends.eventually e).mono fun a hy => show pusher X Y h a x = _ from by simp only [pusher, pullK, hy]) n
end At

lemma dot_slide (i) : dot (fun a => slide X Y a x i) 0 = X x i := by
  have u := niceAt.id (t := (0:K))
  simp only [slide, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [dot_add ((niceAt.const _).add (u.mul (.const _))) ((u.pow 2).mul (.const _)),
      dot_add (.const _) (u.mul (.const _)), dot_mul u (.const _), dot_mul (u.pow 2) (.const _),
      dot_pow u, dot_id]
  simp [dot_const]

lemma At.dot_J (b : At X Y x) :
    dotM (fun a => Jac (slide X Y a) x) 0 = Jac X x := by
  ext i j
  simpa only [dot_slide] using! dot_D (b.phi i) j

lemma At.dot_comp (b : At X Y x) {f : V4 K → K} (hf : nice f x) :
    dot (fun a => f (slide X Y a x)) 0 = X x ⬝ᵥ fun i => D i f x := by
  rw [dot_compV (by rwa [slide_zero]) b.phi.time]
  simp only [dot_slide, smul_eq_mul, slide_zero, dotProduct]

def rate (X : VF) (x : V4 K) : K := (dz K kZ x ⬝ᵥ X x) / kZ x

variable [Collar.Theory]

lemma At.dot_ratio (b : At X Y x) :
    dot (fun a => slideRatio (slide X Y a) x) 0 = -rate X x := by
  have hz : ∀ x, nice kZ x := Collar.nice_z
  simp only [slideRatio, ite_eq_right b.ne]
  rw [dot_div (.const _) ((hz _).compAt b.phi.time) (by rw [slide_zero]; exact b.ne), dot_const,
      b.dot_comp (hz x), slide_zero, rate, dotProduct_comm]
  change (0 * _ - _ * (dz K kZ x ⬝ᵥ X x)) / _ = _
  field_simp [b.ne]
  ring

lemma At.one (b : At X Y x) (m : niceM h x) :
    term X Y 1 h x = wLie .ric X (rate X) h x := by
  have j := b.J.time
  have i := (b.image m).time
  have base : slideRatio (fun x => x) x = 1 := by simp [slideRatio, b.ne]
  rw [term, cf, coeffM_one]
  unfold pusher pullK
  rw [dotM_smul (b.ratio.time.pow 2) ((j.transpose.mul i).mul j),
      dot_pow b.ratio.time,
      dotM_mul (j.transpose.mul i) j, dotM_mul j.transpose i, dotM_transpose, b.dot_J, b.dot_ratio,
      slide_zero, jac_id, Matrix.transpose_one, base]
  norm_num
  ext q r
  simp only [wLie, EE.Spot.lieCov, EE.lieCov, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.mul_apply, dotM_apply, b.dot_comp (m q r), dotProduct, ← Finset.sum_add_distrib]
  rw [Matrix.neg_apply, add_comm, sub_eq_add_neg]
  refine congrArg (· + _) (Finset.sum_congr rfl fun a _ => ?_)
  rw [add_comm ((Jac X x)ᵀ q a * _), mul_comm (h x q a)]
  rfl

section
omit [Collar.Theory]

lemma along {ι : Type} [Fintype ι] [DecidableEq ι]
    {a : K → K} {b : K → ι → K} {f : K → (ι → K) → K}
    (ha : niceAt a 0) (hb : niceAtV b 0) (hf : niceJoint f (a 0) (b 0)) :
    niceAt (fun t => f (a t) (b t)) 0 :=
  hf.comp_spatial ha.toNice (show niceV (fun t => b (t ())) _ from hb)

lemma tends {ι : Type} [Fintype ι] [DecidableEq ι]
    {a : K → K} {b : K → ι → K}
    (ha : niceAt a 0) (hb : niceAtV b 0) :
    Tendsto (fun t => (a t, b t)) (hoodAt 0) (hoodJoint (a 0) (b 0)) :=
  fun _ e => tendsto_hoodJoint ha.toNice (show niceV (fun t => b (t ())) _ from hb) e

lemma slow {f : K → (Unit → K) → K} (hf : niceJoint f 0 0) :
    coeff 2 (fun a => f (a^2) (fun _ => a)) 0 =
      coeff 2 (fun a => f 0 (fun _ => a)) 0 + coeff 1 (fun b => f b 0) 0 := by
  obtain ⟨g, hg, e⟩ := joint_factor_once (hf.sub hf.space.toJoint)
    (Eventually.of_forall fun _ => sub_self _)
  have t := niceAt.id (t := (0:K))
  have b : niceAtV (fun a (_ : Unit) => a) (0 : K) := fun _ => t
  have c := coeff_congr (g := fun s => s • g s 0) (hf.time.sub (.const (f 0 0)))
    (hoodJoint_time.eventually e) 1
  rw [coeff_sub hf.time (.const _), coeff_succ_const, sub_zero,
    coeff_succ_id_smul hg.time] at c
  have z : (0:K)^2 = 0 := by simp
  have h := along (t.pow 2) b (f := f) (by rw [z]; exact hf)
  have i := along (t.pow 2) b (f := g) (by rw [z]; exact hg)
  have j := hf.space.compAt b
  have tend := tends (t.pow 2) b
  rw [z] at tend
  rw [c, add_comm, ← sub_eq_iff_eq_add, ← coeff_sub h j, coeff_congr
      (g := fun a => a^2 • g (a^2) (fun _ => a)) (h.sub j) (tend.eventually e), coeff_pow_smul i]
  simp [coeff_zero]; rfl

def shift (X Y : VF) (a b : K) (y : V4 K) := y + a • X y + b • Y y

lemma jac_shift (m : niceV X x) (n : niceV Y x) (a b) :
    Jac (shift X Y a b) x = 1 + a • Jac X x + b • Jac Y x := by
  rw [← jac_id (x := x)]
  ext i j
  simp only [Jac, Matrix.of_apply, shift, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [D_add ((nice_proj i).add ((nice_const a).mul (m i))) ((nice_const b).mul (n i)),
    D_add (nice_proj i) ((nice_const a).mul (m i)), D_const_mul a (m i), D_const_mul b (n i)]
end

lemma At.two (d : At X Y x) (m : niceM h x) :
    term X Y 2 h x = term X 0 2 h x + term Y 0 1 h x := by
  let φ (b) (a : Unit → K) := shift X Y (a ()) b
  have c : φ 0 0 x = x := by simp [φ, shift]
  have a : niceJoint (fun _ (a : Unit → K) => a ()) 0 0 := (nice_proj ()).toJoint
  have b := niceAt.id (t := (0 : K))
  have n : niceJointV (fun b a => φ b a x) 0 0 := fun i =>
    ((niceJoint.const _).add (a.mul (.const _))).add (b.toJoint.mul (.const _))
  have j : niceJointM (fun b a => Jac (φ b a) x) 0 0 := by
    simp only [φ, jac_shift d.fst d.snd]
    exact fun i j => ((niceJoint.const _).add (a.mul (.const _))).add (b.toJoint.mul (.const _))
  have r : niceJoint (fun b a => slideRatio (φ b a) x) 0 0 := by
    simp only [slideRatio, ite_eq_right d.ne]
    have hz : ∀ x, nice kZ x := Collar.nice_z
    exact (niceJoint.const _).div ((hz _).compJoint n) (by rw [c]; exact d.ne)
  have g : niceJointM (fun b a => h (φ b a x)) 0 0 :=
    fun i j => Spots.nice.compJoint (by rw [c]; exact m i j) n
  have p : niceJointM (fun b a => pullK (φ b a) h x) 0 0 := fun i l =>
    (r.pow 2).mul (niceJoint_sum (s := Finset.univ) fun k =>
      (niceJoint_sum (s := Finset.univ) fun q => (j q i).mul (g q k)).mul (j k l))
  have f t : φ 0 (fun _ => t) = slide X 0 t := by funext; simp [φ, shift, slide]
  have e t : φ t 0 = slide Y 0 t := by funext; simp [φ, shift, slide]
  ext i l
  have w := slow (p i l)
  simp only [f, e] at w
  exact w

/-! ### Vacuum expansion -/

section
omit [Collar.Theory]

structure Eqs (thirdOrder : Prop) (h j u : Disk K K) (x : V4 K) : Prop where
  lin : dN kZ kBg h x = 0
  quad : dN kZ kBg j x + (1/2 : K) • d2N kZ kBg h h x = 0
  cube : thirdOrder → dN kZ kBg u x + d2N kZ kBg h j x +
    (1/6 : K) • d3N kZ kBg h h h x = 0

variable {T : Prop} {u : Disk K K}

lemma Eqs.congr {h' j' u'} (c : Eqs T h j u x)
    (m : niceM h x) (n : niceM j x) (o : niceM u x)
    (e : h =ᶠ[hood x] h') (f : j =ᶠ[hood x] j') (g : u =ᶠ[hood x] u') :
    Eqs T h' j' u' x where
  lin := by rw [← (dN_slot ..).congr m e]; exact c.lin
  quad := by
    rw [← (dN_slot ..).congr n f, ← (d2N_slot1 ..).congr m e, ← (d2N_slot2 ..).congr m e]
    exact c.quad
  cube b := by
    rw [← (dN_slot ..).congr o g, ← (d2N_slot1 ..).congr m e, ← (d2N_slot2 ..).congr n f,
        ← (d3N_slot1 ..).congr m e, ← (d3N_slot2 ..).congr m e, ← (d3N_slot3 ..).congr m e]
    exact c.cube b

end

variable {Q : Prop} {u : Disk K K}

lemma met_bg : EE.Spot.IsMetricAt kBg x := metric_base
lemma z_nice : nice kZ x := Collar.nice_z x

lemma via_residual [Hyp.ZoomAPI] [FG.Theory] {g : K → Disk K K}
    (ng : niceJointM g 0 x) (e : g 0 = kBg) :
    Eqs Q (cf 1 g 0) (cf 2 g 0) (cf 3 g 0) x ↔
      ∀ n : ℕ, (n ≤ 2 ∨ Q ∧ n ≤ 3) → coeffM n (fun a => N kZ (g a) x) 0 = 0 := by
  have m := eventually_moves_zero ng (by rw [e]; exact met_bg.det_ne)
  have m₀ := hoodAt_self m
  have a := coeffM_one_T .ric (z := kZ) m₀
  have b := coeffM_two_T .ric z_nice (niceJoint.const 0) m
  have c := coeffM_three_T .ric z_nice (niceJoint.const 0) m
  rw [e] at a b c
  rw [add_comm, ← one_div] at b
  rw [add_comm, add_comm (_ • _), ← add_assoc, ← one_div] at c
  constructor
  · rintro v (_|_|_|_|n) t
    · rw [coeffM_zero, e]; exact FG.Theory.N_base x
    · exact a.trans v.lin
    · exact b.trans v.quad
    · exact c.trans (v.cube (t.resolve_left (by decide)).1)
    · omega
  · exact fun v =>
      ⟨a.symm.trans (v _ (.inl (by decide))), b.symm.trans (v _ (.inl le_rfl)),
       fun q => c.symm.trans (v _ (.inr ⟨q, le_rfl⟩))⟩

section
omit [Collar.Theory]

def polynomial (h j u : Disk K K) (a : K) : Disk K K :=
  kBg + a^1 • h + a^2 • j + a^3 • u

omit [ZoomTheory] in
lemma polynomial_zero : polynomial h j u 0 = kBg := by simp [polynomial]

def swatch (X Y : VF) (h j u : Disk K K) (a : K) := pusher X Y (polynomial h j u a) a

lemma swatch_zero : swatch X Y h j u 0 = kBg := by rw [swatch, pusher_zero, polynomial_zero]

omit [ZoomTheory] in
lemma swatch_apply (a : K) :
    swatch X Y h j u a x =
     pusher X Y kBg a x + a^1 • pusher X Y h a x +
     a^2 • pusher X Y j a x + a^3 • pusher X Y u a x := by
  simp only [swatch, pusher, pullK, polynomial, Pi.add_apply, Pi.smul_apply, add_mul, mul_add,
    mul_smul_comm, smul_mul_assoc, smul_add]
  rw [smul_comm _ (a^1), smul_comm _ (a^2), smul_comm _ (a^3)]

lemma combine {f g h j i : K → M4 K}
    (b : niceAtM g 0) (c : niceAtM h 0) (d : niceAtM j 0) (e : niceAtM i 0)
    (eq : ∀ a, f a = g a + a^1 • h a + a^2 • j a + a^3 • i a) :
    coeffM 1 f 0 = coeffM 1 g 0 + h 0 ∧
    coeffM 2 f 0 = coeffM 2 g 0 + coeffM 1 h 0 + j 0 ∧
    coeffM 3 f 0 = coeffM 3 g 0 + coeffM 2 h 0 + coeffM 1 j 0 + i 0 := by
  have a := niceAt.id (t := (0:K))
  have t := c.smul (a.pow 1)
  have v := d.smul (a.pow 2)
  have w := e.smul (a.pow 3)
  rw [funext eq]
  simp only [coeffM_add ((b.add t).add v) w, coeffM_add (b.add t) v, coeffM_add b t,
      coeffM_pow_smul c, coeffM_pow_smul d, coeffM_pow_smul e]
  simp [coeffM_zero]

lemma polynomial_cf :
    cf 1 (polynomial h j u) 0 = h ∧ cf 2 (polynomial h j u) 0 = j ∧ cf 3 (polynomial h j u) 0 = u := by
  have m x := combine (.const (kBg x)) (.const (h x)) (.const (j x)) (.const (u x))
    (f := fun a => polynomial h j u a x) (fun _ => rfl)
  simp only [coeffM_succ_const, zero_add] at m
  exact ⟨funext fun x => (m x).1, funext fun x => (m x).2.1, funext fun x => (m x).2.2⟩
end

def to1 (X Y : VF) (h : Disk K K) : Disk K K := term X Y 1 kBg + h

def to2 (X Y : VF) (h j : Disk K K) : Disk K K := term X Y 2 kBg + term X Y 1 h + j

def to3 (X Y : VF) (h j u : Disk K K) : Disk K K :=
  term X Y 3 kBg + term X Y 2 h + term X Y 1 j + u

omit [Collar.Theory] in
lemma swatch_cf
    (b : niceAtM (fun a => pusher X Y kBg a x) 0)
    (c : niceAtM (fun a => pusher X Y h a x) 0)
    (d : niceAtM (fun a => pusher X Y j a x) 0)
    (e : niceAtM (fun a => pusher X Y u a x) 0) :
    cf 1 (swatch X Y h j u) 0 x = to1 X Y h x ∧
    cf 2 (swatch X Y h j u) 0 x = to2 X Y h j x ∧
    cf 3 (swatch X Y h j u) 0 x = to3 X Y h j u x := by
  have m := combine b c d e (f := fun a => swatch X Y h j u a x) swatch_apply
  simp only [pusher_zero] at m
  exact m

section Poly

variable (l : SymAt h x) (m : SymAt j x) (n : SymAt u x)
include l m n

lemma smooth_polynomial : niceJointM (polynomial h j u) 0 x := by
  intro i j
  have a := niceAt.id (t := (0:K))
  exact ((((met_bg.nice i j).toJoint.add
    ((a.toJoint.pow 1).mul (l.nice i j).toJoint)).add
    ((a.toJoint.pow 2).mul (m.nice i j).toJoint)).add
    ((a.toJoint.pow 3).mul (n.nice i j).toJoint))

lemma sym_polynomial (t : K) : SymAt (polynomial h j u t) x :=
  ((((SymAt.of_metric met_bg).add (l.smul (nice_const _))).add
    (m.smul (nice_const _))).add (n.smul (nice_const _)))

variable (d : At X Y x)
include d

lemma At.swatch_ok : niceJointM (swatch X Y h j u) 0 x := by
  rw [show Slide.swatch X Y h j u = _ from funext fun a => funext fun _ => swatch_apply a]
  intro i j
  have a := niceAt.id (t := (0:K))
  exact ((((d.push met_bg.nice i j).add
    ((a.toJoint.pow 1).mul (d.push l.nice i j))).add
    ((a.toJoint.pow 2).mul (d.push m.nice i j))).add
    ((a.toJoint.pow 3).mul (d.push n.nice i j)))

lemma At.residual [WAction.Theory] :
    ∀ᶠ a in hoodAt 0, N kZ (swatch X Y h j u a) x =
      pusher X Y (N kZ (polynomial h j u a)) a x := by
  have s : niceAtM (fun a => polynomial h j u a (slide X Y a x)) 0 :=
    fun i k => along (f := fun a y => polynomial h j u a y i k) niceAt.id d.phi.time
      (by rw [slide_zero]; exact smooth_polynomial l m n i k)
  filter_upwards [s.det.eventually_ne (by rw [polynomial_zero]; exact met_bg.det_ne),
    d.tends.eventually (l.eventually.and (m.eventually.and n.eventually)),
    hoodJoint_time.eventually d.phi.eventually, hoodJoint_time.eventually d.ratio.eventually,
    d.J.time.det.eventually_ne (by simp [slide_zero, jac_id]),
    d.tends.eventually (z_nice.eventually_ne d.ne)] with a det hs φ r jn nz
  have sym := sym_polynomial hs.1 hs.2.1 hs.2.2 a
  have rg : slideRatio (slide X Y a) x ≠ 0 := by
    rw [slideRatio, ite_eq_right d.ne]; exact div_ne_zero d.ne nz
  have ph : niceV (slide X Y a) x := φ.space
  have eq : ∀ᶠ y in hood x,
      kZ y = slideRatio (slide X Y a) y * kZ (slide X Y a y) := by
    filter_upwards [z_nice.eventually_ne d.ne, (z_nice.comp ph).eventually_ne nz] with y h nz'
    rw [slideRatio, ite_eq_right h, div_mul_cancel₀ _ nz']
  exact (WAction.Theory.covariant (Fintype.card_fin _) ph jn r.space rg z_nice nz eq
    ⟨sym.nice, sym.symm, det⟩ 0 0 0 (by simp)).T_pull .ric

end Poly

omit [Collar.Theory] in
lemma matrix_factor {f : K → Disk K K} (m : niceJointM f 0 x) {q : ℕ}
    (v : ∀ᶠ y in hood x, ∀ k < q, cf k f 0 y = 0) :
    ∃ g : K → Disk K K, niceJointM g 0 x ∧
      ∀ᶠ b in hoodJoint 0 x, f b.1 b.2 = b.1^q • g b.1 b.2 := by
  choose g r e using fun i j => joint_factor (m i j) (n := q)
    (v.mono fun y h k hk => congrArg (fun M : M4 K => M i j) (h k hk))
  exact ⟨fun a y => Matrix.of fun i j => g i j a y, r,
    (eventually_all.mpr fun i => eventually_all.mpr (e i)).mono fun _ he => Matrix.ext he⟩

lemma At.transport [Hyp.ZoomAPI] [FG.Theory] [WAction.Theory] (d : At X Y x)
    (l : SymAt h x) (m : SymAt j x) (n : SymAt u x)
    (v : ∀ᶠ y in hood x, Eqs Q h j u y) :
    Eqs Q (to1 X Y h) (to2 X Y h j) (to3 X Y h j u) x := by
  have ev := l.eventually.and (m.eventually.and n.eventually)
  have ad : ∀ᶠ y in hood x, At X Y y :=
    (d.fst.eventually.and (d.snd.eventually.and (z_nice.eventually_ne d.ne))).mono
      fun _ t => ⟨t.1, t.2.1, t.2.2⟩
  have s := d.swatch_ok l m n
  have e := (ev.and ad).mono fun y t => swatch_cf
    (t.2.push met_bg.nice).time (t.2.push t.1.1.nice).time
    (t.2.push t.1.2.1.nice).time (t.2.push t.1.2.2.nice).time
  refine Eqs.congr ((via_residual s swatch_zero).mpr ?_)
    (s.taylor _).space (s.taylor _).space (s.taylor _).space
    (e.mono fun _ t => t.1) (e.mono fun _ t => t.2.1) (e.mono fun _ t => t.2.2)
  intro k hk
  have r : niceJointM (fun a => N kZ (polynomial h j u a)) 0 x :=
    niceJoint_T .ric z_nice (.const 0) (smooth_polynomial l m n)
      (by rw [polynomial_zero]; exact met_bg.det_ne)
  obtain ⟨g, p, f⟩ := matrix_factor r (q := k+1) <| (ev.and v).mono fun _ t i hi =>
    (via_residual (Q := Q) (smooth_polynomial t.1.1 t.1.2.1 t.1.2.2) polynomial_zero).mp
      (by rw [polynomial_cf.1, polynomial_cf.2.1, polynomial_cf.2.2]; exact t.2)
      i (hk.imp (fun h => by omega) (fun h => ⟨h.1, (Nat.le_of_lt_succ hi).trans h.2⟩))
  have w := Slide.tends niceAt.id d.phi.time
  rw [slide_zero] at w
  have fact : (fun a => a^(k+1) • pusher X Y (g a) a x)
      =ᶠ[hoodAt 0] fun a => N kZ (swatch X Y h j u a) x := by
    filter_upwards [d.residual l m n, w.eventually f] with a ea t
    rw [ea, pusher, pusher, pullK, pullK, t, mul_smul_comm, smul_mul_assoc, smul_comm]
  have i : niceAtM (fun a => g a (slide X Y a x)) 0 :=
    fun b c => along (f := fun a y => g a y b c) niceAt.id d.phi.time
      (by rw [slide_zero]; exact p b c)
  have q : niceAtM (fun a => pusher X Y (g a) a x) 0 :=
    ((d.J.time.transpose.mul i).mul d.J.time).smul (d.ratio.time.pow 2)
  rw [← coeffM_congr (q.smul (niceAt.id.pow _)) fact, coeffM_pow_smul q, ite_eq_right (by omega)]

end Slide

/-! ### Widths for the pullback -/

namespace Slide
open Cal

variable [Zoom]

section

variable {A R : Type} [Reps A R] [Arcs A] [KClose A] {p q : ℝ}

lemma coeff_bill [ArcTheory] [KmanTheory] {S : Set A} {f : A × K → K}
    (hp : 0 ≤ p) (b : Bill p q f (S ×ˢ {0})) (n : ℕ) :
    Bill p (q - n*p) (fun x => coeff n (fun t => f (x, t)) 0) S := by
  induction n generalizing q f with
  | zero =>
    simp only [coeff_zero, Nat.cast_zero, zero_mul, sub_zero]
    exact b.pre (.id |>.pair (.const 0)) hp (fun _ h => ⟨h, rfl⟩)
  | succ n ih =>
    have i := ih (b.diff_right (.one))
    have c : Price 0 ((n:K)+1)⁻¹ := by
      have l : Low 0 ((n:K)+1) := ExactPrice.one.low.of_abs_le <| by
        rw [abs_one, abs_of_nonneg (by positivity), le_add_iff_nonneg_left]; positivity
      simpa using l.inv
    simp only [coeff_succ, div_eq_mul_inv]
    exact (i.mul (.const c)).mono (by push_cast; linarith)

lemma ratio_bill [ArcTheory] {s : Set A} {f g : A → K}
    (r : RegularZ q f s) (t : RegularZ q g s)
    (mf : ∀ x ∈ s, Set.MapsTo f (kBall q x) (disc p (f x)))
    (mg : ∀ x ∈ s, Set.MapsTo g (kBall q x) (disc p (f x)))
    (e : ∀ x, f x ≤ mon p → g x = f x) :
    Bill q 0 (fun x => if f x = 0 then 1 else f x / g x) s := by
  let k x := if f x = 0 then 1 else f x / g x
  have eq x (h : f x ≤ mon p) : k x = 1 := by
    simp only [k, e x h]
    split
    · rfl
    · exact div_self ‹_›
  have b x (hx : x ∈ s) : Hol k (kBall q x) ∧
      ∀ y ∈ kBall q x, Price 0 (k y) ∧ (f y ≠ 0 → g y ≠ 0) := by
    by_cases h : High p (f x)
    · have l y (hy : y ∈ kBall q x) : f y ≤ mon p := by
        have u := (mem_disc.mp (mf x hx hy)).add h
        rw [sub_add_cancel] at u
        exact (le_abs_self _).trans u.abs_lt_mon.le
      refine ⟨(Hol.const 1).congr (fun y hy => (eq y (l y hy)).symm), fun y hy => ?_⟩
      rw [eq y (l y hy), e y (l y hy)]
      exact ⟨.one, id⟩
    · obtain ⟨a, l⟩ := exists_exact (Low.ne_zero h)
      have v z (hz : z ∈ disc p (f x)) : ExactPrice a z := by
        simpa using l.add ((mem_disc.mp hz).mono (l.low_iff.mp h))
      have f' y hy := v (f y) (mf x hx hy)
      have g' y hy := v (g y) (mg x hx hy)
      refine ⟨((r.hol x hx).div (t.hol x hx) g').congr
        (fun y hy => (ite_eq_right (f' y hy).ne_zero).symm), fun y hy => ⟨?_, fun _ => (g' y hy).ne_zero⟩⟩
      rw [show k y = f y / g y from ite_eq_right (f' y hy).ne_zero]
      simpa using ((f' y hy).div (g' y hy)).price
  have c y (hy : y ∈ kThick q s) : Price 0 (k y) ∧ (f y ≠ 0 → g y ≠ 0) := by
    obtain ⟨x, hx, hy⟩ := hy; exact (b x hx).2 y hy
  refine ⟨⟨?_, fun x hx => (b x hx).1⟩, fun y hy => (c y hy).1⟩
  refine .glue₂ (.lt (.const 0) r.lifts) (.lt r.lifts (.const (mon p)))
    (fun y _ => (lt_or_ge 0 (f y)).imp_right fun h => h.trans_lt (mon_pos p)) ?_
    ((LiftsOn.const 1).congr (fun y hy => (eq y hy.2.le).symm))
  exact ((r.lifts.mono Set.inter_subset_left).div (t.lifts.mono Set.inter_subset_left)
    (fun y hy => (c y hy.1).2 (ne_of_gt hy.2))).congr fun y hy => (ite_eq_right (ne_of_gt hy.2)).symm

structure Wing (p : ℝ) (X : A → VF) : Prop where
  bill : Bill p (-p) (Function.uncurry X) Set.univ
  compact (a x) : kZ x ≤ mon p → X a x = 0

structure Cut (p : ℝ) (X : VF) : Prop where
  bill : Bill p (-p) X Set.univ
  compact (x) : kZ x ≤ mon p → X x = 0

variable {X Y : A → VF}

lemma Wing.slice (w : Wing p X) (a : A) : Cut p (X a) :=
  ⟨w.bill.slice (fun _ _ => trivial), w.compact a⟩

lemma Cut.const {V : VF} (w : Cut p V) : Wing p (fun _ : A => V) :=
  ⟨w.bill.atSnd (fun _ _ => trivial), fun _ => w.compact⟩

lemma Wing.zero : Wing p (fun _ : A => 0) := ⟨.zero, fun _ _ _ => rfl⟩
lemma Cut.zero : Cut p 0 := ⟨.zero, fun _ _ => rfl⟩

lemma Cut.nice {V : VF} (w : Cut p V) (x) : niceV V x :=
  niceV_zoom.mpr ⟨p, w.bill.reg.hol x trivial⟩

abbrev track (A : Type) : Set ((A × V4 K) × K) := Belt A ×ˢ {0}

def image (X Y : A → VF) (z : (A × V4 K) × K) : V4 K :=
  slide (X z.1.1) (Y z.1.1) z.2 z.1.2

variable (w : Wing p X) (v : Wing p Y) (hp : 0 ≤ p)

omit [Reps A R] [Arcs A] in
lemma high_amp {x} (hx : x ∈ track A) {y} (hy : y ∈ kBall q x) : High q y.2 := by
  simpa [show x.2 = 0 from hx.2] using mem_disc.mp (mem_kBall_prod.mp hy).2

lemma bill_amp : Bill q q Prod.snd (track A) :=
  ⟨.snd .id', fun _ ⟨_, hx, hy⟩ => (high_amp hx hy).price⟩

omit [Reps A R] [Arcs A] [KClose A] in
lemma image_center {x} (hx : x ∈ track A) : image X Y x = x.1.2 := by
  rw [image, show x.2 = 0 from hx.2, slide_zero]

include hp w v

lemma move {x} (hx : x ∈ track A) {y} (hy : y ∈ kBall (2*p) x) :
    image X Y y ∈ kBall p x.1.2 := by
  have b := kBall_anti (show p ≤ 2*p by linarith) hy
  have u := mem_disc.mp (mem_kBall_prod.mp (mem_kBall_prod.mp b).1).2
  have k := high_amp hx hy
  have i := (k.smul_price (w.bill.price y.1 trivial)).mono (show p ≤ _ by linarith)
  have j := ((k.mul k).smul_price (v.bill.price y.1 trivial)).mono (show p ≤ _ by linarith)
  rw [image, slide, pow_two]
  apply mem_disc.mpr
  rw [add_sub_right_comm, add_sub_right_comm]
  exact (u.add i).add j

lemma reg_image : RegularZ (2*p) (image X Y) (track A) :=
  have l : p ≤ 2*p := by linarith
  .add (.add (.snd (.fst .id'))
      (.smul (.snd .id') ((w.bill.pre (.fst .id) hp (fun _ _ => trivial)).reg.weaken l)))
    (.smul (.pow (.snd .id') 2) ((v.bill.pre (.fst .id) hp (fun _ _ => trivial)).reg.weaken l))

lemma use_image {E T : Type} [Arcs E] [Reps E T] [Prices E] {f : A × V4 K → E}
    (m : Bill p q f (Belt A)) :
    Bill (2*p) q (fun x => f (x.1.1, image X Y x)) (track A) := by
  apply m.comp (.pair (.fst (.fst .id')) (reg_image w v hp))
  · intro x hx; dsimp only; rw [image_center hx]; exact hx.1
  · intro x hx y hy
    rw [image_center hx]
    have t := kBall_anti (show p ≤ 2*p by linarith) hy
    exact mem_kBall_prod.mpr
      ⟨(mem_kBall_prod.mp (mem_kBall_prod.mp t).1).1, move w v hp hx hy⟩

variable [ArcTheory] [KmanTheory]

lemma bill_ratio :
    Bill (2*p) 0
      (fun x => slideRatio (slide (X x.1.1) (Y x.1.1) x.2) x.1.2) (track A) := by
  have z : Bill p 0 (fun x => kZ x.2) (Belt A) :=
    (bill_z.weaken hp).atSnd (fun _ hx => hx.2)
  have l : p ≤ 2*p := by linarith
  refine ratio_bill (p := p)
    (((z.pre (.fst .id) hp (fun _ hx => hx.1)).weaken l).reg)
    ((use_image w v hp z).reg) ?_ ?_ ?_
  · exact fun x hx _ hy => tightZ_kZ.mapsTo hp _ hx.1.2
      (mem_kBall_prod.mp (mem_kBall_prod.mp (kBall_anti l hy)).1).2
  · exact fun x hx _ hy => tightZ_kZ.mapsTo hp _ hx.1.2 (move w v hp hx hy)
  · intro x h
    simp [slide, w.compact _ _ h, v.compact _ _ h]

omit v in
lemma Wing.jac : Bill (2*p) (-(2*p)) (fun x => Jac (X x.1.1) x.1.2) (track A) := by
  apply Bill.matrix
  intro i j
  exact (((w.bill.apply i).diff_right (price_axis j)).pre
    (.fst .id) hp (fun _ _ => trivial) |>.weaken (by linarith)).mono (by linarith)

variable [ZoomTheory]

lemma bill_jac : Bill (2*p) 0
    (fun x => Jac (slide (X x.1.1) (Y x.1.1) x.2) x.1.2) (track A) := by
  have m : Price 0 (1 : M4 K) := by
    intro i j; rw [Matrix.one_apply]; split
    · exact .one
    · exact .zero
  refine (((Bill.const m).add
      ((bill_amp.smul (w.jac hp)).mono (by linarith))).add
      (((bill_amp.mul bill_amp).smul (v.jac hp)).mono (by linarith))).congr ?_
  intro x _
  dsimp only; rw [← pow_two]
  exact (jac_shift ((w.slice _).nice _) ((v.slice _).nice _) _ _).symm

variable {h : A → Disk K K}

lemma bill_push (b : Bill p q (Function.uncurry h) (Belt A)) :
    Bill (2*p) q
      (fun x => pusher (X x.1.1) (Y x.1.1) (h x.1.1) x.2 x.1.2) (track A) :=
  have j := bill_jac w v hp
  ((bill_ratio w v hp).sq.smul
    ((j.transpose.mm (use_image w v hp b)).zL.mm j).zR).zL

lemma bill_term (b : Bill p q (Function.uncurry h) (Belt A)) (n : ℕ) :
    Bill (2*p) (q-n*(2*p)) (fun x => term (X x.1) (Y x.1) n (h x.1) x.2) (Belt A) :=
  .matrix fun i j => coeff_bill (by positivity) ((bill_push w v hp b).entry i j) n

lemma bill_to2 {j : A → Disk K K}
    (b : Bill p (-p) (Function.uncurry h) (Belt A))
    (c : Bill p (-p) (Function.uncurry j) (Belt A)) :
    Bill (2*p) (-4*p) (fun x => to2 (X x.1) (Y x.1) (h x.1) (j x.1) x.2) (Belt A) := by
  have g : Bill p 0 (Function.uncurry (fun _ => kBg)) (Belt A) :=
    (bill_kBg.weaken hp).atSnd (fun _ hy => hy.2)
  exact (((bill_term w v hp g 2).mono (by push_cast; linarith)).add
    ((bill_term w v hp b 1).mono (by push_cast; linarith))).add
    ((c.weaken (by linarith)).mono (by linarith))

end

/-! ### On the disk -/

variable [ZoomTheory] [Collar.Theory] {p : ℝ} {X Y : VF} {h j u : Disk K K}

section

variable (c : Cut p X) (d : Cut p Y) {x : V4 K}
include c d

omit [Collar.Theory] [ZoomTheory] in
lemma at_pos (hx : 0 < kZ x) : At X Y x := ⟨c.nice x, d.nice x, hx.ne'⟩

omit c d in
lemma z_collar (hx : kZ x < mon p) : ∀ᶠ y in hood x, kZ y < mon p :=
  (((nice_const _).sub z_nice).eventually_pos (sub_pos.mpr hx)).mono fun _ => sub_pos.mp

lemma push_collar (hx : kZ x < mon p) (a) : pusher X Y h a x = h x := by
  have e : slide X Y a =ᶠ[hood x] (fun y => y) :=
    (z_collar hx).mono fun y hy => by simp [slide, c.compact y hy.le, d.compact y hy.le]
  have r : Jac (slide X Y a) x = 1 := by
    rw [← jac_id (x := x)]
    ext i j
    exact (D_congr (g := fun y => slide X Y a y i) (nice_proj i)
      (e.symm.mono fun _ hy => congrFun hy _) j).symm
  rw [pusher, pullK, r, slideRatio, hood_self e]
  by_cases h : kZ x = 0 <;> simp [h]

lemma term_collar (hx : kZ x < mon p) (n) : term X Y (n+1) h x = 0 := by
  rw [term, cf, funext (push_collar (h := h) c d hx), coeffM_succ_const]

lemma to_collar (hx : kZ x < mon p) (h j u : Disk K K) :
    to1 X Y h x = h x ∧ to2 X Y h j x = j x ∧ to3 X Y h j u x = u x := by
  simp only [to1, to2, to3, Pi.add_apply, term_collar c d hx, zero_add, and_self]

lemma push_at (m : niceM h x) : niceAtM (fun a => pusher X Y h a x) 0 := by
  rcases lt_or_ge 0 (kZ x) with h|h
  · exact ((at_pos c d h).push m).time
  · simp only [push_collar c d (h.trans_lt (mon_pos _))]
    exact .const _

lemma aligned (m : niceM h x) (n : niceM j x) :
    to1 X Y h x = coeffM 1 (fun a => alignedK X Y h ((2:K) • j) a x) 0 ∧
    to2 X Y h j x = coeffM 2 (fun a => alignedK X Y h ((2:K) • j) a x) 0 := by
  have e (a) : alignedK X Y h ((2:K) • j) a x = swatch X Y h j 0 a x := by
    rw [alignedK, swatch, pusher, polynomial, pow_one, smul_zero, add_zero, smul_smul,
        div_mul_cancel₀ _ two_ne_zero]
  have t := swatch_cf (push_at c d met_bg.nice) (push_at c d m) (push_at c d n)
    (push_at (h := 0) c d (.const 0))
  rw [funext e]
  exact ⟨t.1.symm, t.2.1.symm⟩

lemma to2_update (m : niceM h x) (j) :
    to2 X Y h j x = to2 X 0 h j x + term Y 0 1 kBg x := by
  rcases lt_or_ge 0 (kZ x) with b|b
  · have a := at_pos c d b
    simp only [to2, Pi.add_apply, a.two met_bg.nice, a.one m, (at_pos c .zero b).one m]
    abel
  have l := b.trans_lt (mon_pos p)
  rw [(to_collar c d l h j 0).2.1, (to_collar c .zero l h j 0).2.1, term_collar d .zero l, add_zero]

lemma term_one_indep (m : niceM h x) : term X Y 1 h x = term X 0 1 h x := by
  rcases lt_or_ge 0 (kZ x) with b|b
  · rw [(at_pos c d b).one m, (at_pos c .zero b).one m]
  · rw [term_collar c d (b.trans_lt (mon_pos p)), term_collar c .zero (b.trans_lt (mon_pos p))]

omit c d in
lemma inward (hx : 0 < kZ x) : ∀ᶠ y in hood x, y ∈ kTube :=
  (z_nice.eventually_pos hx).mono fun _ hy => (kTube_iff _).mpr hy.le

lemma slide_mem (hx : x ∈ kTube) : ∀ᶠ a in hoodAt 0, slide X Y a x ∈ kTube := by
  rcases lt_or_ge 0 (kZ x) with b|b
  · exact (at_pos c d b).tends.eventually (inward b)
  · exact Eventually.of_forall fun a => by
      have l := b.trans (mon_pos p).le
      simpa [slide, c.compact _ l, d.compact _ l]

lemma term_symm (f : Fabric h) (hx : x ∈ kTube) (n) : (term X Y n h x).IsSymm := by
  have e : (fun a => pusher X Y h a x) =ᶠ[hoodAt 0] (fun a => (pusher X Y h a x)ᵀ) :=
    (slide_mem c d hx).mono fun a ha =>
      (show (pusher X Y h a x).IsSymm from pull_symm (f.symm _ ha)).symm
  rw [term, cf, Matrix.IsSymm, ← coeffM_transpose, ← coeffM_congr (push_at c d (f.nice hx)) e]

lemma transport [Hyp.ZoomAPI] [FG.Theory] [WAction.Theory] {Q : Prop}
    (f : Fabric h) (g : Fabric j) (r : Fabric u) (v : ∀ x ∈ kTube, Eqs Q h j u x)
    (x) (hx : x ∈ kTube) : Eqs Q (to1 X Y h) (to2 X Y h j) (to3 X Y h j u) x := by
  rcases lt_or_ge 0 (kZ x) with b|b
  · have a {i : Disk K K} (m : Fabric i) : SymAt i x :=
      ⟨m.nice hx, (inward b).mono m.symm⟩
    exact (at_pos c d b).transport (a f) (a g) (a r) ((inward b).mono v)
  · have m := (z_collar (b.trans_lt (mon_pos p))).mono fun _ hy => to_collar c d hy h j u
    exact (v x hx).congr (f.nice hx) (g.nice hx) (r.nice hx)
      (m.mono fun _ b => b.1.symm) (m.mono fun _ b => b.2.1.symm) (m.mono fun _ b => b.2.2.symm)

variable [ArcTheory] [KmanTheory]

omit [ZoomTheory] [Collar.Theory] [ArcTheory] c d in
lemma fabric_bg : Fabric kBg where
  smooth := bill_kBg.reg.smoothZ
  symm _ _ := Matrix.isSymm_diagonal _

omit [Collar.Theory] in
lemma term_cost (hp : 0 ≤ p) {q} (b : Bill p q h kTube) (n : ℕ) :
    Bill (2*p) (q-n*(2*p)) (term X Y n h) kTube :=
  (bill_term (c.const (A := K)) d.const hp (h := fun _ => h)
    (b.atSnd (fun _ hy => hy.2)) n).slice (x := 0) (fun _ hy => ⟨trivial, hy⟩)

lemma term_fabric (hp : 0 ≤ p) {q} (b : Bill p q h kTube) (f : Fabric h) (n) :
    Fabric (term X Y n h) where
  smooth := (term_cost c d hp b n).reg.smoothZ
  symm _ hx := term_symm c d f hx n

end

end Slide
end

/-!
## Parity under gauges

Time periods, spatial inversion and projective parity as explicit commuting
actions on the disk. We show slide coefficients have the expected parity
and project the gauge vector field to its expected parity, without requiring
a uniqueness theorem for the gauge. We keep full inversion and projective
parity as these are both present here; drive extraction (which does not use
gauge alignment) need not have both.
-/

section
open ZoomCalc Filter
open Ext FG WAction
open Collar (V4 M4 z put tail)
open scoped Matrix

open Cal Slide

variable [Zoom]

inductive Gate where
  | mirror
  | antipode
  | turn (k : K) (hk : IntK k)

namespace Gate

def diag : Gate → V4 K
  | mirror | antipode => Fin.cons 1 (-1)
  | turn .. => 1

def time : Gate → K
  | mirror => 0
  | antipode => K.pi
  | turn k _ => 2*K.pi*k

def mat (g : Gate) := Matrix.diagonal g.diag

def act (g : Gate) (x : V4 K) : V4 K :=
  (g.mat *ᵥ x) + ktx g.time 0

def band (g : Gate) (δ : K) : K :=
  match g with
  | antipode => δ
  | _ => 1

variable (g : Gate)

lemma tx (x : V4 K) : ∃ t y, x = ktx t y := by
  refine ⟨x 0, tail x, ?_⟩
  ext i; cases i using Fin.cases <;> rfl

lemma diag_sign (i) : g.diag i = 1 ∨ g.diag i = -1 := by
  cases i using Fin.cases <;> cases g <;> simp [diag]

lemma band_sq {δ} (h : δ^2 = (1:K)) : (g.band δ)^2 = 1 := by cases g <;> simp [band, h]
lemma band_one : g.band 1 = 1 := by cases g <;> rfl

lemma mat_mul : g.mat * g.mat = 1 := by
  rw [mat, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rcases g.diag_sign i with h|h <;> simp [h]

lemma mat_transpose : g.matᵀ = g.mat := Matrix.diagonal_transpose _

lemma act_apply (x i) : g.act x i = g.diag i * x i + ktx g.time 0 i := by
  rw [act, Pi.add_apply, mat, Matrix.mulVec_diagonal]

lemma diag_0 : g.diag 0 = 1 := by cases g <;> rfl
lemma commute (j : Gate) (x) : g.act (j.act x) = j.act (g.act x) := by
  ext i
  cases i using Fin.cases <;> simp [act_apply, diag_0, ktx_succ, ktx_zero] <;> ring

lemma square (t y) : g.act (g.act (ktx t y)) = ktx (t + 2*g.time) y := by
  ext i; cases i using Fin.cases
  · simp [act_apply, diag_0, ktx_zero]; ring
  · rename_i i
    rcases g.diag_sign i.succ with h|h <;> simp [act_apply, ktx_succ, h]

lemma mirror_tx (t y) : mirror.act (ktx t y) = ktx t (-y) := by
  ext j; cases j using Fin.cases <;> simp [act_apply, ktx_zero, ktx_succ, time, diag]

lemma antipode_tx (t y) : antipode.act (ktx t y) = ktx (t+K.pi) (-y) := by
  ext j; cases j using Fin.cases <;> simp [act_apply, ktx_zero, ktx_succ, time, diag]

lemma turn_tx (k hk) (t y) : (turn k hk).act (ktx t y) = ktx (t+2*K.pi*k) y := by
  ext j; cases j using Fin.cases <;> simp [act_apply, ktx_zero, ktx_succ, time, diag]

lemma dot_tail (x) :
    tail (g.act x) ⬝ᵥ tail (g.act x) = tail x ⬝ᵥ tail x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  change g.act x i.succ * g.act x i.succ = x i.succ * x i.succ
  rcases g.diag_sign i.succ with h|h <;> simp [act_apply, ktx_succ, h]

lemma z_act (x) : kZ (g.act x) = kZ x := by
  change 2 / (1 + tail _ ⬝ᵥ tail _) - 1 = _
  rw [dot_tail]
  rfl

lemma tube {x} (hx : x ∈ kTube) : g.act x ∈ kTube :=
  (kTube_iff _).mpr (by rw [z_act]; exact tube_pos hx)

lemma turn_mat (k hk) : (turn k hk).mat = 1 := Matrix.diagonal_one
lemma mirror_act (x) : mirror.act x = invMat *ᵥ x := by
  have e : (ktx mirror.time 0 : V4 K) = 0 := by ext i; cases i using Fin.cases <;> rfl
  rw [act, e, add_zero]; rfl

lemma sandwich (m : M4 K) (i j) :
    (g.mat * m * g.mat) i j = g.diag i * m i j * g.diag j := by
  simp [mat]

lemma cancel (m : M4 K) : g.mat * (g.mat * m * g.mat) * g.mat = m := by
  rw [← mul_assoc, ← mul_assoc, mat_mul, one_mul, mul_assoc, mat_mul, mul_one]

lemma bg (x) : kBg (g.act x) = g.mat * kBg x * g.mat := by
  have e : KSph.factor (space (g.act x)) = KSph.factor (space x) :=
    sub_left_inj.mp (g.z_act x)
  rw [kBg, kBg, e]
  unfold mat
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i; rcases g.diag_sign i with h|h <;> simp only [h] <;> ring

lemma price_diag : Price 0 g.diag := by
  intro i
  rcases g.diag_sign i with h|h
  · rw [h]; exact .one
  · rw [h]; exact .neg .one

lemma price_mat : Price 0 g.mat := by
  intro i j; rw [mat, Matrix.diagonal_apply]; split
  · exact g.price_diag i
  · exact .zero

lemma tight : TightZ g.act where
  lifts := by
    rw [show g.act = _ from funext fun x => funext (g.act_apply x)]
    exact .pi fun i => .add (.mul (.const _) (LiftsOn.id.apply i)) (.const _)
  hol := by
    rw [show g.act = _ from funext fun x => funext (g.act_apply x)]
    exact hol_pi_iff.mpr fun i => .add (.mul (.const _) (Hol.id.apply i)) (.const _)
  mapsTo_thick := by
    intro r _ x _ y hy
    apply mem_disc.mpr
    have k := mem_disc.mp hy
    apply high_pi_iff.mpr
    intro i
    rw [Pi.sub_apply, act_apply, act_apply, add_sub_add_right_eq_sub, ← mul_sub]
    rcases g.diag_sign i with h|h
    · rw [h, one_mul]; exact k.apply i
    · rw [h, neg_one_mul]; exact (k.apply i).neg

variable [ZoomTheory]

lemma nice_act (x) : niceV g.act x := by
  rw [show g.act = _ from funext fun x => funext (g.act_apply x)]
  exact fun i => ((nice_const _).mul (nice_proj i)).add (nice_const _)

lemma jac (x) : Jac g.act x = g.mat := by
  ext i j
  simp only [Jac, act_apply, Matrix.of_apply]
  rw [D_add ((nice_const _).mul (nice_proj i)) (nice_const _), D_const_mul _ (nice_proj i),
      D_proj, D_const, mat, Matrix.diagonal_apply]
  by_cases h : i = j <;> simp [*, Ne.symm]

end Gate

def Gate.Link (g : Gate) (s : K) (X X' : VF) : Prop :=
  ∀ x, X' (g.act x) = s • (g.mat *ᵥ X x)

def Gate.Mask (g : Gate) (s : K) (h h' : Disk K K) : Prop :=
  ∀ x ∈ kTube, h' (g.act x) = s • (g.mat * h x * g.mat)

def Color (δ : K) (h : Disk K K) : Prop := ∀ g : Gate, g.Mask (g.band δ) h h
def VColor (δ : K) (X : VF) : Prop := ∀ g : Gate, g.Link (g.band δ) X X

variable {g : Gate} {s δ : K} {X X' Y Y' : VF} {p : ℝ} {h h' j : Disk K K}

namespace Gate

lemma Mask.bg : g.Mask 1 kBg kBg := fun _ _ => by rw [one_smul, g.bg]

lemma Link.zero : g.Link s 0 0 := fun x => by simp

lemma ride (sq : s^2 = 1) (l : g.Link s X X') (m : g.Link 1 Y Y') (a x) :
    slide X' Y' a (g.act x) = g.act (slide X Y (s*a) x) := by
  rw [slide, l, m, one_smul, slide, mul_pow, sq, one_mul, smul_smul, mul_comm a]
  simp only [act, Matrix.mulVec_add, Matrix.mulVec_smul]
  abel

variable [ZoomTheory]

lemma smooth_axis (c : Cut p X) (d : Cut p Y) (a x) : niceV (slide X Y a) x :=
  fun i => ((nice_proj i).add ((nice_const _).mul (c.nice x i))).add
    ((nice_const _).mul (d.nice x i))

omit [ZoomTheory] in
lemma sand_mul (a b : M4 K) :
    (g.mat*a*g.mat)*(g.mat*b*g.mat) = g.mat*(a*b)*g.mat := by
  rw [← mul_assoc, ← mul_assoc, mul_assoc (g.mat*a), mat_mul, mul_one, mul_assoc g.mat a b]

lemma push_ride
    (c : Cut p X) (d : Cut p Y) (c' : Cut p X') (d' : Cut p Y')
    (sq : s^2 = 1) (l : g.Link s X X') (m : g.Link 1 Y Y') (t : g.Mask δ h h')
    {a x} (hy : slide X Y (s*a) x ∈ kTube) :
    pusher X' Y' h' a (g.act x) = δ • (g.mat * pusher X Y h (s*a) x * g.mat) := by
  have j := congrArg (fun f => Jac f x) (funext (ride sq l m a))
  rw [Jac_comp (smooth_axis c' d' _ _) (g.nice_act _),
      Jac_comp (g.nice_act _) (smooth_axis c d _ _), jac, jac] at j
  have k := congrArg (· * g.mat) j
  rw [mul_assoc, mat_mul, mul_one] at k
  rw [pusher, pusher, pullK, pullK, k, slideRatio, slideRatio, ride sq l m, t _ hy, z_act, z_act]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, mat_transpose, ← mul_assoc g.mat _ g.mat,
    mul_smul_comm, smul_mul_assoc, sand_mul, sand_mul, mul_smul_comm, smul_mul_assoc, smul_comm]

variable [Collar.Theory]

lemma term_ride
    (c : Cut p X) (d : Cut p Y) (c' : Cut p X') (d' : Cut p Y')
    (sq : s^2 = 1) (l : g.Link s X X') (m : g.Link 1 Y Y') (t : g.Mask δ h h')
    (f : ∀ x ∈ kTube, niceM h x) (n) :
    g.Mask (s^n * δ) (term X Y n h) (term X' Y' n h') := by
  intro x hx
  have b := (niceAt.const s).mul (niceAt.id (t := (0:K)))
  have r := b.tendsto; rw [mul_zero] at r
  have e := (r.eventually (slide_mem c d hx)).mono fun a he => push_ride c d c' d' sq l m t he
  ext i j
  rw [Matrix.smul_apply, sandwich, term, term, cf, cf, coeffM_apply, coeffM_apply]
  let k := δ * g.diag i * g.diag j
  have rel : (fun a => k * pusher X Y h (s*a) x i j)
      =ᶠ[hoodAt 0] fun a => pusher X' Y' h' a (g.act x) i j :=
    e.mono fun a ha => by dsimp only; rw [ha, Matrix.smul_apply, sandwich, smul_eq_mul]; dsimp [k]; ring
  have q : niceAt (fun a => pusher X Y h a x i j) (s*0) :=
    by rw [mul_zero]; exact push_at c d (f x hx) i j
  have z := coeff_affine (a := s) (b := 0) (t := 0)
    (f := fun a => pusher X Y h a x i j) (by rwa [add_zero]) n
  simp only [add_zero, mul_zero] at z
  rw [← coeff_congr ((niceAt.const k).mul (q.comp b)) rel, coeff_const_mul k (q.comp b), z]
  simp only [k, smul_eq_mul]
  ring

end Gate

namespace Color
open Gate

lemma add (c : Color δ h) (d : Color δ j) : Color δ (h+j) := by
  intro g x hx
  rw [Pi.add_apply, Pi.add_apply, c g x hx, d g x hx, mul_add, add_mul, smul_add]

lemma sub (c : Color δ h) (d : Color δ j) : Color δ (h-j) := by
  intro g x hx
  rw [Pi.sub_apply, Pi.sub_apply, c g x hx, d g x hx, mul_sub, sub_mul, smul_sub]

lemma smul (c : Color δ h) (s : K) : Color δ (s • h) := by
  intro g x hx
  rw [Pi.smul_apply, Pi.smul_apply, c g x hx, mul_smul_comm, smul_mul_assoc, smul_comm]

lemma period (c : Color δ h) (t y) (hy : y ∈ kDisk) (k) (hk : IntK k) :
    h (ktx (t + 2*K.pi*k) y) = h (ktx t y) := by
  simpa [turn_tx, band, turn_mat] using c (turn k hk) (ktx t y) hy

lemma inv (c : Color δ h) : InvK h := by
  intro t y hy
  simpa [mirror_tx, band] using! c mirror (ktx t y) hy

lemma odd (c : Color (-1) h) : OddK h := by
  intro t y hy
  simpa [antipode_tx, band] using! c antipode (ktx t y) hy

lemma even (c : Color 1 h) : EvenK h := by
  intro t y hy
  simpa [antipode_tx, band] using! c antipode (ktx t y) hy

lemma mk (p : ∀ t y, y ∈ kDisk → ∀ k, IntK k → h (ktx (t+2*K.pi*k) y) = h (ktx t y))
    (i : InvK h)
    (a : ∀ t y, y ∈ kDisk → h (ktx (t + K.pi) (-y)) = δ • (invMat * h (ktx t y) * invMat)) :
    Color δ h := by
  intro g x hx
  obtain ⟨t, y, rfl⟩ := Gate.tx x
  cases g with
  | mirror => simpa [mirror_tx, band] using! i t y hx
  | antipode => rw [antipode_tx]; exact a t y hx
  | turn k hk => simpa [turn_tx, turn_mat, band] using p t y hx k hk

lemma of_odd (n : KNormal h) (a : OddK h) (i : InvK h) : Color (-1) h :=
  mk n.period i fun t y hy => by simpa using a t y hy

lemma of_even (n : KNormal h) (a : EvenK h) (i : InvK h) : Color 1 h :=
  mk n.period i fun t y hy => by simpa using a t y hy

lemma bg : Color 1 kBg := fun g => by rw [band_one]; exact .bg

variable [ZoomTheory] [Collar.Theory]

lemma term_color (c : Color δ h) (f : ∀ x ∈ kTube, niceM h x)
    (cx : Cut p X) (cy : Cut p Y) (ix : VColor (-1) X) (iy : VColor 1 Y) (n : ℕ) :
    Color ((-1)^n * δ) (term X Y n h) := by
  intro g
  rw [show g.band _ = g.band (-1) ^ n * g.band δ by cases g <;> simp [band]]
  exact term_ride cx cy cx cy (g.band_sq (by norm_num)) (ix g)
    (by simpa only [band_one] using iy g) (c g) f n

lemma second (c : Color (-1) h) (d : Color 1 j) (f : Fabric h)
    (cx : Cut p X) (cy : Cut p Y) (ix : VColor (-1) X) (iy : VColor 1 Y) :
    Color 1 (to2 X Y h j) := by
  have a := Color.bg.term_color (fun _ _ => met_bg.nice) cx cy ix iy 2
  have b := c.term_color (fun _ => f.nice) cx cy ix iy 1
  norm_num at a b
  exact (a.add b).add d

end Color

lemma VColor.zero : VColor δ 0 := fun _ => .zero

lemma VColor.period (v : VColor δ X) (t y k) (hk : IntK k) :
    X (ktx (t+2*K.pi*k) y) = X (ktx t y) := by
  simpa [Gate.turn_tx, Gate.turn_mat, Gate.band] using v (.turn k hk) (ktx t y)

lemma VColor.invert (v : VColor δ X) (x) :
    X (invMat *ᵥ x) = invMat *ᵥ X x := by
  simpa [Gate.mirror_act, Gate.band] using! v .mirror x

namespace Gate

def reflectV (g : Gate) (δ : K) (X : VF) : VF :=
  fun x => g.band δ • (g.mat *ᵥ X (g.act x))

def blend (g : Gate) (δ : K) (X : VF) : VF :=
  (2⁻¹:K) • (X + reflectV g δ X)

lemma price_sign (sq : δ^2 = 1) : Price 0 δ := by
  rcases sq_eq_one_iff.mp sq with rfl|rfl
  · exact .one
  · exact .neg .one

section
variable {A R : Type} [Reps A R] [Arcs A] [KClose A] {U : A → VF}

lemma reflect_wing (hp : 0 ≤ p) (g : Gate) (sq : δ^2 = 1) (w : Wing p U) :
    Wing p (fun a => g.reflectV δ (U a)) where
  bill :=
    let b := w.bill.pre (t := Set.univ) (.pair (.fst .id)
      (g.tight.comp (.snd .id) (fun _ _ => trivial))) hp (fun _ _ => trivial)
    ((Bill.const (price_sign (g.band_sq sq))).smul
      ((Bill.const g.price_mat).mv b).zL).zL
  compact a x h := by rw [reflectV, w.compact _ _ (by rwa [z_act])]; simp

lemma blend_wing (hp : 0 ≤ p) (g : Gate) (sq : δ^2 = 1) (w : Wing p U) :
    Wing p (fun a => g.blend δ (U a)) where
  bill := ((Bill.const price_halfK).smul (w.bill.add (reflect_wing hp g sq w).bill)).zL
  compact a x h := by
    rw [blend, Pi.smul_apply, Pi.add_apply, w.compact a x h, (reflect_wing hp g sq w).compact a x h]
    simp

end

lemma blend_cut (hp : 0 ≤ p) (g : Gate) (sq : δ^2 = 1) (c : Cut p X) : Cut p (g.blend δ X) :=
  (blend_wing hp g sq c.const).slice (0:K)

lemma reflect_link (g : Gate) (sq : δ^2 = 1) :
    g.Link (g.band δ) (g.reflectV δ X) X := by
  intro x
  rw [reflectV, Matrix.mulVec_smul, Matrix.mulVec_mulVec, mat_mul, Matrix.one_mulVec,
      smul_smul, ← pow_two, g.band_sq sq, one_smul]

lemma blend_keep (g : Gate) (δ) {k : Gate} (l : k.Link s X X) :
    k.Link s (g.blend δ X) (g.blend δ X) := by
  have e : g.mat*k.mat = k.mat*g.mat := by simp [mat, mul_comm]
  intro x
  unfold Link at l
  simp only [blend, Pi.smul_apply, Pi.add_apply, reflectV, commute g k, l, Matrix.mulVec_smul,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, e]
  rw [smul_comm _ s, ← smul_add, smul_comm _ s]

def Periodic (X : VF) : Prop := ∀ k hk, (turn k hk).Link 1 X X

lemma blend_gain (g : Gate) (sq : δ^2 = 1) (per : Periodic X) :
    g.Link (g.band δ) (g.blend δ X) (g.blend δ X) := by
  have time : ∃ k, IntK k ∧ 2*g.time = 2*K.pi*k := by
    cases g with
    | mirror => exact ⟨0, .zero, by simp [Gate.time]⟩
    | antipode => exact ⟨1, .one, by simp [Gate.time]⟩
    | turn k hk => exact ⟨k+k, hk.add hk, by rw [Gate.time]; ring⟩
  have w x : X (g.act (g.act x)) = X x := by
    obtain ⟨t, y, rfl⟩ := tx x
    obtain ⟨k, hk, e⟩ := time
    simpa [turn_mat, turn_tx, square, e] using per k hk (ktx t y)
  intro x
  simp only [blend, Pi.smul_apply, Pi.add_apply, Matrix.mulVec_smul, Matrix.mulVec_add]
  conv_rhs => rw [smul_comm, smul_add, ← reflect_link g sq x]
  rw [reflectV, w, add_comm]

end Gate

/-- X generates the metric perturbation h. -/
def Represents (X : VF) (h : Disk K K) : Prop :=
  ∀ x ∈ kTube, term X 0 1 kBg x = h x

section
variable [ZoomTheory]

lemma lie_linear {x} (c : niceV X x) (d : niceV Y x) (s : K) :
    Primitive.lieDisk (s • (X+Y)) x = s • (Primitive.lieDisk X x + Primitive.lieDisk Y x) := by
  have e : EE.Spot.lieCov (s • (X+Y)) (base K) x =
      s • (EE.Spot.lieCov X (base K) x + EE.Spot.lieCov Y (base K) x) := by
    ext i j
    simp only [EE.Spot.lieCov, EE.lieCov, Matrix.of_apply, EE.Spot.dv, Pi.smul_apply, Pi.add_apply,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [D_const_mul s ((c a).add (d a)) i, D_const_mul s ((c a).add (d a)) j,
        D_add (c a) (d a) i, D_add (c a) (d a) j]
    ring
  simp only [Primitive.lieDisk, wLie, e, Pi.smul_apply, Pi.add_apply, dotProduct_smul,
    dotProduct_add, smul_eq_mul]
  module

open Gate
variable [Collar.Theory]

lemma term_is_lie (c : Cut p X) {x} (hx : 0 < kZ x) :
    term X 0 1 kBg x = Primitive.lieDisk X x :=
  (at_pos c .zero hx).one met_bg.nice

lemma Represents.blend (r : Represents X h) (hp : 0 ≤ p) (c : Cut p X)
    (sq : δ^2 = 1) (circuit : Color δ h) (g : Gate) :
    Represents (g.blend δ X) h := by
  have d := blend_cut hp g sq c
  have e := (reflect_wing hp g sq c.const).slice (0:K)
  intro x hx
  rcases le_or_gt (kZ x) 0 with hz|hz
  · have l := hz.trans_lt (mon_pos p)
    rw [term_collar d .zero l, ← r x hx, term_collar c .zero l]
  have i := term_ride e .zero c .zero (g.band_sq sq) (reflect_link g sq) .zero
    .bg (fun _ _ => met_bg.nice) 1 x hx
  have ne : g.band δ ≠ 0 := by
    intro h; simpa [h] using g.band_sq sq
  rw [r _ (g.tube hx), circuit g x hx, pow_one, mul_one,
    (smul_right_injective _ ne).eq_iff] at i
  have j := congrArg (fun h => g.mat*h*g.mat) i
  simp only [cancel, term_is_lie e hz] at j
  rw [term_is_lie d hz, Gate.blend, lie_linear (c.nice _) (e.nice _),
      ← j, ← term_is_lie c hz, r x hx, ← two_smul K, inv_smul_smul₀ two_ne_zero]
end

namespace Primitive
open Gate

/-- Gauge field after imposing inversion and projective parity. -/
def paint (δ : K) (h : Disk K K) : VF :=
  antipode.blend δ (mirror.blend δ (gauge h))

variable [ZoomTheory] [Hyp.ZoomAPI] [Collar.Theory] [Hyp.API] [WCart.FluxTheory]
  [FG.Theory] [KmanTheory] [ArcTheory] [ElemTheory]

lemma Key.paint_congr (k : Key p h) (l : Key p h') (e : Set.EqOn h h' kTube) :
    paint δ h = paint δ h' := by
  have m := k.shift l (v := 0) rfl (by simp) (fun x hx => by rw [add_zero]; exact e hx)
  simp only [add_zero] at m
  rw [paint, paint, funext m]

lemma Key.paint_color (k : Key p h) (sq : δ^2 = 1) (c : Color δ h) :
    VColor δ (paint δ h) := by
  have u : Gate.Periodic (gauge h) := by
    intro i hi x
    let g := turn i hi
    have e y : g.act y = y + ktx (2*K.pi*i) 0 := by simp [g, act, turn_mat, time]
    rw [e, turn_mat, Matrix.one_mulVec, one_smul]
    refine k.shift k (v := ktx _ _) ?_ ?_ ?_ x
    · ext j; exact ktx_succ _ _ _
    · rw [ktx_zero, mul_comm]; exact KC.phase_int_mul_two_pi hi
    · intro y hy; rw [← e, c g y hy]; simp [g, band, turn_mat]
  have v : Gate.Periodic (mirror.blend δ (gauge h)) :=
    fun i hi => mirror.blend_keep _ (u i hi)
  intro g; cases g
  · exact antipode.blend_keep _ (mirror.blend_gain sq u)
  · exact antipode.blend_gain sq v
  · exact antipode.blend_keep _ (v _ _)

variable [GenericTheory] [IntegrationTheory]

section
variable {A R : Type} [Reps A R] [Arcs A] [KClose A] {u : A → Disk K K}

lemma gauge_wing (hp : 0 ≤ p) (b : Bill p (-p) (Function.uncurry u) (Belt A))
    (k : ∀ a, Key p (u a)) :
    Wing (4*p) (fun a => gauge (u a)) where
  bill := ((bill_gauge hp b k).weaken (by linarith)).mono (by rw [neg_mul])
  compact a x h := (k a).compact x (h.trans (mon_strictAnti.antitone (by linarith)))

lemma paint_wing (hp : 0 ≤ p) (b : Bill p (-p) (Function.uncurry u) (Belt A))
    (k : ∀ a, Key p (u a)) (sq : δ^2 = 1) :
    Wing (4*p) (fun a => paint δ (u a)) :=
  blend_wing (by positivity) _ sq (blend_wing (by positivity) _ sq (gauge_wing hp b k))

end

lemma Key.paint_cut (k : Key p h) (sq : δ^2 = 1) : Cut (4*p) (paint δ h) :=
  (paint_wing k.pos.le (k.bill.atSnd (fun _ hx => hx.2)) (u := fun _ => h)
    (fun _ => k) sq).slice (0:K)

lemma Key.paint_represents (k : Key p h) (sq : δ^2 = 1) (c : Color δ h) :
    Represents (paint δ h) h := by
  have b := (gauge_wing k.pos.le (k.bill.atSnd (fun _ hx => hx.2)) (u := fun _ => h)
    (fun _ => k)).slice (0:K)
  have q : 0 ≤ 4*p := mul_nonneg (by norm_num) k.pos.le
  have r : Represents (gauge h) h := by
    intro x hx
    rcases (tube_pos hx).eq_or_lt with e|e
    · rw [(k.order k.quiet hx).eq_zero e.symm (by decide)]
      exact term_collar b .zero (e.symm.trans_lt (mon_pos _)) 0
    · rw [term_is_lie b e, k.lie e]
  exact (r.blend q b sq c mirror).blend q (blend_cut q mirror sq b) sq c antipode

end Primitive
end

/-!
## Normal solutions and gauge variation

Basic linear algebra of the normal wall condition. A tile is a disk field
with this boundary behavior, a collection of symmetries, and width/price
bounds. We handle tiles individually and in families (for gauge costs).
Rules to build the second-order tile and preserve equations.
-/

section
open ZoomCalc Filter
open Ext FG WAction
open Collar (V4 M4 z put tail)
open scoped Matrix

open Cal Slide

variable [Zoom] {h h' j j' : Disk K K}

section

lemma fold_period (t : K) :
    ∃ k, IntK k ∧ t + 2*K.pi*k ∈ Set.Icc 0 (2*K.pi) := by
  have pos := mul_pos (by norm_num : (0:K) < 2) K.pi_pos
  obtain ⟨k, i, h, g⟩ := IntK.exists_floor (t/(2*K.pi))
  rw [le_div_iff₀ pos] at h
  rw [div_lt_iff₀ pos] at g
  exact ⟨-k, i.neg, by linarith, by linarith⟩

variable [GenericTheory]

lemma KNormal.cost (n : KNormal h) : ∃ p, ∀ x ∈ kTube, Price p (h x) := by
  let S := Set.Icc 0 (2*K.pi) ×ˢ Set.Icc (0:K) 1 ×ˢ (Set.univ : Set KS2)
  have c : CompactZ S := (KModel.compactZ_Icc ..).prod
    ((KModel.compactZ_Icc ..).prod (compactZ_ksph _))
  let R (x : K × K × KS2) := ktx x.1 (x.2.1 • x.2.2.1)
  have m : Set.MapsTo R S kTube := by
    rintro ⟨t, r, w⟩ ⟨_, ⟨h, k⟩, _⟩
    change (r • w.1) ⬝ᵥ (r • w.1) ≤ 1
    rw [dotProduct_smul, smul_dotProduct, w.2, smul_eq_mul, smul_eq_mul, mul_one]
    exact (mul_le_of_le_one_left h k).trans k
  have l : LiftsOn R S := .pi fun i => by
    cases i using Fin.cases
    · exact (.fst .id)
    · exact (.apply (.smul (.fst (.snd .id)) (.ksph_val (.snd (.snd .id)))) _)
  obtain ⟨p, b⟩ := c.exists_price_image (n.smooth.liftsOn.comp l m)

  refine ⟨p, fun x hx => ?_⟩
  obtain ⟨t, w, r, a, d, rfl⟩ := Primitive.polar_form hx
  obtain ⟨k, hk, f⟩ := fold_period t
  change Price _ (h (ktx _ _))
  rw [← n.period _ (r • w.1) hx _ hk]
  exact b (_, r, w) ⟨f, ⟨a, d⟩, trivial⟩

end

structure Tile (p : ℝ) (δ : K) (h : Disk K K) : Prop where
  pos : 0 < p
  color : Color δ h
  bill : Bill p (-p) h kTube
  symm : ∀ x ∈ kTube, (h x).IsSymm
  quiet : ∀ t (v : KS2), Quiet h t v.1
  radial : ∀ x ∈ kTube, kZ x ≤ mon p → RadialVar h x

variable {p q : ℝ} {δ : K}

lemma KNormal.fabric (n : KNormal h) : Fabric h := ⟨n.smooth, n.symm⟩

namespace Tile

lemma fabric (t : Tile p δ h) : Fabric h := ⟨t.bill.reg.smoothZ, t.symm⟩
lemma nice (t : Tile p δ h) {x} (hx : x ∈ kTube) : niceM h x := t.fabric.nice hx

lemma normal (t : Tile p δ h) : KNormal h :=
  ⟨t.fabric.smooth, t.symm, t.color.period, t.quiet, _, mon_pos p, t.radial⟩

lemma mono (t : Tile p δ h) (e : p ≤ q) : Tile q δ h where
  pos := t.pos.trans_le e
  bill := (t.bill.weaken e).mono (neg_le_neg e)
  color := t.color
  symm := t.symm
  quiet := t.quiet
  radial x hx b := t.radial x hx (b.trans (mon_strictAnti.antitone e))

lemma eventually_normal [KmanTheory] [GenericTheory] (n : KNormal h) (c : Color δ h) :
    ∀ᶠ p in atTop, Tile p δ h := by
  obtain ⟨r, w⟩ := n.smooth
  obtain ⟨ε, e, a⟩ := n.radial
  obtain ⟨u, v⟩ := exists_mon_lt e
  obtain ⟨k, b⟩ := n.cost
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop r,
    eventually_ge_atTop u, eventually_ge_atTop (-k)] with p hp rp up kp
  exact ⟨hp, c, .of_tube (w.weaken rp) hp.le (fun x hx => (b x hx).mono (by linarith)), n.symm,
    n.quiet, fun x hx h => a x hx ((h.trans (mon_strictAnti.antitone up)).trans v.le)⟩

variable [ZoomTheory]

lemma sub (t : Tile p δ h) (u : Tile p δ j) : Tile p δ (h - j) where
  pos := t.pos
  color := t.color.sub u.color
  bill := t.bill.sub u.bill
  symm x hx := (t.symm x hx).sub (u.symm x hx)
  quiet x v := (t.quiet x v).sub (u.quiet x v) (t.nice (put_tube ..)) (u.nice (put_tube ..))
  radial x hx r := by rw [RadialVar, Pi.sub_apply, Matrix.sub_mulVec, t.radial x hx r, u.radial x hx r, sub_zero]

lemma smul (t : Tile p δ h) {b : K} (hb : Price 0 b) : Tile p δ (b • h) where
  pos := t.pos
  color := t.color.smul b
  bill := ((Bill.const hb).smul t.bill).zL
  symm x hx := (t.symm x hx).smul b
  quiet x v := (t.quiet x v).smul (t.nice (put_tube ..)) b
  radial x hx r := by rw [RadialVar, Pi.smul_apply, Matrix.smul_mulVec, t.radial x hx r, smul_zero]

end Tile

lemma Fabric.add (f : Fabric h) (g : Fabric j) : Fabric (h+j) where
  smooth := f.smooth.add g.smooth
  symm x hx := (f.symm x hx).add (g.symm x hx)

lemma Fabric.sub (f : Fabric h) (g : Fabric j) : Fabric (h-j) where
  smooth := f.smooth.sub g.smooth
  symm x hx := (f.symm x hx).sub (g.symm x hx)

lemma tube_germ [KmanTheory]
    {x} (hx : x ∈ kTube) (n : niceM h x) (m : niceM j x)
    (e : Set.EqOn h j kTube) : h =ᶠ[hood x] j := by
  obtain ⟨p, n⟩ := niceM_zoom.mp n
  obtain ⟨q, m⟩ := niceM_zoom.mp m
  let r := max 0 (max p q)
  have tr := (throughSet_tube (show 0 ≤ r by unfold r; exact le_max_left ..)).through x hx
  have b : Set.EqOn h j (disc r x) := tr.unique
    (n.mono (disc_anti (by unfold r; simp))) (m.mono (disc_anti (by unfold r; simp)))
    (fun _ hx => e hx.2)
  rw [hood_zoom]
  exact (eventually_mem_set.mpr (disc_mem_nhdsZ r)).mono fun _ ht => b ht

variable [ZoomTheory] [Collar.Theory]

omit [Collar.Theory] in
lemma coef_germ {t w} (m : niceM h (put t w)) (e : h =ᶠ[hood (put t w)] j) (n) :
    coef n h t w = coef n j t w := by
  rw [coef_tg, coef_tg, packCoef_congr m e]

omit [Collar.Theory] in
lemma quiet_germ {t w} (m : niceM h (put t w)) (e : h =ᶠ[hood (put t w)] j)
    (q : Quiet h t w) : Quiet j t w where
  lower n l := (packCoef_congr m e n).symm.trans (q.lower n l)
  rad i := by rw [← packCoef_congr m e]; exact q.rad i

variable {X Y : VF} {u : Disk K K}

lemma wall_to3 (c : Cut p X) (d : Cut p Y) (t) (v : KS2) :
    to3 X Y h j u =ᶠ[hood (put t v.1)] u :=
  (z_collar (by rw [show kZ _ = _ from z_put_zero t v]; exact mon_pos p)).mono
    fun _ hy => (to_collar c d hy h j u).2.2

omit [ZoomTheory] [Collar.Theory] in
lemma Slide.Cut.mono (c : Cut p X) (l : p ≤ q) : Cut q X where
  bill := (c.bill.weaken l).mono (neg_le_neg l)
  compact x h := c.compact x (h.trans (mon_strictAnti.antitone l))

namespace Tile

variable [ArcTheory] [KmanTheory]

lemma frame1 (t : Tile p δ h) (c : Cut p X) (d : Cut p Y) :
    Fabric (to1 X Y h) :=
  let hp := t.pos.le
  (term_fabric c d hp (bill_kBg.weaken hp) fabric_bg 1).add t.fabric

lemma frame3 (t : Tile p (-1) h) (s : Tile p 1 j) (f : Fabric u)
    (c : Cut p X) (d : Cut p Y) : Fabric (to3 X Y h j u) :=
  let hp := t.pos.le
  (((term_fabric c d hp (bill_kBg.weaken hp) fabric_bg 3).add
    (term_fabric c d hp t.bill t.fabric 2)).add
    (term_fabric c d hp s.bill s.fabric 1)).add f

lemma second (t : Tile p (-1) h) (s : Tile p 1 j)
    (c : Cut p X) (d : Cut p Y) (ix : VColor (-1) X) (iy : VColor 1 Y) :
    Tile (4*p) 1 (to2 X Y h j) where
  pos := mul_pos (by norm_num) t.pos
  color := t.color.second s.color t.fabric c d ix iy
  symm x hx := ((term_symm c d fabric_bg hx 2).add (term_symm c d t.fabric hx 1)).add (s.symm x hx)
  bill := by
    rw [← neg_mul]
    exact ((bill_to2 c.const d.const t.pos.le (h := fun _ => h) (j := fun _ => j)
      (t.bill.atSnd (fun _ hy => hy.2)) (s.bill.atSnd (fun _ hy => hy.2))).slice
        (x := (0:K)) (fun _ hy => ⟨trivial, hy⟩)).weaken (by linarith [t.pos])
  quiet a v := by
    have b : kZ (put a v.1) < mon p := (z_put_zero a v).trans_lt (mon_pos p)
    exact quiet_germ (s.nice (put_tube a v))
      ((z_collar b).mono fun _ hy => (to_collar c d hy h j 0).2.1.symm) (s.quiet a v)
  radial x hx b := by
    have l := b.trans_lt (mon_strictAnti (show p < 4*p by linarith [t.pos]))
    rw [RadialVar, (to_collar c d l h j 0).2.1]
    exact s.radial x hx l.le

omit [ArcTheory] [KmanTheory] in
lemma shift_one (c : Cut p X) (d : Cut p Y) (r : Represents X (h'-h)) :
    Set.EqOn (to1 X Y h) h' kTube := by
  intro x hx
  rw [to1, Pi.add_apply, term_one_indep c d met_bg.nice, r x hx, Pi.sub_apply, sub_add_cancel]

variable [Hyp.ZoomAPI] [FG.Theory] [WAction.Theory]

lemma shift_eqs {Q : Prop} (t : Tile p (-1) h) (s : Tile p 1 j) (f : Fabric u)
    (c : Cut p X) (d : Cut p Y) (ix : VColor (-1) X) (iy : VColor 1 Y)
    (v : ∀ x ∈ kTube, Eqs Q h j u x)
    (g : Fabric h') (r : Represents X (h'-h))
    (g₂ : Fabric j') (e : Set.EqOn (to2 X Y h j) j' kTube) :
    ∀ x ∈ kTube, Eqs Q h' j' (to3 X Y h j u) x := by
  intro x hx
  have a := (t.frame1 c d).nice hx
  have b := (t.second s c d ix iy).nice hx
  exact (transport c d t.fabric s.fabric f v x hx).congr a b ((t.frame3 s f c d).nice hx)
    (tube_germ hx a (g.nice hx) (shift_one c d r)) (tube_germ hx b (g₂.nice hx) e)
    EventuallyEq.rfl

lemma shift_pair (t : Tile p (-1) h) (s : Tile p 1 j)
    (c : Cut p X) (ix : VColor (-1) X)
    (v : ∀ x ∈ kTube, dN kZ kBg h x = 0) (pair : vacuumPair h j)
    (g : Fabric h') (r : Represents X (h'-h)) :
    vacuumPair h' (to2 X 0 h j) := fun x hx =>
  (t.shift_eqs (Q := False) s .zero c .zero ix .zero
    (fun x hx => ⟨v x hx, pair x hx, False.elim⟩)
    g r (t.second s c .zero ix .zero).fabric (fun _ _ => rfl) x hx).quad

end Tile

omit [ZoomTheory] [Collar.Theory] in
lemma Tile.key (t : Tile p δ h)
    (v : ∀ x ∈ kTube, dN kZ kBg h x = 0)
    (f : ∀ x ∈ kTube, EE.Spot.linWeyl kBg h x = 0) :
    Primitive.Key p h where
  toFabric := t.fabric
  pos := t.pos
  quiet := t.quiet
  vac := v
  flat := f
  bill := t.bill
  radial := t.radial

/-! ### Adjusting a second-order correction -/

namespace Adjust

omit [ZoomTheory] [Collar.Theory] in
lemma neg_cut (c : Cut p X) : Cut p (-X) where
  bill := c.bill.neg
  compact x b := by simp [c.compact x b]

omit [ZoomTheory] [Collar.Theory] in
lemma neg_color (c : VColor δ X) : VColor δ (-X) := by
  intro g x
  rw [Pi.neg_apply, Pi.neg_apply, c g x, Matrix.mulVec_neg, smul_neg]

lemma neg_term (c : Cut p X) {x} (hx : x ∈ kTube) (n) :
    term (-X) 0 n kBg x = ((-1:K)^n) • term X 0 n kBg x := by
  let g := Gate.turn 0 .zero
  have t y : g.act y = y := by
    obtain ⟨a, b, rfl⟩ := Gate.tx y
    simp [g, Gate.turn_tx]
  have m : g.mat = 1 := Gate.turn_mat ..
  have l : g.Link (-1) X (-X) := fun y => by simp [t, m]
  simpa [t, m] using Gate.term_ride c .zero (neg_cut c) .zero (by norm_num) l .zero .bg
    (fun _ _ => met_bg.nice) n x hx

lemma back (c : Cut p X) (r : Represents X (h'-h)) : Represents (-X) (h-h') := by
  intro x hx
  rw [neg_term c hx, pow_one, neg_one_smul, r x hx, Pi.sub_apply, Pi.sub_apply, neg_sub]

lemma germ (c : Cut p X) {x} (m : niceM h x) (e : h =ᶠ[hood x] 0) (j) :
    to2 X 0 h j x = term X 0 2 kBg x + j x := by
  suffices term X 0 1 h x = 0 by rw [to2, Pi.add_apply, Pi.add_apply, this, add_zero]
  rcases lt_or_ge 0 (kZ x) with b|b
  · rw [(at_pos c .zero b).term_congr m e]
    have z a : pusher X 0 0 a x = 0 := by simp [pusher, pullK]
    rw [term, cf, funext z, coeffM_succ_const]
  · exact term_collar c .zero (b.trans_lt (mon_pos p)) _

def Goal (h h' j : Disk K K) : Prop :=
  ∃ j', KNormal j' ∧ EvenK j' ∧ InvK j' ∧ vacuumPair h' j' ∧
    ∀ x ∈ kTube, h =ᶠ[hood x] 0 → h' =ᶠ[hood x] 0 → j' x = j x

abbrev Vac (h : Disk K K) := ∀ x ∈ kTube, dN kZ kBg h x = 0

variable [ArcTheory] [KmanTheory] [WAction.Theory] [Hyp.ZoomAPI] [FG.Theory]

lemma correct (t : Tile p (-1) h) (t' : Tile p (-1) h') (s : Tile p 1 j)
    (v : Vac h) (v' : Vac h') (pair : vacuumPair h j)
    (c : Cut p X) (ix : VColor (-1) X) (r : Represents X (h'-h)) :
    Goal h h' j := by
  let a := to2 X 0 h j
  let b := to2 (-X) 0 h' a
  have l : p ≤ 4*p := by linarith [t.pos]
  have L : 4*p ≤ 4*(4*p) := by linarith [t.pos]
  have A : Tile (4*p) 1 a := t.second s c .zero ix .zero
  have D := (neg_cut c).mono l
  have B : Tile (4*(4*p)) 1 b := (t'.mono l).second A D .zero (neg_color ix) .zero
  have f : vacuumPair h' a := t.shift_pair s c ix v pair t'.fabric r
  have g : vacuumPair h b :=
    (t'.mono l).shift_pair A D (neg_color ix) v' f t.fabric (back c r)
  -- Subtract half the round trip (a homogeneous solution).
  have sub := B.sub (s.mono (l.trans L))
  have e := (A.mono L).sub (sub.smul price_halfK)
  refine ⟨_, e.normal, e.color.even, e.color.inv, fun x hx => ?_, fun x hx i k => ?_⟩
  · have hbj : dN kZ kBg b x = dN kZ kBg j x :=
      add_right_cancel ((g x hx).trans (pair x hx).symm)
    have m := dN_slot kZ kBg x
    rw [m.sub (A.nice hx) ((sub.smul price_halfK).nice hx),
        m.smul _ (sub.nice hx), m.sub (B.nice hx) (s.nice hx), hbj,
        sub_self, smul_zero, sub_zero]
    exact f x hx
  · dsimp only [a, b, Pi.sub_apply, Pi.smul_apply]
    rw [germ D (t'.nice hx) k, germ c (t.nice hx) i, neg_term c hx,
      neg_one_sq, one_smul, ← add_assoc, add_sub_cancel_right, ← two_smul K,
      inv_smul_smul₀ two_ne_zero]
    abel

lemma adjust [Hyp.API] [WCart.FluxTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
    (nh : KNormal h) (o : OddK h) (i : InvK h) (v : Vac h)
    (nh' : KNormal h') (o' : OddK h') (i' : InvK h') (v' : Vac h')
    (w : ∀ x ∈ kTube, EE.Spot.linWeyl kBg h x = EE.Spot.linWeyl kBg h' x)
    (nj : KNormal j) (e : EvenK j) (ij : InvK j) (pair : vacuumPair h j) :
    Goal h h' j := by
  obtain ⟨p, t, t', s⟩ := ((Tile.eventually_normal nh (.of_odd nh o i)).and
    ((Tile.eventually_normal nh' (.of_odd nh' o' i')).and
      (Tile.eventually_normal nj (.of_even nj e ij)))).exists
  have z := t'.sub t
  have k : Primitive.Key p (h'-h) := by
    apply z.key
    · intro x hx
      rw [(dN_slot ..).sub (t'.nice hx) (t.nice hx), v' x hx, v x hx, sub_zero]
    · intro x hx
      exact ((EE.Spot.linWeyl_linear _).sub (t'.nice hx) (t.nice hx)).trans
        (sub_eq_zero.mpr (w x hx).symm)
  have l : p ≤ 4*p := by linarith [z.pos]
  exact correct (t.mono l) (t'.mono l) (s.mono l) v v' pair
    (k.paint_cut neg_one_sq) (k.paint_color neg_one_sq z.color)
    (k.paint_represents neg_one_sq z.color)

end Adjust

end

section
open ZoomCalc Filter Ext FG WAction
open Pack TT WCart
open Collar (V4 M4 z put tail)
open scoped Matrix

variable [Zoom]

/-! ### Recovering the Weyl curvature -/

section Star

local notation "cc" => starRingEnd KC

lemma both_star (a b : M3 KC) (i j k l) :
    cc (both KC.I a b i j k l) = both KC.I (b.map cc) (a.map cc) i j k l := by
  apply map_pack <;> intro i j <;> simp [map_ofNat] <;> ring

lemma flip_cross (f g : KESU → M3 KC) (x) :
    kFlip (fun y => f y + (g y).map cc) x = kFlip f x + (kFlip g x).map cc := by
  have m (a b : M3 KC) : (a*b).map cc = a.map cc * b.map cc := by
    ext i j : 1
    simp [Matrix.mul_apply]
  have r (a : M3 K) : (a.map KC.ofK).map cc = a.map KC.ofK := by ext : 1; simp
  simp only [kFlip, kMirrorPoint, m, mul_add, add_mul]
  rw [Matrix.transpose_map, r]

lemma pack_polar [KTheory] (x : WallOsc) (y : V4 K) (i j k l) :
    kPack (Grav.kPolar x x) (KESU.unstereo y) i j k l = KC.ofK (spinFrame x y i j k l) := by
  have r (u : KC) : KC.ofK (2*u.re) = u + cc u := by ext <;> simp; ring
  rw [spinFrame, r, kPack, kPack, both_star]
  unfold Grav.kPolar
  rw [flip_cross, KTheory.flip_flip, both_add]
  rfl

lemma disk_real (y : V4 K) {u : R4 KC} {v : R4 K}
    (e : ∀ i j k l, u i j k l = KC.ofK (v i j k l)) (i j k l) :
    WCart.disk y u i j k l = KC.ofK (WCart.disk y v i j k l) := by
  exact disk_base y e i j k l

end Star

variable {h j : Disk K K} {x : WallOsc}

def Receives (h : Disk K K) : Prop :=
  ∃ w, KWeakFree w ∧ ReturnsWK h w

lemma receives_normal [CurlbackTheory] (n : KNormal h) (v : Adjust.Vac h) : Receives h :=
  CurlbackTheory.free_real n.smooth n.symm v (fun t w => (n.quiet t w).radial3)
    (fun t w => (n.quiet t w).wall)

variable [KTheory]

lemma Receives.signal (r : Receives h) :
    ∀ t w, cornerK h (t + K.pi, -w) = -cornerK h (t, w) := by
  obtain ⟨y, a, b⟩ := r
  intro t w
  have e := KTheory.trace_projective (KTheory.weak_chiral a) (t, w)
  rw [b.trace, b.trace] at e
  ext i j
  apply KC.ofK_injective
  rw [Matrix.neg_apply, KC.ofK_neg]
  exact congrArg (fun m => m i j) e

lemma Receives.increment (r : Receives h) (t w) :
    cornerK h (t + 2*K.pi, w) = cornerK h (t, w) := by
  have nw : - - w = w := Subtype.ext (neg_neg _)
  rw [show (t + 2*K.pi, w) = (t + K.pi + K.pi, - - w) by rw [nw, two_mul, add_assoc],
      r.signal, r.signal, neg_neg]

lemma Receives.spin (r : Receives h) (a : SoftZ x) (e : cornerK h = Grav.kWallReal x)
    (y) (hy : y ∈ kTube) :
    EE.Spot.linWeyl kBg h y = kZ y • WCart.disk y (spinFrame x y) := by
  obtain ⟨w, g, k⟩ := r
  have l := KTheory.weak_pack (KTheory.free_polar a a)
  have c : Set.EqOn w (kPack (Grav.kPolar x x)) KESU.half := by
    apply KTheory.trace_inj_weak g l
    have b : WCart.chiral KC.I ∘ kPack (Grav.kPolar x x) = Grav.kPolar x x :=
      funext fun _ => chiral_both KC.I_sq _ _
    funext u
    rw [b, KTheory.trace_polar_diagonal, ← e]
    exact k.trace u
  have z := k.weyl y hy
  rw [c (KESU.mapsTo_unstereo hy)] at z
  funext i j m n
  have t := congrArg (fun w => w i j m n) z
  apply KC.ofK_injective
  simp only [Pi.smul_apply] at t ⊢
  rw [t, disk_real _ (pack_polar x y), smul_eq_mul, KC.ofK_mul]
  exact Algebra.smul_def ..

lemma Receives.flat (r : Receives h) (z : cornerK h = 0) (y) (hy : y ∈ kTube) :
    EE.Spot.linWeyl kBg h y = 0 := by
  have a : SoftZ (0 : WallOsc) := ⟨0, .const _, fun _ hz => (hz rfl).elim, fun _ => .const _⟩
  have e : cornerK h = Grav.kWallReal 0 := by
    rw [z]; funext x; ext; simp [Grav.kWallReal, KTheory.wall_zero]
  have b : kPack (kGraviton 0) (KESU.unstereo y) = 0 := by
    have zero : both KC.I 0 0 = 0 := by
      simpa using both_smul KC.I 0 0 0
    simp [kPack, KTheory.graviton_zero, kFlip, kMirrorPoint, zero]
  have s : spinFrame 0 y = 0 := by
    funext i j k l; simp [spinFrame, b]
  have d : WCart.disk y (0 : R4 K) = 0 := by
    simp
  rw [r.spin a e y hy, s, d, smul_zero]

end

section
open ZoomCalc

theorem makeAdjustTheory [ArcTheory] [KmanTheory] [GenericTheory] [IntegrationTheory]
    [ElemTheory] [Cal.ZoomTheory] [Hyp.ZoomAPI] [Collar.Theory] [Hyp.API]
    [TT.KTheory] [WCart.FluxTheory] [FG.Theory] [CurlbackTheory] [WAction.Theory] :
    AdjustTheory where
  weyl n v a e := (receives_normal n v).spin a.1 e
  adjust := Adjust.adjust

/-! ### Corner actions -/

open FG Cal Filter
open Collar (V4 M4 pt put)
open scoped Matrix

variable [Zoom]

lemma atf_diff (v : Fin 3 → K) (A B : Collar.M3 K) : atf v (A-B) = atf v A - atf v B := by
  rw [eq_sub_iff_add_eq, ← atf_add, sub_add_cancel]

lemma atf_opposite (v : Fin 3 → K) (A : Collar.M3 K) : atf (-v) A = atf v A := by
  simp [atf, ATF.tang]

lemma frame_flip (y : K) (w) :
    Collar.frame y (-w) = invMat * Collar.frame y w * invMat := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Collar.frame, Collar.proj, Collar.nn, invMat] <;> rfl

variable {h j : Disk K K} [ZoomTheory]

lemma Fabric.corner_sub (f : Fabric h) (g : Fabric j) (x) :
    cornerK (h-j) x = cornerK h x - cornerK j x := by
  simp only [cornerK, coef_sub (f.nice (put_tube x.1 x.2)) (g.nice (put_tube x.1 x.2)), atf_diff]

lemma Fabric.corner_flip [KmanTheory] (f : Fabric h) (e : Fabric j)
    (g : Gate) (mg : g.mat = invMat) (t s : K)
    (a : ∀ v, g.act (ktx t v) = ktx s (-v)) (m : g.Mask 1 h j)
    (w : KS2) :
    cornerK j (s, -w) = cornerK h (t, w) := by
  let k x := g.mat * j (g.act x) * g.mat
  have z : h =ᶠ[hood (put t w.1)] k :=
    tube_germ (put_tube t w) (f.nice (put_tube t w))
      ((niceM.const _).mul ((e.nice (g.tube (put_tube t w))).comp (g.nice_act _)) |>.mul (.const _))
      (fun x hx => by unfold k; rw [m x hx, one_smul, g.cancel])
  have pp y : g.act (pt y t w.1) = pt y s (-w.1) := by
    rw [pt, pt, smul_neg]; exact a _
  have b y : pack j y s (-w.1) = g.mat * pack k y t w.1 * g.mat := by
    rw [pack, pack, frame_flip, ← mg, ← pp]
    have e (A : M4 K) : A.map (algebraMap K K) = A := rfl
    simp only [e,
      Matrix.transpose_mul, g.mat_transpose, k, mul_smul_comm, smul_mul_assoc, mul_assoc]
  have G y : gamma j y s (-w.1) = gamma k y t w.1 := by
    rw [gamma, gamma, b, mg]
    ext i j; simp [invMat]
  change atf (-w.1) (coef 3 j s (-w.1)) = atf w.1 (coef 3 h t w.1)
  rw [atf_opposite, coef_germ (f.nice (put_tube t w)) z, coef, funext G]
  rfl

variable [CurlbackTheory] [TT.KTheory]

omit [ZoomTheory] in
lemma Tile.key_of_corner {p δ} (t : Tile p δ h) (v : Adjust.Vac h) (e : cornerK h = 0) :
    Primitive.Key p h :=
  t.key v ((receives_normal t.normal v).flat e)

lemma Tile.key_of_even [KmanTheory] {p} (t : Tile p 1 h) (v : Adjust.Vac h) :
    Primitive.Key p h := by
  apply t.key_of_corner v
  funext ⟨a, w⟩
  have e := (t.fabric.corner_flip t.fabric .antipode rfl a _ (Gate.antipode_tx a)
    (t.color .antipode) w).symm.trans ((receives_normal t.normal v).signal a w)
  ext i j; exact eq_zero_of_neg_eq (congrArg (fun m => m i j) e.symm)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ward.makeAdjustTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward
