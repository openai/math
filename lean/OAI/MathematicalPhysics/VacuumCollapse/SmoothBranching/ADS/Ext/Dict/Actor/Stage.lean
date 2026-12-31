module

public import Mathlib.Algebra.Module.LinearMap.Rat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.ActorTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Plane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Ruling waveforms

For the proof of `ActorTheory`. A ring of regular waveforms on `D`,
with one derivation. We install the algebraic plane geometry here.
Both the prices (on various apertures) and the budgets
(for issuing commands) live on this same ring.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Actor.Stage

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Filter Set ZoomCalc
open scoped Matrix

variable [Zoom] {ι : Type} (a : Stage ι)

/-- Standing assumptions. -/
class Ready : Prop where
  good : a.Good
  writes : a.Writes

lemma good [a.Ready] : a.Good := Ready.good
lemma writes [a.Ready] : a.Writes := Ready.writes

def Line (f : Accent ι) : Prop :=
  ∀ x ∈ a.D, Hol (fun s => f (x.1,s)) (disc a.w x.2)

variable {a}

lemma axis_rect (a : Stage ι) (x) : MapsTo axis (disc a.w x.2) (a.rect x) := by
  intro s hs i
  fin_cases i
  · exact mem_disc_self
  · exact mem_disc_self
  · exact mem_disc_self
  · exact hs

lemma hol_axis : Hol axis univ := by
  refine hol_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact .const 0
  · exact .const 0
  · exact .const 0
  · exact .id

lemma Line.dot_mem [ArcTheory] {f : Accent ι} (h : a.Line f) : a.Line (dot f) :=
  fun x hx => (h x hx).hol_difZ_const (.disc ..) _

/-- The ring is made by restricting regular accents to D. -/
def waves (a : Stage ι) : Subalgebra ℚ (a.D → KC) where
  carrier := {v | ∃ f, a.Line f ∧ a.D.domRestrict f = v}
  algebraMap_mem' r := ⟨fun _ => algebraMap ℚ KC r, fun _ _ => .const _, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,h,rfl⟩ ⟨g,k,rfl⟩
    exact ⟨f + g, fun x hx => (h x hx).add (k x hx), rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,h,rfl⟩ ⟨g,k,rfl⟩
    exact ⟨f * g, fun x hx => (h x hx).mul (k x hx), rfl⟩

def R (a : Stage ι) : Type := a.waves
deriving CommRing, Algebra ℚ

def Line.wave {f : Accent ι} (h : a.Line f) : a.R :=
  ⟨_,f,h,rfl⟩

def ev (x : a.D) : a.R →ₐ[ℚ] KC :=
  (Pi.evalAlgHom ℚ _ x).comp a.waves.val

lemma extR {f g : a.R} (h : ∀ x, ev x f = ev x g) : f = g :=
  Subtype.ext (funext h)

lemma R.has_rep (f : a.R) :
    ∃ r, a.Line r ∧ a.D.domRestrict r = f.1 :=
  f.2

def R.rep (f : a.R) : Accent ι := f.has_rep.choose

lemma R.line (f : a.R) : a.Line f.rep := f.has_rep.choose_spec.1

lemma R.rep_val (f : a.R) (x : a.D) : f.rep x.val = ev x f :=
  congrFun f.has_rep.choose_spec.2 _

lemma Line.ev_wave {f : Accent ι} (h : a.Line f) (x) :
    ev x h.wave = f x := rfl

section
variable [a.Ready]

lemma Stable.axis {V : Set (Site ι)} (h : a.Stable V)
    {x : Site ι} (hx : x ∈ V) (hd : x ∈ a.D)
    {s} (hs : s ∈ disc a.w x.2) :
    (x.1,s) ∈ V :=
  ((a.good.base x hd).hop_axis s hs) ▸ h x hx (a.axis_rect x hs)

lemma dot_congr {f g : Accent ι} (h : EqOn f g a.D) : EqOn (dot f) (dot g) a.D := by
  intro x hx
  apply difZ_congr
  filter_upwards [disc_mem_nhdsZ a.w] with s hs
  exact h (a.good.stable.axis hx hx hs)

lemma Wide.line {f : Accent ι} (h : a.Wide f) : a.Line f :=
  fun x hx =>
    ((h x hx).comp (hol_axis.mono (subset_univ _)) (a.axis_rect x)).congr
      (fun s hs => congrArg f ((a.good.base x hx).hop_axis s hs))

lemma Wide.congr {f g : Accent ι} (h : a.Wide f) (e : EqOn f g a.D) : a.Wide g :=
  fun x hx => (h x hx).congr (fun _ hz => e (a.good.stable x hx hz))

section Dot

variable [ArcTheory]

omit [a.Ready] [ArcTheory] in
lemma R.atZ (f : a.R) (x : a.D) :
    HolAt (fun s => f.rep (x.val.1,s)) x.val.2 :=
  (f.line x x.property).at_disc mem_disc_self

def R.dt (f : a.R) : a.R := f.line.dot_mem.wave

lemma R.dt_eq (f : a.R) (g : Accent ι) (h : ∀ x, ev x f = g x) (x) :
    ev x f.dt = dot g x :=
  dot_congr (a := a) (fun _ hy => (f.rep_val ⟨_,hy⟩).trans (h _)) x.property

lemma R.dt_add (f g : a.R) :
    (f+g).dt = f.dt + g.dt := by
  refine extR fun x => ?_
  rw [R.dt_eq _ (f.rep+g.rep) (by simp [rep_val]), map_add]
  exact (f.atZ x).difZ_add (g.atZ x) 1

lemma R.dt_mul (f g : a.R) :
    (f*g).dt = f*g.dt + g*f.dt := by
  refine extR fun x => ?_
  rw [R.dt_eq _ (f.rep*g.rep) (by simp [rep_val]), map_add,
    map_mul, map_mul, ← f.rep_val, ← g.rep_val, add_comm, mul_comm (g.rep _)]
  exact (f.atZ x).difZ_mul (g.atZ x) 1

def δ (a : Stage ι) [a.Ready] : Derivation ℚ a.R a.R :=
  Derivation.mk' ((AddMonoidHom.mk' R.dt R.dt_add).toRatLinearMap) R.dt_mul

lemma ev_δ (x) (f : a.R) : ev x (a.δ f) = dot f.rep x := rfl

end Dot
end

/-! ## Matrices -/

abbrev M (a : Stage ι) (n : ℕ) := Plane.Mat n a.R

variable {n : ℕ}

def atM (x : a.D) : a.M n →ₐ[ℚ] Mat n := (ev x).mapMatrix

lemma atM_apply (x) (f : a.M n) (i j) :
    atM x f i j = ev x (f i j) := rfl

def whole (f : a.M n) (x : Site ι) : Mat n :=
  Matrix.of fun i j => (f i j).rep x

lemma whole_val (f : a.M n) (x : a.D) :
    whole f x.val = atM x f :=
  Matrix.ext fun i j => (f i j).rep_val x

lemma extM {f g : a.M n} (h : ∀ x, atM x f = atM x g) : f = g :=
  Matrix.ext fun i j => extR fun x =>
    congrArg (fun M : Mat n => M i j) (h x)

lemma symm_iff (f : a.M n) :
    f.IsSymm ↔ ∀ x, (atM x f).IsSymm :=
  ⟨fun h x => congrArg (atM x) h, fun h => extM h⟩

lemma whole_symm {f : a.M n} (h : f.IsSymm) :
    SymmOn (whole f) a.D := by
  rintro x hx
  rw [show _ = _ from whole_val f ⟨x,hx⟩]
  exact (symm_iff f).mp h _

lemma wide_mat {f : Site ι → Mat n} :
    a.Wide f ↔ ∀ i j, a.Wide (fun x => f x i j) :=
  ⟨fun h i j x hx _ ok maps => h x hx ok maps i j,
    fun h x hx _ ok maps i j => h i j x hx ok maps⟩

section
variable [a.Ready]

def Wide.onWave {f : Site ι → Mat n} (h : a.Wide f) : a.M n :=
  Matrix.of fun i j => (wide_mat.mp h i j).line.wave

lemma Wide.onWave_val {f : Site ι → Mat n} (h : a.Wide f) (x : a.D) :
    atM x h.onWave = f x :=
  Matrix.ext fun _ _ => rfl

/-! ## Plane geometry -/

def qmat (a : Stage ι) [a.Ready] : a.M 2 := a.good.Q_wide.onWave

section Sky

variable [ArcTheory]

def sky (a : Stage ι) [a.Ready] : Plane.Sky a.R where
  γ := a.good.γ_wide.onWave
  G := a.good.G_wide.onWave
  ν := a.good.ν_wide.line.wave
  δ := a.δ
  symm := (symm_iff _).mpr fun x => by
    rw [Wide.onWave_val]
    exact (a.good.base x x.property).γ_symm
  inverse := extM fun x => by
    rw [map_mul, map_one, Wide.onWave_val, Wide.onWave_val]
    exact (a.good.base x x.property).inverse
  volume := extR fun x => by
    rw [map_pow, AlgHom.map_det, ← atM, Wide.onWave_val, Line.ev_wave]
    exact (a.good.base x x.property).ν_sq

@[simp] lemma atM_γ (x) : atM x a.sky.γ = a.γ x := a.good.γ_wide.onWave_val x
@[simp] lemma atM_G (x) : atM x a.sky.G = a.G x := a.good.G_wide.onWave_val x
@[simp] lemma ev_ν (x) : ev x a.sky.ν = a.ν x := rfl

@[simp] lemma atM_m (x) : atM x a.sky.m = a.m x := by
  ext i j : 1
  rw [Plane.Sky.m, m, ← atM_γ x]
  rcases Plane.blocks i with rfl|⟨i,rfl⟩|rfl <;>
    rcases Plane.blocks j with rfl|⟨j,rfl⟩|rfl <;> simp [atM_apply, -atM_γ]

end Sky
end

/-! ## Prices -/

/-- Price through a set (only points in D count). -/
def Paid (V : Set (Site ι)) (p : ℝ) (f : a.R) : Prop :=
  ∀ x, x.val ∈ V → Price p (ev x f)

variable {V V' : Set (Site ι)} {p q : ℝ} {f g : a.R}

lemma Paid.zero : Paid V p (0 : a.R) :=
  fun _ _ => by rw [map_zero]; exact .zero

lemma Paid.one : Paid V 0 (1 : a.R) :=
  fun _ _ => by rw [map_one]; exact .one

lemma Paid.mono (h : Paid V p f) (hp : q ≤ p) : Paid V q f :=
  fun x hx => (h x hx).mono hp

lemma Paid.on (h : Paid V p f) (hv : V' ⊆ V) : Paid V' p f :=
  fun x hx => h x (hv hx)

lemma Paid.neg (h : Paid V p f) : Paid V p (-f) :=
  fun x hx => by rw [map_neg]; exact (h x hx).neg

lemma Paid.add (h : Paid V p f) (k : Paid V p g) : Paid V p (f+g) :=
  fun x hx => by rw [map_add]; exact (h x hx).add (k x hx)

lemma Paid.sub (h : Paid V p f) (k : Paid V p g) : Paid V p (f-g) :=
  fun x hx => by rw [map_sub]; exact (h x hx).sub (k x hx)

lemma Paid.sum {I : Type} [Fintype I] {f : I → a.R} (h : ∀ i, Paid V p (f i)) :
    Paid V p (∑ i, f i) :=
  fun x hx => by rw [map_sum]; exact Price.sum (fun i _ => h i x hx)

lemma Paid.two : Paid V 0 (2 : a.R) := by rw [← one_add_one_eq_two]; exact one.add one

lemma Paid.mul (h : Paid V p f) (k : Paid V q g) : Paid V (p+q) (f*g) :=
  fun x hx => by rw [map_mul]; exact (h x hx).mul (k x hx)

lemma Paid.times (h : Paid V 0 f) (k : Paid V p g) : Paid V p (f*g) :=
  (h.mul k).mono (zero_add _).symm.le

lemma Paid.der [a.Ready] [ArcTheory] (h : Paid V p f) (hv : a.Stable V) :
    Paid V (p-a.w) (a.sky.δ f) := by
  intro x hx
  have hp (s) (hs : s ∈ disc a.w x.val.2) :
      Price p (f.rep (x.val.1,s)) := by
    rw [f.rep_val ⟨_,a.good.stable.axis x.property x.property hs⟩]
    exact h _ (hv.axis hx x.property hs)
  have hp' := (f.line x x.property).price_difZ_disc hp mem_disc_self Price.one
  rw [add_zero] at hp'
  exact hp'

lemma half_price : Price 0 (EE.half : KC) := by
  simpa [EE.half, map_ofNat] using (Price.real (2⁻¹)).ofK

lemma Paid.half : Paid V 0 (EE.half : a.R) := by
  intro x _
  rw [EE.half, AlgHom.commutes]
  exact half_price

/-- Entrywise version. -/
def PaidM (V : Set (Site ι)) (p : ℝ) (f : a.M n) : Prop :=
  ∀ i j, Paid V p (f i j)

section PaidM

variable {F G : a.M n}

lemma paidM_iff : PaidM V p F ↔ ∀ x, x.val ∈ V → Price p (atM x F) :=
  ⟨fun h x hx i j => h i j x hx, fun h i j x hx => h x hx i j⟩

lemma PaidM.val (h : PaidM V p F) : ∀ x, x.val ∈ V → Price p (atM x F) :=
  paidM_iff.mp h

lemma PaidM.mono (h : PaidM V p F) (hp : q ≤ p) : PaidM V q F :=
  fun i j => (h i j).mono hp

lemma PaidM.sub (h : PaidM V p F) (k : PaidM V p G) :
    PaidM V p (F-G) :=
  fun i j => (h i j).sub (k i j)

lemma PaidM.mul (h : PaidM V p F) (k : PaidM V q G) :
    PaidM V (p+q) (F*G) :=
  fun i j => Paid.sum fun l => (h i l).mul (k l j)

lemma PaidM.pair (h : PaidM V p F) (k : PaidM V q G) :
    Paid V (p+q) (EE.pair F G) :=
  Paid.sum fun i => Paid.sum fun j => (h i j).mul (k i j)

lemma Paid.smul (h : Paid V p f) (k : PaidM V q F) :
    PaidM V (p+q) (f • F) :=
  fun i j => h.mul (k i j)

end PaidM

/-! ## Command algebra

Indices saturate at the budget limit, for convenient additive arithmetic.
-/

def Note (k : ℕ) (f : a.R) : Prop := a.P (min k a.steps) f.rep

section Note

variable [a.Ready] {k : ℕ}

omit [a.Ready] in
lemma Note.mem (h : Note k f) (hk : k ≤ a.steps) : a.P k f.rep := by
  simpa only [Note, min_eq_left hk] using h

lemma Note.mono (h : Note k f) {l} (hk : k ≤ l) : Note l f :=
  a.good.mono (min_le_min_right _ hk) (min_le_right ..) h

lemma note_of {s : Accent ι} (h : a.P (min k a.steps) s)
    (e : ∀ x, ev x f = s x) : Note k f := by
  refine (a.good.narrow (min_le_right ..)).congr ?_ h
  intro x hx
  exact ((f.rep_val ⟨x,hx⟩).trans (e _)).symm

lemma Note.wide (h : Note k f) : a.Wide f.rep :=
  (a.good.narrow (min_le_right ..)).wide h

lemma Note.zero : Note k (0 : a.R) :=
  note_of (a.good.narrow (min_le_right ..)).zero (fun _ => map_zero _)

lemma Note.add (h : Note k f) (k' : Note k g) : Note k (f+g) := by
  refine note_of ((a.good.narrow (min_le_right ..)).add h k') ?_
  intro x
  rw [map_add, Pi.add_apply, R.rep_val, R.rep_val]

lemma Note.neg (h : Note k f) : Note k (-f) := by
  refine note_of ((a.good.narrow (min_le_right ..)).smul (-1) h) ?_
  intro x
  simp [R.rep_val]

lemma Note.sub (h : Note k f) (k' : Note k g) : Note k (f-g) :=
  sub_eq_add_neg f g ▸ h.add k'.neg

lemma Note.sum {I : Type} [Fintype I] {f : I → a.R}
    (h : ∀ i, Note k (f i)) : Note k (∑ i, f i) :=
  Finset.sum_induction _ (Note k) (fun _ _ => Note.add) Note.zero (fun i _ => h i)

lemma Note.der [ArcTheory] (h : Note k f) : Note k (a.sky.δ f) :=
  note_of ((a.good.narrow (min_le_right ..)).dot_mem h) (fun _ => rfl)

end Note

/-- Available coefficients for command fabrication. -/
structure Tool (p : ℝ) (c : a.R) : Prop where
  paid : Paid a.D p c
  note {k : ℕ} {f} : Note k f → Note k (c * f)

structure Spends (k : ℕ) (p : ℝ) (f : a.R) : Prop where
  note : Note k f
  paid : Paid a.D p f

variable {k : ℕ}

lemma Spends.mono (h : Spends k p f) (hp : q ≤ p) : Spends k q f :=
  ⟨h.note,h.paid.mono hp⟩

lemma Tool.mono (h : Tool p f) (hp : q ≤ p) : Tool q f :=
  ⟨h.paid.mono hp,h.note⟩

lemma Tool.one : Tool 0 (1 : a.R) :=
  ⟨Paid.one,fun h => by simpa using h⟩

lemma Tool.pays (h : Tool p f) : Paid V p f :=
  fun x _ => h.paid x x.property

lemma Tool.mul (h : Tool p f) (h' : Spends k q g) :
    Spends k (p+q) (f*g) :=
  ⟨h.note h'.note, h.paid.mul h'.paid⟩

lemma Tool.times (h : Tool 0 f) (h' : Spends k q g) : Spends k q (f*g) :=
  (h.mul h').mono (zero_add _).symm.le

variable [a.Ready]

lemma tool_of {s : Accent ι} (acts : a.Acts s)
    (e : ∀ x, ev x f = s x) (price : ∀ x ∈ a.D, Price p (s x)) :
    Tool p f := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [e]; exact price _ hx
  intro k g h
  exact note_of (acts (min_le_right ..) h) (by simp [e,R.rep_val])

lemma Tool.zero : Tool p (0 : a.R) :=
  ⟨Paid.zero,fun _ => by rw [zero_mul]; exact Note.zero⟩

lemma Tool.neg (h : Tool p f) : Tool p (-f) :=
  ⟨h.paid.neg,fun h' => by rw [neg_mul]; exact (h.note h').neg⟩

lemma Tool.sub (h : Tool p f) (k : Tool p g) : Tool p (f-g) :=
  ⟨h.paid.sub k.paid,fun t => by rw [sub_mul]; exact (h.note t).sub (k.note t)⟩

lemma Tool.half : Tool 0 (EE.half : a.R) := by
  refine tool_of (s := fun _ => EE.half) ?_ (fun x => AlgHom.commutes ..) (fun _ _ => half_price)
  exact fun _ hk _ h => (a.good.narrow hk).smul EE.half h

lemma Spends.zero : Spends k p (0 : a.R) :=
  ⟨Note.zero,Paid.zero⟩

lemma Spends.neg (h : Spends k p f) : Spends k p (-f) :=
  ⟨h.note.neg,h.paid.neg⟩

lemma Spends.sub (h : Spends k p f) (k' : Spends k p g) : Spends k p (f-g) :=
  ⟨h.note.sub k'.note,h.paid.sub k'.paid⟩

lemma Spends.sum {I : Type} [Fintype I] {f : I → a.R} (h : ∀ i, Spends k p (f i)) :
    Spends k p (∑ i, f i) :=
  ⟨Note.sum (fun i => (h i).note),Paid.sum (fun i => (h i).paid)⟩

variable [ArcTheory]

lemma Spends.der (h : Spends k p f) :
    Spends k (p-a.w) (a.sky.δ f) :=
  ⟨h.note.der, h.paid.der a.good.stable⟩

/-! ## Tools in the plane geometry -/

lemma tool_γ (i j) : Tool (-a.w) (a.sky.γ i j) :=
  tool_of (a.good.γ_acts i j) (fun _ => rfl)
    (fun x hx => (a.good.base x hx).γ_price.entry i j)

lemma tool_G (i j) : Tool (-a.w) (a.sky.G i j) :=
  tool_of (a.good.G_acts i j) (fun _ => rfl)
    (fun x hx => (a.good.base x hx).G_price.entry i j)

lemma tool_ν : Tool (-a.w) a.sky.ν :=
  tool_of a.good.ν_acts (fun _ => rfl)
    (fun x hx => (a.good.base x hx).ν_price)

omit [ArcTheory] in
lemma tool_metric {F : a.M 2} (h : ∀ i j, Tool (-a.w) (F i j))
    (i j) : Tool (-a.w) (SW.Rosen.metric F i j) := by
  rcases Plane.blocks i with rfl|⟨i,rfl⟩|rfl <;>
    rcases Plane.blocks j with rfl|⟨j,rfl⟩|rfl <;>
    simp <;> first
    | exact Tool.zero
    | exact Tool.one.neg.mono (neg_nonpos.mpr a.good.pos.le)
    | exact h _ _

lemma tool_m (i j) : Tool (-a.w) (a.sky.m i j) := tool_metric tool_γ i j

lemma tool_u (i j) : Tool (-a.w) (a.sky.u i j) := tool_metric tool_G i j

lemma paid_γ : PaidM V (-a.w) a.sky.γ := fun i j => (tool_γ i j).pays
lemma paid_G : PaidM V (-a.w) a.sky.G := fun i j => (tool_G i j).pays
lemma paid_m : PaidM V (-a.w) a.sky.m := fun i j => (tool_m i j).pays
lemma paid_u : PaidM V (-a.w) a.sky.u := fun i j => (tool_u i j).pays

omit [ArcTheory] in
lemma paid_qmat : PaidM V (-a.w) a.qmat :=
  fun i j x _ => (a.good.base x x.property).Q_price.entry i j

def recip (a : Stage ι) [a.Ready] : a.R :=
  a.sky.ν * a.sky.G.det

lemma ν_recip : a.sky.ν * a.recip = 1 := by
  rw [recip, ← mul_assoc, ← pow_two, a.sky.volume, ← Matrix.det_mul,
    a.sky.inverse, Matrix.det_one]

lemma tool_recip : Tool (-a.w) a.recip := by
  refine tool_of a.good.νinv_acts ?_
    (fun x hx => (a.good.base x hx).ν_low.inv)
  intro x
  apply eq_inv_of_mul_eq_one_right
  rw [← ev_ν x, ← map_mul, ν_recip, map_one]

/-- Inverting the (1,1)-entry on commands. The function itself
doesn't need to be a regular waveform on the full disc; the
hypothesis on this multiplier is just that it acts there. -/
lemma Spends.divide (h : Spends k p f) :
    ∃ g, Spends k (-a.w + p) g ∧ a.sky.G 0 0 * g = f := by
  have m := a.good.Ginv_acts (min_le_right ..) h.note
  let g := ((a.good.narrow (min_le_right ..)).wide m).line.wave
  have e (x) : ev x g = (a.G x 0 0)⁻¹ * ev x f :=
    congrArg _ (f.rep_val x)
  refine ⟨g, ⟨note_of m (fun _ => rfl), fun x hx => ?_⟩, extR fun x => ?_⟩
  · rw [e]
    exact (a.good.base x hx).G_low.inv.mul (h.paid _ hx)
  · rw [map_mul,e]
    exact mul_inv_cancel_left₀ (a.good.base x x.property).G_low.ne_zero _

/-! ## Primitive -/

section Primitive

omit [ArcTheory]

open Classical in
/-- Totalized primitive on R; only used on commands. -/
def area (f : a.R) : a.R :=
  if h : a.Line (a.take f.rep) then h.wave else 0

lemma Note.bank (h : Note k f) (hk : k < a.steps) :
    a.Primitive k f.rep :=
  a.good.primitive hk (h.mem hk.le)

lemma Note.area_val (h : Note k f) (hk : k < a.steps) (x) :
    ev x (area f) = a.take f.rep x := by
  have l := ((a.good.narrow hk).wide (h.bank hk).mem).line
  rw [area, dite_eq_left l]
  exact l.ev_wave x

lemma Note.area_mem (h : Note k f) (hk : k < a.steps) :
    Note (k+1) (area f) :=
  note_of (by rw [min_eq_left hk]; exact (h.bank hk).mem) (h.area_val hk)

lemma Note.area_paid (h : Note k f) (hk : k < a.steps)
    {j} (hj : j ≤ a.n) (hp : Paid (a.U j) p f) :
    Paid (a.U j) (p-a.w) (area f) := by
  intro x hx
  rw [h.area_val hk]
  refine (h.bank hk).local_price hj (fun y hy => ?_) x hx
  rw [f.rep_val ⟨_,a.good.shrinkU.sub hj hy⟩]
  exact hp _ hy

lemma Spends.area_mem (h : Spends k p f) (hk : k < a.steps) :
    Spends (k+1) (p-a.w) (area f) := by
  refine ⟨h.note.area_mem hk,fun x hx => ?_⟩
  rw [h.note.area_val hk]
  refine (h.note.bank hk).price (fun y hy => ?_) x hx
  rw [f.rep_val ⟨_,hy⟩]
  exact h.paid _ hy

end Primitive

lemma Note.area_der (h : Note k f) (hk : k < a.steps) :
    a.sky.δ (area f) = f :=
  extR fun x =>
    ((area f).dt_eq _ (h.area_val hk) x).trans
      (((h.bank hk).derivative x x.property).trans (f.rep_val x))

/-! ## Cutting to nested apertures -/

omit [ArcTheory]

def gate (a : Stage ι) [a.Ready] {j} (hj : j < a.n) : a.R :=
  (a.good.shrinkU.wide hj).line.wave

def veil (a : Stage ι) [a.Ready] {j} (hj : j < a.n) : a.R :=
  (a.good.shrinkW.wide hj).line.wave

variable {j : ℕ}

lemma tool_gate (hj : j < a.n) : Tool 0 (a.gate hj) :=
  tool_of (a.good.shrinkU.acts hj) (fun _ => rfl) (a.good.shrinkU.price hj)

lemma tool_veil (hj : j < a.n) : Tool 0 (a.veil hj) :=
  tool_of (a.good.shrinkW.acts hj) (fun _ => rfl) (a.good.shrinkW.price hj)

lemma gate_open (hj : j < a.n) {x : a.D} (hx : x.val ∈ a.U (j+1)) :
    ev x (a.gate hj) = 1 :=
  a.good.shrinkU.one hj _ hx

lemma veil_open (hj : j < a.n) {x : a.D} (hx : x.val ∈ a.W (j+1)) :
    ev x (a.veil hj) = 1 :=
  a.good.shrinkW.one hj _ hx

lemma veil_closed (hj : j < a.n) {x : a.D} (hx : x.val ∉ a.W j) :
    ev x (a.veil hj) = 0 :=
  a.good.shrinkW.zero hj _ x.property hx

lemma gate_mul (hj : j < a.n) {x : a.D} (hx : x.val ∈ a.U (j+1)) (f : a.R) :
    ev x (a.gate hj * f) = ev x f := by
  rw [map_mul, gate_open hj hx, one_mul]

lemma Note.cut (h : Note k f) (hj : j < a.n)
    (hp : Paid (a.U j) p f) :
    Spends k p (a.gate hj * f) := by
  refine ⟨(tool_gate hj).note h,fun x hx => ?_⟩
  by_cases h : x.val ∈ a.U j
  · exact (tool_gate hj).pays.times hp x h
  · have z : ev x (a.gate hj) = 0 := a.good.shrinkU.zero hj _ hx h
    rw [map_mul,z,zero_mul]
    exact .zero

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Actor.Stage
