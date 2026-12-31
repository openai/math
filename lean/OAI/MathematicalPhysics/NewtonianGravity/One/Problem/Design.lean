module

public import OAI.MathematicalPhysics.NewtonianGravity.One.TerminalSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.StraightSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Backstage
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.One.Order
import OAI.MathematicalPhysics.NewtonianGravity.One.Outer

/-!
# Design of a dispatch

Formulas below (Paper I, §J) for a terminal at a fixed encounter with
fixed settings. The `Job` can score attempts on an open domain of
inputs. As in Paper III we use yaw increments with unambiguous lifts.
All the parameters of the actual cut chart are kept bounded per design.
In particular **no lifted yaw** is needed there: only the cut base
(which incorporates the yaw lift by using the spinor).

A `Row` freezes data like the installation and access. There is
only a finite list of rows for each design and test. Each row gets
a kit of estimates: in particular, how far to go for an apocenter.
Or, more precisely, matching has asked for those distant cuts as a
function of available bounds; now we fix launch bounds guaranteed
by the access.
-/

/-!
## Admissible terminal look

Check the label window of T, including yaw lift, in terms of
the geometric reference properties (`Backstage`).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem

open Filter

variable {P : Problem}

private lemma bounds {L A : ℝ} (ha : 0 < A) (ha' : A ≤ 1)
    (hl : 2 ≤ L) (h : 21 ≤ L ^ (0.001 * A)) :
    let r := (L ^ A)⁻¹ ^ 8
    r ≤ L ^ (-6.8 * A) ∧
    20 * L ^ (-A) + r ≤ L ^ (-0.999 * A) ∧
    2 * L ^ (0.005 * A) + r ≤ L ^ 10 := by
  have h1 : 1 ≤ L := by est [hl]
  have hp : 0 < L := by est [hl]
  dsimp
  rw [← Real.rpow_neg hp.le, ← Real.rpow_mul_natCast hp.le]
  have hr : L ^ (-A * ((8 : ℕ) : ℝ)) ≤ L ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by est [ha])
  refine ⟨Real.rpow_le_rpow_of_exponent_le h1 (by est [ha]), ?_, ?_⟩
  · rw [show -0.999 * A = 0.001 * A + -A by est, Real.rpow_add hp]
    est [hr, h, Real.rpow_pos_of_pos hp (-A)]
  · have hb : L ^ (0.005 * A) ≤ L := Real.rpow_le_self_of_one_le h1 (by est [ha'])
    est [hr, Real.rpow_le_rpow_of_exponent_le h1 (show -A ≤ 0.005*A by est [ha]),
      hl, hb, pow_le_pow_right₀ h1 (show 3 ≤ 10 by decide)]

open Three.Terminal (laps)

private lemma turn {l : Side → ℝ} {y r c t e d : ℝ} {s : Side}
    (h : ∃ j : ℤ, |l .future - l .past - 2 * Real.pi * (t + j)| ≤ c)
    (hy : l s = y - r) (hd : |d| ≤ e) :
    ∃ m : ℤ,
      |y - l .past + d - ((bif (s == .future) then 2*Real.pi*t else 0) + r) - laps m| ≤ c + e := by
  obtain ⟨j,hj⟩ := h
  cases s with
  | past =>
    refine ⟨0, ?_⟩
    change |_ - (0 + r) - laps 0| ≤ _
    unfold laps
    rw [Int.cast_zero]
    est [hj,hy,hd]
  | future =>
    refine ⟨j, ?_⟩
    change |_ - (2*Real.pi*t + r) - laps j| ≤ _
    unfold laps
    est [hj,hy,hd]

private lemma tipBounds {d : ℕ} (t : Match.Tip d) {b : ℝ} (h : ‖t‖ ≤ b) :
    |t.yaw| ≤ b ∧ |t.level| ≤ b :=
  max_le_iff.mp ((norm_snd_le _).trans ((norm_snd_le _).trans h))

private lemma yaw_abs {y l d r b : ℝ} (hy : |y| ≤ b) (hl : |l| ≤ b) (hd : |d| ≤ r) :
    |y-l+d| ≤ 2 * b + r := by est [hy,hl,hd]

private theorem Backstage.window (h : P.Backstage) :
    ∀ᶠ q in P.queries, ∀ p ∈ Set.range q.panel, ∀ s (b : Match.Orbit P.D.d × ℝ),
      ‖b - ((p.tip s).orbit, 0)‖ ≤ q.a⁻¹ ^ 8 →
      q.inst.Window q.k (q.access s) q.n p.setting 0.5 1 (b.1,p.angle s + b.2) (p.tip s).root ∧
      |p.angle s + b.2| ≤ q.L ^ 10 := by
  have pow : ∀ᶠ q in P.queries, 21 < q.L ^ (0.001 * q.k.A) :=
    P.above_L_rpow (e := fun o => 0.001 * o.k.A)
      (Eventually.of_forall fun o => mul_pos (by est) (o.k.lo_pos _)) (fun _ => 21)
  refine (((h.perform.and pow).and (P.tendsto_L.eventually
    (eventually_ge_atTop 2)))).mono ?_
  rintro q ⟨⟨perf,large⟩,min⟩ p hp s b hb
  obtain ⟨h₁,h₂,h₃⟩ := bounds (q.k.lo_pos _) (q.k.lo_le_one _) min large.le
  have d : |b.2 - 0| ≤ _ := (norm_snd_le _).trans hb
  rw [sub_zero] at d
  have h0 := perf _ hp
  have col := h0.column s
  refine ⟨⟨?_, ?_, ?_⟩, (yaw_abs (tipBounds _ (h0.bound s)).1
    (tipBounds _ (h0.bound .past)).2 d).trans h₃⟩
  · rw [show (0.5 : ℝ) = 2⁻¹ by norm_num, mul_comm, ← div_eq_mul_inv]
    exact col.narrow
  · have dist : ‖b.1 - (p.tip s).orbit‖ ≤ _ := (norm_fst_le _).trans hb
    rw [col.orbit] at dist
    rw [dist_eq_norm, one_mul]
    exact dist.trans h₁
  · obtain ⟨m,hm⟩ := turn (l := fun t => (p.tip t).level) h0.yaw col.level d
    rw [← (h0.cert s).out] at hm
    refine ⟨m, ?_⟩
    rw [one_mul]
    exact hm.trans h₂

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem

/-! ## Design -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Terminal

open Set Filter NC
open Three (Dim)
open scoped Topology FastNormed FastBox FastBoxCLM

abbrev Cut (D : Dim) := D.Inputs × Three.RayCut.Pt D

-- Standard box also on this block (which involves `Center`).
scoped instance (d : ℕ) : FastBox (Look d) := {}

/-- Fixed data for choosing bounds, not depending on `L`. -/
structure Row (P : Problem) where
  o : P.Outer
  s : Side
  site : Option P.D.Ext
  flip : Bool
  a : Two.Final.Access P.D.d

/-- Row data used for constructing a dispatch and for estimates. -/
structure Kit (P : Problem) where
  K : P.D.Env
  B : ℝ
  J : Set (Cut P.D)
  permit : Permit
  deriving Inhabited

abbrev Table (P : Problem) := Row P → Kit P

variable {P : Problem}

namespace Row

variable (r : Row P)

abbrev k := r.o.k
abbrev setup := P.setup r.site
abbrev I := r.setup.idx
abbrev inst := P.install r.k r.site
abbrev C := r.a.chart
abbrev sign := Match.parity r.flip

def Cert := Match.Certified (Train.split r.site) (P.farRule r.k) r.s
  r.inst.toTerminalSite r.a

def dom : Set (Cut P.D) := Three.RayCut.dom r.I r.C

def args (x : Cut P.D) := Three.RayCut.args r.I r.C x
def loc (x : Cut P.D) := Three.RayCut.loc r.I r.C x
def u (x : Cut P.D) := x.1.units r.I x.2.1.1
def frame (x : Cut P.D) := r.sign • (r.args x).2.1.2.frame
def pt (x : Cut P.D) :=
  r.C.cut.pt (Three.epochH r.I r.C.cut (r.args x), r.loc x)

/-- Launch in K units, after undoing any reflection. -/
def start (x : Cut P.D) : K.Input P.D.Ext P.D.d :=
  ((r.u x).pt (Triple.mapPt (r.frame x) (r.pt x)), r.sign • x.2.1.1)

def state (x : Cut P.D) := Three.RayCut.state r.I r.C x

/-- Signal on launch. -/
def signal (u : K.Input P.D.Ext P.D.d) : Signal P.D :=
  let (v, b) := K.far P.t P.m r.site r.s u.1
  (u.2, (v, b.ray), - b.H (P.t.k P.m))

def message (x : Cut P.D) := r.signal (r.start x)

/-- Good to go (still need apocenter condition for physical flights). -/
structure Ready (p : Permit) (x : Cut P.D) : Prop where
  mem : x ∈ r.dom
  cone : K.Cone P.t P.m r.s (r.start x).1 p.j p.R
  bound : ‖(r.start x).1.1.1‖ < p.S

/-- Permit reliability. At any isolated parameters in the compact
and with units in range, we already meet the cutoff for K. -/
structure Remote (J : Set (Cut P.D)) (p : Permit) : Prop where
  large : 4 * P.layoutCap r.k ≤ p.j
  pos : 1 ≤ p.R
  range : K.Range P.t P.D.d p.j p.R p.S p.C
  ready : ∀ x ∈ J, x.1.1 = 0 → x.1.w = r.setup.w →
    r.u x ∈ Far.unitsBox P r.k → r.Ready p x

def relation (k : Kit P) (n h) := r.inst.Query r.setup r.k r.a n h k.K

/-- Commitments by the row. -/
structure Fit (k : Kit P) : Prop where
  cert : r.Cert
  compact : IsCompact k.J
  sub : k.J ⊆ r.dom
  remote : r.Remote k.J k.permit
  predict : Predict (r.k.lo 21000) (r.k.hi 21000) 100 (r.relation k)

def Branch (k : Kit P) (n : ℕ) (h : Three.Setting P.D) :=
  r.inst.Branch r.setup r.k r.a n h k.B k.J
    (r.inst.dom r.setup r.k r.a n h k.K)

end Row

/-! ## Formulas for a fixed encounter -/

def row (q : P.Query) (s : Side) : Row P :=
  ⟨q.o, s, q.site, q.flip, q.access s⟩

def badge (q : P.Query) (s : Side) : ℕ :=
  code (q.site, q.flip, q.index s)

/-- One terminal at a given encounter with fixed settings. These data
are also sufficient for exact replay. -/
structure Job (P : Problem) where
  r : Row P
  n : ℕ
  p : Panel P.D
  e : Enc P.D
  num : ℕ

def job (q : P.Query) (p : Panel P.D) (s : Side) : Job P :=
  ⟨row q s, q.n, p, q.enc p, badge q s⟩

namespace Job

variable (j : Job P)

abbrev s := j.r.s
abbrev L := Three.scaleL j.n
abbrev h := j.p.setting
abbrev X := (j.p.tip j.s).root

/-- Panel/row reliability for this job. -/
structure Valid (T : Table P) : Prop where
  fit : j.r.Fit (T j.r)
  branch : j.r.Branch (T j.r) j.n j.h

def label (b : Look P.D.d) : Look P.D.d :=
  (b.1, j.p.angle j.s + b.2)

/-- Translate the call to terminal arguments. -/
def arg (x : Call P.D) : Three.Terminal.Args P.D :=
  ((j.r.setup.w, x.1), j.e.base x.2.1.1 x.2.1.2, j.label x.2.2)

def solution (x : Call P.D) :=
  j.r.inst.term j.r.a j.n j.h (j.arg x)

def z (x : Call P.D) := (j.solution x).1

def cut (x : Call P.D) : Cut P.D :=
  j.r.inst.cut j.r.a j.n j.h (j.arg x)

/-- Shadow cut: zero field, exactly yawed processor base; same
orbital labels **and same phase**, so no apocenter phase estimate needed. -/
def shadow (x : Call P.D) : Cut P.D :=
  ((0, j.r.setup.w, x.1),
   P.D.yaw (j.arg x).2.2.2 (j.arg x).2.1,
   (j.cut x).2.2)

def launch (x : Call P.D) := j.r.start (j.cut x)

def work := 10 * j.L ^ (100 * j.r.k.A)

variable (T : Table P)

structure Clear (x : Call P.D) : Prop where
  analytic : AnalyticAt ℝ (Function.uncurry j.e.base) x.2.1
  authentic : j.e.Authentic x.2.1.1 x.2.1.2
  warm : j.e.Warm x.1 x.2.1.1 x.2.1.2 P.m
  point : j.r.inst.Point j.r.setup j.r.k j.r.a j.n j.h (T j.r).K (j.arg x) j.X
  lift : |(j.arg x).2.2.2| ≤ j.L ^ 10
  yaw : |x.2.2.2| < 1

def good : Set (Call P.D) :=
  interior {x | j.Clear T x ∧ j.r.Ready (T j.r).permit (j.cut x)}

/-- Reconstruction in true physical units. -/
def write : K.Input P.D.Ext P.D.d →L[ℝ] Phase P.D.Body P.D.d :=
  (similarity j.e.speed⁻¹).comp
    (j.r.I.write (Train.split j.r.site) P.m j.L⁻¹)

/-- State is read from the virtual coordinates instead of the look:
invert `Dispatch.card` on the good domain. -/
def send : Dispatch P.D where
  badge := j.num
  permit := (T j.r).permit
  work := j.work
  good := j.good T
  z := j.z
  launch := j.launch
  state := j.write ∘ j.launch ∘
    Function.invFunOn (fun x => (x.1, x.2.1, j.z x)) (j.good T)

end Job

/-- A table prepared for the global construction. -/
structure Prepared (T : Table P) : Prop where
  crossing : Three.CrossingAPI
  layouts : P.Layouts
  legible : P.Legible
  back : P.Backstage
  input : P.GoodInput
  load : P.Loaded
  valid (s) : ∀ᶠ q in P.queries, ∀ p ∈ range q.panel, Job.Valid (job q p s) T
  clear ⦃α : Type⦄ ⦃l : Filter α⦄ ⦃q : α → P.Query⦄ ⦃p s g x⦄ :
    Near l q p s g x → ∀ᶠ i in l, Job.Clear (job (q i) (p i) s) T (x i)

/-! ## Finiteness and lookup -/

lemma finite_badge (hb : P.Backstage) (s : Side) (o : P.Outer) :
    ((fun q : P.Query => badge q s) '' {q | q.o = o}).Finite := by
  let h := hb.finite o.k s
  have h₁ : (univ : Set (Option P.D.Ext)).Finite := finite_univ
  have h₂ : (univ : Set Bool).Finite := finite_univ
  refine ((h₁.prod (h₂.prod h)).image code).subset ?_
  rintro _ ⟨q, (hq : q.o = o), rfl⟩
  exact ⟨(q.site, q.flip, q.index s), ⟨trivial, trivial, q, congrArg Outer.k hq, rfl⟩, rfl⟩

private lemma row_eq (hb : P.Backstage) (s : Side) (q p : P.Query)
    (ho : q.o = p.o) (hb' : badge q s = badge p s) : row q s = row p s := by
  obtain ⟨hi, hf, h⟩ := Prod.mk.inj (Encode.inj hb') |>.imp_right Prod.mk.inj
  have he := hb.freeze s (congrArg Outer.k ho) h
  unfold row
  rw [hi, hf, he, ho]

lemma replay (hb : P.Backstage) {q q' : P.Query} {p : Panel P.D} {s : Side}
    (ho : q.o = q'.o) (hs : q.site = q'.site) (hn : q.n = q'.n)
    (hf : q.flip = q'.flip) (hi : q.index s = q'.index s)
    (he : q.enc p = q'.enc p) : job q p s = job q' p s := by
  have ha : badge q s = badge q' s := by
    unfold badge
    rw [hs, hf, hi]
  unfold job
  rw [row_eq hb s q q' ho ha, hn, he, ha]

lemma lookup (hb : P.Backstage) (s : Side) :
    ∃ f : P.Outer → ℕ → Row P, ∀ q, row q s = f q.o (badge q s) := by
  have h (o : P.Outer) (n : ℕ) :
      ∃ r, ∀ q : P.Query, q.o = o → badge q s = n → row q s = r := by
    by_cases e : ∃ q : P.Query, q.o = o ∧ badge q s = n
    · obtain ⟨p, rfl, rfl⟩ := e
      exact ⟨_, fun q => row_eq hb s q p⟩
    · obtain ⟨a⟩ := Match.nonempty_access P.D.d
      exact ⟨⟨o, s, none, false, a⟩, fun q h g => (e ⟨q, h, g⟩).elim⟩
  choose f hf using h
  exact ⟨f, fun q => hf _ _ q rfl rfl⟩

lemma table (hb : P.Backstage) (T : Table P) (s : Side) :
    ∃ f : P.Outer → ℕ → Permit, ∃ size : P.Outer → ℕ,
      ∀ q, badge q s < size q.o ∧ (T (row q s)).permit = f q.o (badge q s) := by
  obtain ⟨f, hf⟩ := lookup hb s
  choose n hn using fun o => (finite_badge hb s o).bddAbove
  refine ⟨fun o i => (T (f o i)).permit, fun o => (n o).succ, fun q => ⟨?_, ?_⟩⟩
  · exact Nat.lt_succ_of_le (hn _ ⟨q, rfl, rfl⟩)
  · rw [hf]

lemma above_row (hb : P.Backstage) {a : P.Query → ℝ} (ha : Above P.queries Query.o a)
    (s : Side) : Above P.queries (fun q => row q s) a := by
  obtain ⟨f, hf⟩ := lookup hb s
  refine ha.split (fun o => (finite_badge hb s o).image (f o)) ?_
  exact Eventually.of_forall fun q => ⟨badge q s, ⟨q, rfl, rfl⟩, (hf q).symm⟩

/-! ## Constructing tables

Row-wise use of the terminal theorem; finite data vary between
encounters, but our index dominates functions of all row data.
-/

variable {α : Type} {l : Filter α} {q : α → P.Query} {p : α → Panel P.D}
  {g : α → Gr P.D.d} {x : α → Call P.D} {s : Side}

lemma Near.visit (h : Near l q p s g x) :
    Seating.Visit l q p g (fun i => (x i).1) (fun i => (x i).2.1.1)
      (fun i => (x i).2.1.2) := by
  have h₁ : Tiny _ _ (fun i => (x i).1 - 0) := h.tiny.fst
  have h₂ : Tiny _ _ (fun i => (x i).2.1.1 - 0) := h.tiny.snd.fst.fst
  simp only [sub_zero] at h₁ h₂
  exact ⟨⟨h.query, h.panel, h.gr⟩, h₁, h₂, h.tiny.snd.fst.snd⟩

private lemma clear (hb : P.Backstage) (T : Table P) (h : Near l q p s g x)
    (hp : ∀ᶠ i in l,
      (q i).Primed (p i) (T (row (q i) s)).K (x i).1 (x i).2.1.1 (x i).2.1.2) :
    ∀ᶠ i in l, Job.Clear (job (q i) (p i) s) T (x i) := by
  filter_upwards [hp, h.query.eventually hb.window, h.panel, h.query.eventually hb.perform,
    tiny_iff.mp h.tiny.snd.snd 8] with i hi hwin hm ha hn
  have hperf := ha _ hm
  have hlook : ‖(x i).2.2 - (p i).look s‖ ≤ (q i).a⁻¹ ^ 8 := by
    rw [inv_pow]
    exact hn.trans (inv_anti₀ (pow_pos (q i).a_pos _) (pow_le_pow_left₀ (q i).a_pos.le
      ((le_abs_self _).trans (le_max_left ..)) _))
  obtain ⟨hw, hl⟩ := hwin _ hm s _ hlook
  refine ⟨hi.analytic, hi.authentic, hi.warm, ⟨hi.config, hperf.axis s, ?_, hw⟩, hl, ?_⟩
  · rw [one_mul]
    exact hi.near
  have hd : |(x i).2.2.2 - 0| ≤ (scaleBar (q i).a ^ 8)⁻¹ :=
    (norm_snd_le _).trans hn
  rw [sub_zero] at hd
  exact hd.trans_lt (inv_lt_one_of_one_lt₀ (one_lt_pow₀
    (one_lt_two.trans_le (le_max_right ..)) (by decide)))

/-- The premise we need on the K side. -/
def HasPermits (P : Problem) : Prop :=
  ∀ (r : Row P), r.Cert → ∀ J, IsCompact J → J ⊆ r.dom →
    ∃ p, r.Remote J p

private lemma supply (hp : HasPermits P) (r : Row P) (K : P.D.Env)
    (hK : Three.Dim.Bounded r.I K) :
    ∃ k : Kit P, k.K = K ∧ ∀ᶠ n in atTop, P.InstalledAt r.k → r.Cert →
      r.Fit k ∧ ∀ h, r.Branch k n h := by
  by_cases h : P.InstalledAt r.k ∧ r.Cert
  · have hw := (h.1.spec r.site).terminal.works _ h.2.valid K hK
    obtain ⟨B, _, J, hJ, hs, hbr⟩ := hw.branch
    obtain ⟨p, hp⟩ := hp _ h.2 J hJ hs
    exact ⟨⟨K, B, J, p⟩, rfl, hbr.mono fun _ hb _ _ => ⟨⟨h.2, hJ, hs, hp, hw.predict⟩, hb⟩⟩
  · exact ⟨⟨K, 0, ∅, default⟩, rfl, Eventually.of_forall fun _ hi hc => (h ⟨hi, hc⟩).elim⟩

private lemma advance (hb : P.Backstage) {R : Row P → ℕ → Prop}
    (h : ∀ r, ∀ᶠ n in atTop, R r n) (s : Side) :
    ∀ᶠ q in P.queries, R (row q s) q.n := by
  choose b hb' using fun r => eventually_atTop.mp (h r)
  exact (above_row hb P.above_n s (fun r => b r)).mono
    fun _ h => hb' _ _ (Nat.cast_le.mp h.le)

lemma prepare (hc : Three.CrossingAPI) (hp : HasPermits P)
    (hi : P.Installed) (hl : P.Layouts) (hg : P.Legible) (hb : P.Backstage)
    (hu : P.GoodInput) (hv : P.Loaded) : ∃ T : Table P, Prepared T := by
  obtain ⟨K, hK, hprim⟩ := hv.env
  choose T hT hs using fun r => supply hp r _ (hK r.o r.site)
  refine ⟨T, hc, hl, hg, hb, hu, hv, fun s => ?_, fun _ _ _ _ _ _ _ h => clear hb T h ?_⟩
  · filter_upwards [P.query_k.eventually hi, hb.perform, advance hb hs s]
      with q hi hpp hs p hp
    have hm := hpp p hp
    obtain ⟨a, b⟩ := hs hi (hm.cert s)
    exact ⟨a, b _⟩
  · exact (hprim h.visit).mono fun _ hi => by
      rw [hT]
      exact hi.self_of_nhds

/-! ## Using the prepared table -/

lemma Near.comp_tendsto (h : Near l q p s g x) {β : Type} {m : Filter β}
    {f : β → α} (hf : Tendsto f m l) :
    Near m (q ∘ f) (p ∘ f) s (g ∘ f) (x ∘ f) :=
  ⟨h.query.comp hf, hf.eventually h.panel, hf.eventually h.gr, h.tiny.comp_tendsto hf⟩

lemma Near.move (h : Near l q p s g x) {y : α → Call P.D}
    (hy : Tiny l (fun i => (q i).a) (fun i => y i - x i)) :
    Near l q p s g y := by
  refine ⟨h.query, h.panel, h.gr, ?_⟩
  simpa only [sub_add_sub_cancel] using hy.add h.tiny

lemma Near.micro (h : Near l q p s g x) :
    Near (One.micro l (fun i => (q i).a) x) (q ∘ Prod.fst) (p ∘ Prod.fst) s (g ∘ Prod.fst)
      Prod.snd :=
  (h.comp_tendsto micro_fst).move tiny_micro

variable {T : Table P}

lemma Prepared.often (ht : Prepared T) (h : Near l q p s g x) :
    ∀ᶠ i in l, Job.Valid (job (q i) (p i) s) T ∧ Job.Clear (job (q i) (p i) s) T (x i) :=
  (((h.query.eventually (ht.valid s)).and h.panel).mono fun _ hi => hi.1 _ hi.2).and (ht.clear h)

namespace Job

variable {j : Job P} {x : Call P.D}

lemma of_good (h : x ∈ j.good T) :
    j.Clear T x ∧ j.r.Ready (T j.r).permit (j.cut x) :=
  by have hh := interior_subset h; exact hh

lemma Clear.mem (h : j.Clear T x) :
    j.arg x ∈ j.r.inst.dom j.r.setup j.r.k j.r.a j.n j.h (T j.r).K :=
  ⟨j.X, h.point⟩

lemma Valid.cut_mem (h : j.Valid T) (hx : j.Clear T x) :
    j.cut x ∈ (T j.r).J :=
  h.branch.image _ hx.mem

lemma Valid.point (h : j.Valid T) (hx : j.Clear T x) :
    j.r.inst.GoodAt j.r.setup j.r.k j.r.a j.n j.h (T j.r).B (j.arg x) :=
  h.branch.point _ hx.mem

end Job
end OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Terminal
