module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Bed

/-!
# Exchanges from separated matches

Given separated squares along a distinguished edge, on each remaining
or "active" oriented edge (a `Ray`, written i→j) define an exchange
operator. Define globally, by rewrites: first the one testing for matches;
then two along links from the distinguished edge back to the active edge.
In particular it's a morphism, and preserves slot congruences on all
active edges.

On matches it's an open-ended shift: congruent to identity through a fixed
thickness on i→j, and shifts exponents i, j by approximately the prescribed
displacement, minus the displacement resp. On narrow inputs therefore
a single rewrite along i→j. It follows by cutting up that on matches these
operators are automorphisms (inverse is exchange on j→i), commuting with
e.g. support projections in pair total.
-/

@[expose] public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Radial
open scoped Classical
open Function

variable {ι : Type} {V : Type*} [AddCommGroup V]

namespace Twin

/-- Ray: a directed edge on remaining axes. -/
structure Ray (t : Twin ι) extends Edge ι where
  ok : t.e.Apart toEdge

namespace Ray
variable {t : Twin ι} (d : t.Ray)

attribute [coe] Ray.toEdge
instance : CoeOut (Ray t) (Edge ι) := ⟨toEdge⟩

def rev : t.Ray := ⟨d.toEdge.rev, Edge.apart_rev.mpr d.ok⟩

@[simp] lemma coe_rev : (d.rev : Edge ι) = d.toEdge.rev := rfl

@[simp] lemma rev_rev : d.rev.rev = d := rfl

end Ray

variable (t : Twin ι)

/-- Shift with error h. -/
def drift (I : Band) (d : ℝ) : Band :=
  ⟨I.lo+d-t.h, I.width+2*t.h, by linarith [I.pos, t.pos]⟩

@[simp] lemma drift_lo (I d) : (t.drift I d).lo = I.lo+d-t.h := rfl

@[simp] lemma drift_width (I d) : (t.drift I d).width = I.width+2*t.h := rfl

lemma drift_twice (I d x) (hx : x ∈ I) : x ∈ t.drift (t.drift I d) (-d) := by
  simp only [Band.mem, drift_lo, drift_width] at *
  constructor <;> linarith [t.pos]

lemma drift_narrow {I : Band} (hi : I.width = t.h) (d) :
    (t.drift I d).width ≤ t.r/2 := by
  rw [drift_width, hi]
  linarith [t.pos, t.tiny]

end Twin

namespace Bed

variable {R : Bed ι V} {t : Twin ι} {x y : V}

/-- Exchange. The global definition by three rewrites, including the first
step testing the match, is convenient for kernel preservation. -/
def U (R : Bed ι V) (d : t.Ray) : Op V :=
  R.W d.ok.lastLink t.B * (R.W d.ok.firstLink t.A * R.switch t)

lemma U_def (d : t.Ray) (x : V) :
    R.U d x = R.W d.ok.lastLink t.B (R.W d.ok.firstLink t.A (R.switch t x)) := by
  rfl

/-- Exchanges preserve all active congruences by the leaf rule. -/
lemma Same.U {r} {d : t.Ray} (h : R.Same d r x y) (g : t.Ray) :
    R.Same d r (R.U g x) (R.U g y) := by
  rw [U_def, U_def]
  apply Same.wrt _ d.ok.symm.2
  apply Same.wrt (d := g.ok.firstLink) _ d.ok.symm.1
  exact h.wrt d.ok.symm.1 _

namespace Match

lemma zero : R.Match t 0 :=
  ⟨.zero, .zero, by rw [map_zero]; exact .zero, by rw [map_zero]; exact .zero⟩

lemma add (h : R.Match t x) (k : R.Match t y) : R.Match t (x+y) :=
  ⟨h.i.add k.i, h.j.add k.j,
    by rw [map_add]; exact h.i'.add k.i', by rw [map_add]; exact h.j'.add k.j'⟩

lemma sub (h : R.Match t x) (k : R.Match t y) : R.Match t (x-y) :=
  ⟨h.i.sub k.i, h.j.sub k.j,
    by rw [map_sub]; exact h.i'.sub k.i', by rw [map_sub]; exact h.j'.sub k.j'⟩

lemma clip (h : R.Match t x) {f : Form ι} (bal : t.e.Balanced f) (I) :
    R.Match t (R.clip f I x) := by
  have c : R.switch t (R.clip f I x) = R.clip f I (R.switch t x) :=
    R.wr_clip bal _ _ _
  exact ⟨h.i.clip .., h.j.clip ..,
    by rw [c]; exact h.i'.clip .., by rw [c]; exact h.j'.clip ..⟩

lemma wrt (h : R.Match t x) (d : t.Ray) (I) : R.Match t (R.W d I x) := by
  have c : R.switch t (R.W d I x) = R.W d I (R.switch t x) :=
    R.comm_w d.ok _ _ _
  exact ⟨h.i.spec d.ok.symm.1 I, h.j.spec d.ok.symm.2 I,
    by rw [c]; exact h.i'.spec d.ok.symm.1 I, by rw [c]; exact h.j'.spec d.ok.symm.2 I⟩

lemma same (h : R.Match t x) (d : t.Ray) : R.Same d t.r (R.U d x) x := by
  have k := (R.same_wrt t.e t.target x).both d.ok t.A t.B t.r
    (by dsimp [Twin.target, Twin.A, Twin.B]; linarith [t.pos, t.tiny])
  rw [On.fix (e := d.ok.firstLink) h.i, On.fix (e := d.ok.lastLink) h.j] at k
  rw [U_def]
  exact k

private lemma step_drift (f : Edge ι) (J : Band) (s : ℝ) (w : J.width=t.h)
    (xi : R.In (ax f.i) (J.shift s) x)
    {I} (xj : R.In (ax f.j) I x) :
    R.In (ax f.j) (t.drift I s) (R.W f J x) := by
  let K : Band := ⟨J.lo+s+I.lo, J.width+I.width, add_pos J.pos I.pos⟩
  have q : R.In f.pair K x := by
    refine (xi.inf xj).mono ?_
    rw [Zone.le_def]
    simp only [Zone.mem_inf, Band.mem_cut, Band.mem, Band.shift_lo, Band.shift_width,
      K, ax_apply, f.pair_apply]
    intro z h; constructor <;> linarith
  refine ((q.pair J).inf (R.out ..)).mono ?_
  rw [Zone.le_def]
  simp only [Zone.mem_inf, Band.mem_cut, Band.mem, Twin.drift_lo, Twin.drift_width,
    K, ax_apply, f.pair_apply]
  intro z h; constructor <;> linarith

lemma shift_i (h : R.Match t x) (d : t.Ray) {I} (xi : R.In (ax d.i) I x) :
    R.In (ax d.i) (t.drift I t.s) (R.U d x) := by
  rw [U_def]
  exact (step_drift d.ok.firstLink t.A t.s rfl h.i'
    (xi.spec d.ok.1 _)).spec d.ok.cross.symm.2 _

lemma shift_j (h : R.Match t x) (d : t.Ray) {I} (xj : R.In (ax d.j) I x) :
    R.In (ax d.j) (t.drift I (-t.s)) (R.U d x) := by
  rw [U_def]
  exact step_drift d.ok.lastLink t.B (-t.s) rfl
    (h.j'.spec d.ok.cross.1 _) ((xj.spec d.ok.2 _).spec d.ok.cross.2 _)

lemma as_wrt (h : R.Match t x) (d : t.Ray) {I : Band}
    (w : I.width=t.h) (xi : R.In (ax d.i) I x) :
    R.U d x = R.W d (t.drift I t.s) x :=
  ((h.same d).symm.rewrite
    ((t.drift_narrow w t.s).trans (by linarith [t.rp])) (h.shift_i d xi)).symm

/-- Disjoint rewrite. Commutes even globally. -/
lemma wrt_comm (d g : t.Ray) (a : d.toEdge.Apart g) (J) :
    R.W g J (R.U d x) = R.U d (R.W g J x) := by
  have a₁ : g.toEdge.Apart d.ok.firstLink := ⟨g.ok.symm.1, a.symm.1⟩
  have a₂ : g.toEdge.Apart d.ok.lastLink := ⟨g.ok.symm.2, a.symm.2⟩
  rw [U_def, U_def]
  unfold switch
  rw [R.comm_w a₂, R.comm_w a₁, R.comm_w g.ok.symm]

variable [Fintype ι]

lemma narrow (h : R.Match t x) (i : ι) (ok : t.e.Away i) (q : V → Prop) (zero : q 0)
    (add : ∀ x y, q x → q y → q (x+y))
    (step : ∀ y, R.Match t y → ∀ I : Band, I.width = t.h → R.In (ax i) I y → q y) :
    q x :=
  R.narrow x (ax i) t.pos q zero add fun I w =>
    step _ (h.clip ok.bal I) I w (R.clip_in ..)

lemma exch (h : R.Match t x) (d : t.Ray) : R.Match t (R.U d x) := by
  apply h.narrow d.i d.ok.1 (fun x => R.Match t (R.U d x))
  · rw [map_zero]; exact .zero
  · intros x y a b; rw [map_add]; exact a.add b
  · intro y k I w yi
    rw [k.as_wrt d w yi]
    exact k.wrt ..

lemma inv (h : R.Match t x) (d : t.Ray) : R.U d.rev (R.U d x) = x := by
  apply h.narrow d.i d.ok.1 (fun x => R.U d.rev (R.U d x) = x)
  · rw [map_zero, map_zero]
  · intros x y a b; rw [map_add, map_add, a, b]
  · intro y k I w yi
    have s : R.Same d t.r (R.U d.rev (R.U d y)) y :=
      ((k.exch d).same d.rev).rev.trans (k.same d)
    exact s.eq (I := t.drift (t.drift I t.s) (-t.s))
      (by rw [Twin.drift_width, Twin.drift_width, w]; linarith [t.tiny, t.pos])
      ((k.exch d).shift_j d.rev (k.shift_i d yi))
      (yi.wider (t.drift_twice _ _))

lemma clip_comm (h : R.Match t x) (d : t.Ray) {f : Form ι}
    (b₁ : t.e.Balanced f) (b₂ : d.toEdge.Balanced f) (J) :
    R.clip f J (R.U d x) = R.U d (R.clip f J x) := by
  apply h.narrow d.i d.ok.1 (fun x => R.clip f J (R.U d x) = R.U d (R.clip f J x))
  · simp only [map_zero]
  · intros x y a b; simp only [map_add, a, b]
  · intro y k I w yi
    rw [k.as_wrt d w yi, (k.clip b₁ J).as_wrt d w (yi.clip ..)]
    exact (R.wr_clip b₂ _ _ _).symm

lemma exch_in (h : R.Match t x) (d : t.Ray) {f : Form ι}
    (b₁ : t.e.Balanced f) (b₂ : d.toEdge.Balanced f)
    {I} (xi : R.In f I x) : R.In f I (R.U d x) := by
  change R.clip f I (R.U d x) = _
  rw [h.clip_comm d b₁ b₂]
  exact congrArg _ xi.eq

/-- d : i→j, f : j→k, g : i→k. Agree through half thickness by pivot. -/
private lemma turn (h : R.Match t x) (d f g : t.Ray)
    (hi : g.i=d.i) (hj : f.i=d.j) (hk : g.j=f.j) :
    R.Same f (t.r/2) (R.U d x) (R.U g x) := by
  apply h.narrow d.i d.ok.1 (fun x => R.Same f (t.r/2) (R.U d x) (R.U g x))
  · rw [map_zero, map_zero]; exact .refl _
  · intros x y a b; rw [map_add, map_add]; exact a.add b
  · intro y k I w yi
    have pi := (k.same d).pivot g f hi hj hk.symm (t.drift I t.s) (t.r/2)
      (by linarith [t.drift_narrow w t.s])
    have b : R.In (ax g.i) (t.drift I t.s) (R.U d y) := by rw [hi]; exact k.shift_i d yi
    rwa [b.fix, ← k.as_wrt g w (by rwa [hi])] at pi

/-- Exchange composition. For d : i→j, f : j→k, g : i→k. -/
lemma compose (h : R.Match t x) (d f g : t.Ray)
    (hi : g.i=d.i) (hj : f.i=d.j) (hk : g.j=f.j) :
    R.U f (R.U d x) = R.U g x ∧ R.U d (R.U f x) = R.U g x := by
  -- Take k narrow. The turn stays true inserting the f exchange.
  refine h.narrow f.j f.ok.2
    (fun x => R.U f (R.U d x) = R.U g x ∧ R.U d (R.U f x) = R.U g x) ?_ ?_ ?_
  · simp
  · rintro x y ⟨a, b⟩ ⟨c, k⟩; simp only [map_add, a, b, c, k, and_self]
  intro x m I w xi
  have a := m.turn d f g hi hj hk
  have b : R.In (ax f.j) (t.drift I (-t.s)) (R.U g x) := by
    rw [← hk]; exact m.shift_j g (by rwa [hk])
  have k : d.toEdge.Away f.j := ⟨by rw [← hk, ← hi]; exact g.ne.symm,
    by rw [← hj]; exact f.ne.symm⟩

  have le : t.r/2 ≤ t.r := by linarith [t.rp]
  constructor
  · have s := (((m.exch d).same f).down le).trans a
    exact s.rev.eq (t.drift_narrow w _) ((m.exch d).shift_j f
      (m.exch_in d f.ok.2.bal k.bal xi)) b
  · have s := (((m.same f).down le).U d).trans a
    exact s.rev.eq (t.drift_narrow w _) ((m.exch f).exch_in d f.ok.2.bal k.bal
      (m.shift_j f xi)) b

/-- Parallel exchanges now agree on the slot for the change of endpoint. -/
lemma parallel (h : R.Match t x) (d g : t.Ray) (hi : g.i=d.i) (hne : d.j ≠ g.j) :
    R.Same ⟨d.j, g.j, hne⟩ t.r (R.U d x) (R.U g x) := by
  let f : t.Ray := ⟨⟨_, _, hne⟩, d.ok.2, g.ok.2⟩
  rw [← (h.compose d f g hi rfl rfl).1]
  exact ((h.exch d).same f).symm

lemma parallel' (h : R.Match t x) (d g : t.Ray) (hj : g.j=d.j) (hne : d.i ≠ g.i) :
    R.Same ⟨d.i, g.i, hne⟩ t.r (R.U d x) (R.U g x) := by
  let f : t.Ray := ⟨⟨_, _, hne⟩, d.ok.1, g.ok.1⟩
  rw [← (h.compose f g d rfl rfl hj.symm).2]
  exact (h.exch g).same f

end Match

/-- Iterated exchange. -/
def flow (R : Bed ι V) (d : t.Ray) (n : ℕ) : Op V := R.U d ^ n

lemma flow_zero (R : Bed ι V) (d : t.Ray) (x) : R.flow d 0 x = x := by rw [flow, pow_zero]; rfl

lemma flow_succ (R : Bed ι V) (d : t.Ray) (n x) :
    R.flow d (n+1) x = R.U d (R.flow d n x) := by rw [flow, pow_succ']; rfl

lemma flow_add (R : Bed ι V) (d : t.Ray) (n m x) :
    R.flow d (n+m) x = R.flow d n (R.flow d m x) := by rw [flow, pow_add]; rfl

lemma Same.flow {r} {d : t.Ray} (h : R.Same d r x y) (g : t.Ray) (n : ℕ) :
    R.Same d r (R.flow g n x) (R.flow g n y) := by
  induction n with
  | zero => rwa [flow_zero, flow_zero]
  | succ _ ih => rw [flow_succ, flow_succ]; exact ih.U _

variable [Fintype ι]

lemma Match.flow (h : R.Match t x) (d : t.Ray) (n) : R.Match t (R.flow d n x) := by
  induction n with
  | zero => rwa [flow_zero]
  | succ _ ih => rw [flow_succ]; exact ih.exch d

lemma Match.flow_same (h : R.Match t x) (d : t.Ray) (n) :
    R.Same d t.r (R.flow d n x) x := by
  induction n with
  | zero => rw [flow_zero]; exact .refl _
  | succ _ ih => rw [flow_succ]; exact ((h.flow d _).same d).trans ih

end Bed

end BSD.P3.Radial


namespace BSD.P3.Radial
open scoped Classical
open Function

variable {ι : Type} {V : Type u} [AddCommGroup V]

namespace Twin
variable (t : Twin ι)

/-- Amplified configuration. -/
def scale {p : ℝ} (hp : 0 < p) : Twin ι where
  e := t.e
  a := p*t.a
  b := p*t.b
  s := p*t.s
  h := p*t.h
  r := p*t.r
  pos := mul_pos hp t.pos
  tiny := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left t.tiny hp.le
  gap := by rw [mul_left_comm]; exact mul_lt_mul_of_pos_left t.gap hp

lemma scale_target {p : ℝ} (hp : 0 < p) : (t.scale hp).target = t.target.scale hp :=
  Band.ext (mul_add ..).symm (mul_left_comm ..)

/-- n-step shift on first index of an exchange. -/
def walk (I : Band) (n : ℕ) : Band :=
  ⟨I.lo+n*t.s-n*t.h, I.width+2*(n*t.h),
    add_pos_of_pos_of_nonneg I.pos (mul_nonneg (by norm_num)
      (mul_nonneg (Nat.cast_nonneg _) t.pos.le))⟩

lemma walk_zero (I) : t.walk I 0 = I := by ext <;> simp [walk]

lemma walk_succ (I n) : t.walk I (n+1) = t.drift (t.walk I n) t.s := by
  ext <;> simp only [walk, drift_lo, drift_width, Nat.cast_add, Nat.cast_one] <;> ring

def home := t.A.cut (ax t.e.i) ⊓ t.B.cut (ax t.e.j)

def away := t.A'.cut (ax t.e.i) ⊓ t.B'.cut (ax t.e.j)

lemma scale_home {p : ℝ} (hp : 0 < p) (z) :
    t.e.scale p z ∈ (t.scale hp).home ↔ z ∈ t.home := by
  have ka : (t.scale hp).A = t.A.scale hp := rfl
  have kb : (t.scale hp).B = t.B.scale hp := rfl
  have ke : (t.scale hp).e = t.e := rfl
  simp [home, ka, kb, ke]

lemma scale_away {p : ℝ} (hp : 0 < p) (z) :
    t.e.scale p z ∈ (t.scale hp).away ↔ z ∈ t.away := by
  have ka : (t.scale hp).A' = t.A'.scale hp := Band.ext (mul_add ..).symm rfl
  have kb : (t.scale hp).B' = t.B'.scale hp := Band.ext (by simp [scale, B', B, mul_add]) rfl
  have ke : (t.scale hp).e = t.e := rfl
  simp [away, ka, kb, ke]

end Twin

namespace Bed

variable (R : Bed ι V)

/-- Output zone test implication. -/
def Check (s : Zone ι) (e : Edge ι) (I : Band) (t : Zone ι)
    (f : Edge ι) (J : Band) (w : Zone ι) :=
  ∀ x, R.On s x → R.On t (R.W e I x) → R.On w (R.W f J x)

/-- Under amplification along e, a test on e and a disjoint edge transfers back. -/
def Amplifies {V' : Type v} [AddCommGroup V'] (T : Bed ι V')
    (e : Edge ι) {p : ℝ} (hp : 0 < p) :=
  ∀ s I t (f : Edge ι) J w, e.Apart f →
    T.Check s e (I.scale hp) t f J w →
    R.Check (s.pull (e.scale p)) e I (t.pull (e.scale p)) f J (w.pull (e.scale p))

/-- Availability of arbitrarily large amplifications for each edge.
Use integers acting injectively. -/
def CanAmplify :=
  ∀ (e : Edge ι) (b : ℝ), ∃ (p : ℕ) (hp : 0 < (p : ℝ)), b < p ∧
    Injective (fun x : V => p • x) ∧
    ∃ (V' : Type v) (_ : AddCommGroup V') (T : Bed ι V'), R.Amplifies T e hp

/-- Detection setup with exchanges of period p on slots through thickness p*r. -/
structure Signal (t : Twin ι) (p : ℕ) : Prop where
  large : 20*(t.r+t.s) < p*t.r
  injects : Injective (fun x : V => p • x)
  nonzero : ∃ x, x ≠ 0 ∧ R.Match t x
  period {x} : R.Match t x → ∀ d : t.Ray, R.Same d (p*t.r) (R.flow d p x) x

variable {R} {t : Twin ι} {x : V} {p : ℕ}

lemma match_iff : R.Match t x ↔ R.On t.home x ∧ R.On t.away (R.switch t x) := by
  rw [Twin.home, Twin.away, on_inf, on_inf]
  exact ⟨fun h => ⟨⟨h.i, h.j⟩, h.i', h.j'⟩, fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, c, d⟩⟩

private lemma check_shift (d : t.Ray) (I J : Band) (w : J.width ≤ t.r)
    (incl : ∀ z ∈ t.drift I t.s, z ∈ J) :
    R.Check (t.home ⊓ I.cut (ax d.i)) t.e t.target t.away d J ((t.drift I t.s).cut (ax d.i)) := by
  intro x xh xa
  rw [on_inf] at xh
  have h : R.Match t x := match_iff.mpr ⟨xh.1, xa⟩
  have out := h.shift_i d xh.2
  rw [(h.same d).symm.rewrite w (out.wider incl)]
  exact out

variable {V' : Type v} [AddCommGroup V'] {T : Bed ι V'} {hp : 0 < (p : ℝ)}

/-- Exchange range test at thickness up to p*r. -/
private lemma transfer (k : R.Amplifies T t.e hp)
    (d : t.Ray) (I J : Band) (w : J.width ≤ p*t.r)
    (incl : ∀ a ∈ t.walk I p, a ∈ J) (h : R.Match t x) (xi : R.In (ax d.i) I x) :
    R.In (ax d.i) (t.walk I p) (R.W d J x) := by
  let t' := t.scale hp
  let d' : t'.Ray := ⟨d, d.ok⟩
  have k' : R.Check
      ((t'.home ⊓ I.cut (ax d.i)).pull (t.e.scale p))
      t.e t.target (t'.away.pull (t.e.scale p))
      d J (((t.walk I p).cut (ax d.i)).pull (t.e.scale p)) := by
    apply k _ _ _ _ _ _ d.ok
    rw [← Twin.scale_target]
    exact check_shift d' I J w incl
  obtain ⟨xh, xa⟩ := match_iff.mp h
  have test := k' x ((xh.inf xi).mono (by
    simp [Zone.le_def, t', Twin.scale_home, Edge.scale_away d.ok.1]))
    (xa.mono (by simp [Zone.le_def, t', Twin.scale_away]))
  exact test.mono (by simp [Zone.le_def, Edge.scale_away d.ok.1])

variable [Fintype ι]

lemma Match.walk (h : R.Match t x) (d : t.Ray) {I} (xi : R.In (ax d.i) I x) (n) :
    R.In (ax d.i) (t.walk I n) (R.flow d n x) := by
  induction n with
  | zero => rwa [flow_zero, Twin.walk_zero]
  | succ _ ih =>
    rw [flow_succ, Twin.walk_succ]
    exact (h.flow d _).shift_i d ih

/-- Through all thicknesses up to the amplified scale, the p-th power of exchange
fixes slot classes of matches. -/
lemma Amplifies.periodic (amp : R.Amplifies T t.e hp)
    (small : 16 * (p*t.h) ≤ t.r) (h : R.Match t x) (d : t.Ray) :
    R.Same d (p*t.r) (R.flow d p x) x := by
  apply h.narrow d.i d.ok.1 (fun x => R.Same d (p*t.r) (R.flow d p x) x)
  · rw [map_zero]; exact .refl _
  · intro x y a b; rw [map_add]; exact a.add b
  intro y k I w yi
  have wd : (t.walk I p).width ≤ t.r := by
    dsimp [Twin.walk]
    linarith [small, t.tiny, t.pos]
  let J : Band := ⟨(t.walk I p).lo, p*t.r, mul_pos hp t.rp⟩
  have big : t.r ≤ p*t.r := le_mul_of_one_le_left t.rp.le (by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (show p ≠ 0 by exact_mod_cast hp.ne')))
  have incl : ∀ a ∈ t.walk I p, a ∈ J :=
    fun _ h => ⟨h.1, h.2.trans_le (by dsimp [J]; linarith [big])⟩
  have s := R.same_wrt d J y
  have eq := ((k.flow_same d p).trans (s.down big).symm).eq wd
    (k.walk d yi p) (transfer amp d I J le_rfl incl k yi)
  rw [eq]
  exact s

lemma signal (amp : R.CanAmplify.{v}) {e : Edge ι} {δ s : ℝ}
    (d : 0 < δ) (sp : 0 < s) (sq : ∀ h, 0 < h → R.Squares e δ s h) :
    ∃ (p : ℕ) (t : Twin ι), 0 < p ∧ R.Signal t p := by
  let r := δ/2
  have rp : 0 < r := half_pos d
  obtain ⟨p, hp, b, inj, V', add, T, k⟩ := amp e (20*(r+s)/r)
  rw [div_lt_iff₀ rp] at b
  obtain ⟨h, pos, l⟩ := exists_between (lt_min (half_pos sp) (lt_min
    (show 0 < r/16 by linarith) (div_pos (show 0 < r/16 by linarith) hp)))
  rw [lt_min_iff, lt_min_iff, lt_div_iff₀' hp] at l
  obtain ⟨⟨a, w, _⟩, ⟨c, w', _⟩, a', k', x, y, n, eq, i, j, yi, yj⟩ := sq h pos
  dsimp at a' k'
  subst w; subst w'
  let t : Twin ι := ⟨e, a, c, s, h, r, pos, by linarith, by linarith⟩
  have matching : R.switch t x = y :=
    eq.rewrite (I := t.target) (by dsimp [Twin.target, t, r]; linarith)
      (yi.wider fun _ a => t.subset a)
  exact ⟨p, t, by exact_mod_cast hp, b, inj,
    ⟨x, n, i, j, matching.symm ▸ yi, matching.symm ▸ yj⟩,
    k.periodic (t := t) (by dsimp [t]; linarith)⟩

end Bed
end BSD.P3.Radial

end OAI.NumberTheory.BirchSwinnertonDyer
