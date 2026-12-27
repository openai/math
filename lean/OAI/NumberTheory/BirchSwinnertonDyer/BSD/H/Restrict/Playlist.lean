module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Studio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Show
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Margin

/-!
# Playlists for a geographical issue

Each leaf has a queue (tag and plays at all factors; scripts induced by
the issue) and an assigned nonnegative price.

* `Playable`: given any deck and seed, there are observation events
  (forkable; using each queue's script footprint) with scene-and-hit
  probability at least exp(-z) times price in the offset window, under
  Gaussian laws giving a prescribed portrait of the script readouts.
* `Rich`: total prices for each tag meet a lower target.

A good playlist will come from transcripts of a walk search.
In this file we also prepare the verification: given queue and seed,
the studio gives the portrait and accurate query prediction coefficients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict

open P2 SharedCat ProbabilityTheory MeasureTheory Real Set
open scoped BigOperators

set_option maxHeartbeats 20000

attribute [local instance_reducible] Stage.race

variable {ι : Type} [Fintype ι] {r : Round ι} {s : Stage r}
variable {X : Type} [CompleteLattice X]

namespace Geo.Issue

variable (u : Issue s.race X)

/-- Choice of candidates, one on each axis. -/
abbrev Field := (i : WithBot ι) → (u.g i).Candidate

/-- Bin, cell, candidates. -/
abbrev Tag := r.Bin × r.Cell × u.Field

variable [MetricSpace X] [LengthLattice X] [CompleteSpace X] [LinearOrder ι]

/-- Forget accuracy/criterion. -/
def Active := ∃ Accept δ, u.OK Accept δ r.slack

end Geo.Issue

namespace Prob
open Geo

structure Queue (u : Issue s.race X) (n : ℕ) where
  tag : u.Tag
  play : Fin n → (i : WithBot ι) → (p : (u.g i).Seat) → Option ((u.g i).Bid p)

variable {u : Issue s.race X} {n : ℕ} {K : Type}

namespace Queue
variable (q : Queue u n) (e : u.Seed)

abbrev bin : r.Bin := q.tag.1
abbrev cell : r.Cell := q.tag.2.1
abbrev won : u.Field := q.tag.2.2

abbrev page (j : Fin n) : Page u.g :=
  ⟨q.bin, fun i => ⟨q.won i, q.play j i⟩⟩

def score : Score X := u.sample e q.won q.bin q.cell

abbrev script (j : Fin n) := u.script e (q.page j)

def cuts (j : Fin n) := (q.script e j).cuts

variable (d : Deck X K n)

def feet := d.patch (q.cuts e)

def read (c : r.Cell) := d.mix (fun j => (q.script e j).read c)

def key := q.read e d q.cell

def pilot := d.mix (fun j => (q.script e j).pilot)

def probe (i : WithBot ι) (p : (u.g i).Seat) (j : Fin n) :=
  d.tap j ((q.script e j).probe i p)

variable [Fintype K]

open scoped Classical in
/-- Covariance portrait of the script readouts. -/
structure Portrait (μ : Measure (K → ℝ)) : Prop where
  centered (Z) : avg μ Z = 0
  across (c c') : cvs μ (q.read e d c) (q.read e d c') = r.corr c c'
  pilot_var : cvs μ (q.pilot e d) (q.pilot e d) ≤ 1
  pilot_key :
    s.T * cvs μ (q.pilot e d) (q.key e d) = u.intercept + u.gain * r.center q.bin q.cell
  probe_diag (i p) (hp : p ≤ (q.won i).1) (j j') :
    cvs μ (q.probe e d i p j) (q.probe e d i p j') =
      if j = j' then 2 * (u.g i).info p / n else 0
  probe_pair {i i' : WithBot ι} {p p'}
      (hne : (⟨i,p⟩ : Σ i, (u.g i).Seat) ≠ ⟨i',p'⟩) (j j') :
    cvs μ (q.probe e d i p j) (q.probe e d i' p' j') = 0
  probe_pilot (i p j) : cvs μ (q.probe e d i p j) (q.pilot e d) = 0
  probe_read (i p j c) :
    s.T * cvs μ (q.probe e d i p j) (q.read e d c) =
      if ((q.page j).slip i).active p then 2 * (u.g i).info p / n else 0

end Queue

structure Playlist (u : Issue s.race X) (n : ℕ) (L : Type) where
  queue : L → Queue u n
  price : L → ℝ
  nonneg : ∀ l, 0 ≤ price l

namespace Playlist

variable {L : Type} (p : Playlist u n L)

def Playable : Prop :=
  ∀ (e : u.Seed) (K : Type) [Fintype K] (d : Deck X K n),
    ∃ scene : L → Set (K → ℝ),
      Forkable (fun l => (p.queue l).feet e d) scene ∧
      (∀ l, MeasurableSet (scene l)) ∧
      (∀ l, DependsOn (· ∈ scene l) ((p.queue l).feet e d)) ∧
      ∀ l μ [IsGaussian μ], (p.queue l).Portrait e d μ →
        ∀ {z : ℝ}, |z| ≤ log r.L →
          exp (-z) * p.price l ≤ μ.real (scene l ∩ {x | s.cut z ≤ (p.queue l).key e d x})

open scoped Classical in
def Rich [Fintype L] : Prop :=
  ∀ tag : u.Tag, ((1-r.slack)*r.ε)^r.D * s.net tag.2.1 ≤
    ∑ l with (p.queue l).tag = tag, p.price l

end Playlist

variable [MetricSpace X] [LengthLattice X] [CompleteSpace X]

namespace Queue
variable (q : Queue u n) (e : u.Seed)

/-- Q factor average, interpreted as normalized covariance with a test. -/
def Q (f : Score X) := 𝔼 j, (q.script e j).Q u.slope q.cell f

variable [LinearOrder ι]

lemma ok (h : u.Active) (j) :
    (q.script e j).OK (q.page j) (u.sample e q.won q.bin) u.slope u.gain u.intercept :=
  let ⟨_,_,h⟩ := h
  h.script e (q.page j)

lemma chain (h : u.Active) (j) : IsChain (· ≤ ·) (q.cuts e j : Set X) :=
  (q.ok e h j).chain

lemma good (h : u.Active) :
    (q.score e).Bounded ∧ (q.score e).inner (q.score e) = size (⊤:X) :=
  let ⟨_,_,h⟩ := h
  let t := h.sample e q.won q.bin q.cell
  ⟨t.bounded,t.norm⟩

private lemma rs (h : u.Active) (c : r.Cell) (j) :
    ((q.script e j).read c).support ⊆ q.cuts e j :=
  (q.ok e h j).read_support c

private lemma ps (h : u.Active) (j) :
    ((q.script e j).pilot).support ⊆ q.cuts e j :=
  (q.ok e h j).pilot_support

private lemma zs (h : u.Active) (i p j) :
    ((q.script e j).probe i p).support ⊆ q.cuts e j :=
  (q.ok e h j).probe_support _ _

lemma read_dep (d : Deck X K n) (h : u.Active) (c) :
    DependsOn (q.read e d c) (q.feet e d) :=
  d.mix_dep _ (q.rs e h c)

lemma key_dep (d : Deck X K n) (h : u.Active) :
    DependsOn (q.key e d) (q.feet e d) := q.read_dep e d h _

lemma pilot_dep (d : Deck X K n) (h : u.Active) :
    DependsOn (q.pilot e d) (q.feet e d) :=
  d.mix_dep _ (q.ps e h)

lemma probe_dep (d : Deck X K n) (h : u.Active) (i p j) :
    DependsOn (q.probe e d i p j) (q.feet e d) :=
  d.dep _ _ _ (q.zs e h i p j)

variable {Y : Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
  [Fintype K] [NeZero n] {G : Score X → Score Y} {W : ℝ} {f : Score X}
  {d : Studio X Y K n} {t : Take Y K}

lemma portrait (h : u.Active) (ht : d.Heard G W (q.cuts e) f t) :
    q.Portrait e d.toDeck t.law where
  centered := t.avg_zero
  across c c' := by
    rw [read,read,ht.mix (q.rs e h _) (q.rs e h _),r.corr_def q.bin]
    refine Eq.trans ?_ (Fintype.expect_const (ι := Fin n) _)
    exact Finset.expect_congr rfl fun j _ => (q.ok e h j).read_pair c c'
  pilot_var := by
    rw [pilot,ht.mix (q.ps e h) (q.ps e h)]
    exact Finset.expect_le (Finset.univ_nonempty) fun j _ => (q.ok e h j).pilot_var
  pilot_key := by
    rw [pilot,key,read,ht.mix (q.ps e h) (q.rs e h _),Finset.mul_expect]
    refine Eq.trans ?_ (Fintype.expect_const (ι := Fin n) _)
    exact Finset.expect_congr rfl fun j _ => (q.ok e h j).pilot_read q.cell
  probe_diag i p hp j j' := by
    rw [probe,probe,ht.tap _ _ _ _ (q.zs e h _ _ _) (q.zs e h _ _ _)]
    split
    · subst j'; rw [(q.ok e h j).probe_var i p hp]
    · rfl
  probe_pair hne j j' := by
    rw [probe,probe,ht.tap _ _ _ _ (q.zs e h _ _ _) (q.zs e h _ _ _)]
    split
    · subst j'; rw [(q.ok e h j).probe_pair hne, zero_div]
    · rfl
  probe_pilot i p j := by
    rw [probe,pilot,ht.tap_mix _ (q.zs e h _ _ _) (q.ps e h),
      (q.ok e h j).probe_pilot,zero_div]
  probe_read i p j c := by
    rw [probe,read,ht.tap_mix _ (q.zs e h _ _ _) (q.rs e h _),← mul_div_assoc,
      show s.T = s.race.T from rfl,(q.ok e h j).probe_read]
    split <;> simp

lemma key_std (h : u.Active) (ht : d.Heard G W (q.cuts e) f t) :
    cvs t.law (q.key e d.toDeck) (q.key e d.toDeck) = 1 := by
  rw [key,(q.portrait e h ht).across,r.corr_self]

lemma key_exact (h : u.Active) (hw : 0 < W) (hX : size (⊤:X) = W)
    (ht : d.Heard G W (q.cuts e) (q.score e) t) :
    ∀ᵐ x ∂t.law, q.key e d.toDeck x = coord d.port x := by
  let U := q.key e d.toDeck
  let V := coord d.port
  have vv : cvs t.law V V = 1 := by
    rw [show V = _ from rfl, ht.variance,(q.good e h).2,hX,div_self hw.ne']
  have uv : 1 ≤ cvs t.law U V := by
    unfold U V
    rw [key,read,ht.mix_port (q.rs e h _)]
    exact Finset.le_expect Finset.univ_nonempty fun j _ => (q.ok e h j).witness_le q.cell
  have uu := q.key_std e h ht
  have var : cvs t.law (U-V) (U-V) ≤ 0 := by
    simp only [map_sub,sub_apply]
    rw [cvs_comm _ V U]
    change cvs t.law U U = _ at uu
    linarith only [uu,vv,uv]
  filter_upwards [ae_zero_of_sq _ _ (t.avg_zero _) var] with x hx
  exact sub_eq_zero.mp hx

omit [NeZero n] in
lemma key_query (h : u.Active) (ht : d.Heard G W (q.cuts e) f t) :
    cvs t.law (q.key e d.toDeck) (coord d.port) = u.slope * q.Q e f := by
  have hp : 0 < u.slope := by obtain ⟨_,_,h⟩ := h; exact h.slope_pos
  rw [key,read,ht.mix_port (q.rs e h _),Q,Finset.mul_expect]
  exact Finset.expect_congr rfl fun j _ => (mul_div_cancel₀ _ hp.ne').symm

omit [NeZero n] in
lemma Q_mono (h : u.Active) {f g : Score X} (hf : f.Bounded) (hg : g.Bounded) (le : f ≤ g) :
    q.Q e f ≤ q.Q e g :=
  Finset.expect_le_expect fun j _ => (q.ok e h j).q_mono _ hf hg le

lemma Q_shift (h : u.Active) {f : Score X} (hf : f.Bounded) (a : ℝ) :
    q.Q e (f.shift a) = q.Q e f + a := by
  simp [Q,(q.ok e h _).q_shift _ hf,Finset.expect_add_distrib]

omit [NeZero n] in
lemma Q_scale (h : u.Active) (f : Score X) {a : ℝ} (ha : 0 ≤ a) :
    q.Q e (f.scale a) = a * q.Q e f := by
  simp [Q,(q.ok e h _).q_scale _ ha,←Finset.mul_expect]

omit [NeZero n] in
lemma Q_zero (h : u.Active) : q.Q e 0 = 0 := by simpa using q.Q_scale e h 0 le_rfl

lemma Q_const (h : u.Active) (a : ℝ) : q.Q e (Score.const a) = a := by
  simpa [q.Q_zero e h] using q.Q_shift e h (f := 0) .zero a

omit [LinearOrder ι] in
lemma Q_credit {f : Score X} {b : r.Bin → (WithBot ι → r.Bin) → ℝ} (h : u.Credit f b) :
    (𝔼 e, q.Q e f) ≤ b q.bin (fun i => (q.won i).1.1) := by
  unfold Q
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun j _ => h.le (q.page j) q.cell

end Queue
end Prob

namespace Geo.Issue

variable (u : Issue s.race X)

def Full (n : ℕ) : Prop :=
  ∃ (L : Type) (_ : Fintype L) (p : Prob.Playlist u n L), p.Playable ∧ p.Rich

end Geo.Issue

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict
