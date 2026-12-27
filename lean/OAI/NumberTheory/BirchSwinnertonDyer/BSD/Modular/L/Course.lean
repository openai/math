module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bridge.Harbor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L.Palette
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start.Profile
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Torsion

/-!
# The course of jumps

Deterministic part, setting up the data for each jump. A route starts
with a full point, and can drop a set of St slots (the hills) to sea
level (spherical ur). A jump toggles one hill.

A frame is a box and mode either on the route or temporarily with the
new sign constraint (`crest`). The transfer mechanism is that a frame
can be lit from another at a common local point by a selector spark.
Here we specify the points and make the sparks. `Leap` describes
the situation for the transport of vectors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L
open Auto Bridge B
open Nat (Primes)
open scoped Classical

abbrev Point (p : Primes) := (q : Primes) → Place p q
abbrev Shore := (q : Primes) → LocalLevel q

structure Frame (p : Primes) where
  b : Box
  c : Modes p

variable {p : Primes} (X : Start p) (S : Finset Primes)

def Frame.Valid (f : Frame p) : Prop := f.b.Valid p S ∧ ModesValid X S f.c

def Ready (y : Point p) : Prop := ∀ q ∈ S, LocalRestore (X.r.loc q) (y q)

def Frame.opens (f : Frame p) (y : Point p) : Prop :=
  ∀ q ∈ S, q ≠ p → (f.c q).Allows (y q)

def Frame.target (f : Frame p) : Goal p :=
  fun ρ => X.Occurs {x | f.b.Has p S x} ρ →
    ∀ q ∈ S, q ≠ p → fitsGoal (f.c q) ρ

def alongside (y : Point p) : Trial p :=
  fun n ρ => ∀ q ∈ S, near (y q) n ρ

def Frame.readyToLight (f : Frame p) (y : Point p) : Prop :=
  Spark X (alongside S y) (f.target X S)

/-- Data for the course. -/
structure Route where
  ρ : GRep Gℚ ℤ_[p]
  launch : X.Launch ρ
  ℓ : Shore
  mark : prime3 ≠ p → ℓ prime3 ≤ neat prime3

variable {X S}

/-- For transport: a pair of frames, low and high, with point on
the intersection. The high frame is also considered with the
specified sign imposed. -/
structure Leap (S : Finset Primes) (l h : Frame p) (y : Point p) (q : Primes) (σ : ℤ) : Prop where
  mem : q ∈ S
  ne : q ≠ p
  marker : q ≠ prime3
  sign : σ ^ 2 = 1
  unram : (y q).Unram
  trace : (y q).tr (Fq q) = (σ : ℤ_[p]) * (q.val+1)
  lo : l.b.K q = ⊤
  hi : h.b.K q = iw q
  agree (r) : r ≠ q → l.b.K r = h.b.K r
  clearLo : l.b.fresh = none
  clearHi : h.b.fresh = none

def crest (h : Frame p) (q : Primes) (σ : ℤ) : Frame p :=
  ⟨⟨h.b.K,some (q, -σ)⟩,h.c⟩

def Frame.shines (f : Frame p) (A : Harbor X S) : Prop :=
  Lit X S A.safe f.b f.c


variable {l h : Frame p} {y : Point p} {q : Primes} {σ : ℤ}

lemma crest_valid (vh : h.Valid X S) (j : Leap S l h y q σ) :
    (crest h q σ).Valid X S := by
  refine ⟨⟨vh.1.marker,?_⟩,vh.2⟩
  change ∀ r t, some (q,-σ) = some (r,t) → _
  intro r t e; cases e
  exact ⟨j.mem,j.ne,j.marker,j.hi,sq_eq_one_iff.mp (by rw [neg_sq,j.sign])⟩

lemma selector {F} (hF : Selects X F (l.target X S)) : Selector X S l.b l.c F :=
  fun _ h e => hF _ h.1 e h

lemma alongside_extend (S : Finset Primes) (ρ : GRep Gℚ ℤ_[p]) (n : ℕ) :
    alongside S (ρ.loc) n (ρ.extend (Mini p n)) :=
  fun q _ => near_extend ρ q n

variable (X S)

/-- Local test giving light readiness. -/
def Slot (f : Frame p) (y : Point p) (q : Primes) : Prop :=
  Spark X (near (y q)) (fitsGoal (f.c q)) ∨
    ∀ ρ, X.Occurs {x | f.b.Has p S x} ρ → fitsGoal (f.c q) ρ

variable {X S}

lemma ready_of_slot (h : ∀ q ∈ S, q ≠ p → Slot X S l y q) :
    l.readyToLight X S y := by
  let P (q) : Goal p := fun ρ => q ≠ p → X.Occurs {x | l.b.Has p S x} ρ → fitsGoal (l.c q) ρ
  refine (Spark.finset S (Q:=P) ?_).imp (fun _ _ a b q hq e => a q hq e b)
  intro q hq
  by_cases e : q = p
  · exact Spark.basic (fun _ _ h => (h e).elim)
  rcases h q hq e with s | s
  · exact (s.narrow (fun _ _ _ ha => ha q hq)).imp (fun _ _ a _ _ => a)
  · exact Spark.basic (fun ρ _ _ => s ρ)

lemma slot_low (hq : q ∈ S) (hne : q ≠ p) (hk : l.b.K q = ⊤) (hc : l.c q = .ur) :
    Slot X S l y q := by
  right
  intro ρ ho
  rw [hc]
  exact ho.spherical hne (fun _ hx => hk ▸ hx.fixed q hq hne)

lemma slot_crest (hne : q ≠ p) (hu : X.r.UnramAt q) (hs : σ ^ 2 = 1)
    (hc : h.c q = .st (tau X q) σ) : Slot X S (crest h q σ) y q := by
  right
  intro ρ ho
  have n (x) (hx : (crest h q σ).b.Has p S (x : X.H)) := hx.fresh q (-σ) rfl
  change fitsGoal (h.c q) _
  rw [hc]
  exact ((ho.lift.loc q).tame hne (GRep.Unram.tame hu)).st hne
    (ho.lift.cyclo.loc _) (gen ..)
    (ho.iw_trace hne (fun x hx => (n x hx).1.fixed) (gen ..).mem) (ho.iw_new hne hs n)

namespace Route

variable (R : Route X)

/-- Hill where we can jump. -/
structure Jump (S : Finset Primes) (q : Primes) : Prop extends Hill X R.ρ q where
  marker : q ≠ prime3
  mem : q ∈ S
  level : R.ℓ q = iw q

/-- Frame with chosen set of hills lowered. -/
def frame (T : Finset Primes) : Frame p :=
  ⟨⟨fun q => if q ∈ T then ⊤ else R.ℓ q,none⟩,
    fun q => if q ∈ T then .ur else home X R.ρ q⟩

def point (T : Finset Primes) : Point p :=
  fun q => if q ∈ T then (R.ρ.loc q).calm else R.ρ.loc q

def Path (S T : Finset Primes) : Prop :=
  ∀ q ∈ T, R.Jump S q

variable {T : Finset Primes}

lemma frame_K (T : Finset Primes) (q) :
    (R.frame T).b.K q = if q ∈ T then ⊤ else R.ℓ q := rfl

lemma frame_c (T : Finset Primes) (q) :
    (R.frame T).c q = if q ∈ T then .ur else home X R.ρ q := rfl

lemma frame_fresh (T : Finset Primes) : (R.frame T).b.fresh = none := rfl

lemma point_empty : R.point ∅ = R.ρ.loc := funext fun _ => by simp [point]

lemma start (S : Finset Primes) : R.Path S ∅ := fun _ h => (Finset.notMem_empty _ h).elim

variable {R}

lemma Path.valid (ht : R.Path S T) : (R.frame T).Valid X S := by
  refine ⟨⟨fun h3 => ?_,by simp [frame_fresh]⟩,fun r _ hr => ?_⟩
  · rw [frame_K,_root_.ite_eq_right (fun h => (ht _ h).marker rfl)]
    exact R.mark h3
  · rw [frame_c]
    split
    next a => exact (ht r a).plain
    next => exact (home_cert R.launch hr).1

lemma Path.ready (ht : R.Path S T) : Ready X S (R.point T) := by
  intro r _
  have l := R.launch.restore.loc r
  rw [point]
  split
  next a => exact l.calm (ht r a).ne (ht r a).plain
  next => exact l

variable (R)

lemma opens (S T) : (R.frame T).opens S (R.point T) := by
  intro r _ hr
  rw [frame_c,point]
  split
  · exact GRep.calm_unram _
  · exact (home_cert R.launch hr).2.1

private lemma slot (hr : q ∈ S) (hne : q ≠ p) (hk : h.b.K q = (R.frame T).b.K q)
    (hc : h.c q = (R.frame T).c q) (hy : y q = R.point T q) :
    Slot X S h y q := by
  rw [frame_K] at hk; rw [frame_c] at hc; rw [point] at hy
  split_ifs at hk hc hy
  · exact slot_low hr hne hk hc
  · left; rw [hc,hy]; exact (home_cert R.launch hne).2.2

lemma readyToLight (S T) : (R.frame T).readyToLight X S (R.point T) :=
  ready_of_slot (fun _ hr hne => R.slot hr hne rfl rfl rfl)

variable {R}

lemma point_away (R : Route X) (T : Finset Primes) {r} (hr : r ≠ q) :
    R.point (insert q T) r = R.point T r := by simp [point,hr]

namespace Jump

variable (j : R.Jump S q) (lo : q ∉ T)
include j lo

lemma mode : (R.frame T).c q = .st (tau X q) (polarity R.ρ q) := by
  rw [frame_c,_root_.ite_eq_right lo,j.toHill.mode]

lemma leap : Leap S (R.frame (insert q T)) (R.frame T) (R.point (insert q T)) q
    (polarity R.ρ q) := by
  refine ⟨j.mem,j.ne,j.marker,polarity_sq ..,?_,?_,?_,?_,?_,rfl,rfl⟩
  · rw [point,_root_.ite_eq_left (Finset.mem_insert_self ..)]
    exact GRep.calm_unram _
  · rw [point,_root_.ite_eq_left (Finset.mem_insert_self ..),GRep.calm_Fq_tr]
    exact (j.toHill.st R.launch.restore).trace
  · simp [frame_K]
  · rw [frame_K,_root_.ite_eq_right lo,j.level]
  · intro r hr; simp [frame_K,hr]

lemma opens : (R.frame T).opens S (R.point (insert q T)) := by
  intro r hr hne
  by_cases e : r = q
  · subst r
    rw [j.mode lo]
    exact (j.leap lo).unram.st (gen ..).mem (j.leap lo).trace
  · rw [point_away _ _ e]; exact R.opens _ _ r hr hne

lemma readyToLight :
    (crest (R.frame T) q (polarity R.ρ q)).readyToLight X S (R.point (insert q T)) := by
  apply ready_of_slot
  intro r hr hne
  by_cases e : r = q
  · subst r
    exact slot_crest hne j.plain (polarity_sq ..) (j.mode lo)
  · exact R.slot hr hne rfl rfl (R.point_away T e)

end Jump

end Route

/-! ## Relighting principle -/

variable (A : Harbor X S)

/-- Payload from patch at the common point. -/
structure Coals (l : Frame p) (y : Point p) (m d n : ℕ)
    (ρ : GRep Gℚ (Mini p n)) (x : X.H) : Prop where
  safe : x ∈ A.safe m d
  has : l.b.Has p S x
  order : addOrderOf x = p.val^n
  lift : X.MiniLift ρ
  eigen : Mini.Eigen X.t ρ x
  matchAt : alongside S y n ρ

/-- Vector transport problem to go from one box to another. For
each nonzero constant a, choose synthetic precision n. For any synthetic
payload x in the source, and any expression acting by a on x, obtain
a vector in the target not killed by the expression. -/
def Ferry (l h : Frame p) (y : Point p) : Prop :=
  ∀ a : ℤ_[p], a ≠ 0 → ∃ n, 0 < n ∧
    ∀ m d ρ x, Coals A l y m d n ρ x →
    ∀ F : Expr p Gℚ, F.op X.t x = a • x →
      ∃ x' ∈ A.safe m d, h.b.Has p S x' ∧ F.op X.t x' ≠ 0

variable {A}

lemma Ferry.light (hf : Ferry A l h y) (vl : l.Valid X S)
    (ry : Ready X S y) (oy : l.opens S y) (sp : h.readyToLight X S y)
    (hs : l.shines A) : h.shines A := by
  obtain ⟨a,ha,hsp⟩ := sp
  obtain ⟨n,hn,hf⟩ := hf a ha
  obtain ⟨d,hd⟩ := A.synthetic vl.1 vl.2 hs y ry oy n hn
  refine ⟨d,hd.mono ?_⟩
  rintro m ⟨x,s,b,o,ρ,L,E,M⟩
  obtain ⟨F,hF,e⟩ := hsp n ρ L M
  obtain ⟨x',s',b',ne⟩ := hf m d ρ x ⟨s,b,o,L,E,M⟩ F ((E.eval F a e.symm).symm)
  exact ⟨x',s',b',F,selector hF,ne⟩

/-- Nonzero precision. -/
lemma p_precision {a : ℤ_[p]} (ha : a ≠ 0) :
    ∃ n, 0 < n ∧ algebraMap ℤ_[p] (Mini p n) a ≠ 0 := by
  obtain ⟨k,hk⟩ := pow_multiple ha
  refine ⟨k+1,Nat.succ_pos _,fun e => ?_⟩
  obtain ⟨u,hu⟩ := ((Mini.eq_zero a).mp e).trans hk
  rw [pow_succ,mul_assoc,eq_comm,mul_eq_left₀
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero))] at hu
  have := congrArg (algebraMap ℤ_[p] (ZMod p)) hu
  simp at this

lemma Coals.ne {m d n ρ x} (c : Coals A l y m d n ρ x)
    {a : ℤ_[p]} (ha : algebraMap ℤ_[p] (Mini p n) a ≠ 0) :
    a • x ≠ 0 := by
  intro e
  have h := Mini.Act.of_map (c.eigen 1).kill a
  rw [e] at h
  exact ha (h.faithful c.order)

/-- Forgetting an extra box condition. -/
lemma ferry_forget (A : Harbor X S) (y : Point p)
    (f : ∀ x : X.H, l.b.Has p S x → h.b.Has p S x) : Ferry A l h y := by
  intro a ha
  obtain ⟨n,hn,e⟩ := p_precision ha
  exact ⟨n,hn,fun _ _ _ x c _ he => ⟨x,c.safe,f x c.has,he.symm ▸ c.ne e⟩⟩

lemma ferry_crest (A : Harbor X S) (y : Point p) (q : Primes) (σ : ℤ)
    (hh : h.b.fresh = none) : Ferry A (crest h q σ) h y :=
  ferry_forget A y fun _ hx => ⟨hx.fixed,by rw [hh]; simp⟩

/-- All necessary ferry capabilities at a harbor. -/
def Fleet (A : Harbor X S) : Prop :=
  ∀ {l h y q σ}, Leap S l h y q σ → Ferry A h l y ∧ Ferry A l (crest h q σ) y

namespace Route

variable {R : Route X}

theorem round_trip (fleet : Fleet A) {T} (ht : R.Path S T) :
    (R.frame T).shines A ↔ (R.frame ∅).shines A := by
  induction T using Finset.induction with
  | empty => rfl
  | insert q T lo ih =>
    have v : R.Path S T := fun r hr => ht r (Finset.mem_insert_of_mem hr)
    have j := ht q (Finset.mem_insert_self ..)
    have leap := j.leap lo
    obtain ⟨down,up⟩ := fleet leap
    refine Iff.trans ⟨?_,?_⟩ (ih v)
    · intro s
      have c := up.light ht.valid ht.ready (R.opens _ _) (j.readyToLight lo) s
      exact (ferry_crest A _ _ _ leap.clearHi).light (crest_valid v.valid leap)
        v.ready (R.opens _ T) (R.readyToLight ..) c
    · exact down.light v.valid ht.ready (j.opens lo) (R.readyToLight ..)

end Route

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L
