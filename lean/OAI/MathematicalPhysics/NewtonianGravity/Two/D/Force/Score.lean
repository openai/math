module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Spec

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force

open Set Function

/-! ## Low-level paths -/

/-- Context throughout a performance. -/
structure Env where
  s : Setting
  gates : Set Gate
  R : ℝ
  σ : ℝ

def Program.env (p : Program) (s : Setting) : Env :=
  ⟨s, p.gates, p.radius, p.sigma s⟩

section

variable (E : Env) (K : Set Plane) (P : Frame → Prop)

/-- A gate executes `f` exactly between the specified frames, with inputs
available on `K`. The equality is global. -/
def Hop (f : Plane → Plane) (u v : Frame) : Prop :=
  ∃ g ∈ E.gates, g.go ∘ u.put = v.put ∘ f ∧ MapsTo u.put K g.dom

/-- A path of identity gates in valid frames, also satisfying invariant `P`. -/
structure IsWire (n : ℕ) (u v : Frame) (F : ℕ → Frame) : Prop where
  start : F 0 = u
  finish : F n = v
  valid : ∀ i ≤ n, (F i).Valid E.σ
  inv : ∀ i ≤ n, P (F i)
  step : ∀ i < n, Hop E K id (F i) (F (i+1))

/-- Existence of such a path between two frames. -/
def Wire (n : ℕ) (u v : Frame) : Prop := ∃ F, IsWire E K P n u v F

end

/-- Full internal availability mask. -/
def Env.mask (E : Env) : Set Plane := {z | ‖z‖ ≤ E.R}

/-- Abbreviation for a wire with full mask and no additional invariant. -/
abbrev Plain (E : Env) := Wire E E.mask (fun _ => True)

/-- Availability masks on opening and closing (`a` = 100 and 102).
They include a buffer around the input and output constraints in
`testDomain`. -/
def endMask (a : ℝ) : Set Plane :=
  {z | ‖z‖ ≤ 300 ∧ xCoord z ∈ Icc (a-1/4) (a+100+1/4)}

/-! ## Timing -/

namespace Setting

/-- Periods per beat. -/
def beat (s : Setting) : ℕ := 8 * s.b + 1

/-- Pulses per burst. -/
def m (s : Setting) : ℕ := 2 ^ (300 * s.w)

/-- Register modulus; in particular, each count must be strictly smaller. -/
def M (s : Setting) : ℕ := 2 ^ s.b

/-- With addend `d < M`, delay flag for octet `i`, numbered from zero
within the command block. -/
def delay (s : Setting) (d i : ℕ) : ℕ :=
  ((i+1)*d) / s.M - (i*d) / s.M

end Setting

/-! ## Pulses -/

/-- Signs will be labeled by booleans, `true` for negative. -/
def polarity (b : Bool) : ℝ := if b then -1 else 1

/-- Tiny scale for other coordinates in a pulse. -/
def Setting.tiny (s : Setting) : ℝ := (2 ^ s.b : ℝ)⁻¹

/-- Scale for x in a pulse. -/
def Setting.h (s : Setting) : ℝ := s.N ^ (-100 : ℤ)

/-- Throughout a pulse the x-coordinate is magnified relative to all
the others. The y-scale doesn't increase above its value `y₀` (absolute)
at pulse start. -/
structure Exposed (s : Setting) (neg : Bool) (y₀ : ℝ) (f : Frame) : Prop where
  x : f.diag.1 0 = polarity neg * s.h
  y : |f.diag.1 1| ≤ s.tiny
  p : |f.diag.2 0| ≤ s.tiny
  q : |f.diag.2 1| ≤ s.tiny
  ratio : |f.diag.1 1| ≤ y₀

/-- The pulse start centers should be very close across all calls
and all pulse indices. At the **same** index there should only be y-variation.
This is recorded via a common template of start points. -/
structure Beacon where
  base : Plane
  pt : ℕ → Plane

def Beacon.Here (b : Beacon) (s : Setting) (j : ℕ) (f : Frame) : Prop :=
  ∃ d : ℝ, |d| ≤ s.tiny ∧ f.center = b.pt j + pos 1 d

/-- Pulse of index `j` within a signed burst. -/
structure Pulse (E : Env) (b : Beacon) (neg : Bool) (j : ℕ) (u v : Frame) : Prop where
  here : b.Here E.s j u
  path : Wire E E.mask (Exposed E.s neg |u.diag.1 1|) E.s.beat u v

/-- Template conditions, including availability of samples. -/
structure Beacon.Good (E : Env) (b : Beacon) : Prop where
  close : ∀ j < E.s.m, dist (b.pt j) b.base ≤ E.s.tiny
  pilot : ∀ j < E.s.m, ∃ neg u v, Pulse E b neg j u v

/-! ## The score -/

/-- Perform `r i` for indices `0 ≤ i < n` in order. -/
def Series {α : Type*} (n : ℕ) (r : ℕ → α → α → Prop) (u v : α) : Prop :=
  ∃ f : ℕ → α, f 0 = u ∧ f n = v ∧ ∀ i < n, r i (f i) (f (i+1))

def burstSign (a : Axis) (t : ℝ) (j : ℕ) : Bool :=
  j == (match a with
    | .re => if t < 0 then 0 else 2
    | .im => if t < 0 then 3 else 1)

/-- Counting parameters requested for a performance. -/
structure Demand where
  add : ℕ
  count : Axis → ℝ → ℕ

structure Demand.Valid (s : Setting) (d : Demand) : Prop where
  add : d.add < s.M
  pos : ∀ a t, 0 < d.count a t
  lt : ∀ a t, d.count a t < s.M

section

variable (E : Env) (b : Beacon) (d : Demand)

def Burst (neg : Bool) (u v : Frame) : Prop :=
  ∃ x y, Plain E E.s.beat u x ∧
    Series E.s.m (Pulse E b neg) x y ∧
    Plain E E.s.beat y v

def Octet (a : Axis) (t : ℝ) (i : ℕ) (u v : Frame) : Prop :=
  ∃ x, Series 8 (fun j => Burst E b (burstSign a t j)) u x ∧
    Plain E ((2 + 2 * E.s.delay d.add i) * E.s.beat) x v

def MixedBlock (a : Axis) (t : ℝ) (u v : Frame) : Prop :=
  ∃ x y, Plain E (2 * E.s.beat) u x ∧
    Series (d.count a t) (Octet E b d a t) x y ∧
    Plain E (2 * E.s.beat) y v

def PlanarBlock (h : Shear) (t : ℝ) (u v : Frame) : Prop :=
  ∃ x y n n', n + 1 + n' = 2 * E.s.beat ∧
    Plain E n u x ∧ Hop E E.mask (h.step t) x y ∧ Plain E n' y v

def Block (c : Cmd × ℝ) : Frame → Frame → Prop :=
  match c.1 with
  | .mixed a => MixedBlock E b d a c.2
  | .planar h => PlanarBlock E h c.2

def Blocks : Script → Frame → Frame → Prop
  | [], u, v => u = v
  | c::l, u, v => ∃ x, Block E b d c u x ∧ Blocks l x v

/-- Performance meeting a demand. -/
def Performance (l : Script) : Prop :=
  ∃ (mark : ℝ) (u v : Frame), |mark| ≤ 2 * E.σ ∧
    Wire E (endMask 100) (fun _ => True) (2 * E.s.beat) (rootFrame E.σ mark) u ∧
    Blocks E b d l u v ∧
    Wire E (endMask 102) (fun _ => True) (2 * E.s.beat) v (rootFrame E.σ mark)

end

/-- Program construction goal. -/
def ScoreSpec : Prop :=
  ∀ (l : Script), l.Valid → ∀ R : ℝ, 300 ≤ R →
    ∃ p : Program, p.Valid ∧ p.radius = R ∧
      ∃ w₀ : ℕ, ∀ s : Setting, s.Valid → w₀ ≤ s.w →
        ∃ b : Beacon, b.Good (p.env s) ∧
          ∀ d : Demand, d.Valid s → Performance (p.env s) b d l

/-! ## Basic operations on paths -/

section

variable {E : Env} {K K' : Set Plane} {P P' : Frame → Prop}
variable {n m : ℕ} {u v w : Frame} {F G : ℕ → Frame}

lemma Hop.restrict {f : Plane → Plane} (h : Hop E K f u v)
    (hs : K' ⊆ K) : Hop E K' f u v := by
  obtain ⟨g, hg, he, hm⟩ := h
  exact ⟨g, hg, he, fun _ hx => hm (hs hx)⟩

lemma hop_id_iff :
    Hop E K id u v ↔
      ∃ g ∈ E.gates, g.go ∘ u.put = v.put ∧ MapsTo u.put K g.dom := Iff.rfl

lemma IsWire.weaken (h : IsWire E K P n u v F)
    (hs : K' ⊆ K) (hi : ∀ x, P x → P' x) : IsWire E K' P' n u v F where
  start := h.start
  finish := h.finish
  valid := h.valid
  inv _ hj := hi _ (h.inv _ hj)
  step _ hj := (h.step _ hj).restrict hs

lemma Wire.weaken (h : Wire E K P n u v)
    (hs : K' ⊆ K) (hi : ∀ x, P x → P' x) : Wire E K' P' n u v := by
  obtain ⟨F, hF⟩ := h
  exact ⟨F, hF.weaken hs hi⟩

lemma Wire.restrict (h : Wire E K P n u v)
    (hs : K' ⊆ K) : Wire E K' P n u v :=
  h.weaken hs fun _ h => h

lemma Wire.relax (h : Wire E K P n u v)
    (hi : ∀ x, P x → P' x) : Wire E K P' n u v :=
  h.weaken Subset.rfl hi

lemma Wire.plain (h : Wire E E.mask P n u v) : Plain E n u v :=
  h.relax fun _ _ => trivial

lemma Wire.valid_start (h : Wire E K P n u v) : u.Valid E.σ := by
  obtain ⟨_, hF⟩ := h
  exact hF.start ▸ hF.valid 0 (Nat.zero_le _)

lemma Wire.valid_end (h : Wire E K P n u v) : v.Valid E.σ := by
  obtain ⟨_, hF⟩ := h
  exact hF.finish ▸ hF.valid n (Nat.le_refl _)

lemma Wire.refl (hu : u.Valid E.σ) (hi : P u) : Wire E K P 0 u u :=
  ⟨fun _ => u, rfl, rfl, fun _ _ => hu, fun _ _ => hi,
    fun _ h => (Nat.not_lt_zero _ h).elim⟩

lemma Hop.wire (h : Hop E K id u v) (hu : u.Valid E.σ) (hv : v.Valid E.σ)
    (pu : P u) (pv : P v) : Wire E K P 1 u v := by
  refine ⟨fun | 0 => u | _+1 => v, rfl, rfl, ?_, ?_, ?_⟩
  · rintro (_|_) _ <;> assumption
  · rintro (_|_) _ <;> assumption
  · intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    exact h

/-- Concatenate lists of junctions, keeping the left endpoint at the join
(i.e., the endpoint supplied by the list on the left). -/
def splice {α : Type*} (n : ℕ) (f g : ℕ → α) (i : ℕ) : α :=
  if i ≤ n then f i else g (i-n)

lemma splice_left {α : Type*} {f g : ℕ → α} {i : ℕ} (hi : i ≤ n) :
    splice n f g i = f i :=
  ite_eq_left hi

lemma splice_right {α : Type*} {f g : ℕ → α} (he : f n = g 0) (i : ℕ) :
    splice n f g (n+i) = g i := by
  cases i with
  | zero => exact (splice_left (Nat.le_refl n)).trans he
  | succ i =>
    rw [splice, ite_eq_right (by omega), Nat.add_sub_cancel_left]

private lemma splice_on {Q : Frame → Prop} (he : F n = G 0)
    (hf : ∀ i ≤ n, Q (F i)) (hg : ∀ i ≤ m, Q (G i)) :
    ∀ i ≤ n+m, Q (splice n F G i) := by
  intro i hi
  rcases le_total i n with h | h
  · rw [splice_left h]
    exact hf i h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [splice_right he]
    exact hg j (Nat.le_of_add_le_add_left hi)

lemma IsWire.trans (hf : IsWire E K P n u v F) (hg : IsWire E K P m v w G) :
    IsWire E K P (n+m) u w (splice n F G) := by
  have he := hf.finish.trans hg.start.symm
  refine ⟨(splice_left (Nat.zero_le n)).trans hf.start, (splice_right he _).trans hg.finish,
    splice_on he hf.valid hg.valid, splice_on he hf.inv hg.inv, ?_⟩
  intro i hi
  rcases lt_or_ge i n with h | h
  · rw [splice_left h.le, splice_left (show i + 1 ≤ n from h)]
    exact hf.step i h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [splice_right he, Nat.add_assoc, splice_right he]
    exact hg.step j (Nat.lt_of_add_lt_add_left hi)

lemma Wire.trans (h : Wire E K P n u v) (h' : Wire E K P m v w) :
    Wire E K P (n+m) u w := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  exact ⟨_, h.trans h'⟩

lemma Wire.length (h : Wire E K P n u v) (he : n = m) : Wire E K P m u v := he ▸ h

end

section

variable {α : Type*} {n : ℕ} {r : ℕ → α → α → Prop} {x z : α}

lemma series_zero : Series 0 r x z ↔ x = z := by
  constructor
  · rintro ⟨_, rfl, rfl, _⟩
    rfl
  · rintro rfl
    exact ⟨fun _ => x, rfl, rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩

lemma series_succ : Series (n+1) r x z ↔ ∃ y, Series n r x y ∧ r n y z := by
  constructor
  · rintro ⟨f, rfl, rfl, hf⟩
    exact ⟨f n, ⟨f, rfl, rfl, fun _ hi => hf _ (Nat.lt_succ_of_lt hi)⟩, hf n (Nat.lt_succ_self _)⟩
  · rintro ⟨_, ⟨f, rfl, rfl, hf⟩, he⟩
    let g := splice n f (fun _ => z)
    have hg : g (n+1) = z := ite_eq_right (Nat.not_succ_le_self _)
    refine ⟨g, splice_left (Nat.zero_le _), hg, fun i hi => ?_⟩
    have hn := Nat.le_of_lt_succ hi
    change r i (splice n f _ i) (splice n f _ (i+1))
    rw [splice_left hn]
    rcases hn.lt_or_eq with h | rfl
    · rw [splice_left (show i + 1 ≤ n from h)]
      exact hf i h
    · change r i (f i) (g (i+1))
      rw [hg]
      exact he

end

lemma Blocks.of_points {E : Env} {b : Beacon} {d : Demand} (l : Script) (F : ℕ → Frame)
    (h : ∀ i : Fin l.length, Block E b d (l.get i) (F i.val) (F (i.val+1))) :
    Blocks E b d l (F 0) (F l.length) := by
  induction l generalizing F with
  | nil => rfl
  | cons _ _ ih =>
    exact ⟨F 1, h 0, ih (fun i => F (i+1)) (fun i => h i.succ)⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force
