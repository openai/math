module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Wick
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Isle
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Pattern
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
import OAI.Analysis.AsymptoticField.ISum

/-!
# Aggregating angular profiles

Paper III, §§RO/RP. A table over finitely many hyperinteger rectangles,
as when adding up the local aperture contributions for a slot. Helpers:

* Static smoothness, keeping crude price controls while summing. For
  hyperinteger sums, joint near-internality and uniform slot estimates
  suffice.
* Stress billing on the table, when launch atoms are disjoint.
* Marked modes: price and square mass when reading a periodic profile through a mode.
* Turns (both ways) for verifying invariance through a gate.
* Tick derivatives and tick averages.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField Set Matrix
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale] {I : Type} {J : ℕ}

namespace Banner

variable [Fintype I] [DecidableEq I]
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Static certificate. The price can be crude, e.g. proportional to
the number of summed terms: we just need it uniformly, to aggregate.
No gates are involved. -/
structure Foil (b : Banner I J) (n : Node J) (f : Z I → X) (p : ℝ) : Prop where
  reg : RegularOn f b.S
  jet : ∀ z ∈ b.S, JetBound b.dirs f z p
  loops (k) : ∀ z ∈ b.S, f (z + e k) = f z
  early : ∀ x ∈ b.W, ∀ θ θ', (∀ k, (b.slot k).castSucc < n → θ k = θ' k) →
    f (x, θ) = f (x, θ')

variable {b : Banner I J} {n : Node J} {f : Z I → X} {p q : ℝ}

namespace Foil

theorem nice {f : Knurl I} (h : b.Foil n f p) : b.Nice f :=
  ⟨h.reg, h.loops, _, h.jet⟩

theorem const (x : X) : b.Foil n (fun _ => x) ‖x‖ :=
  ⟨RegularOn.const x, fun _ _ => JetBound.const x, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem mono (h : b.Foil n f p) (le : p ≤ q) : b.Foil n f q :=
  ⟨h.reg, fun _ hz => (h.jet _ hz).mono le, h.loops, h.early⟩

theorem apply {K : Type} [Fintype K] {f : Z I → K → 𝓡}
    (h : b.Foil n f p) (k : K) : b.Foil n (fun z => f z k) p :=
  ⟨h.reg.apply k, fun _ hz => (h.jet _ hz).apply k,
   fun _ _ hz => congrFun (h.loops _ _ hz) _,
   fun _ hx _ _ e => congrFun (h.early _ hx _ _ e) _⟩

theorem spatial {g : AsymptoticVector3 → X} (hr : RegularOn g b.W)
    (hj : ∀ x ∈ b.W, JetBound b.xdirs g x p) :
    b.Foil n (fun z => g z.1) p := by
  refine ⟨hr.comp RegularOn.id.fst (fun _ hz => hz.1), fun z hz => ?_,
    fun k z _ => by simp [e], fun _ _ _ _ _ => rfl⟩
  exact (hj _ hz.1).comp_fst (fun v hv =>
    show ‖b.dx * v.1‖ ≤ 1 from le_trans (le_max_left _ ‖b.da * v.2‖) hv)

variable [ModelVectorSpace X X₀]

theorem smul {a : Knurl I} (ha : b.Foil n a p) (h : b.Foil n f q) :
    b.Foil n (fun z => a z • f z) (p * q) :=
  ⟨ha.reg.smul h.reg, fun _ hz => (ha.jet _ hz).smul (h.jet _ hz),
    fun _ _ hz => congrArg₂ (· • ·) (ha.loops _ _ hz) (h.loops _ _ hz),
    fun _ hx _ _ e => congrArg₂ (· • ·) (ha.early _ hx _ _ e) (h.early _ hx _ _ e)⟩

theorem mul {a g : Knurl I} (ha : b.Foil n a p) (hg : b.Foil n g q) :
    b.Foil n (fun z => a z * g z) (p * q) := ha.smul hg

theorem isum (ht : b.Thick)
    {a c : 𝓡} {g : 𝓡 → Z I → X}
    (hni : NearlyInternalOn (fun y => g y.1 y.2) (irange a c ×ˢ b.S))
    (h : ∀ k ∈ irange a c, b.Foil n (g k) p) :
    b.Foil n (fun z => isum a c (g · z)) (‖isize a c‖ * p) :=
  have ⟨r, j⟩ := regularOn_cjet_isum ht.region (f := fun z k => g k z)
    (hni.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst) (fun _ hy => ⟨hy.2, hy.1⟩))
    (fun _ hk => (h _ hk).reg) (fun _ hk => (h _ hk).jet)
  ⟨r, j, fun _ _ hz => isum_congr (fun k hk => (h k hk).loops _ _ hz),
    fun _ hx _ _ e => isum_congr (fun k hk => (h k hk).early _ hx _ _ e)⟩

theorem sum {L : Type} [Fintype L] {g : L → Z I → X}
    (h : ∀ k, ∃ p, b.Foil n (g k) p) :
    ∃ p, b.Foil n (fun z => ∑ k, g k z) p := by
  choose price h using h
  obtain ⟨q, hq⟩ := (finite_range price).bddAbove
  exact ⟨max 0 q, RegularOn.sum (fun k _ => (h k).reg),
    fun z hz => JetBound.sum (le_max_left ..) fun k _ =>
      ((h k).jet z hz).mono ((hq (mem_range_self k)).trans (le_max_right ..)),
    fun _ _ hz => Finset.sum_congr rfl fun k _ => (h k).loops _ _ hz,
    fun _ hx _ _ e => Finset.sum_congr rfl fun k _ => (h k).early _ hx _ _ e⟩

end Foil
end Banner

/-! ## Table totals -/

/-- Rectangle ends (outer a thru b, inner c thru d). -/
structure Table (L : Type) where
  a : L → 𝓡
  b : L → 𝓡
  c : L → 𝓡
  d : L → 𝓡

namespace Table

variable {L : Type}

abbrev Entry (L : Type) := L × 𝓡 × 𝓡

variable (t : Table L)

def patch (l : L) := irange (t.a l) (t.b l) ×ˢ irange (t.c l) (t.d l)

def seats : Set (Entry L) := {e | e.2 ∈ t.patch e.1}

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]

/-- Joint NI on each rectangle. -/
def Joint (s : Set Z) (f : Entry L → Z → X) : Prop :=
  ∀ l, NearlyInternalOn (fun y => f (l, y.1) y.2) (t.patch l ×ˢ s)

namespace Joint

variable {t} {s : Set Z} {f : Entry L → Z → X}

theorem slice (h : t.Joint s f) {e} (he : e ∈ t.seats) : NearlyInternalOn (f e) s :=
  (h e.1).comp ((NearlyInternalOn.const e.2).prod NearlyInternalOn.id) (fun _ hz => ⟨he, hz⟩)

theorem comp (h : t.Joint s f) {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    {s' : Set Y} {g : Y → Z} (hg : NearlyInternalOn g s') (hm : MapsTo g s' s) :
    t.Joint s' (fun e y => f e (g y)) :=
  fun l => (h l).comp (NearlyInternalOn.id.fst.prod
    (hg.comp NearlyInternalOn.id.snd (fun _ hx => hx.2)))
    (fun _ hx => ⟨hx.1, hm hx.2⟩)

private theorem row (h : t.Joint s f) (l : L) (i : 𝓡) (hi : i ∈ irange (t.a l) (t.b l)) :
    NearlyInternalOn (fun y => f (l, i, y.1) y.2) (irange (t.c l) (t.d l) ×ˢ s) :=
  (h l).comp (((NearlyInternalOn.const i).prod NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd)
    (fun _ hy => ⟨⟨hi, hy.1⟩, hy.2⟩)

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]

theorem smul {a : Entry L → Z → 𝓡} (ha : t.Joint s a) (h : t.Joint s f) :
    t.Joint s (fun e z => a e z • f e z) :=
  fun l => (ha l).smul (h l)

theorem mul {a g : Entry L → Z → 𝓡} (ha : t.Joint s a) (hg : t.Joint s g) :
    t.Joint s (fun e z => a e z * g e z) := ha.smul hg

private theorem isum (h : t.Joint s f) (l : L) :
    NearlyInternalOn (fun y => isum (t.c l) (t.d l) fun j => f (l, y.1, j) y.2)
      (irange (t.a l) (t.b l) ×ˢ s) :=
  NearlyInternalOn.isum ((h l).comp
    ((NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd).prod NearlyInternalOn.id.fst.snd)
    (fun _ hy => ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩))

end Joint

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]

theorem isum_eq_zero {a b : 𝓡} {f : 𝓡 → X} (h : ∀ i ∈ irange a b, f i = 0) :
    isum a b f = 0 :=
  (isum_congr (fun i hi => h i hi)).trans (isum_zero a b)

variable [Fintype L]

def total (f : Entry L → X) : X :=
  ∑ l, isum (t.a l) (t.b l) fun i => isum (t.c l) (t.d l) fun j => f (l, i, j)

omit [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] in
theorem congr {f g : Entry L → X} (h : ∀ e ∈ t.seats, f e = g e) :
    t.total f = t.total g :=
  Finset.sum_congr rfl fun l _ => isum_congr fun i hi =>
    isum_congr fun j hj => h (l, i, j) ⟨hi, hj⟩

theorem eq_zero {f : Entry L → X} (h : ∀ e ∈ t.seats, f e = 0) : t.total f = 0 :=
  Finset.sum_eq_zero fun l _ => isum_eq_zero fun i hi =>
    isum_eq_zero fun j hj => h (l, i, j) ⟨hi, hj⟩

theorem single {e} (he : e ∈ t.seats) {f : Entry L → X}
    (h : ∀ d ∈ t.seats, d ≠ e → f d = 0) :
    t.total f = f e := by
  obtain ⟨l, i, j⟩ := e
  obtain ⟨hi, hj⟩ := he
  unfold total
  rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
  · rw [isum_eq_single hi]
    · exact isum_eq_single hj fun j' hj' ne => h (l, i, j') ⟨hi, hj'⟩ (by simp [ne])
    · exact fun i' hi' ne => isum_eq_zero fun j' hj' => h (l, i', j') ⟨hi', hj'⟩ (by simp [ne])
  · exact fun l' _ ne => isum_eq_zero fun i' hi' =>
      isum_eq_zero fun j' hj' => h (l', i', j') ⟨hi', hj'⟩ (by simp [ne])

variable [Fintype I] [DecidableEq I] {B : Banner I J}

/-- Uniform static control extends to table totals (at some price). -/
theorem foil (ht : B.Thick) {f : Entry L → Banner.Z I → X} {p n}
    (hni : t.Joint B.S f)
    (h : ∀ e ∈ t.seats, B.Foil n (f e) p) :
    ∃ p, B.Foil n (fun z => t.total (f · z)) p :=
  Banner.Foil.sum fun l =>
    ⟨_, Banner.Foil.isum ht (hni.isum l) fun i hi =>
      Banner.Foil.isum ht (hni.row l i hi) fun j hj => h (l, i, j) ⟨hi, hj⟩⟩

/-! ## Billing a table -/

variable {w : World I} {u : Isle w J} {slot : Slot J} {x : AsymptoticVector3}

private theorem bill_total (bk : u.Book slot x B) {q : Entry L → (I → 𝓡) → 𝓡}
    {S : Entry L → 𝓡 → AsymptoticMatrix3}
    (hni : t.Joint univ q)
    (h : ∀ e ∈ t.seats, u.Bill slot x (q e) (S e)) :
    u.Bill slot x (fun θ => t.total (q · θ)) (fun z => t.total (S · z)) :=
  bk.sum _ fun l _ =>
    bk.isum _ _ (hni.isum l) fun i hi =>
      bk.isum _ _ (hni.row l i hi) fun j hj => h (l, i, j) ⟨hi, hj⟩

/-- Bill a launch made of disjoint pieces. The weights should
include the multiplier `v` and the mean squared launch amplitude. -/
theorem bill (bk : u.Book slot x B)
    {q : (I → 𝓡) → 𝓡} {S : Entry L → 𝓡 → AsymptoticMatrix3} {v weight : Entry L → 𝓡}
    {mask piece : Entry L → (I → 𝓡) → 𝓡}
    (hn : NearlyInternalOn q univ) (hm : t.Joint univ mask)
    (hit : ∀ θ, u.amp slot (x, θ) ≠ 0 → ∃! e, e ∈ t.seats ∧ mask e θ ≠ 0)
    (pay : ∀ e ∈ t.seats, ∀ θ, u.amp slot (x, θ) ≠ 0 → mask e θ ≠ 0 →
      mask e θ = 1 ∧ u.amp slot (x, θ) = piece e θ ∧ q θ = v e ∧
      (v e ≠ 0 → u.Pays slot (x, θ) u.start (S e)))
    (keep : ∀ e ∈ t.seats, ∀ θ,
      piece e θ ≠ 0 → mask e θ ≠ 0 ∧ u.amp slot (x, θ) ≠ 0)
    (hw : ∀ e ∈ t.seats, Isle.Weight (fun θ => v e * piece e θ ^ 2) (weight e)) :
    u.Bill slot x q (fun z => t.total fun e => weight e • S e z) := by
  have ni : t.Joint univ (fun e θ => mask e θ * q θ) :=
    fun l => (hm l).mul (hn.comp NearlyInternalOn.id.snd (fun _ hy => hy.2))
  refine bk.congr (t.bill_total bk (S := fun e z => weight e • S e z) ni ?_) hn ?_ (fun _ _ => rfl)
  · intro e he
    refine bk.atom (ni.slice he) ?_ ?_
    · have eq : (fun θ => mask e θ * q θ * u.amp slot (x, θ)^2) =
          (fun θ => v e * piece e θ ^ 2) := by
        funext θ
        by_cases h : mask e θ ≠ 0 ∧ u.amp slot (x, θ) ≠ 0
        · obtain ⟨m, p, v', -⟩ := pay e he θ h.2 h.1
          rw [m, one_mul, p, v']
        · have h₀ : piece e θ = 0 := not_ne_iff.mp (fun n => h (keep e he θ n))
          rw [h₀]
          rcases not_and_or.mp h with m | a
          · simp [not_ne_iff.mp m]
          · simp [not_ne_iff.mp a]
      rw [eq]
      exact hw e he
    · intro θ h a
      obtain ⟨m, k⟩ := mul_ne_zero_iff.mp h
      obtain ⟨-, -, v', hp⟩ := pay e he θ a m
      exact hp (v' ▸ k)
  · intro θ a
    obtain ⟨e, ⟨he, m⟩, uniq⟩ := hit θ a
    rw [t.single he]
    · rw [(pay e he θ a m).1, one_mul]
    · intro d hd ne
      exact mul_eq_zero_of_left (not_ne_iff.mp fun n => ne (uniq d ⟨hd, n⟩)) _

end Table

namespace Banner

variable {b : Banner I J}

/-! ## Tick averages
-/

section

variable [DecidableEq I]

lemma travel {z} (hz : z ∈ b.S) (k) (t : 𝓡) : z + t • e k ∈ b.S :=
  ⟨by simpa [e] using hz.1, trivial⟩

variable [Fintype I] {f : Z I → 𝓡}

private lemma ni_iter (hf : NearlyInternalOn f b.S)
    (l : List I) : NearlyInternalOn (l.foldr avgOne f) b.S := by
  induction l with
  | nil => exact hf
  | cons k l ih =>
    exact NearlyInternalOn.intervalIntegral_const
      (ih.comp (NearlyInternalOn.id.fst.add (NearlyInternalOn.id.snd.smul (.const (e k))))
      (fun _ hz => travel hz.1 _ _))

lemma foldr_avgOne_perm (hf : NearlyInternalOn f b.S) {l l' : List I} (perm : l.Perm l') :
    EqOn (l.foldr avgOne f) (l'.foldr avgOne f) b.S := by
  induction perm with
  | nil => exact fun _ _ => rfl
  | cons k _ ih => exact fun _ hz => intervalIntegral_congr (fun _ _ => ih (travel hz k _))
  | trans _ _ ih ih' => exact ih.trans ih'
  | swap j k l =>
    intro z hz
    simp only [List.foldr, avgOne]
    rw [intervalIntegral_swap]
    · exact intervalIntegral_congr fun _ _ => intervalIntegral_congr fun _ _ => by rw [add_right_comm]
    · exact (ni_iter hf l).comp
        (((NearlyInternalOn.const z).add (NearlyInternalOn.id.fst.smul (.const _))).add
          (NearlyInternalOn.id.snd.smul (.const _)))
        (fun _ _ => travel (travel hz _ _) _ _)

/-- A mean-zero tick suffices for mean-zero voice. -/
lemma avg_zero_of_tick (hf : NearlyInternalOn f b.S) {i k} (hk : b.slot k = i)
    (ht : ∀ z ∈ b.S, avgOne k f z = 0) :
    ∀ z ∈ b.S, b.avg i f z = 0 := by
  have h : k ∈ (b.angles i).toList := by simp [angles, hk]
  obtain ⟨s, t, eq⟩ := List.append_of_mem h
  have perm : (b.angles i).toList.Perm ((s ++ t) ++ [k]) := by
    rw [eq]
    exact List.perm_middle.trans (List.perm_append_comm (l₁ := [k]))
  have aux (l : List I) : ∀ z ∈ b.S, (l ++ [k]).foldr avgOne f z = 0 := by
    induction l with
    | nil => exact ht
    | cons j l ih =>
      intro z hz
      exact (intervalIntegral_congr (fun _ _ => ih _ (travel hz j _))).trans
        (by simp [intervalIntegral_const])
  exact fun z hz => (foldr_avgOne_perm hf perm hz).trans (aux _ z hz)

end

/-! ## Turning through a gate -/

variable [Fintype I]

/-- Invariants of a gate move (either direction). -/
structure Turn (b : Banner I J) (j : Slot J) (x : AsymptoticVector3) (θ θ' : I → 𝓡) : Prop where
  mem : x ∈ b.W
  agree (k) : b.slot k ≠ j → θ k = θ' k
  wick {r : Wick I} : r.Uses b j → r.lit (x, θ) →
    r.mode (x, θ) ⬝ᵥ θ = r.mode (x, θ) ⬝ᵥ θ'
  gated {f} : b.Gated f → f (x, θ) = f (x, θ')

variable {i j : Slot J} {x : AsymptoticVector3} {θ θ' : I → 𝓡}

private lemma dot_on {m : I → 𝓡} (hm : ∀ k, b.slot k ≠ i → m k = 0)
    (e : ∀ k, b.slot k = i → θ k = θ' k) : m ⬝ᵥ θ = m ⬝ᵥ θ' :=
  Finset.sum_congr rfl fun k _ => by
    by_cases ek : b.slot k = i
    · rw [e k ek]
    · rw [hm k ek, zero_mul, zero_mul]

lemma Turn.dot (h : b.Turn j x θ θ') {r : Wick I} (u : r.Uses b i)
    {m : I → 𝓡} (hm : ∀ k, b.slot k ≠ i → m k = 0)
    (hl : i = j → r.lit (x, θ) ∧ r.mode (x, θ) = m) :
    m ⬝ᵥ θ = m ⬝ᵥ θ' := by
  by_cases e : i = j
  · subst j
    rw [← (hl rfl).2]
    exact h.wick u (hl rfl).1
  · exact dot_on hm fun k ek => h.agree k (ek ▸ e)

/-- To prove gate invariance it suffices to reason from nonzero values
and make use of any active wick, previously secured invariants, etc. -/
lemma gated_of_turn (ok : b.OK) {f : Knurl I}
    (h : ∀ ⦃j x θ θ'⦄, b.Turn j x θ θ' → f (x, θ) ≠ 0 → f (x, θ) = f (x, θ')) :
    b.Gated f := by
  rintro ⟨x, θ⟩ hz j a hg
  change f (x, θ+a) = f (x, θ)
  have e : ∀ k, b.slot k ≠ j → (θ+a) k = θ k :=
    fun k ne => by simp [ok.shift hz.1 hg k ne]
  have hg' : (x, θ+a) ∈ b.gate j a :=
    ok.cylinder hz.1 hg (fun k lt => e k lt.ne)
  by_cases nz : f (x, θ) ≠ 0
  · exact (h (j := j) ⟨hz.1, fun k ne => (e k ne).symm, fun u l => by
      rw [dotProduct_add, (u.mem.mp hg).2 l, add_zero],
      fun g => (g (x, θ) hz j a hg).symm⟩ nz).symm
  by_cases nz' : f (x, θ+a) ≠ 0
  · exact h (j := j) ⟨hz.1, e, fun u l => by
      rw [dotProduct_add, (u.mem.mp hg').2 l, add_zero],
      fun g => g (x, θ) hz j a hg⟩ nz'
  exact (not_ne_iff.mp nz').trans (not_ne_iff.mp nz).symm

/-! ## Voice calculus on a tick line -/

/-- Sound on a tick line: zero mean and specified slope. -/
structure Sound (g : 𝓡 → 𝓡) (d : 𝓡) : Prop where
  ni : NearlyInternalOn g univ
  slope : HasDerivAt g d 0
  mean : intervalIntegral 0 1 g = 0

variable {g : 𝓡 → 𝓡} {d : 𝓡}

theorem Sound.zero : Sound (fun _ => 0) 0 :=
  ⟨.const _, hasDerivAt_const .., by rw [intervalIntegral_const]; simp⟩

theorem Sound.scale (h : Sound g d) (c : 𝓡) :
    Sound (fun t => c * g t) (c * d) :=
  ⟨(NearlyInternalOn.const c).mul h.ni, h.slope.const_mul c,
   (intervalIntegral_smul (h.ni.mono (subset_univ _)) _).trans (by rw [h.mean, smul_zero])⟩

theorem Sound.congr (h : Sound g d) {g' : 𝓡 → 𝓡} (eq : ∀ t, g' t = g t) :
    Sound g' d := (funext eq).symm ▸ h

variable [DecidableEq I] {f : Knurl I} {z : Z I}

private theorem slope (nf : b.Nice f) (hz : z ∈ b.S) (k : I) :
    HasDerivAt (fun t : 𝓡 => f (z + t • e k)) (dirDerivWithin univ (e k) f z) 0 := by
  obtain ⟨_, j⟩ := nf.jet
  exact hasDerivAt_dirDerivWithin_line (j _ hz).reg.diff _

theorem Nice.sound (nf : b.Nice f) (hz : z ∈ b.S) {k : I}
    (h : avgOne k f z = 0) :
    Sound (fun t => f (z + t • e k)) (dirDerivWithin univ (e k) f z) :=
  ⟨nf.reg.ni.comp ((NearlyInternalOn.const z).add (NearlyInternalOn.id.smul (.const _)))
    (fun _ _ => travel hz _ _),
    slope nf hz k, h⟩

theorem Sound.deriv (nf : b.Nice f) (hz : z ∈ b.S) {k : I}
    (h : Sound (fun t => f (z + t • e k)) d) :
    dirDerivWithin univ (e k) f z = d :=
  (Banner.slope nf hz k).unique h.slope

omit [Fintype I] in
theorem Early.tick (h : b.Early i.castSucc f) (hz : z ∈ b.S) {k : I} (hk : b.slot k = i)
    (t : 𝓡) : f (z + t • e k) = f z := by
  rcases z with ⟨x, θ⟩
  simp only [e, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
  refine h x hz.1 _ _ fun l hl => ?_
  have : l ≠ k := by rintro rfl; simp [hk] at hl
  simp [this]

end Banner

namespace Banner

/-! ## Marked modes with a distinguished tick -/

open ApertureScript
variable {B : Banner I J}

/-- Price and role of a single mode, with a multiplier to cover
the extra cost of clock-phase cutoffs. -/
structure TickMark (B : Banner I J) (tick : I) (m : I → 𝓡) (cost : ℝ) : Prop where
  one : m tick = 1
  integer (k) : m k ∈ cInt
  here (k) : B.slot k ≠ B.slot tick → m k = 0
  bound (k) : ‖m k‖ * cost ≤ ‖B.da k‖

namespace TickMark

variable {m : I → 𝓡} {k : I} {D : ℝ} (h : TickMark B k m D)
include h

lemma mono {d} (le : d ≤ D) : TickMark B k m d :=
  ⟨h.one, h.integer, h.here, fun l =>
    (mul_le_mul_of_nonneg_left le (norm_nonneg _)).trans (h.bound l)⟩

variable [Fintype I]

/-- A mark probes angles through `D⁻¹` on banner directions. -/
lemma reach (dp : 0 < D) {v} (hv : v ∈ B.dirs) :
    ‖m ⬝ᵥ v.2‖ ≤ D⁻¹ := by
  have da : ‖B.da * v.2‖ ≤ 1 :=
    (max_le_iff.mp (show max ‖B.dx*v.1‖ ‖B.da*v.2‖ ≤ 1 from hv)).2
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => ?_
  rw [← one_div, le_div_iff₀ dp, norm_mul, mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (h.bound l) (norm_nonneg _)).trans
    ((norm_mul (B.da l) (v.2 l)) ▸ (norm_le_pi_norm (B.da * v.2) l).trans da)

variable [DecidableEq I]

/-- Play a waveform on a marked phase, optionally offset.
Modes are confined to the slot, so only later slots can use this factor. -/
lemma subtract (dp : 0 < D) {f P} (hf : Pattern D⁻¹ f P)
    {N} (lt : (B.slot k).castSucc < N) (x : 𝓡) :
    B.Foil N (fun z => f (m ⬝ᵥ z.2 - x)) P := by
  refine ⟨hf.reg.after ?_, ?_, ?_, ?_⟩
  · unfold dotProduct; fun_prop
  · intro z _
    simp only [sub_eq_add_neg]
    let L : Banner.Z I →L[𝓡] 𝓡 :=
      (dotProductBilin 𝓡 𝓡 m).toContinuousLinearMap.comp (.snd ..)
    exact (hf.jet _).comp ((PositiveOrderJetBound.of_clm L (by simpa using inv_nonneg.mpr dp.le)
      (fun _ hv => h.reach dp hv)).add_const (-x))
  · intro l z _
    rw [Prod.snd_add, dotProduct_add, Banner.e, dotProduct_single, add_sub_right_comm]
    exact periodic_cInt hf.reg.ni hf.period (h.integer l) _
  · intro y _ θ θ' e
    exact congrArg (fun t => f (t-x)) (dot_on h.here fun l el => e l (el ▸ lt))

omit h in
lemma phase (h : TickMark B k m 1) {f P} (hf : Pattern 1 f P)
    {N} (lt : (B.slot k).castSucc < N) :
    B.Foil N (fun z => f (m ⬝ᵥ z.2)) P := by
  simpa using h.subtract zero_lt_one (by simpa using hf) lt 0

end TickMark

end Banner

end PressureFeedback.NonlinearStack

namespace PressureFeedback.ApertureScript

open NonlinearStack Banner Analysis.AsymptoticField Set Matrix
open scoped FastCol

variable [Scale]

lemma Pattern.sound {d f p} (pat : Pattern d f p)
    (mean : intervalIntegral 0 1 f = 0) {r v} (der : HasDerivAt f v r) :
    Sound (fun t => f (r+t)) v :=
  ⟨pat.reg.ni.after ((NearlyInternalOn.const _).add NearlyInternalOn.id),
    (show HasDerivAt f v (r+0) from (add_zero r).symm ▸ der).comp_const_add r 0,
    (intervalIntegral_shift_period pat.reg.ni pat.period _).trans mean⟩

lemma swell_sound {l : 𝓡} (hl : l ∈ Ioc 0 (1/8)) (r : 𝓡) :
    Sound (fun t => swell l (r+t)) (pulse l r) :=
  Pattern.sound (swell_pattern hl) (swell_zero_mean hl) (deriv_swell hl r)

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Square mass after multiplying by a new profile, along a tick
preserving the old factor. -/
lemma Pattern.weight_mul {d f p} (pat : Pattern d f p) {r : (I → 𝓡) → 𝓡} {a}
    (hr : Isle.Weight (fun θ => r θ ^ 2) a) (k : I)
    (inv : ∀ θ t, r (θ + Pi.single k t) = r θ) {m : I → 𝓡} (one : m k = 1) (x : 𝓡) :
    Isle.Weight (fun θ => (r θ * f (m ⬝ᵥ θ - x)) ^ 2)
      (a * intervalIntegral 0 1 (fun t => f t ^ 2)) := by
  let g := fun t => f t ^ 2
  have ni : NearlyInternal g := (pat.reg.pow 2).ni
  have per : Function.Periodic g 1 := fun t => congrArg (· ^ 2) (pat.period t)
  have s := hr.mode k (fun θ t => congrArg (· ^ 2) (inv θ t)) one
    (ni.after ((NearlyInternalOn.const (-x)).add NearlyInternalOn.id))
    (fun t => by rw [← add_assoc, per])
  rw [intervalIntegral_shift_period ni per] at s
  simpa only [g, mul_pow, sub_eq_neg_add] using s

end PressureFeedback.ApertureScript

end

end OAI.MathematicalPhysics.NavierStokes
