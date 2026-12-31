module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Deteriorate
import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Fill
import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Utility

/-!
# Positive comparison
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Set Filter Scale Amp
open scoped NNReal ENNReal Topology

namespace Concerto

variable {E : Point} {C : Concerto E Amp.w} {P : Tactus C}
variable {T : Zoom E} {I : ℕ → Type} [∀ n, Finite (I n)]
variable {x y : ℕ} {S : Finset ℕ} {η : ℝ}
variable {j k : ℕ → ℕ} {e : ℕ → C.Edge x y}
variable {b : Band} {r : ℝ≥0} {f : C.Edge x y}

omit [∀ n, Finite (I n)] in
/-- Each slot incurs the debit cost; only active slots have to be
counted toward filling. -/
lemma Track.fill_debit
    {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]
    (u : Track T I X) {B : ∀ n, Set (X n)}
    (st : ∀ᶠ n in uf.f, E.Stable (B n))
    {a : ∀ n, Finset (I n)}
    (size : ∀ᶠ n in uf.f, 2 * (a n).card ≤ 2 ^ k n)
    (off : ∀ᶠ s in roll T I, s.i ∉ a s.n → u s = 0)
    (fee : ∀ᶠ s in roll T I, E.cost {m | m • u s ∈ B s.n} ≤ debit (k s.n) * 2) :
    ∀ᶠ s in roll T I, u s ∈ B s.n := by
  let c n : ℝ := (2 ^ k n)⁻¹ * 2
  have pos (n) : 0 ≤ c n := by unfold c; positivity
  have cost : ∀ᶠ s in roll T I, E.cost {m | m • u s ∈ B s.n} ≤ ENNReal.ofReal (c s.n) :=
    fee.mono fun s h => by
      rw [show ENNReal.ofReal (c s.n) = debit (k s.n) * 2 from ?_]
      · exact h
      · unfold c debit
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
  have active : ∀ᶠ s in roll T I, s.i ∈ a s.n → u s ∈ B s.n := by
    apply (u.test (fun s x => s.i ∈ a s.n → x ∈ B s.n)).mp
    change On T a B u.val
    apply fill c st
    · filter_upwards [size] with n h
      rw [show (a n).card * c n = ((2:ℝ) * (a n).card) / (2 ^ k n) from by unfold c; ring]
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast h)
    · exact (u.test (fun s x => s.i ∈ a s.n →
        E.cost {m | m • x ∈ B s.n} ≤ ENNReal.ofReal (c s.n))).mpr
        (cost.mono fun _ h _ => h)
  filter_upwards [active,off,cost] with s hit miss fee
  by_cases h : s.i ∈ a s.n
  · exact hit h
  · have forcing : E.Force _ (fun m => m • u s ∈ B s.n) := ⟨pos _,fee⟩
    obtain ⟨m,hm⟩ := forcing.nonempty
    rw [miss h] at hm ⊢
    rwa [smul_zero] at hm

namespace Tactus.Soft

omit [∀ n, Finite (I n)] in
lemma gear (s : P.Soft) (d : P.Drive e k)
    {u : C.SongTrack T I x} {v : C.SongTrack T I y}
    (hu : u.Modest b r) (hv : v.Modest b r)
    (h : ∀ᶠ z in roll T I, C.Horizontal (e z.n) (u z) (v z))
    {a : ∀ n, Finset (I n)}
    (size : ∀ᶠ n in uf.f, 2 * (a n).card ≤ 2 ^ k n)
    (ou : Silent T a u.val) (ov : Silent T a v.val) :
    C.AtGear e k (u.read k).val (v.read _).val := by
  rw [Track.atGear]
  refine ((u.read k).pair (v.read (C.later e k))).fill_debit
    (B := fun n => C.gear (e n) (k n))
    (d.ok.mono fun _ o => s.stable o _) size ?_ ?_
  · filter_upwards [u.silent.mp ou,v.silent.mp ov] with z zero zero'
    exact fun ne => Prod.ext (congrFun (zero ne) _) (congrFun (zero' ne) _)
  · filter_upwards [hu,hv,h,atSlots T I (s.decay d b r)] with z uz vz hz bound
    exact bound _ _ uz vz hz

lemma resonance {F : Cascade C T I} (s : P.Soft) (g : F.Flowing P)
    (c : P.Covers b e k) (high : High k)
    {u : C.SongTrack T I x} {v : C.SongTrack T I y}
    (hu : u.Modest b r) (hv : v.Modest b r)
    (h : ∀ᶠ z in roll T I, C.Horizontal (e z.n) (u z) (v z))
    {a : ∀ n, Finset (I n)}
    (size : ∀ᶠ n in uf.f, 2 * (a n).card ≤ 2 ^ k n)
    (ou : Silent T a u.val) (ov : Silent T a v.val) :
    F.Resonates e k (u.read k).val (v.read _).val :=
  g.high c.drive high (hu.quiet c.root) (hv.quiet c.leaf)
    (s.gear c.drive hu hv h size ou ov)

/-- Slow regime: arbitrary drive; we go out far enough for the active
rows. -/
theorem melody {F : Cascade C T I} (s : P.Soft) (g : F.Flowing P) : F.Melody P := by
  intro x y e k d r u v hu hv h a pol ou ov
  obtain ⟨l,le,fin,high,large⟩ := d.fine.sample_above pol
  let j n := l n + 1
  have jl : k ≤ᶠ[uf.f] j := .of_forall fun n => (le n).trans (Nat.le_succ _)
  have hj : High j := high.larger (.of_forall fun _ => Nat.le_succ _)
  have c := s.toSteady.cover_slow (s.toSteady.drive_mono d jl fin.succ)
  have size : ∀ᶠ n in uf.f, 2 * (a n).card ≤ 2 ^ j n := .of_forall fun n => by
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (by exact_mod_cast (large n).le)
  have mu : u.Modest slow r := hu
  have mv : v.Modest slow r := hv
  exact g.read_down s.toSteady c d jl mu mv (s.resonance g c hj mu mv h size ou ov)

theorem evaluates {F : Cascade C T I} (s : P.Soft) (g : F.Flowing P) : F.Evaluates P :=
  Cascade.Melody.evaluates (s.melody g) s.toSteady g

variable {F : Cascade C T seats} (s : P.Soft) (g : F.Flowing P)
include s g

section
variable {u : C.SongTrack T seats x} {v : C.SongTrack T seats y}

/-- In any band at probe, we can afford the further-out match.
The band's allowed growth was chosen with this in mind. -/
lemma further (d : P.Drive e k) (p : Probe k)
    (hu : u.Modest b r) (hv : v.Modest b r)
    (h : ∀ᶠ z in roll T seats, C.Horizontal (e z.n) (u z) (v z)) :
    F.Resonates e (extended k) (u.read _).val (v.read _).val := by
  refine s.resonance g (s.toSteady.cover_extended b d p)
    p.extended_high hu hv h (a := fun _ => Finset.univ) ?_
    (.of_forall fun _ _ ne => (ne (Finset.mem_univ _)).elim)
    (.of_forall fun _ _ ne => (ne (Finset.mem_univ _)).elim)
  filter_upwards [p.extended_lower,uf_le (eventually_ge_atTop 1)] with n h n'
  rw [Finset.card_univ,Fintype.card_fin,max_eq_right (one_le_pow₀ n')]
  exact (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)).trans h

lemma resonant (d : P.Drive e k) (p : Probe k)
    (hu : u.Modest b r) (hv : v.Modest b r)
    (h : ∀ᶠ z in roll T seats, C.Horizontal (e z.n) (u z) (v z)) :
    F.Resonates e k (u.read _).val (v.read _).val :=
  g.read_down s.toSteady (s.toSteady.cover_extended b d p) d (extended_le k) hu hv
    (s.further g d p hu hv h)

end

variable {u : C.Stream x} {v : C.Stream y}

theorem authentic (o : P.OK f)
    (hu : u ∈ ((C.atRate b).tune x).ball r)
    (hv : v ∈ ((C.atRate b).tune y).ball r)
    (h : C.Horizontal f u v) :
    F.Check f (MulAction.orbit E.M (u,v)) := by
  intro k p l w rows
  let L : C.SongTrack T seats x := Track.raw l
  let W : C.SongTrack T seats y := Track.raw w
  change ∀ᶠ z in roll T seats, (L z,W z) ∈ MulAction.orbit E.M (u,v) at rows
  have facts : ∀ᶠ z in roll T seats,
      L z ∈ ((C.atRate b).tune x).ball r ∧
      W z ∈ ((C.atRate b).tune y).ball r ∧
      C.Horizontal f (L z) (W z) := by
    filter_upwards [rows] with z hz
    obtain ⟨m,eq⟩ := hz
    have fst : m • u = L z := congrArg Prod.fst eq
    have snd : m • v = W z := congrArg Prod.snd eq
    rw [← fst,← snd]
    exact ⟨((C.atRate b).tune x).stable _ m hu,((C.atRate b).tune y).stable _ m hv,
      C.horizontal_move h m⟩
  exact s.resonant g (s.toSteady.probe o p) p (u := L) (v := W) (b := b) (r := r)
    (facts.mono fun _ a => a.1) (facts.mono fun _ a => a.2.1) (facts.mono fun _ a => a.2.2)

lemma beep (o : P.OK f)
    (hu : u ∈ ((C.atRate b).tune x).ball r)
    (hv : v ∈ ((C.atRate b).tune y).ball r)
    (h : C.Horizontal f u v) (p : Probe k) :
    F.Beep f k u v :=
  Cascade.Check.beep (s.authentic g o hu hv h) p

theorem enhanced (o : P.OK f)
    (hu : u ∈ ((C.atRate b).tune x).ball r)
    (hv : v ∈ ((C.atRate b).tune y).ball r)
    (h : C.Horizontal f u v) (p : Probe k) :
    F.Beep f (extended k) u v :=
  fun m => s.further g (s.toSteady.probe o p) p
    (blow_modest m hu) (blow_modest m hv)
    (.of_forall fun _ => C.horizontal_move h _)
