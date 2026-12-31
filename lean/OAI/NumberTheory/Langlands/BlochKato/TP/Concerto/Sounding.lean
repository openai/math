module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Ensemble
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Samples

/-!
# Pair tests and reach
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

namespace Tactus

/-- The hush budget covers both ends of a drive. -/
structure Covers (P : Tactus C) (b : Band) (e : ℕ → C.Edge x y) (k : ℕ → ℕ) : Prop where
  drive : P.Drive e k
  root : b.V k ≤ hush
  leaf : b.V (C.later e k) ≤ hush

theorem drive_succ (g : P.Steady) (d : P.Drive e k) :
    P.Drive e (fun n => k n + 1) :=
  g.drive_mono d (.of_forall fun _ => Nat.le_succ _) d.fine.succ

lemma extended_le (k) : k ≤ᶠ[uf.f] extended k :=
  .of_forall (by intro n; change _ ≤ 6*_ ; omega)

namespace Steady

variable (g : P.Steady)
include g

theorem cover_slow (d : P.Drive e k) : P.Covers slow e k :=
  ⟨d,d.fine.W_le_hush,(g.later_fine d).W_le_hush⟩

theorem cover (b) (d : P.Drive e k) (hi : ∀ᶠ n in uf.f, 2 ^ (k n) ≤ n^6) :
    P.Covers b e k := by
  have one := uf_le (eventually_ge_atTop (1:ℕ))
  refine ⟨d,b.V_le_hush ?_,b.V_le_hush ?_⟩
  · filter_upwards [hi,one] with n h n' using h.trans (Nat.pow_le_pow_right n' (by decide))
  · filter_upwards [g.later_cost d,hi,one] with n a h n'
    apply (a.trans (Nat.pow_le_pow_left h _)).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right n' (by decide)

theorem cover_extended (b) (d : P.Drive e k) (p : Probe k) : P.Covers b e (extended k) :=
  g.cover b (g.drive_mono d (extended_le k) p.extended_fine) p.extended_upper

theorem cover_probe (b) (d : P.Drive e k) (p : Probe k) : P.Covers b e k :=
  g.cover b d (((extended_le k).and p.extended_upper).mono fun _ a =>
    (Nat.pow_le_pow_right (by decide) a.1).trans a.2)

theorem cover_probe_succ (b) (d : P.Drive e k) (p : Probe k) :
    P.Covers b e (fun n => k n + 1) := by
  apply g.cover b (drive_succ g d)
  filter_upwards [p.extended_upper,p.tendsto.eventually (eventually_ge_atTop 1)] with n h q
  exact (Nat.pow_le_pow_right (by decide)
    (show k n + 1 ≤ extended k n from by unfold extended; omega)).trans h

theorem probe (o : P.OK f) (p : Probe k) : P.Drive (fun _ => f) k :=
  g.drive o p.fine (probe_reaches p)

theorem covered (b) (o : P.OK f) (p : Probe k) : P.Covers b (fun _ => f) k :=
  g.cover_probe b (g.probe o p) p

theorem covered_ext (b) (o : P.OK f) (p : Probe k) : P.Covers b (fun _ => f) (extended k) :=
  g.cover_extended b (g.probe o p) p

end Steady
end Tactus

namespace Track

variable {u : C.SongTrack T I x}

/-- Rowwise bound, with compatibility. -/
def Modest (u : C.SongTrack T I x) (b : Band) (r : ℝ≥0) : Prop :=
  ∀ᶠ s in roll T I, u s ∈ ((C.atRate b).tune x).ball r

theorem reading_low (k) (h : ∀ᶠ s in roll T I,
    u s (k s.n) ∈ (C.voice x (k s.n)).ball (b.v (k s.n) * r)) :
    C.Low (b.V k) (u.read k).val := by
  have l := (u.read k).low (r := fun n => b.v (k n) * r) h
  rw [vol_mul,mul_comm] at l
  exact l.cancel

namespace Modest

theorem low (h : u.Modest b r) (k) : C.Low (b.V k) (u.read k).val :=
  reading_low k (r := r) (h.mono fun _ s => ((C.atRate b).tune_ball.mp s).1 _)

theorem quiet (h : u.Modest b r) (hk : b.V k ≤ hush) : C.Low hush (u.read k).val :=
  (h.low k).mono hk

omit [∀ n, Finite (I n)] in
theorem down (h : u.Modest b r) (le : j ≤ᶠ[uf.f] k) :
    C.stepDown x j k (u.read k).val = (u.read j).val :=
  u.step_read le (h.mono fun _ s => ((C.atRate b).tune_ball.mp s).2)

end Modest
end Track

variable {u : C.Stream x} (m : Fork T I)

section
omit [∀ n, Finite (I n)]

lemma Fork.modest (u : ℕ → C.Stream x)
    (hu : ∀ᶠ n in uf.f, u n ∈ ((C.atRate b).tune x).ball r) :
    (m.act u).Modest b r :=
  (atSlots T I hu).mono fun _ s => ((C.atRate b).tune x).stable _ _ s

lemma blow_modest (hu : u ∈ ((C.atRate b).tune x).ball r) :
    (m.act fun _ => u).Modest b r :=
  Fork.modest m _ (.of_forall fun _ => hu)

lemma blow_step (hu : u ∈ ((C.atRate b).tune x).ball r) (le : j ≤ᶠ[uf.f] k) :
    C.stepDown x j k (blow m u k).val = (blow m u j).val :=
  (blow_modest m hu).down le

lemma blow_at (u : C.Stream x) (k) (s) : blow m u k s = m s • u (k s.n) := rfl

lemma blow_zero (x k) : (blow m (0 : C.Stream x) k).val = 0 :=
  Track.val_zero _ (.of_forall fun _ => smul_zero _)

lemma blow_sub (u v : C.Stream x) (k) :
    (blow m (u-v) k).val = (blow m u k).val - (blow m v k).val :=
  Track.val_sub _ _ _ (.of_forall fun _ => smul_sub _ _ _)

lemma blow_nsmul (u : C.Stream x) (k) (n : ℕ) :
    (blow m (n • u) k).val = n • (blow m u k).val := by
  exact map_nsmul (AddMonoidHom.ofMapSub (fun u => (blow m u k).val)
    (fun a b => blow_sub m a b k)) n u

end

lemma blow_low (b : Band) (hu : u ∈ ((C.atRate b).tune x).ball r) (hk : b.V k ≤ hush) :
    C.Low hush (blow m u k).val :=
  (blow_modest m hu).quiet hk

namespace Cascade.Flowing

lemma digit_lower_blow {F : Cascade C T I} (a : F.Flowing P) (m : Fork T I)
    (b : Band) (hu : u ∈ ((C.atRate b).tune x).ball r)
    (hk : b.V k ≤ hush)
    (fin : Fine k) (le : j ≤ᶠ[uf.f] k) :
    F.lower x j k (F.digit x k (blow m u k).val) = F.digit x j (blow m u j).val := by
  rw [← a.digit_down fin (fin.smaller le) le (blow_low m b hu hk).relax,
    blow_step m hu le]

variable {F : Cascade C T I} (a : F.Flowing P)
include a

lemma zero_beep (g : P.Steady) (d : P.Drive (fun _ => f) k) : F.Beep f k 0 0 := by
  intro m
  rw [blow_zero,blow_zero]
  exact a.zero_pair g d

lemma sub_beep (g : P.Steady) (c : P.Covers b (fun _ => f) k)
    {v u' v'} (hu : u ∈ ((C.atRate b).tune x).ball r)
    (hv : v ∈ ((C.atRate b).tune y).ball r)
    (hu' : u' ∈ ((C.atRate b).tune x).ball r)
    (hv' : v' ∈ ((C.atRate b).tune y).ball r)
    (h : F.Beep f k u v) (h' : F.Beep f k u' v') :
    F.Beep f k (u-u') (v-v') := by
  intro m
  rw [blow_sub,blow_sub]
  exact a.sub_pair g c.drive (blow_low m b hu c.root).relax
    (blow_low m b hv c.leaf).relax (blow_low m b hu' c.root).relax
    (blow_low m b hv' c.leaf).relax (h m) (h' m)

lemma desmul_beep (c : P.Covers b (fun _ => f) k)
    {n : ℕ} (pos : 0 < n)
    {v} (hu : u ∈ ((C.atRate b).tune x).ball r)
    (hv : v ∈ ((C.atRate b).tune y).ball r)
    (h : F.Beep f k (n • u) (n • v)) :
    F.Beep f k u v := by
  intro m
  exact a.cancel_pair c.drive pos (blow_low m b hu c.root).relax
    (blow_low m b hv c.leaf).relax (by rw [← blow_nsmul,← blow_nsmul]; exact h m)

lemma read_down (g : P.Steady) (c : P.Covers b e k) (d : P.Drive e j)
    (le : j ≤ᶠ[uf.f] k)
    {u : C.SongTrack T I x} {v : C.SongTrack T I y}
    (hu : u.Modest b r) (hv : v.Modest b r)
    (h : F.Resonates e k (u.read k).val (v.read _).val) :
    F.Resonates e j (u.read j).val (v.read _).val := by
  have h' := a.down_pair g c.drive d le (hu.quiet c.root).relax (hv.quiet c.leaf).relax h
  rwa [hu.down le,hv.down (g.later_le d le)] at h'

lemma down_beep (g : P.Steady) (c : P.Covers b (fun _ => f) k)
    (d : P.Drive (fun _ => f) j) (le : j ≤ᶠ[uf.f] k)
    {v} (hu : u ∈ ((C.atRate b).tune x).ball r)
    (hv : v ∈ ((C.atRate b).tune y).ball r)
    (h : F.Beep f k u v) :
    F.Beep f j u v :=
  fun m => a.read_down g c d le (blow_modest m hu) (blow_modest m hv) (h m)
