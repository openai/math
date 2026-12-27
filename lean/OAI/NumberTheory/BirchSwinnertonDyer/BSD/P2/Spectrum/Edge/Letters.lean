module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Travel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Edge

open Press Gauss MeasureTheory Filter
open scoped Topology Classical

universe u v
variable {d : Type} [Fintype d]

variable {R : Type v} [Ring R] [Algebra ℚ R]
variable {M : Arena R} {D : Market R d}

open Ops Space Layer
variable {X : Space M D} {Y : Layer X}

variable {P : Shifts d} {p : Test P}
  {S : Finset P.Letter} {E : Finset P.EqIdx}
  {B J K q n : ℕ} {r τ η : ℝ} {F : Platform X p η n}
variable {c : ℝ}
open Finsupp (degree)

/-!
# Setting the letter numerators

Direct formulas use auxiliary variables clamped in the specified
directions. Where the mesh gives a power formula we prefer to use
the actual operator expression. This file also schedules the
procurement. These operations are strictly pre-procurement: in
particular, test expressions are given before we have any of the
sharpened estimates on auxiliaries and letters.
-/

theorem num_aug {ι : Type*} {k : ℕ} (hk : 0 < k) {δ : X.A} {x : ι → X.A}
    (hd : X.aug δ = 0) (hx : ∀ i, X.aug (x i) = 0) (f) :
    X.aug (num δ x k f) = 0 := by
  rw [num_apply, map_sum]
  refine Finset.sum_eq_zero (fun e _ => ?_)
  rw [map_smul]
  suffices X.aug (δ ^ (k-degree e) * mpow x e) = 0 by rw [this, smul_zero]
  induction e using exp_induct with
  | zero => simp [hd, hk.ne']
  | succ e i _ => rw [mpow_add, mpow_single, map_mul, map_mul, hx, mul_zero, mul_zero]

def cube (F : Platform X p η n) (s : ℝ) := cage F.frame.dir (fun _ : F.w.Face => s)

structure Shelled (F : Platform X p η n) (Y : Layer X) (c : ℝ) (K : ℕ) (x : X.A) (a : ℝ) :
    Prop where
  aug : X.aug x = 0
  paid (i : F.w.Face) : Paid Y c K n (F.frame.dir i) x a

namespace Bench

variable {m : Mesh P S E B K η n n Set.univ R} (w : Bench F m J q r τ)

def radius (m : Mesh P S E B K η n n Set.univ R) (i : m.G) :=
  if i ∈ m.basic then tiny n else rho n

def clamp (i : m.G) : X.A :=
  X.part mainPage (cube F (radius m i)) (w.gen i)

def direct (l : P.Letter) : X.A :=
  F.read w.clamp (big J n) (m.formula l)

def letter (l : P.Letter) : X.A :=
  if l ∈ S then if l ∈ m.power then w.op l else w.direct l else 0

variable {l : P.Letter}

theorem letter_power (hl : l ∈ S) (hp : l ∈ m.power) : w.letter l = w.op l := by
  rw [letter, _root_.ite_eq_left hl, _root_.ite_eq_left hp]

theorem cases_letter {l} {mot : X.A → Prop}
    (zero : mot 0) (power : l ∈ S → l ∈ m.power → mot (w.op l))
    (direct : l ∈ S → l ∈ m.direct → mot (w.direct l)) :
    mot (w.letter l) := by
  unfold letter
  split_ifs with hl hp
  · exact power hl hp
  · exact direct hl ((m.cover l hl).resolve_right hp)
  · exact zero

theorem gen_v (h : Position F Y c) (i) : Y.V c (w.gen i) (-fee n) :=
  ((w.gen_base i).up Y.start_le).slope h.nonneg

theorem clamp_v (h : Position F Y c) (i) : Y.V c (w.clamp i) (-fee n) :=
  (w.gen_v h i).part ..

theorem direct_v (h : Position F Y c) (hl : l ∈ S) (hd : l ∈ m.direct) :
    Y.V c (w.direct l) (-beta n) :=
  h.read _ (m.direct_ok l hl hd).2.1 (w.clamp_v h)

variable [Nonempty d]

theorem direct_aug (hl : l ∈ S) (hd : l ∈ m.direct) :
    X.aug (w.direct l) = 0 := by
  simpa only [one_mul, direct] using (w.direct_flight hl hd).aug w.clamp

theorem letter_aug (l) : X.aug (w.letter l) = 0 := by
  apply w.cases_letter (mot := fun x => X.aug x = 0)
  · exact map_zero _
  · exact fun hl _ => w.op_aug l hl
  · exact w.direct_aug

theorem op_v (h : Position F Y c) (hl : l ∈ S) (hp : l ∈ m.power) :
    Y.V c (w.op l) (-beta n) := by
  obtain ⟨k,f,hk,_,eq,hf,_⟩ := w.power_flight hl hp
  apply v_root hk
  rw [eq]
  have := (h.close_read (s := 0) (k * big J n) hf.deg
    (fun _ _ i _ => (w.gen_v h i).close)).left
  rw [Nat.cast_mul, mul_comm (n : ℝ), mul_assoc] at this
  rw [mul_neg]
  exact this

theorem letter_v (h : Position F Y c) (l) : Y.V c (w.letter l) (-beta n) :=
  w.cases_letter (mot := fun x => Y.V c x (-beta n)) v_zero (w.op_v h) (w.direct_v h)

def petition : Petition X p S q n where
  G := m.G
  basic := m.basic
  card := m.card
  card_basic := m.card_basic
  gen := w.gen
  letter := w.op
  test j := run (F.den J) w.letter F.input q (p.term j)
  gen_aug := w.gen_aug
  gen_v := w.gen_base
  letter_aug := w.op_aug
  letter_v l hl := (w.op_base _ hl).mono (by linarith [w.g.ts])
  test_aug j := num_aug w.b.qp w.den_aug (by
    rintro (l|i)
    · exact w.letter_aug l
    · rw [Sum.elim_inr, map_mul, w.den_aug, zero_mul]) _
  test_v j := by
    have h := w.contract.start
    apply v_num (beta_pos w.g.np).le (w.b.q_test j) (h.den _)
    rintro (l|i)
    · exact w.letter_v h l
    · exact ((h.den _).mul_zero (h.input_v i)).mono (neg_nonpos.mpr (beta_pos w.g.np).le)

/-- Post-procurement data needed in the main upgrades. -/
structure Bought (Y : Layer X) (c : ℝ) : Prop extends Position F Y c where
  strata (i : F.w.Face) (g) : Y.V c (strip X n (F.frame.dir i) (w.gen g)) (margin n)
  basics (g) : g ∈ m.basic → Shelled F Y c K (w.gen g) (tiny n/2)
  operators (l : P.Letter) : l ∈ S → Shelled F Y c K (w.op l) (N n)
  pierces (i : F.w.Face) (l : P.Letter) : l ∈ S → Pierced Y c K n (F.frame.dir i) (w.op l)

theorem bought (h : Granted F J K r τ w.petition Y c) : w.Bought Y c :=
  ⟨h.toPosition, fun i => (h.funded i).strips,
    fun g hg => ⟨w.gen_aug g, fun i => (h.funded i).basics g hg⟩,
    fun l hl => ⟨w.op_aug l hl, fun i => (h.funded i).letters l hl⟩,
    fun i => (h.funded i).pierced⟩

omit [Nonempty d] in
theorem clamp_conf (i : F.w.Face) (g) :
    X.Conf mainPage (w.clamp g) ⟨F.frame.dir i, radius m g⟩ :=
  conf_cage i

theorem direct_conf (hl : l ∈ S) (hd : l ∈ m.direct) (i : F.w.Face) :
    X.Conf mainPage (w.direct l) ⟨F.frame.dir i, dest J (P.shape l) i.val + τ⟩ := by
  have hcl (g) : X.Conf mainPage (w.clamp g) ⟨F.frame.dir i, rho n⟩ :=
    (w.clamp_conf i g).mono (by unfold radius; split; exact w.g.tiny_rho; exact le_rfl)
  rw [direct, Platform.read_eq]
  refine conf_sum fun a ha => Conf.smul ?_ _
  have ht := ((w.direct_flight hl hd).trip a ha).frame i
  simp only [one_mul, Nat.cast_one] at ht
  refine (ht.mul (conf_mpow fun g _ => hcl g)).mono ?_
  have hb : degree a.2 * rho n ≤ τ/8 :=
    (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((m.direct_ok l hl hd).2.1 a ha)) (rho_pos w.g.np).le).trans w.g.rho_τ
  linarith [w.g.tp]

end Bench

/-! ## Consequences of paying shells -/

namespace Platform

def trim (F : Platform X p η n) (K : ℕ) :=
  X.part mainPage (cube F (roof K n))

variable (F) {x : X.A}

lemma upper (i : F.w.Face) :
    X.Conf mainPage (F.trim K x) ⟨F.frame.dir i, roof K n⟩ :=
  conf_cage i

lemma lower (i : F.w.Face) :
    X.Conf mainPage (F.trim K x) ⟨-F.frame.dir i, roof K n⟩ := by
  rw [← Frame.dir_flip]
  exact F.upper _

lemma pierce (i : F.w.Face) (h : Pierced Y c K n (F.frame.dir i) x) :
    Pierced Y c K n (F.frame.dir i) (F.trim K x) := by
  intro z hz
  obtain ⟨r,s,h₁,h₂,h₃,h⟩ := h z hz
  refine ⟨r,s,h₁,h₂,h₃,?_⟩
  rw [trim, proj_part, proj_part]
  exact h.part ..

end Platform

namespace Shelled

variable {x : X.A} {a b : ℝ}

lemma error (h : Shelled F Y c K x a) :
    Y.V c (x-F.trim K x) (5*angle n*roof K n) := by
  refine near_part (all_cage.mpr fun i => ?_)
  rw [← proj_neg h.aug]
  exact (h.paid i).tail

lemma close (h : Shelled F Y c K x a) (hb : 0 ≤ b) (hx : Y.V c x (-b)) :
    Y.Close c (5*angle n*roof K n) b x (F.trim K x) :=
  ⟨hx, hx.part .., h.error.mono (sub_le_self _ hb)⟩

lemma recover (h : Shelled F Y c K x a) (C : Cut d)
    (hv : Y.V c (X.proj mainPage (-C) (F.trim K x)) b)
    (hb : b ≤ 5*angle n*roof K n) :
    Y.V c (x - X.proj mainPage C x) b := by
  rw [← proj_neg h.aug]
  have := (h.error.mono hb).proj mainPage (-C)
  simpa using this.add hv

lemma weigh (h : Shelled F Y c K x a) (i : F.w.Face) (γ)
    (hg : γ = angle n ∨ γ = 2*angle n) :
    Y.Weigh c mainPage (F.frame.dir i) γ (F.trim K x) (-(γ*a)) := by
  refine ⟨short (F.lower i) (F.upper i), fun r => ?_⟩
  rcases le_or_gt r (roof K n) with hr|hr
  · rw [Platform.trim, proj_part, add_comm, ← sub_eq_add_neg, ← mul_sub]
    exact ((h.paid i).shells γ hg r hr).part ..
  rw [(F.upper i).kill_above hr]
  exact v_zero

end Shelled

namespace Bench

variable {m : Mesh P S E B K η n n Set.univ R} (w : Bench F m J q r τ)

include w

theorem margin_tail : margin n ≤ 5*angle n*roof K n := by
  linarith [w.g.roof_gain, margin_pos w.g.np]

/-- Basic auxiliaries cost almost nothing to clamp. -/
theorem clamp_tail (h : w.Bought Y c) {g} (hg : g ∈ m.basic) :
    Y.V c (w.gen g - w.clamp g) (margin n) := by
  rw [clamp, radius, _root_.ite_eq_left hg]
  refine near_part (all_cage.mpr fun i => ?_)
  rw [← proj_neg (w.gen_aug g)]
  exact (((h.basics _ hg).paid i).shells _ (.inl rfl) _ w.g.tiny_roof).mono
    (by linarith [w.g.tiny_gain])

theorem clamp_close (h : w.Bought Y c) {g} (hg : g ∈ m.basic) :
    Y.Close c (margin n) (fee n) (w.gen g) (w.clamp g) :=
  ⟨w.gen_v h.toPosition _, w.clamp_v h.toPosition _,
    (w.clamp_tail h hg).mono (sub_le_self _ fee_nn)⟩

end Bench

end Edge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
