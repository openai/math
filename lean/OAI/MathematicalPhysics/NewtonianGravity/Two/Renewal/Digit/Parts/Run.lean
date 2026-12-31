module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit.Parts.Statics
import OAI.MathematicalPhysics.NewtonianGravity.Bound

/-!
# Part 1: macros for strokes and squeezes

Here we arrange the actions needed on individual workspaces (about the
different "hubs" of the hardware layout). There can be one slot type per
generator and choice of coefficients, each a bounded dyadic of
controlled precision. For the template argument it is useful to restrict
ourselves to a fixed, finite set of coefficient sequences (functions of the
resolution index).

* `palette` – this finite set
* `Elementary` – letter allowed in macros
* `Macro` – short word of these, with no quadratics until possibly the last
  (in fact macros longer than one consist entirely of affine steps).
* stroke for every tick (general pairs reduced to central pair)
* squeezes
* small translations (for the links)
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit.Parts

open Exec Set Metric Filter

variable {d : ℕ}

/-! ## Palette -/

/-- Denominator precision of the form `B*n` and absolute value ≤4. -/
private def Tint (c : ℕ → ℝ) : Prop :=
  ∃ B, ∀ᶠ n in atTop, DyadAt (B*n) (c n) ∧ |c n| ≤ 4

private lemma Tint.neg {c} (hc : Tint c) : Tint (-c) := by
  obtain ⟨B, h⟩ := hc
  exact ⟨B, h.mono fun n hn => ⟨hn.1.neg, (abs_neg (c n)).trans_le hn.2⟩⟩

private lemma Tint.div {c : ℝ} (hc : IsDyad c) (k : ℕ) (h : |c| ≤ 4 ∨ k ≠ 0) :
    Tint (fun n => c * ((2 : ℝ) ^ (k*n))⁻¹) := by
  have bound : ∀ᶠ n in atTop, |c| ≤ 4 * (2:ℝ)^(k*n) := by
    by_cases hk : k = 0
    · exact Eventually.of_forall fun _ => by simpa [hk] using h
    · simp only [pow_mul]
      exact (tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ one_lt_two hk)).eventually
        ((eventually_ge_atTop (|c| / 4)).mono fun _ hn => (div_le_iff₀' (by norm_num)).mp hn)
  obtain ⟨B, hB⟩ := isDyad_iff.mp hc
  refine ⟨B+k, ?_⟩
  filter_upwards [bound, eventually_ge_atTop 1] with n hn h1
  rw [Nat.add_mul, abs_mul, abs_of_pos (by positivity : 0 < ((2 : ℝ)^(k*n))⁻¹)]
  exact ⟨(hB.mono (Nat.le_mul_of_pos_right _ h1)).mul (.inv_two_pow _),
    (mul_inv_le_iff₀ (by positivity)).mpr hn⟩

private lemma Tint.const {c : ℝ} (hc : IsDyad c) (h : |c| ≤ 4) : Tint (fun _ => c) := by
  simpa using Tint.div hc 0 (.inl h)

variable {C : ℕ} {p : Problem d}

/-- Some fixed coefficients. -/
def fixed : Set ℝ := {0, 1, 4, 4⁻¹}

def basic (C : ℕ) (p : Problem d) : Set (ℕ → ℝ) :=
  (fun t _ => t) '' fixed ∪
  range (fun x : Tick d => (fun n => ink C n x)) ∪
  range (fun i : p.doors × Fin d => (fun n => (radix C n)⁻¹ * (i.1.val.center false).1 i.2)) ∪
  range (fun i : p.doors × Fin d => (fun n => (radix C n)⁻¹ * (i.1.val.center false).2 i.2))

/-- Palette for all macros. It supports
* strokes at the required times (`ink`);
* translations to recenter for the links (offsets by the sending door
  centers, scaled by 1/M);
* simple affine motions, including diagonal factors 4 and 1/4. -/
def palette (C : ℕ) (p : Problem d) : Set (ℕ → ℝ) :=
  basic C p ∪ Neg.neg '' basic C p

theorem finite_palette (C : ℕ) (hp : p.Valid) : (palette C p).Finite := by
  have := hp.finite.to_subtype
  have hf : fixed.Finite := by simp [fixed]
  have hb : (basic C p).Finite :=
    (((hf.image _).union (finite_range _)).union (finite_range _)).union (finite_range _)
  exact hb.union (hb.image _)

private theorem tints (hC : 0 < C) (hp : p.Valid) : ∀ c ∈ palette C p, Tint c := by
  have inv : IsDyad (4:ℝ)⁻¹ := by
    rw [show (4:ℝ) = 2^2 by norm_num]
    exact IsDyad.inv_two_pow 2
  have center {r} (hr : IsDyad r) : Tint (fun n => (radix C n)⁻¹ * r) := by
    simp only [radix_eq, mul_right_comm 4 _ (3*C), mul_comm _ r]
    exact Tint.div hr _ (.inr (by positivity))
  have basics : ∀ c ∈ basic C p, Tint c := by
    rintro c (((⟨x, h, rfl⟩ | ⟨x, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · rcases h with rfl | rfl | rfl | h
      · exact .const .zero (by norm_num)
      · exact .const .one (by norm_num)
      · exact .const (.ofNat 4) (by norm_num)
      · obtain rfl := mem_singleton_iff.mp h
        exact .const inv (by norm_num)
    · have h : IsDyad x.time := by
        rw [Tick.time, one_div]
        split
        · exact inv
        · exact inv.neg
      have e (n) : ink C n x =
          x.time * ((2:ℝ) ^ ((4*((C-8)*loss (arity x.gen)))*n))⁻¹ := by
        rw [ink, zoom, show (16:ℝ) = 2^4 by norm_num, ← pow_mul,
          mul_right_comm (C-8) n, ← Nat.mul_assoc]
      simp only [e]
      exact Tint.div h _ (.inl (by rw [Tick.time]; split <;> norm_num))
    · exact center (((hp.door _ i.1.property).center false).1 i.2)
    · exact center (((hp.door _ i.1.property).center false).2 i.2)
  rintro c (h | ⟨c, h, rfl⟩)
  · exact basics _ h
  · exact (basics _ h).neg

/-- Coefficient available at this resolution. -/
def Ink (C : ℕ) (p : Problem d) (n : ℕ) (r : ℝ) : Prop :=
  ∃ c ∈ palette C p, r = c n

variable {n : ℕ}

private lemma Ink.neg {r} (hr : Ink C p n r) : Ink C p n (-r) := by
  obtain ⟨c, h, rfl⟩ := hr
  rcases h with h | ⟨b, h, rfl⟩
  · exact ⟨-c, .inr (mem_image_of_mem _ h), rfl⟩
  · exact ⟨b, .inl h, neg_neg _⟩

private lemma Ink.of_mem {x} (h : x ∈ fixed) : Ink C p n x :=
  ⟨_, .inl (.inl (.inl (.inl (mem_image_of_mem _ h)))), rfl⟩

private lemma Ink.zero : Ink C p n 0 := .of_mem (.inl rfl)

private lemma Ink.one : Ink C p n 1 := .of_mem (.inr (.inl rfl))

private lemma Ink.stroke (x : Tick d) : Ink C p n (ink C n x) :=
  ⟨_, .inl (.inl (.inl (.inr (mem_range_self x)))), rfl⟩

/-! ## Macros -/

/-- These generators are elementary (possibly with mixed indices transposed). -/
def Light (g : Gen d) : Prop :=
  ∃ h : Gen d, SimpleGen h ∧ g.step = h.step

def Elementary (C : ℕ) (p : Problem d) (n : ℕ) (a : Gen d × ℝ) : Prop :=
  Light a.1 ∧ Ink C p n a.2

def fuel (d : ℕ) := 16 + d * 6

structure Macro (C : ℕ) (p : Problem d) (n : ℕ) (w : Word d) : Prop where
  length : w.length ≤ fuel d
  elem : ∀ a ∈ w, Elementary C p n a
  affine : 1 < w.length → ∀ a ∈ w, arity a.1 ≤ 1

/-- Arbitrary length, all affine steps. -/
private def Mild (C : ℕ) (p : Problem d) (n : ℕ) (w : Word d) : Prop :=
  ∀ a ∈ w, Elementary C p n a ∧ arity a.1 ≤ 1

private lemma Light.simple {g : Gen d} (hg : SimpleGen g) : Light g := ⟨g, hg, rfl⟩

namespace Mild

variable {w v : Word d}

private lemma done (h : Mild C p n w) (hw : w.length ≤ fuel d) : Macro C p n w :=
  ⟨hw, fun _ ha => (h _ ha).1, fun _ _ ha => (h _ ha).2⟩

private lemma single {g : Gen d} (hg : Light g) {t} (ht : Ink C p n t) (ha : arity g ≤ 1) :
    Mild C p n [(g, t)] := by
  intro _ h
  obtain rfl := List.mem_singleton.mp h
  exact ⟨⟨hg, ht⟩, ha⟩

private lemma append (h : Mild C p n w) (h' : Mild C p n v) : Mild C p n (w ++ v) :=
  List.forall_mem_append.mpr ⟨h, h'⟩

private lemma rev (h : Mild C p n w) : Mild C p n w.rev := by
  intro _ ha
  obtain ⟨a, hrev, rfl⟩ := List.mem_map.mp ha
  obtain ⟨⟨hg, ht⟩, ha⟩ := h _ (List.mem_reverse.mp hrev)
  exact ⟨⟨hg, ht.neg⟩, ha⟩

private lemma conjugate (h : Mild C p n w) (h' : Mild C p n v) : Mild C p n (w.conjugate v) :=
  (h.append h').append h.rev

private lemma ps {t} (ht : Ink C p n t) (i) : Mild C p n [(.ps i, t)] :=
  single (g := .ps i) (.simple trivial) ht le_rfl

private lemma qs {t} (ht : Ink C p n t) (i) : Mild C p n [(.qs i, t)] :=
  single (g := .qs i) (.simple trivial) ht le_rfl

private lemma turn {t} (ht : Ink C p n t) (hs : Ink C p n t⁻¹) (i) :
    Mild C p n (Word.turn i t) :=
  ((ps ht i).append (qs hs i)).append (ps ht i)

private lemma separate {w : Fin d → Word d} (h : ∀ i, Mild C p n (w i)) (r : ℕ) (hr : r ≤ 6)
    (hl : ∀ i, (w i).length = r) : Macro C p n (Word.separate w) := by
  apply Mild.done
  · intro a ha
    obtain ⟨i, -, ha⟩ := List.mem_flatMap.mp ha
    exact h i a ha
  · simp only [Word.separate, List.length_flatMap, hl,
      List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]
    exact (Nat.mul_le_mul_left d hr).trans (Nat.le_add_left ..)

end Mild

private theorem squeeze {t} (ht : t ∈ fixed) (hne : t ≠ 0) :
    Macro C p n (Word.squeezeAll (fun _ => t)) := by
  have hi : t⁻¹ ∈ fixed := by
    rcases ht with rfl | rfl | rfl | h
    · contradiction
    · rw [inv_one]; exact .inr (.inl rfl)
    · exact .inr (.inr (.inr rfl))
    · rw [mem_singleton_iff.mp h, inv_inv]; exact .inr (.inr (.inl rfl))
  refine Mild.separate (fun i => ?_) 6 le_rfl (fun _ => rfl)
  exact (Mild.turn Ink.one.neg (by rw [inv_neg, inv_one]; exact Ink.one.neg) i).append
    (Mild.turn (.of_mem ht) (.of_mem hi) i)

/-- Bias for the recentering step; `b=true` for the reverse motion. -/
def bias (b : Bool) (C n : ℕ) (a : Door d) : PC d :=
  let v := (radix C n)⁻¹ • a.center false
  if b then v else -v

theorem recenter (b : Bool) (a : p.doors) :
    Macro C p n (Word.translate (bias b C n a.val)) := by
  refine Mild.separate (fun i => ?_) 2 (by decide) (fun _ => rfl)
  let v := (radix C n)⁻¹ • a.val.center false
  have hx : Ink C p n (v.1 i) :=
    ⟨_, .inl (.inl (.inr (mem_range_self (a, i)))), rfl⟩
  have hy : Ink C p n (v.2 i) :=
    ⟨_, .inl (.inr (mem_range_self (a, i))), rfl⟩
  have h1 : Ink C p n ((bias b C n a.val).1 i) := by cases b; exact hx.neg; exact hx
  have h2 : Ink C p n ((bias b C n a.val).2 i) := by cases b; exact hy.neg; exact hy
  exact (Mild.single (g := .q i) (.simple trivial) h2.neg (Nat.zero_le _)).append
    (Mild.single (g := .p i) (.simple trivial) h1 (Nat.zero_le _))

/-- Generator pattern for synchronized macros. -/
def stamp (w : Word d) : List (Gen d) := w.map Prod.fst

private theorem stamp_squeeze (a b : Rn d) :
    stamp (Word.squeezeAll a) = stamp (Word.squeezeAll b) := by
  simp only [stamp, Word.squeezeAll, Word.separate, List.map_flatMap]
  rfl

theorem stamp_translate (x y : PC d) :
    stamp (Word.translate x) = stamp (Word.translate y) := by
  simp only [stamp, Word.translate, Word.separate, List.map_flatMap]
  rfl

/-! ## Reducing the mixed stroke

Only allow the mixed interactions with a central pair o. For other
indices i, j (distinct or not) we use the Hamiltonian identity

  `q_i q_j = (q_o + q_i) q_j - q_o q_j`

and get the first summand by conjugation.
-/

open Word

private theorem via_center {i j o : Fin d} (hi : i ≠ o) (hj : j ≠ o) (t : ℝ) (z : PC d) :
    act ([(Gen.mix o j, -t)] ++ (mixQP i o 1).conjugate [(.mix o j, t)]) z =
      (Gen.mix i j).step t z := by
  rw [act_append, conjugate, act_append, act_append]
  apply (mixQP i o 1).act_injective
  rw [act_rev_act]
  simp only [act_mixQP hi, act_cons, act_nil, Gen.step_mix, Prod.mk.injEq,
    true_and, Pi.neg_apply, neg_zero, one_mul, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj.symm, Pi.single_eq_of_ne hi.symm,
    add_zero, sub_zero, mul_add, neg_mul, Pi.single_add, Pi.single_sub, Pi.single_neg]
  abel

private theorem mix_direct {i j : Fin d} (hi : i.val = 0) (hj : j ≠ i) :
    Light (Gen.mix i j) ∧ Light (Gen.mix j i) := by
  have h : SimpleGen (Gen.mix i j) := ⟨hi, by omega⟩
  refine ⟨Light.simple h, _, h, ?_⟩
  funext t z
  rw [Gen.step_mix, Gen.step_mix, add_comm]

private theorem substitute (g : Gen d) {t : ℝ} (ht : Ink C p n t) :
    ∃ w, Macro C p n w ∧ w.act = g.step t ∧ (arity g = 0 → w.length = 1) := by
  by_cases hg : Light g
  · refine ⟨[(g, t)], ⟨?_, ?_, ?_⟩, rfl, fun _ => rfl⟩
    · exact (by decide : 1 ≤ 16).trans (Nat.le_add_right ..)
    · intro _ h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨hg, ht⟩
    · exact fun h => (Nat.lt_irrefl 1 h).elim
  cases g with
  | mix i j =>
    have fuel₁ : 16 ≤ fuel d := Nat.le_add_right ..
    let o : Fin d := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
    by_cases hi : i = o
    · have hj : j = i := by_contra fun h => hg (mix_direct (hi ▸ rfl) h).1
      subst j
      refine ⟨_, ((Mild.qs ht i).append (Mild.qs ht i)).done ((by decide : 2 ≤ 16).trans fuel₁),
        ?_, by simp [arity]⟩
      funext z
      rw [act_append, act_cons, act_cons, act_nil, act_nil, ← Gen.step_add]
      simp only [Gen.step, Gen.X, add_smul, neg_add, smul_add]
    have hj : j ≠ o := by
      rintro rfl
      exact hg (mix_direct rfl hi).2
    have A {u} (hu : Ink C p n u) : Mild C p n [(.mix o j, u)] :=
      Mild.single (mix_direct rfl hj).1 hu le_rfl
    have T : Mild C p n (mixQP i o 1) :=
      (Mild.turn .one (by rw [inv_one]; exact .one) _).conjugate
        (Mild.single (mix_direct rfl hi).2 .one le_rfl)
    refine ⟨_, ((A ht.neg).append (T.conjugate (A ht))).done ?_,
      funext (via_center hi hj _), by simp [arity]⟩
    simp only [mixQP, conjugate, List.length_append, length_rev]
    exact fuel₁
  | _ => exact (hg (Light.simple trivial)).elim

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit.Parts

/-!
# Part 2: the slots for macros

Demand one token per elementary generator and choice of time
(color), independently at each hub. For these slots we need
templates supporting some variation of coefficients: we leave
room for it in the vaults.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit.Parts

open Exec Set Metric Filter

variable {d : ℕ}

variable {p : Problem d} {a : Stand p}

/-- Interpret in local coordinates at `o`. -/
def hereAt (o : PC d) (f : Aut d) : Aut d :=
  ((Equiv.addRight (-o)).trans f).trans (Equiv.addLeft o)

lemma hereAt_apply (o) (f : Aut d) (x) : hereAt o f x = o + f (x - o) :=
  congrArg (fun y => o + f y) (sub_eq_add_neg x o).symm

def kick (o : PC d) (a : Gen d × ℝ) : Aut d := hereAt o (Word.equiv [a])

private lemma kick_apply (o : PC d) (g : Gen d) (t : ℝ) (x) :
    kick o (g, t) x = o + g.step t (x - o) :=
  hereAt_apply ..

private lemma kick_zero (o : PC d) (g : Gen d) : kick o (g, 0) = .refl _ :=
  Equiv.ext fun x => by rw [kick_apply, Gen.step_zero, add_sub_cancel]; rfl

/-- Common sliding axis: shift in a coordinate the shear doesn't read. -/
private lemma kick_axis (g : Gen d) (i : Fin d) :
    ∃ z : PC d, DyadPoint z ∧ z ≠ 0 ∧ ∀ o t x (r : ℝ),
      kick o (g, t) (x + r • z) = kick o (g, t) x + r • z := by
  have h : ∃ z, DyadPoint z ∧ z ≠ 0 ∧ ∀ x (r : ℝ), g.X (x + r • z) = g.X x := by
    rcases g.shear with ⟨_, h⟩ | ⟨_, h⟩
    · exact ⟨_, .eP i, nonzeroP i, fun _ _ =>
        (h _ _ (by simp [eP])).1⟩
    · exact ⟨_, .eQ i, nonzeroQ i, fun _ _ =>
        (h _ _ (by simp [eQ])).1⟩
  obtain ⟨z, hz, ne, m⟩ := h
  refine ⟨z, hz, ne, fun o t x r => ?_⟩
  rw [kick_apply, kick_apply, show x + r • z - o = x - o + r • z by abel,
    Gen.step, Gen.step, m]
  abel

private def strike (o : PC d) (a : Gen d × ℝ) : Word d :=
  Word.translate (-o) ++ [a] ++ Word.translate o

private lemma strike_eq (o : PC d) (g : Gen d) (t : ℝ) :
    (strike o (g, t)).equiv = kick o (g, t) := by
  ext x : 1
  simp only [strike, Word.coe_equiv, Word.act_append, Word.act_translate,
    Word.act_cons, Word.act_nil, kick_apply, sub_eq_add_neg]
  exact add_comm ..

private lemma cheap_strike {o : PC d} (ho : DyadPoint o) (g : Gen d) {c} (hc : Tint c) :
    Cheap (fun n => strike o (g, c n)) := by
  have h : Cheap (fun n => [(g, c n)]) := by
    obtain ⟨B, hB⟩ := hc
    refine ⟨B+4, hB.mono fun n hn => ⟨?_, ?_⟩⟩
    · exact Nat.succ_pos _
    · intro _ hm
      obtain rfl := List.mem_singleton.mp hm
      exact ⟨hn.2.trans (by exact_mod_cast Nat.le_add_left ..),
        hn.1.mono (Nat.mul_le_mul_right n (Nat.le_add_right ..))⟩
  exact ((Cheap.fixed (Word.dyadic_translate ho.neg)).append h).append
    (Cheap.fixed (Word.dyadic_translate ho))

/-- A version carried in a single cap (on both sides). -/
private structure Contained (p : Problem d) (K : Set (PC d)) (z : PC d) (n B : ℕ)
    (v : Version d) : Prop where
  regular : v.Regular p.patch
  src : v.K ⊆ K
  tgt : v.image ⊆ K
  shift : ∀ x (r : ℝ), v.G (x + r • z) = v.G x + r • z
  small : Within n B v.word

private lemma slot_caps {ι : Type} [Finite ι] {K : ι → Set (PC d)} {z n B} {v : ι → Version d}
    (hd : Pairwise (fun i j => Disjoint (K i) (K j)))
    (h : ∀ i, Contained p (K i) z n B (v i)) :
    RegularSlot (range v) p.patch ∧
      (⟨ι, K, K, z⟩ : Template d).Fits n B (range v) := by
  refine ⟨⟨finite_range _, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro _ ⟨i, rfl⟩
    exact (h i).regular
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ne
    exact (hd (fun e => ne (congrArg v e))).mono (h i).src (h j).src
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ne
    exact (hd (fun e => ne (congrArg v e))).mono (h i).tgt (h j).tgt
  · choose f hf using fun i : range v => i.property
    refine ⟨⟨f, fun {i j} e => Subtype.ext ((hf i).symm.trans
      ((congrArg v e).trans (hf j)))⟩, fun i => ?_⟩
    rw [← hf i]
    exact ⟨(h _).src, (h _).tgt⟩
  · rintro _ ⟨i, rfl⟩
    exact (h i).shift
  · rintro _ ⟨i, rfl⟩
    exact (h i).small.1
  · rintro _ ⟨i, rfl⟩
    exact (h i).small.2

/-! ## Gear catalogue -/

abbrev Task (C : ℕ) (a : Stand p) :=
  {g : Gen d // Light g} × (a.Key → ↥(palette C p))

/-- Slot playing one letter: independently prescribed times (possibly
zero) at each hub, but a common generator. The workspace balls have
radius R. Include also the wrap wait as for all internal slots. -/
def gear (C : ℕ) (hub : a.Key → PC d) (R : ℝ) (x : Task C a) : Want d :=
  fun n S => p.q.wrap ∈ S ∧
    ∀ k, Enables S (ball (hub k) R) (kick (hub k) (x.1.val, (x.2 k).val n))

/-- How large the vaults must be, given the workspace size. -/
structure Shelters (d : ℕ) (R W : ℝ) : Prop where
  workspace : 1 ≤ R
  vault : R ≤ W
  bound (g : Gen d) (t : ℝ) : |t| ≤ 4 → ∀ x, ‖x‖ ≤ R → ‖g.step t x‖ ≤ W

def Usable (p : Problem d) (C n : ℕ) : Prop :=
  ∀ t, Ink C p n t → IsDyad t ∧ |t| ≤ 4

variable {C : ℕ}

lemma usable (hp : p.Valid) (hC : 0 < C) : ∀ᶠ n in atTop, Usable p C n := by
  have h : ∀ᶠ n in atTop, ∀ c ∈ palette C p, IsDyad (c n) ∧ |c n| ≤ 4 := by
    refine (eventually_all_finite (finite_palette C hp)).mpr fun c hc => ?_
    obtain ⟨B, hB⟩ := tints hC hp _ hc
    exact hB.mono fun _ hn => ⟨hn.1.isDyad, hn.2⟩
  filter_upwards [h] with n hn
  rintro _ ⟨c, hc, rfl⟩
  exact hn c hc

variable {hub : a.Key → PC d} {R W : ℝ}

theorem gear_ok (hp : p.Valid) (ha : a.Valid) (i : Fin d)
    (hC : 0 < C) (size : Shelters d R W) (park : Park p hub W) (x : Task C a) :
    Obtainable p (gear C hub R x) := by
  have := ha.finite
  let g := x.1.val
  obtain ⟨z, hz, ne, slide⟩ := kick_axis g i
  let c k := (x.2 k).val
  let u k n : Version d := ⟨closedBall (hub k) R, strike (hub k) (g, c k n)⟩
  have eu k n : (u k n).G = kick (hub k) (g, c k n) := strike_eq ..
  let v (n) (k : Option a.Key) := k.elim p.q.wrap (fun k => u k n)
  -- The words have uniform precision bounds.
  obtain ⟨B, hB⟩ := cheap_family (w := fun k n => (v n k).word) (by
    rintro (_|k)
    · exact Cheap.fixed Word.dyadic_nil
    · exact cheap_strike (park.dyad k) _ (tints hC hp _ (x.2 k).property))
  -- Template can use whole W-vaults, accommodating both sources
  -- and targets at all sufficiently high resolutions.
  let cap (k : Option a.Key) := k.elim p.q.wrap.K (fun k => closedBall (hub k) W)
  have patch (k) : IsPatch (cap k) := by
    cases k <;> exact IsPatch.convex (isCompact_closedBall _ _) (convex_closedBall _ _)
  have apart : Pairwise (fun i j => Disjoint (cap i) (cap j)) := by
    rintro (_|k) (_|l) h
    · exact (h rfl).elim
    · exact park.wrap true _
    · exact (park.wrap true _).symm
    · exact park.disjoint (fun e => h (congrArg some e))
  refine ⟨⟨_, cap, cap, z⟩, B,
    ⟨inferInstanceAs (Finite (Option a.Key)), patch, patch, apart, apart, hz, ne⟩, ?_⟩
  filter_upwards [hB, usable hp hC] with n hv usable
  have hc (k) := usable (c k n) ⟨_, (x.2 k).property, rfl⟩
  have contained (k) : Contained p (cap k) z n B (v n k) := by
    cases k with
    | none =>
      exact ⟨ball_regular hp _ hp.wrap_pos Word.dyadic_nil, subset_rfl, (wait_side false _).subset,
        fun _ _ => rfl, hv _⟩
    | some k =>
      change Contained _ (closedBall _ W) _ _ _ (u k n)
      have rp := zero_lt_one.trans_le size.workspace
      refine ⟨ball_regular hp _ rp (hv (some k)).dyadic,
        closedBall_subset_closedBall size.vault, ?_, ?_, hv (some k)⟩
      · rintro _ ⟨y, hy, rfl⟩
        rw [eu, kick_apply, mem_closedBall, dist_eq_norm_sub, add_sub_cancel_left]
        exact size.bound _ _ (hc k).2 _ ((dist_eq_norm_sub ..).ge.trans hy)
      · rw [eu]
        exact slide _ _
  obtain ⟨reg, fits⟩ := slot_caps apart contained
  obtain ⟨g', sg, eq⟩ := x.1.property
  refine ⟨range (v n), reg, .inl ⟨g', sg, ?_⟩, fits, mem_range_self none, ?_⟩
  · rintro _ ⟨(_|k), rfl⟩
    · exact .inl (wait_trans _)
    · refine .inr ⟨hub k, _, park.dyad k, (hc k).1, ?_⟩
      rw [← eq]
      exact fun y => (DFunLike.congr_fun (eu k n) y).trans (kick_apply ..)
  · exact fun k => ⟨_, mem_range_self (some k), convex_closedBall _ _,
      ball_subset_interior_closedBall, eu k n⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit.Parts

/-!
# Part 3: programming macros

The possibly different actions on different hubs must use a synchronous
program of slot tokens (aligned generator patterns suffice).
`Desk` assembles the operating capabilities from gear; these include
the needed stroke and squeeze actions.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit.Parts

open Exec Set Metric Filter

variable {d : ℕ}

/-! ## The various workspace sizes

`D` is the workspace radius needed at macro boundaries;
`R` at each entrance to a letter during a macro; `W` the whole vault
(fitting each such letter's image). `A` will bound length as well as
cost (linear part of the affine placement) at letter entrances.

Given D, choose these other sizes by considering all short words with
bounded times. Existence of uniform bounds through first derivatives
is provided by `Word.exists_cBound`.
-/

structure Sizes (d : ℕ) (D R W : ℝ) (A : ℕ) : Prop extends Shelters d R W where
  disk : 1 ≤ D
  room : D ≤ R
  length : fuel d ≤ A
  control (w : Word d) : w.length ≤ fuel d → (∀ a ∈ w, |a.2| ≤ 4) →
    (∀ x, ‖x‖ ≤ D → ‖w.act x‖ < R) ∧
    ((∀ a ∈ w, arity a.1 ≤ 1) → IsAffineBound A w.equiv)

open ContinuousLinearMap in
private lemma affine_X {g : Gen d} (hg : arity g ≤ 1) :
    ∃ o, ∃ L : PC d →L[ℝ] PC d, ∀ z, g.X z = o + L z := by
  let proj' (i : Fin d) := proj (R := ℝ) (φ := fun _ => ℝ) i
  let q i := proj' i ∘L fst ℝ (Rn d) (Rn d)
  let p i := proj' i ∘L snd ℝ (Rn d) (Rn d)
  cases g with
  | ct | q | p => exact ⟨_, 0, fun _ => (add_zero _).symm⟩
  | qc | pc => exact ((by decide : ¬2 ≤ (1:ℕ)) hg).elim
  | qs i => exact ⟨0, -((q i).smulRight (eP i)), fun _ => (zero_add _).symm⟩
  | ps i => exact ⟨0, (p i).smulRight (eQ i), fun _ => (zero_add _).symm⟩
  | mix i j =>
    exact ⟨0, -((q i).smulRight (eP j) + (q j).smulRight (eP i)), fun _ => (zero_add _).symm⟩

private lemma affine_word {w : Word d} (hw : ∀ a ∈ w, arity a.1 ≤ 1) :
    ∃ o, ∃ L : PC d →L[ℝ] PC d, ∀ z, w.act z = o + L z := by
  induction w with
  | nil => exact ⟨0, .id ℝ _, fun _ => (zero_add _).symm⟩
  | cons a w ih =>
    obtain ⟨ha, hw⟩ := List.forall_mem_cons.mp hw
    obtain ⟨o, L, e⟩ := ih hw
    obtain ⟨q, K, h⟩ := affine_X ha
    let B := ContinuousLinearMap.id ℝ _ + a.2 • K
    refine ⟨o + L (a.2 • q), L.comp B, fun z => ?_⟩
    have h' : a.1.step a.2 z = a.2 • q + B z := by
      rw [Gen.step, h, smul_add, add_left_comm]
      rfl
    rw [Word.act_cons, e, h', map_add, ← add_assoc]
    rfl

theorem size (d : ℕ) {D} (hD : 1 ≤ D) : ∃ R W A, Sizes d D R W A := by
  obtain ⟨B, hB⟩ := Word.exists_cBound d 1 (fuel d) 4 D
  let R := max D (B+1)
  have dr : D ≤ R := le_max_left ..
  obtain ⟨W, hW⟩ := Word.exists_cBound d 1 1 4 R
  obtain ⟨a, ha⟩ := exists_nat_gt B
  refine ⟨R, max R W, max (fuel d) a, ⟨hD.trans dr, le_max_left .., ?_⟩, hD, dr, le_max_left .., ?_⟩
  · intro g t ht x hx
    exact (hW [(g, t)] le_rfl (by simpa) x hx).norm_le.trans (le_max_right ..)
  · intro w hw hc
    refine ⟨fun x hx => (hB _ hw hc x hx).norm_le.trans_lt
      ((lt_add_one _).trans_le (le_max_right ..)), fun he => ?_⟩
    have h := hB _ hw hc 0 ((norm_zero.trans_le zero_le_one).trans hD)
    obtain ⟨o, L, e⟩ := affine_word he
    refine IsAffineBound.of_clm L ?_ o e
    have g := h.norm_fderiv_le (by decide)
    rw [funext e, fderiv_const_add, L.fderiv] at g
    exact g.trans (ha.le.trans (Nat.cast_le.mpr (le_max_right ..)))

/-! ## Running aligned patterns -/

variable {s : Stock d} {a : Stand s.req} {hub : a.Key → PC d} {D R W : ℝ} {A : ℕ}

/-- Each token plays one letter at the indicated hub. -/
private def Plays (s : Stock d) (R : ℝ) (o : PC d) (ts : List s.Tok) (w : Word d) : Prop :=
  List.Forall₂ (fun t b => s.fits (ball o R) t (.refl _) (kick o b)) ts w

/-- A macro performed on a workspace. -/
def Does (s : Stock d) (D : ℝ) (A : ℕ) (ts : List s.Tok) (o : PC d) (g : Aut d) : Prop :=
  Steps (s.motion (ball o D) A) ts (.refl _) (hereAt o g)

private lemma hereAt_append (o : PC d) (u v : Word d) :
    hereAt o (Word.equiv (u ++ v)) = (hereAt o u.equiv).trans (hereAt o v.equiv) := by
  refine Equiv.ext fun x => ?_
  rw [Word.equiv_append, hereAt_apply, Equiv.trans_apply, Equiv.trans_apply, hereAt_apply,
    hereAt_apply, add_sub_cancel_left]

private lemma hereAt_nil (o : PC d) : hereAt o (Word.equiv []) = .refl _ := by
  exact Equiv.ext fun x => (hereAt_apply ..).trans (add_sub_cancel _ _)

/-- Compose: if each token of a macro can play the right letter,
the whole macro acts on radius D with cost bound A. -/
private lemma Plays.does {o ts w}
    (hp : Plays s R o ts w) (hw : Macro s.C s.req s.n w)
    (hs : Sizes d D R W A) (hu : Usable s.req s.C s.n) :
    Does s D A ts o w.equiv := by
  have aux {ts : List s.Tok} {v} (hp : Plays s R o ts v) {u} (he : u ++ v = w) :
      Steps (s.motion (ball o D) A) ts (hereAt o (Word.equiv u)) (hereAt o w.equiv) := by
    induction hp generalizing u with
    | nil =>
      rw [← he, List.append_nil]
      exact .nil _
    | @cons t b ts v fits _ ih =>
      have len : u.length < w.length := by
        rw [← he, List.length_append, List.length_cons]
        exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
      have sub {x} (hx : x ∈ u) : x ∈ w := he ▸ List.mem_append_left _ hx
      obtain ⟨inner, cost⟩ := hs.control u (len.le.trans hw.length)
        (fun _ hx => (hu _ (hw.elem _ (sub hx)).2).2)
      have aff := cost (fun x hx =>
        hw.affine (lt_of_le_of_lt (List.length_pos_of_mem hx) len) x (sub hx))
      have maps : MapsTo (hereAt o (Word.equiv u)) (ball o D) (ball o R) := by
        intro x hx
        rw [hereAt_apply, mem_ball, dist_eq_norm_sub, add_sub_cancel_left]
        exact inner _ ((dist_eq_norm_sub ..).ge.trans (mem_ball.mp hx).le)
      have cost' := ((IsAffineBound.addRight (-o)).trans aff).trans (.addLeft o)
      rw [one_mul, mul_one] at cost'
      refine .cons ⟨cost', fits.pre maps⟩ ?_
      have next := ih (u := u ++ [b]) (by rwa [List.append_assoc])
      rw [hereAt_append] at next
      exact next
  rw [Does, ← hereAt_nil o]
  exact aux hp rfl

structure Desk {s : Stock d} {a : Stand s.req} (hub : a.Key → PC d)
    (D R W : ℝ) (A : ℕ) : Prop where
  sizes : Sizes d D R W A
  palette : Usable s.req s.C s.n
  offers : Offers s (gear s.C hub R)

namespace Desk
variable (h : Desk (s := s) hub D R W A)
include h

private lemma task (g : Gen d) (hg : Light g)
    (t : a.Key → ℝ) (ht : ∀ k, Ink s.C s.req s.n (t k)) :
    ∃ x : s.Tok, s.internal x ∧
      ∀ k, Enables (s.slot x) (ball (hub k) R) (kick (hub k) (g, t k)) := by
  choose c hc he using ht
  obtain ⟨x, ne, mem, on⟩ := h.offers (⟨g, hg⟩, fun k => ⟨c k, hc k⟩)
  refine ⟨x, ⟨ne, mem⟩, fun k => ?_⟩
  rw [he k]
  exact on k

theorem rest : ∃ x : s.Tok, s.internal x ∧ ∀ k, s.idle (hub k) x := by
  obtain ⟨x, hx, on⟩ := h.task .ct (.simple trivial) (fun _ => 0) (fun _ => .zero)
  refine ⟨x, hx, fun k => ?_⟩
  specialize on k
  rw [kick_zero] at on
  exact on.mono (ball_subset_ball h.sizes.workspace)

variable {ι : Type} [Nonempty ι] (key : ι ↪ a.Key)

variable {quiet : Bool} (hq : quiet = true → a.work ∉ range key)
include hq

private lemma program {l : List (Gen d)} {w : ι → Word d} (stamp : ∀ i, stamp (w i) = l)
    (elem : ∀ i, ∀ b ∈ w i, Elementary s.C s.req s.n b) :
    ∃ ts, (∀ t ∈ ts, s.safe quiet (hub a.work) t) ∧
      ∀ i, Plays s R (hub (key i)) ts (w i) := by
  induction l generalizing w with
  | nil =>
    refine ⟨[], by simp, fun i => ?_⟩
    rw [List.map_eq_nil_iff.mp (stamp i)]
    exact List.Forall₂.nil
  | cons g l ih =>
    choose b u eq gen tail using fun i => List.map_eq_cons_iff.mp (stamp i)
    simp only [eq, List.forall_mem_cons] at elem
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    let t := Function.extend key (fun i => (b i).2) (fun _ => 0)
    have active i : t (key i) = (b i).2 := key.injective.extend_apply ..
    have off {k} (hk : k ∉ range key) : t k = 0 := Function.extend_apply' _ _ _ hk
    have hg : Light g := by rw [← gen i]; exact (elem i).1.1
    obtain ⟨x, hx, on⟩ := h.task g hg t (by
      intro k
      by_cases hk : k ∈ range key
      · obtain ⟨j, rfl⟩ := hk
        rw [active]
        exact (elem j).1.2
      · rw [off hk]
        exact .zero)
    obtain ⟨ts, safe, plays⟩ := ih tail (fun j => (elem j).2)
    refine ⟨x :: ts, List.forall_mem_cons.mpr ⟨⟨hx, ?_⟩, safe⟩, ?_⟩
    · intro hquiet
      specialize on a.work
      rw [off (hq hquiet), kick_zero] at on
      exact on.mono (ball_subset_ball h.sizes.workspace)
    · intro j
      rw [eq]
      specialize on (key j)
      rw [active, ← gen j] at on
      exact List.Forall₂.cons on (plays j)

/-- Run the selected macros. The injection key indicates the selected
hubs. We can assume there is at least one. In quiet mode do not select
Work; we need each slot to idle there.

We can play the macros in sync if their stamps (generator patterns)
agree: the coefficients can differ. `program` provided the tokens from
the offered gear, playing coefficient zero on unselected hubs. -/
theorem run {w : ι → Word d} (hw : ∀ i, Macro s.C s.req s.n (w i))
    (pattern : ∀ i j, stamp (w i) = stamp (w j)) :
    ∃ ts : List s.Tok, ts.length ≤ A ∧
      (∀ t ∈ ts, s.safe quiet (hub a.work) t) ∧
      ∀ i, ts.length = (w i).length ∧ Does s D A ts (hub (key i)) (w i).equiv := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  obtain ⟨ts, safe, plays⟩ := h.program key hq (fun j => pattern j i) (fun j => (hw j).elem)
  have length j := List.Forall₂.length_eq (plays j)
  exact ⟨ts, (length i).le.trans ((hw i).length.trans h.sizes.length),
    safe, fun j => ⟨length j, (plays j).does (hw j) h.sizes h.palette⟩⟩

/-- Squeeze. Factors may vary across hubs. -/
theorem compress {t : ι → ℝ} (ht : ∀ i, t i ∈ fixed) (hn : ∀ i, t i ≠ 0) :
    ∃ ts : List s.Tok, ts.length ≤ A ∧
      (∀ t ∈ ts, s.safe quiet (hub a.work) t) ∧
      ∀ i, Does s D A ts (hub (key i)) (stretch (t i) (t i)⁻¹) := by
  obtain ⟨ts, len, safe, acts⟩ := h.run key hq (fun i => squeeze (ht i) (hn i))
    (fun _ _ => stamp_squeeze _ _)
  refine ⟨ts, len, safe, fun i => ?_⟩
  rw [show stretch (t i) (t i)⁻¹ =
      (Word.squeezeAll (fun _ : Fin d => t i)).equiv by
    ext z : 1
    rw [Word.coe_equiv, Word.act_squeezeAll (fun _ => hn i),
      stretch_apply (hn i) (inv_ne_zero (hn i))]
    rfl]
  exact (acts i).2

end Desk

private lemma Does.acts {o ts f} (hd : Does s D A ts o f) (hD : 1 ≤ D)
    {g : PC d → PC d} (eq : ∀ z, f z = g z) :
    s.acts A ts o g := by
  refine ⟨hereAt o f, fun z => by rw [hereAt_apply, add_sub_cancel_left, eq], ?_⟩
  have hm : MapsTo (Equiv.refl _) (ball o 1) (ball o D) :=
    fun _ hx => ball_subset_ball hD hx
  have ho := Steps.motion_pre hd .refl hm
  rw [one_mul] at ho
  exact ho

/-! ## Diagonal and stroke at hubs -/

private lemma factor_mem (r) : factor r ∈ fixed := by
  cases r <;> simp [factor, fixed]

private lemma factor_ne (r) : factor r ≠ 0 := by
  cases r <;> simp [factor]

variable (h : Desk (s := s) hub D R W A)
include h

theorem Desk.diag (quiet r : Bool) :
    ∃ ts : List s.Tok, ts.length ≤ A ∧ (∀ t ∈ ts, s.safe quiet (hub a.work) t) ∧
      ∀ k, (quiet = true → k = a.white) →
        s.acts A ts (hub k) (fun z => (factor r • z.1, (factor r)⁻¹ • z.2)) := by
  let ι := {k // quiet = true → k = a.white}
  have : Nonempty ι := ⟨⟨_, fun _ => rfl⟩⟩
  let key : ι ↪ a.Key := ⟨_, Subtype.val_injective⟩
  have hq : quiet = true → a.work ∉ range key := by
    rintro q ⟨i, e⟩
    have eq := e.symm.trans (i.property q)
    cases a.spot.injective eq
  obtain ⟨ts, len, safe, acts⟩ := h.compress key hq (fun _ => factor_mem r) (fun _ => factor_ne r)
  exact ⟨ts, len, safe, fun k hk => (acts ⟨k, hk⟩).acts h.sizes.disk
    (stretch_apply (factor_ne _) (inv_ne_zero (factor_ne _)))⟩

theorem Desk.stroke (x : Tick d) :
    ∃ ts : List s.Tok, ts.length ≤ A ∧ (arity x.gen = 0 → ts.length = 1) ∧
      (∀ t ∈ ts, s.safe true (hub a.work) t) ∧
      s.acts A ts (hub a.white) (x.gen.step (ink s.C s.n x)) := by
  obtain ⟨w, hw, e, one⟩ := substitute x.gen (Ink.stroke (C := s.C) (p := s.req) (n := s.n) x)
  let key : Unit ↪ a.Key := ⟨fun _ => a.white, fun _ _ _ => rfl⟩
  have hq : true = true → a.work ∉ range key := by
    rintro _ ⟨_, e⟩
    cases a.spot.injective e
  obtain ⟨ts, len, safe, acts⟩ := h.run key hq (fun _ => hw) (fun _ _ => rfl)
  exact ⟨ts, len, fun ar => (acts ()).1.trans (one ar), safe,
    (acts ()).2.acts h.sizes.disk (congrFun e)⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit.Parts
