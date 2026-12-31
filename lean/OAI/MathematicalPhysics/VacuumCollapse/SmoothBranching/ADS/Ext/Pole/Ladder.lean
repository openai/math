module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pole.Chamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.Calculus

/-!
# Singular part of the optical ladder

Use only the Hamiltonian estimates, phase estimates, bracket and
resolvent estimates from the phase chamber analysis. Construct a *regular*
comparison ladder by omitting the two exceptional equations. Subtract
the regular ladder from the actual ladder. The compact support of this
subtraction in **labels** matters: any smaller subtree paired with a
singular label must use only strict subsets of the complementary label.
Thus in the subtraction we never pay the large upper bounds for mixed
non-exceptional channels.

In the optical gain the result is a sum of the two double-pole terms,
with factor one half from the first difference in the ladder equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pole

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc
open Set (EqOn)
open scoped Matrix
open Finset (univ)
open Slit

section

variable {σ : Type} [Fintype σ] [DecidableEq σ]
variable {S I J K' : Finset σ}

theorem Mid.flip (h : Mid I) : Mid Iᶜ := by
  constructor
  · exact Finset.sdiff_nonempty.mpr (Finset.ssubset_univ_iff.mpr h.2).2
  · intro he
    have := congrArg (fun T => Tᶜ) he
    simp [h.1.ne_empty] at this

theorem Mid.separate (h : Mid I) : ¬ I ⊆ Iᶜ :=
  let ⟨_, ha⟩ := h.1
  fun e => Finset.mem_compl.mp (e ha) ha

theorem Mid.ne (h : Mid I) : I ≠ Iᶜ := fun e => h.separate e.subset

structure Cut (S I : Finset σ) : Prop where
  fst : I ⊂ S
  snd : S \ I ⊂ S
  left : Mid I
  right : Mid (S \ I)

theorem cut (h : I ∈ cuts S) : Cut S I := by
  have ⟨h1, h2, h3⟩ := Finset.mem_filter.mp h
  have h4 := Finset.mem_powerset.mp h1
  have hl := Finset.ssubset_iff_subset_ne.mpr ⟨h4, h3⟩
  have hr := Finset.sdiff_ssubset h4 h2
  have ne {T} (e : T ⊂ S) : T ≠ univ := by
    rintro rfl
    exact e.2 (Finset.subset_univ _)
  exact ⟨hl, hr, ⟨h2, ne hl⟩, ⟨Finset.sdiff_nonempty.mpr hl.2, ne hr⟩⟩

theorem Mid.cut (h : Mid I) : I ∈ cuts univ :=
  Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), h⟩

variable [Zoom]

abbrev Layers := ℕ → Scalar

def pulse (f : Scalar) : Layers
  | 0 => f
  | _ + 1 => fun _ => 0

/-- A single-node ladder. -/
structure Ladder (σ : Type) where
  d : Slit
  half : Finset σ
  a : Finset σ → Note

namespace Ladder

variable (l : Ladder σ)

def tip (I : Finset σ) : Prop := I = l.half ∨ I = l.halfᶜ

instance (I : Finset σ) : Decidable (l.tip I) := by unfold tip; infer_instance

def focus (I : Finset σ) : Prop := l.half ⊆ I ∨ l.halfᶜ ⊆ I

/-- Hypotheses for a bounded ladder. -/
structure Good : Prop where
  slit : l.d.Good
  half : Mid l.half
  bounded {I : Finset σ} : Mid I → ∃ p, On l.d.deck p (l.a I).H
  all {I : Finset σ} : Mid I → l.d.Bearing (l.a I)
  reg {I : Finset σ} : Mid I → ¬ l.tip I →
    On l.d.deck (l.d.N - l.d.h) (l.d.key (l.a I))
  tip {I : Finset σ} : l.tip I → l.d.Tip (l.a I)
  sub {I J : Finset σ} : Mid I → l.tip J → I ⊂ J →
    On l.d.deck (2*l.d.Q - l.d.h) (l.a I).H

/-! ## Recursion on proper subsets -/

def sum (W : Finset σ → Layers) (S : Finset σ) : Layers := fun n z =>
  ∑ I ∈ cuts S, (l.a I).pair (l.a (S \ I)) (deltaSeq (W (S \ I)) n) z

def rhs (W : Finset σ → Layers) (S : Finset σ) : Layers := fun n z =>
  pulse (l.a S).H n z + l.sum W S n z

/-- `true`: actual ladder; `false`: omit the tip solutions. -/
def layer (live : Bool) (S : Finset σ) (r : Layers) : Layers := fun n =>
  if l.tip S ∧ live = false then (fun _ => 0) else l.d.solve (l.d.key (l.a S)) (r n)

@[no_expose] def gen (live : Bool) (S : Finset σ) : Layers :=
  S.strongInductionOn fun T rec => l.layer live T (l.rhs
    (fun U => if h : U ⊂ T then rec U h else (fun _ _ => 0)) T)

def bias (live : Bool) := l.sum (l.gen live)
def source (live : Bool) := l.rhs (l.gen live)

theorem gen_eq (live : Bool) (S : Finset σ) :
    l.gen live S = l.layer live S (l.source live S) := by
  rw [gen, Finset.strongInductionOn_eq]
  change l.layer live S (l.rhs (fun U => if _ : U ⊂ S then l.gen live U else _) S) = _
  apply congrArg
  funext n z
  unfold source rhs sum
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun I hi => ?_)
  simp only [dite_eq_left (cut hi).snd]

theorem live_gen (S : Finset σ) (n) :
    l.gen true S n = l.d.solve (l.d.key (l.a S)) (l.source true S n) := by
  rw [gen_eq, layer, ite_eq_right (by simp)]

variable {l}

theorem dead_gen (ht : l.tip I) (n) :
    l.gen false I n = (fun _ => 0) := by
  rw [gen_eq, layer, ite_eq_left ⟨ht, rfl⟩]

theorem regular_gen (ht : ¬ l.tip I) (live n) :
    l.gen live I n = l.d.solve (l.d.key (l.a I)) (l.source live I n) := by
  rw [gen_eq, layer, ite_eq_right (fun e => ht e.1)]

theorem tip_focus (h : l.tip I) : l.focus I := by
  rcases h with rfl|rfl
  exacts [Or.inl le_rfl, Or.inr le_rfl]

theorem focus_mono (h : l.focus I) (e : I ⊆ S) : l.focus S :=
  h.imp (fun w => w.trans e) (fun w => w.trans e)

/-- Only supersets of the two exceptional labels can see omitted solutions. -/
theorem off (h : ¬ l.focus S) : l.gen true S = l.gen false S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have ht : ¬ l.tip S := fun w => h (tip_focus w)
    funext n
    rw [regular_gen ht, regular_gen ht]
    apply congrArg
    funext z
    unfold source rhs sum
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun I hi => ?_)
    rw [ih _ (cut hi).snd (fun w => h (focus_mono w (cut hi).snd.1))]

end Ladder

variable {D : Set Phase} {p : ℝ} {r : Layers}

theorem On.pulse {f} (h : On D p f) : ∀ n, On D p (pulse f n)
  | 0 => h
  | _+1 => .zero

theorem On.delta (h : ∀ n, On D p (r n)) : ∀ n, On D p (deltaSeq r n)
  | 0 => h 0
  | n+1 => (h _).sub (h n)

namespace Ladder

def Bounded (D : Set Phase) (r : Layers) := ∃ p, ∀ n, On D p (r n)

theorem boundedSum {ι : Type} (s : Finset ι) {f : ι → Layers}
    (h : ∀ i ∈ s, Bounded D (f i)) :
    Bounded D (fun n z => ∑ i ∈ s, f i n z) := by
  have h' (i : ↥s) := h i i.property
  choose q hq using h'
  obtain ⟨p, hp⟩ := (Set.finite_range q).bddBelow
  refine ⟨p, fun n => On.sum fun i hi => ?_⟩
  exact (hq ⟨i, hi⟩ n).mono (hp ⟨_, rfl⟩)

namespace Good

variable {l : Ladder σ} (g : l.Good)
include g

theorem mid (ht : l.tip J) : Mid J := by
  rcases ht with rfl|rfl
  exacts [g.half, g.half.flip]

theorem no_tip (ht : l.tip J) (e : I ⊂ J) : ¬ l.tip I := by
  intro hi
  rcases ht with rfl|rfl <;> rcases hi with rfl|rfl
  · exact e.2 le_rfl
  · exact g.half.flip.separate (by rw [compl_compl]; exact e.1)
  · exact g.half.separate e.1
  · exact e.2 le_rfl

variable [ArcTheory] {live : Bool}

theorem regular (h : Mid I) (ht : ¬ l.tip I) :
    l.d.Resonant l.d.deck (l.d.key (l.a I)) (l.d.N-l.d.h) :=
  g.slit.width.resonant (g.reg h ht) (by rw [gain]; price [g.slit.fees])

private theorem bias_aux (ih : ∀ J, J ⊂ S → Mid J → Bounded l.d.deck (l.gen live J)) :
    Bounded l.d.deck (l.bias live S) := by
  unfold bias sum
  apply boundedSum
  intro I hi
  have c := cut hi
  obtain ⟨_, h⟩ := g.bounded c.left
  obtain ⟨_, k⟩ := ih _ c.snd c.right
  exact ⟨_, fun n => g.slit.pair (g.all c.left) (g.all c.right) h (On.delta k n)⟩

private theorem source_aux (h : Mid S)
    (ih : ∀ J, J ⊂ S → Mid J → Bounded l.d.deck (l.gen live J)) :
    Bounded l.d.deck (l.source live S) := by
  obtain ⟨p, hp⟩ := g.bounded h
  obtain ⟨q, hq⟩ := g.bias_aux ih
  exact ⟨min p q, fun n => ((hp.pulse n).mono (min_le_left ..)).add
    ((hq n).mono (min_le_right ..))⟩

theorem gen_bound (live) (h : Mid S) : Bounded l.d.deck (l.gen live S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨p, hp⟩ := g.source_aux h ih
    refine ⟨p + (l.d.N - l.d.Q - l.d.h), fun n => ?_⟩
    rw [gen_eq, layer]
    split
    · exact .zero
    · exact ((g.all h).strong g.slit).on (hp n)

theorem bias_bound (live S) : Bounded l.d.deck (l.bias live S) :=
  g.bias_aux (fun _ _ => g.gen_bound live)

theorem solution (h : Mid I) (n) (ht : ¬ (l.tip I ∧ live = false)) :
    l.d.Solution l.d.deck (l.d.key (l.a I)) (l.source live I n) (l.gen live I n) := by
  obtain ⟨_, hp⟩ := g.source_aux h (fun _ _ => g.gen_bound live)
  rw [gen_eq, layer, ite_eq_right ht]
  exact ((g.all h).strong g.slit).solution (hp n)

theorem live_sol (h : Mid I) (n) :
    l.d.Solution l.d.deck (l.d.key (l.a I)) (l.source true I n) (l.gen true I n) :=
  g.solution h n (by simp)

/-! ## Through a half -/

private theorem bias_sub (ht : l.tip J) (e : S ⊆ J)
    (ih : ∀ K, K ⊂ S → Mid K → ∀ n,
      On l.d.deck (l.d.N + 2*l.d.Q - 2*l.d.h) (l.gen true K n)) (n) :
    On l.d.deck (3*l.d.Q - 5*l.d.h) (l.bias true S n) := by
  unfold bias sum
  refine On.sum fun I hi => ?_
  have c := cut hi
  exact (g.slit.pair (g.all c.left) (g.all c.right)
    (g.sub c.left ht (lt_of_lt_of_le c.fst e))
    (On.delta (ih _ c.snd c.right) n)).mono (by price [])

theorem strict (ht : l.tip J) (h : Mid S) (e : S ⊂ J) : ∀ n,
    On l.d.deck (l.d.N + 2*l.d.Q - 2*l.d.h) (l.gen true S n) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro n
    have src : On l.d.deck (2*l.d.Q - l.d.h) (l.source true S n) :=
      ((g.sub h ht e).pulse n).add
        ((g.bias_sub ht e.1 (fun _ hk hm => ih _ hk hm (lt_trans hk e)) n).mono
          (by price [g.slit.fees]))
    exact ((g.regular h (g.no_tip ht e)).force (g.live_sol h n) src).mono (by price [])

theorem tip_bias (ht : l.tip J) (n) : On l.d.deck (3*l.d.Q - 5*l.d.h) (l.bias true J n) :=
  g.bias_sub ht le_rfl (fun _ e hm => g.strict ht hm e) n

theorem tip_bound (ht : l.tip J) (n) :
    On l.d.deck (l.d.N - l.d.Q - 2*l.d.h) (l.gen true J n) := by
  have src : On l.d.deck (-l.d.h) (l.source true J n) :=
    ((g.tip ht).H.pulse n).add ((g.tip_bias ht n).mono (by price [g.slit.fees]))
  have hm := g.mid ht
  exact (((g.all hm).strong g.slit).force (g.live_sol hm n) src).mono (by price [])

theorem tip_error (ht : l.tip J) (n) :
    On l.d.deck (l.d.N - l.d.Q + 1000*l.d.h)
      (fun z => l.gen true J n z - pulse (l.d.lead (l.a J)) n z) := by
  have rem : On l.d.deck (1001*l.d.h)
      (fun z => l.bias true J n z + l.d.X (l.gen true J n) z) :=
    ((g.tip_bias ht n).mono (by price [g.slit.fees])).add
      ((g.slit.on_X (g.tip_bound ht n)).mono (by rw [Slit.gain]; price [g.slit.fees]))
  refine ((((g.tip ht).inv.mul rem).neg).mono (by price [])).congr fun z hz => ?_
  dsimp only
  have ee := (g.live_sol (g.mid ht) n).eqn hz
  rw [ee, step]
  have p : pulse (l.d.lead (l.a J)) n z =
      -(l.d.key (l.a J) z * pulse (l.a J).H n z) := by
    cases n
    · rfl
    · simp [pulse]
  rw [p, source, rhs, add_assoc, mul_add _ (pulse _ _ _), bias]
  abel

end Good

/-! ## Subtract the ladders -/

variable (l : Ladder σ)

def jump (J : Finset σ) : Layers :=
  fun n z => l.gen true J n z - l.gen false J n z

def excess (S I : Finset σ) (n : ℕ) : Scalar :=
  (l.a I).pair (l.a (S \ I)) (l.jump (S \ I) n)

def total (S : Finset σ) : Layers := fun n z =>
  ∑ I ∈ cuts S, l.excess S I n z

variable {l}

theorem jump_tip (ht : l.tip J) : l.jump J = l.gen true J := by
  funext n z
  rw [jump, dead_gen ht, sub_zero]

theorem excess_off (h : ¬ l.focus (S \ I)) (n z) : l.excess S I n z = 0 := by
  unfold excess jump
  simp only [off h, sub_self, Note.pair_zero]

namespace Good

variable [ArcTheory] (g : l.Good) {z : Phase}
include g

theorem gen_hol (live) (hm : Mid S) (hz : z ∈ l.d.deck) (n) : HolAt (l.gen live S n) z :=
  let ⟨_, h⟩ := g.gen_bound live hm
  (h n).hol.atZ (g.slit.wide.near hz)

theorem bias_diff (hz : z ∈ l.d.deck) (S : Finset σ) (n) :
    l.bias true S n z - l.bias false S n z = deltaSeq (l.total S) n z := by
  unfold bias sum
  rw [← Finset.sum_sub_distrib]
  cases n with
  | zero =>
    refine Finset.sum_congr rfl fun I hi => ?_
    exact (Note.pair_sub _ _ (g.gen_hol true (cut hi).right hz 0)
      (g.gen_hol false (cut hi).right hz 0)).symm
  | succ n =>
    simp only [deltaSeq, total, Pi.sub_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I hi => ?_
    have H (e) := g.gen_hol e (cut hi).right hz
    unfold excess jump
    rw [Note.pair_sub _ _ (H true (n+1)) (H false _),
      Note.pair_sub _ _ (H true n) (H false _), sub_sub_sub_comm]
    exact congrArg₂ _ (Note.pair_sub _ _ (H true _) (H true _))
      (Note.pair_sub _ _ (H false _) (H false _))

end Good

theorem flip (ht : l.tip J) : l.tip Jᶜ := by
  rcases ht with rfl|rfl
  · exact .inr rfl
  · rw [compl_compl]; exact .inl rfl

/-- Only strict labels can pair with the singularity, outside the final
complementary pairing. -/
theorem partner (hi : I ∈ cuts S) (hf : l.focus (S \ I))
    (hn : S = univ → ¬ l.tip I) : ∃ J, l.tip J ∧ I ⊂ J := by
  have : ∃ J, l.tip J ∧ J ⊆ S \ I :=
    hf.elim (fun e => ⟨_, Or.inl rfl, e⟩) (fun e => ⟨_, Or.inr rfl, e⟩)
  obtain ⟨J, ht, h⟩ := this
  have e : I ⊆ Jᶜ :=
    fun _ hx => Finset.mem_compl.mpr (fun hj => (Finset.mem_sdiff.mp (h hj)).2 hx)
  refine ⟨_, flip ht, ⟨e, fun r => ?_⟩⟩
  have hs : univ ⊆ S := by
    intro i _
    by_cases hj : i ∈ J
    · exact (Finset.mem_sdiff.mp (h hj)).1
    · exact (cut hi).fst.1 (r (Finset.mem_compl.mpr hj))
  exact hn ((hs.antisymm (Finset.subset_univ _)).symm) (e.antisymm r ▸ flip ht)

namespace Good

variable [ArcTheory] (g : l.Good) {z : Phase}
include g

private theorem excess_bound (hi : I ∈ cuts S) (hn : S = univ → ¬ l.tip I) {n}
    (h : On l.d.deck (l.d.N-l.d.Q-2*l.d.h) (l.jump (S \ I) n)) :
    On l.d.deck (-5*l.d.h) (l.excess S I n) := by
  by_cases hf : l.focus (S \ I)
  · obtain ⟨J, ht, e⟩ := partner hi hf hn
    have c := cut hi
    exact (g.slit.pair (g.all c.left) (g.all c.right) (g.sub c.left ht e) h).mono
      (by price [])
  exact .of_eq_zero (fun _ _ => excess_off hf ..)

theorem jump_bound (hm : Mid S) : ∀ n, On l.d.deck (l.d.N-l.d.Q-2*l.d.h) (l.jump S n) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ht : l.tip S
    · rw [jump_tip ht]; exact g.tip_bound ht
    have u (n) : On l.d.deck (-5*l.d.h) (l.total S n) := by
      unfold total
      exact On.sum (fun _ hi => g.excess_bound hi (fun e _ => hm.2 e)
        (ih _ (cut hi).snd (cut hi).right n))
    intro n
    have h₂ := g.solution hm n (live := false) (fun e => ht e.1)
    have f := (g.live_sol hm n).sub h₂ g.slit.wide
    have r := On.delta u n
    have eqn : EqOn (fun z => l.source true S n z - l.source false S n z)
        (deltaSeq (l.total S) n) l.d.deck :=
      fun _ hz => (add_sub_add_left_eq_sub ..).trans (g.bias_diff hz S n)
    exact ((g.regular hm ht).force (f.congr eqn) r).mono (by price [g.slit.fees])

theorem excess_tip (ht : l.tip I) (hz : z ∈ l.d.deck) (n) :
    Price (100*l.d.h - 2*l.d.Q) (l.excess univ I n z -
      pulse (l.d.double (l.a I) (l.a Iᶜ)) n z) := by
  have hb := g.tip (flip ht)
  have ha := g.tip ht
  have err := (g.slit.pair ha.toBearing hb.toBearing ha.H (g.tip_error (flip ht) n)).bound hz
  have hol := (hb.lead.pulse n).hol.atZ (g.slit.wide.near hz)
  rw [Note.pair_sub _ _ (g.gen_hol true (g.mid (flip ht)) hz n) hol] at err
  rw [excess, show (univ \ I) = Iᶜ from rfl, jump_tip (flip ht)]
  refine (err.mono (by price [g.slit.fees])).sub_trans ?_
  cases n with
  | zero => exact g.slit.double ha hb hz
  | succ n =>
    rw [pulse, pulse, Note.pair_zero, sub_zero]
    exact .zero

end Good

def principal (l : Ladder σ) : Scalar := fun z =>
  l.d.double (l.a l.half) (l.a l.halfᶜ) z +
    l.d.double (l.a l.halfᶜ) (l.a l.half) z

theorem principal_eq (hm : Mid l.half) (n z) :
    pulse l.principal n z = ∑ I ∈ cuts univ,
      if l.tip I then pulse (l.d.double (l.a I) (l.a Iᶜ)) n z else 0 := by
  have h : (cuts univ).filter l.tip = {l.half, l.halfᶜ} := by
    ext I
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨And.right, ?_⟩
    intro ht
    refine ⟨?_, ht⟩
    rcases ht with rfl|rfl
    exacts [hm.cut, hm.flip.cut]
  rw [← Finset.sum_filter, h, Finset.sum_pair hm.ne, compl_compl]
  cases n
  · rfl
  · exact (add_zero _).symm

theorem Good.total [ArcTheory] (g : l.Good) {z} (hz : z ∈ l.d.deck) (n) :
    Price (100*l.d.h - 2*l.d.Q) (l.total univ n z - pulse l.principal n z) := by
  rw [Ladder.total, principal_eq g.half, ← Finset.sum_sub_distrib]
  apply Price.sum
  intro I hi
  split
  · rename_i ht; exact g.excess_tip ht hz n
  · rename_i ht
    rw [sub_zero]
    exact ((g.excess_bound hi (fun _ => ht) (g.jump_bound (cut hi).right n)).bound hz).mono
      (by price [g.slit.fees])

def weight (n : ℕ) : KC := ((n:KC)+1)⁻¹

theorem weight_price (n : ℕ) : Price 0 (weight n) := by
  rw [weight, ← Nat.cast_add_one]
  zprice []

private theorem pulse_total (f : Scalar) (z) :
    (∑ n ∈ Finset.range 24, weight n * deltaSeq (pulse f) n z) = f z / 2 := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have e (n) : deltaSeq (pulse f) (n+1+1) z = 0 := sub_self _
  simp only [e, mul_zero, Finset.sum_const_zero, zero_add]
  change weight 1 * (0 - f z) + weight 0 * f z = _
  unfold weight
  push_cast
  ring

def output (l : Ladder σ) (live : Bool) : Scalar := fun z =>
  ∑ n ∈ Finset.range 24, weight n * l.bias live univ n z

theorem Good.gap [ArcTheory] (g : l.Good) {z} (hz : z ∈ l.d.deck) :
    Price (100*l.d.h - 2*l.d.Q)
      (l.output true z - l.output false z - l.principal z / 2) := by
  rw [output, output, ← pulse_total, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Price.sum
  intro n _
  rw [← mul_sub, ← mul_sub, g.bias_diff hz]
  rw [← zero_add (100*l.d.h - 2*l.d.Q)]
  apply (weight_price n).mul
  cases n with
  | zero => exact g.total hz 0
  | succ n =>
    simp only [deltaSeq, Pi.sub_apply]
    rw [sub_sub_sub_comm]
    exact (g.total hz (n+1)).sub (g.total hz n)

theorem Good.output [ArcTheory] (g : l.Good) (live) : Hol (l.output live) l.d.deck := by
  obtain ⟨_, h⟩ := g.bias_bound live univ
  unfold Ladder.output
  exact Hol.sum fun n _ => (Hol.const _).mul (h n).hol

end Ladder

/-! ## Agreement with raw observed data -/

open Filter
open OpticK (dx dp brC)

variable {z : Phase} {d : Slit} {p : Plate} {f F g G : Scalar}

lemma eventually {z : Phase} (hw : WideZ D) (hz : z ∈ D) :
    ∀ᶠ y in nhdsZ z, y ∈ D :=
  mem_nhdsZ.mpr (hw.near hz)

namespace Plate

variable [ArcTheory]

theorem Good.launch (h : p.Good d) (hx : z.1 ∈ d.room) : HolAt p.launch z := by
  have e := (h.regular hx).matrix_invZ (h.unit hx)
  have x := (HolAt.id (x := z)).fst
  exact ((h.hit hx).comp x).pair (((e.transposeZ).comp x).mulVecZ HolAt.id.snd)

theorem Good.liouville (h : p.Good d) (hx : z.1 ∈ d.room) (v) :
    OpticK.liouville (p.launch z) (difZ p.launch z v) = OpticK.liouville z v := by
  have f := ((h.launch hx).hasDifZ v).fst
  have ee : (fun t => (p.launch t).1) = fun t => p.hit t.1 := rfl
  rw [ee] at f
  have g := (h.hit hx).hasDifZ_comp (HasDifZ.id (x := z) (v := v)).fst
  have e := f.uniq g
  unfold OpticK.liouville
  rw [e, h.jac hx]
  rw [show (p.launch z).2 = ((p.jac z.1)⁻¹)ᵀ *ᵥ z.2 from rfl]
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h.unit hx)), Matrix.one_mulVec]

theorem Good.canon (h : p.Good d) (hx : z.1 ∈ d.room) : OpticK.CanonAt p.launch z := by
  refine (OpticK.HCanonAt.of_liouville (h.launch hx) ?_).toCanonAt
  have hz : z ∈ d.room ×ˢ Set.univ := ⟨hx, trivial⟩
  exact (eventually (d.wide_room.prod .univ) hz).mono fun _ hy => h.liouville hy.1

theorem Good.br (h : p.Good d) (hx : z.1 ∈ d.room)
    (hf : HolAt f (p.launch z)) (hg : HolAt g (p.launch z))
    (e : (fun t => p.scale * f (p.launch t)) =ᶠ[nhdsZ z] F)
    (k : (fun t => g (p.launch t)) =ᶠ[nhdsZ z] G) :
    p.scale * brC f g (p.launch z) = brC F G z := by
  have c := h.canon hx
  rw [← OpticK.brC_congr e k, OpticK.brC_mul_left (.const _) (hf.comp c.hol),
    OpticK.brC_const_left, zero_mul, zero_add, c.brC_comp hf hg]

end Plate

/-- Phase derivatives of an oscillatory charge. -/
structure Charged (z : Phase) (a : Note) (m : Scalar) : Prop where
  x (i : Fin 4) : HasDifZ m z (Pi.single i 1, 0) (m z * a.vel z.1 i)
  p (i : Fin 4) : HasDifZ m z (0, Pi.single i 1) 0

namespace Charged

variable {a b : Note} {m n : Scalar}

theorem scale (h : Charged z a m) (c : KC) : Charged z a (fun y => c * m y) where
  x i := ((HasDifZ.const c).mul (h.x i)).congr_value (by simp only [zero_mul, zero_add, mul_assoc])
  p i := ((HasDifZ.const c).mul (h.p i)).congr_value (by rw [zero_mul, mul_zero, zero_add])

variable [ArcTheory]

theorem dx_eq (h : Charged z a m) (hf : HolAt f z) (i) :
    dx (fun y => m y * f y) z i = m z * a.tx f z i := by
  refine ((h.x i).mul (hf.hasDifZ _)).difZ.trans ?_
  rw [Note.tx, mul_assoc, mul_add, add_comm]
  rfl

theorem dp_eq (h : Charged z a m) (hf : HolAt f z) (i) :
    dp (fun y => m y * f y) z i = m z * dp f z i := by
  refine ((h.p i).mul (hf.hasDifZ _)).difZ.trans ?_
  rw [zero_mul, zero_add]
  rfl

theorem pair (h : Charged z a m) (k : Charged z b n)
    (ha : HolAt a.H z) (hf : HolAt f z) :
    brC (fun y => m y * a.H y) (fun y => n y * f y) z =
      (m z * n z) * a.pair b f z := by
  rw [Note.pair, Finset.mul_sum, brC]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.dp_eq ha, k.dx_eq hf, h.dx_eq ha, k.dp_eq hf, mul_sub]
  exact congrArg₂ _ (mul_mul_mul_comm ..) (mul_mul_mul_comm ..)

theorem bracket (h : Charged z a m) (g : d.Good) (hz : z ∈ d.deck) (hf : HolAt f z) :
    brC d.H (fun y => m y * f y) z = m z * (d.X f z + d.divisor a z * f z) := by
  rw [Slit.X, brC, brC, divisor, dotProduct, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.dx_eq hf, h.dp_eq hf, g.dp_H hz, Note.tx]
  ring

end Charged

theorem Slit.Solution.scale [ArcTheory] {k r : Scalar} (h : d.Solution D k r f) (hw : WideZ D)
    (c : KC) : d.Solution D k (fun z => c * r z) (fun z => c * f z) := by
  obtain ⟨p, hp⟩ := h.bounded
  obtain ⟨q, hq⟩ := exists_price c
  refine ⟨⟨_, (On.const hq).mul hp⟩, fun z hz => ?_⟩
  rw [h.eqn hz, step, step]
  unfold X
  rw [OpticK.brC_mul_right _ (.const _) (hp.hol.atZ (hw.near hz)),
    OpticK.brC_const_right]
  ring

namespace Ladder

def dress (c : Finset σ → KC) (θ : Finset σ → Vec → KC) (I : Finset σ) (z : Phase) : KC :=
  c I * θ I z.1

/-- Physical reading of the Hamiltonians of the ladder. -/
structure Reads (l : Ladder σ) (r : Raw σ) (u : Vec) (p : Plate)
    (c : Finset σ → KC) (θ : Finset σ → Vec → KC) : Prop where
  good : l.Good
  spot : l.d.Spot u
  live : r.Live l.d u p θ
  charged {I : Finset σ} {z : Phase} : Mid I → z ∈ l.d.inset u →
    Charged z (l.a I) (fun y => θ I y.1)
  phase {I : Finset σ} {z : Phase} : Mid I → z ∈ l.d.inset u → θ I z.1 ≠ 0
  product {I S : Finset σ} {z : Phase} : I ∈ cuts S → z ∈ l.d.inset u →
    dress c θ I z * dress c θ (S \ I) z = dress c θ S z
  bg {z : Phase} : z ∈ l.d.inset u →
    p.scale * r.H ∅ (p.launch z) = l.d.H z
  read {I : Finset σ} {z : Phase} : Mid I → z ∈ l.d.inset u →
    p.scale * r.H I (p.launch z) = dress c θ I z * (l.a I).H z

namespace Reads

variable {l : Ladder σ} {r : Raw σ} {u : Vec} {c : Finset σ → KC}
variable {θ : Finset σ → Vec → KC} {n : ℕ}

/-- Analogous agreement for all generators of this label. -/
def Plays (l : Ladder σ) (r : Raw σ) (u : Vec) (p : Plate)
    (c : Finset σ → KC) (θ : Finset σ → Vec → KC) (I : Finset σ) : Prop :=
  ∀ ⦃n⦄, n < 24 → ∀ ⦃z⦄, z ∈ l.d.inset u →
    r.G I n (p.launch z) = dress c θ I z * l.gen true I n z

theorem term (hp : Plays l r u p c θ I) (hn : n < 24) (hz : z ∈ l.d.inset u) :
    deltaSeq (r.G I) n (p.launch z) = dress c θ I z * deltaSeq (l.gen true I) n z := by
  cases n
  · exact hp hn hz
  · simp only [deltaSeq, Pi.sub_apply, hp hn hz, hp (Nat.lt_of_succ_lt hn) hz, mul_sub]

variable [ArcTheory] (h : l.Reads r u p c θ)
include h

theorem width : l.d.Width (l.d.inset u) l.d.uFee := h.good.slit.thin_width h.spot

omit [ArcTheory] in
theorem dress_charge (hm : Mid I) (hz : z ∈ l.d.inset u) :
    Charged z (l.a I) (dress c θ I) :=
  (h.charged hm hz).scale _

theorem bias (ih : ∀ J, J ⊂ S → Mid J → Plays l r u p c θ J)
    (hn : n < 24) (hz : z ∈ l.d.inset u) :
    p.scale * r.bias S n (p.launch z) = dress c θ S z * l.bias true S n z := by
  have deck := h.width.subset hz
  have ev := eventually h.width.wide hz
  unfold Raw.bias Ladder.bias sum
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hi => ?_
  have hm := cut hi
  have hright : HolAt (deltaSeq (r.G (S \ I)) n) (p.launch z) := by
    cases n
    · exact h.live.gen hm.right hn hz
    · exact (h.live.gen hm.right hn hz).sub (h.live.gen hm.right (Nat.lt_of_succ_lt hn) hz)
  have br := h.live.plate.br hz.1 (h.live.kinetic hm.left.2 hz) hright
    (F := fun y => dress c θ I y * (l.a I).H y)
    (G := fun y => dress c θ (S \ I) y * deltaSeq (l.gen true (S \ I)) n y)
    (ev.mono fun _ hy => h.read hm.left hy)
    (ev.mono fun _ hy => term (ih _ hm.snd hm.right) hn hy)
  obtain ⟨_, ha⟩ := h.good.bounded hm.left
  obtain ⟨_, hg⟩ := h.good.gen_bound true hm.right
  have nh := h.good.slit.wide.near deck
  rw [br, (h.dress_charge hm.left hz).pair (h.dress_charge hm.right hz)
    (ha.hol.atZ nh) ((On.delta hg n).hol.atZ nh), h.product hi hz]

theorem force (ih : ∀ J, J ⊂ S → Mid J → Plays l r u p c θ J)
    (hm : Mid S) (hn : n < 24) (hz : z ∈ l.d.inset u) :
    p.scale * brC (r.H ∅) (r.G S n) (p.launch z) =
      -(dress c θ S z * l.source true S n z) := by
  have e : p.scale * (if n = 0 then r.H S (p.launch z) else 0) =
      dress c θ S z * pulse (l.a S).H n z := by
    cases n
    · exact h.read hm hz
    · simp [pulse]
  rw [h.live.equation hm hn hz, mul_neg, mul_add, e, h.bias ih hn hz, ← mul_add]
  rfl

omit [ArcTheory] in
theorem phase_body (hm : Mid S) (hz : z ∈ l.d.inset u) (n) :
    r.G S n (p.launch z) = θ S z.1 * r.body p θ S n z :=
  (mul_div_cancel₀ _ (h.phase hm hz)).symm

theorem motion (hm : Mid S) (hn : n < 24) (hz : z ∈ l.d.inset u) :
    p.scale * brC (r.H ∅) (r.G S n) (p.launch z) =
      θ S z.1 * (l.d.X (r.body p θ S n) z + l.d.divisor (l.a S) z * r.body p θ S n z) := by
  have hv := (hm.1.mono (Finset.subset_univ _)).ne_empty.symm
  have ev := eventually h.width.wide hz
  have br := h.live.plate.br hz.1 (h.live.kinetic hv hz) (h.live.gen hm hn hz)
    (F := l.d.H) (G := fun y => θ S y.1 * r.body p θ S n y)
    (ev.mono fun _ hy => h.bg hy)
    (ev.mono fun _ hy => h.phase_body hm hy n)
  exact br.trans ((h.charged hm hz).bracket h.good.slit (h.width.subset hz)
    ((h.live.hol hm hn).atZ (h.width.wide.near hz)))

theorem solution (ih : ∀ J, J ⊂ S → Mid J → Plays l r u p c θ J)
    (hm : Mid S) (hn : n < 24) :
    l.d.Solution (l.d.inset u) (l.d.key (l.a S))
      (fun z => c S * l.source true S n z) (r.body p θ S n) := by
  obtain ⟨_, hb⟩ := h.live.bounded hm hn
  refine ⟨⟨_, h.live.hol hm hn, fun hz => hb _ hz⟩, fun z hz => ?_⟩
  have e := (h.motion hm hn hz).symm.trans (h.force ih hm hn hz)
  rw [dress, mul_comm (c S), mul_assoc, ← mul_neg] at e
  have d := mul_left_cancel₀ (h.phase hm hz) e
  have nd := (h.good.all hm).nonzero (h.width.subset hz)
  rw [step, Slit.key, ← mul_neg]
  apply (eq_inv_mul_iff_mul_eq₀ nd).mpr
  rw [neg_add, ← d]
  abel

/-- Exact reading by uniqueness on the inset; does not divide by `c`. -/
theorem plays (hm : Mid S) : Plays l r u p c θ S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro n hn z hz
    have g := ((h.good.live_sol hm n).subset h.width.subset).scale h.width.wide (c S)
    have e := ((h.good.all hm).resonant h.good.slit h.width).uniq
      (h.solution ih hm hn) g hz
    rw [h.phase_body hm hz, e, dress]
    ring

theorem output (hz : z ∈ l.d.inset u) :
    p.scale * r.gain (p.launch z) = dress c θ univ z * l.output true z := by
  rw [Raw.gain, Ladder.output, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [mul_left_comm p.scale, h.bias (fun _ _ => h.plays) (Finset.mem_range.mp hn) hz]
  exact mul_left_comm ..

end Reads
end Ladder
end

/-! ## Stencil estimates for the regular solution -/

open Solo (Cyan Swatch)
open OpticK (dx dp)

variable [Zoom]
variable {ι : Type} [Fintype ι]

abbrev Family (ι : Type) := ι → Scalar

structure Tint (d : Slit) (s : Swatch ι) (p : ℝ) (f : Family ι) : Prop where
  hol (i) : Hol (f i) d.deck
  cyan {z} : z ∈ d.deck → Cyan s p (fun i => f i z)

variable {d : Slit} {s : Swatch ι} {f g : Family ι} {p q : ℝ}

namespace Tint

theorem mono (h : Tint d s p f) (e : q ≤ p) : Tint d s q f :=
  ⟨h.hol, fun hz => (h.cyan hz).mono e⟩

theorem on (h : Tint d s p f) (i) : On d.deck p (f i) :=
  ⟨h.hol i, fun hz => (h.cyan hz).price i⟩

theorem const {f} (h : On d.deck p f) : Tint d s p (fun _ => f) :=
  ⟨fun _ => h.hol, fun hz => .const (h.bound hz)⟩

theorem zero : Tint d s p (fun _ _ => 0) := const On.zero

theorem add (h : Tint d s p f) (k : Tint d s p g) : Tint d s p (fun i z => f i z + g i z) :=
  ⟨fun i => (h.hol i).add (k.hol i), fun hz => (h.cyan hz).add (k.cyan hz)⟩

theorem neg (h : Tint d s p f) : Tint d s p (fun i z => -f i z) :=
  ⟨fun i => (h.hol i).neg, fun hz => (h.cyan hz).neg⟩

theorem sub (h : Tint d s p f) (k : Tint d s p g) : Tint d s p (fun i z => f i z - g i z) :=
  ⟨fun i => (h.hol i).sub (k.hol i), fun hz => (h.cyan hz).sub (k.cyan hz)⟩

theorem mul (h : Tint d s p f) (k : Tint d s q g) :
    Tint d s (p+q) (fun i z => f i z * g i z) :=
  ⟨fun i => (h.hol i).mul (k.hol i), fun hz => (h.cyan hz).mul (k.cyan hz)⟩

theorem sum {κ : Type} {U : Finset κ} {r : κ → Family ι} (h : ∀ j ∈ U, Tint d s p (r j)) :
    Tint d s p (fun i z => ∑ j ∈ U, r j i z) :=
  ⟨fun i => .sum fun j hj => (h j hj).hol i, fun hz => .sum fun j hj => (h j hj).cyan hz⟩

theorem pulse (h : Tint d s p f) : ∀ n, Tint d s p (fun i => pulse (f i) n)
  | 0 => h
  | _+1 => zero

theorem delta {r : ι → Layers} (h : ∀ n, Tint d s p (fun i => r i n)) :
    ∀ n, Tint d s p (fun i => deltaSeq (r i) n)
  | 0 => h 0
  | n+1 => (h (n+1)).sub (h n)

theorem coef (h : Tint d s p f) (j) : On d.deck (p + s.δ * (j : Swatch.Ix ι).val)
    (fun z => s.coef (fun i => f i z) j) :=
  ⟨.sum fun i _ => (Hol.const _).smul (h.hol i), fun hz => h.cyan hz j⟩

variable [ArcTheory]

theorem dif (h : Tint d s p f) (good : d.Good) {v w} (hw : Stable d.deck v w) :
    Tint d s (p-w) (fun i z => difZ (f i) z v) where
  hol i := (h.hol i).hol_difZ_const good.wide _
  cyan {z} hz j := by
    have eqn : HasDifZ (fun y => s.coef (fun i => f i y) j) z v
        (s.coef (fun i => difZ (f i) z v) j) :=
      .sum fun i _ => (((h.hol i).atZ (good.wide.near hz)).hasDifZ v).const_smul _
    rw [← eqn.difZ]
    exact (((h.coef j).dif good.wide hw).bound hz).mono (by price [])

theorem drift (h : Tint d s p f) (good : d.Good) : Tint d s (p+d.gain) (fun i => d.X (f i)) := by
  have k := good.width
  unfold X OpticK.brC
  refine sum fun j _ => sub ?_ ?_
  · exact ((const (k.cx j)).mul (h.dif good (k.sx j))).mono (by price [])
  · exact ((const (k.cp j)).mul (h.dif good (k.sp j))).mono (by price [])

theorem solve {k : Family ι} (hr : Tint d s p f) (hk : Tint d s q k)
    (good : d.Good) (pos : 0 < q + d.gain) :
    Tint d s (p+q) (fun i => d.solve (k i) (f i)) := by
  have h (i) := good.width.resonant (hk.on i) pos
  refine ⟨fun i => ((h i).on (hr.on i)).hol, ?_⟩
  intro z hz
  have iter (n) : Tint d s (p+q) (fun i => d.iterate (k i) (f i) n) := by
    induction n with
    | zero => exact zero
    | succ n ih =>
      simp only [iterate_succ]
      exact (hk.mul (hr.add ((ih.drift good).mono (by price [pos])))).neg.mono (by price [])
  obtain ⟨n, hn⟩ := exists_nat_gt (s.δ * Fintype.card ι / (q + d.gain))
  rw [div_lt_iff₀ pos] at hn
  have he : Cyan s (p+q) (fun i => d.solve (k i) (f i) z - d.iterate (k i) (f i) n z) :=
    Cyan.of_price fun i => (((h i).remainder (hr.on i) n).bound hz).mono (by price [hn])
  exact (he.add ((iter n).cyan hz)).congr fun _ => sub_add_cancel _ _

theorem mom (h : Tint d s p f) (good : d.Good) (j) :
    Tint d s (p-d.Q-d.h) (fun i z => dp (f i) z j) :=
  (h.dif good (good.width.sp j)).mono (by price [good.vWidth_le j, good.fees])

end Tint

/- A family of regular ladders. -/

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def batch (d : Slit) (I : Finset σ) (a : ι → Finset σ → Note) (i : ι) : Ladder σ :=
  ⟨d, I, a i⟩

structure Tinted (d : Slit) (s : Swatch ι) (I : Finset σ)
    (a : ι → Finset σ → Note) : Prop where
  good : d.Good
  size : Fintype.card σ = 24
  vel {S} : Mid S → ∀ j, Tint d s (-d.N-d.h) (fun i z => (a i S).vel z.1 j)
  H {S} : Mid S → Tint d s (-d.N-d.h) (fun i => (a i S).H)
  key {S} : Mid S → S ≠ I → S ≠ Iᶜ →
    Tint d s (d.N-d.h) (fun i => d.key (a i S))

namespace Tinted

variable {I S J : Finset σ} {a : ι → Finset σ → Note}
variable [ArcTheory] (h : Tinted d s I a)
include h

theorem tx (hs : Mid S) (hf : Tint d s p f) (j) :
    Tint d s (p-d.N-d.h) (fun i z => (a i S).tx (f i) z j) :=
  Tint.add
    ((hf.dif h.good (h.good.width.sx j)).mono (by price [h.good.fees, h.good.xWidth_le j]))
    (((h.vel hs j).mul hf).mono (by price []))

theorem pair (hs : Mid S) (hj : Mid J) (hf : Tint d s p f) :
    Tint d s (p - 3*(d.N+d.Q)) (fun i => (a i S).pair (a i J) (f i)) := by
  unfold Note.pair
  refine Tint.sum fun j _ => Tint.sub ?_ ?_
  · exact (((h.H hs).mom h.good j).mul (h.tx hj hf j)).mono (by price [h.good.fees])
  · exact ((h.tx hs (h.H hs) j).mul (hf.mom h.good j)).mono (by price [h.good.fees])

def bill (d : Slit) (S : Finset σ) : ℝ := -3*(d.N+d.Q) * S.card

omit [ArcTheory] in
theorem bill_sub (e : J ⊂ S) : bill d S ≤ bill d J - 3*(d.N+d.Q) := by
  have hcard : (J.card:ℝ) + 1 ≤ S.card := by exact_mod_cast Finset.card_lt_card e
  unfold bill
  exact (mul_le_mul_of_nonpos_left hcard (by price [h.good.fees])).trans (by price [])

open Ladder

theorem bias_aux
    (ih : ∀ J, J ⊂ S → Mid J → ∀ n,
      Tint d s (bill d J) (fun i => (batch d I a i).gen false J n)) (n) :
    Tint d s (bill d S) (fun i => (batch d I a i).bias false S n) := by
  unfold bias Ladder.sum
  refine Tint.sum fun J hj => ?_
  obtain ⟨_, e, jm, km⟩ := cut hj
  exact (h.pair jm km (Tint.delta (ih _ e km) n)).mono (h.bill_sub e)

theorem gen (hs : Mid S) :
    ∀ n, Tint d s (bill d S) (fun i => (batch d I a i).gen false S n) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro n
    by_cases ht : S = I ∨ S = Iᶜ
    · simp_rw [dead_gen (l := batch d I a _) ht]
      exact .zero
    simp_rw [regular_gen (l := batch d I a _) ht]
    have er : bill d S ≤ -d.N-d.h := by
      apply (h.bill_sub (Finset.empty_ssubset.mpr hs.1)).trans
      rw [bill, Finset.card_empty, Nat.cast_zero]
      price [h.good.fees]
    have src : Tint d s (bill d S) (fun i => (batch d I a i).source false S n) :=
      ((h.H hs).mono er |>.pulse n).add (h.bias_aux ih n)
    obtain ⟨h1, h2⟩ := not_or.mp ht
    exact (src.solve (h.key hs h1 h2) h.good
      (by rw [gain]; price [h.good.fees])).mono (by price [h.good.fees])

theorem output : Tint d s (-d.fee) (fun i => (batch d I a i).output false) := by
  unfold Ladder.output
  refine Tint.sum fun n _ => ?_
  refine ((Tint.const (.const (weight_price n))).mul
    (h.bias_aux (fun _ _ hs => h.gen hs) (S := univ) n)).mono ?_
  rw [bill, Finset.card_univ, h.size, fee]
  price [h.good.fees]

end Tinted

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pole
