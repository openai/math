module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Loupe
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Crew
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Law
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Chord

/-!
# Canonical Tate day law
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Studio ENV Filter Function
open Real (log exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {E : Point}
variable {p : ℕ} [Fact p.Prime] {X : Warp E.R (Paint K)} {T : ENV.Staff X Unit}
    {L : Shader p Unit} (O : Coat L T)

structure Budget (k : ℝ) : Prop where
  neg : L.n = 0
  active : ¬L.idle
  prime : 2 * log p ≤ k
  one : 1 ≤ k
  coat : O.c ≤ k
  time : O.c * log p * 2 ≤ k

theorem budget (neg : L.n = 0) (active : ¬L.idle) : ∀ᶠ k in atTop, Budget O k := by
  filter_upwards [eventually_ge_atTop (2 * log p),eventually_ge_atTop (1:ℝ),eventually_ge_atTop O.c,
    eventually_ge_atTop (O.c * log p * 2)] with k two h g l
  exact ⟨neg,active,two,h,g,l⟩

section
variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]

/-- Shared patch and width conclusions for a Tate site. -/
structure Coffee (q : Floor K) (S : Finset (Place ℚ)) (k : ℝ) : Prop
    extends Dawn ⟨p,X,T⟩ q k where
  safe : Armor.Safe p S
  crew : O.Crew (Shader.square ℚ p 1) S
  chord (m) : (X.F m).Chord
  silk (x) {c} : 0 ≤ c → ∀ m, ((T.patch x c 0).F m).Chord
  budget : Budget O k

end

lemma shift_plus {a b : ℝ} (h : a ≤ b) :
    L.Step a 0 b 0 := ⟨fun _ => h,fun _ => le_rfl⟩

variable {O} {k : ℝ} {x y : ℕ} {c a v : ℝ}

theorem Budget.price (b : Budget O k) (S) (f : Flint K)
    (n : x ≠ y) (_src : 0 ≤ a) (high : f.b < c) (lt : a < exp f.l * c)
    (pay : k*f.b ≤ v) :
    O.Price S x y f.e c 0 a 0 f.l f.h f.b (toll K S x v) :=
  Coat.Price.of_le n f.sash f.pos (.inr (.inl ⟨b.neg,high,lt⟩)) .left
    (toll_mono x ((mul_le_mul_of_nonneg_right b.coat f.pos.le).trans pay))

theorem radius_plus (active : ¬L.idle) (h : 0 ≤ c) : L.radius c 0 = c := by
  simp [Shader.radius,active,h]

theorem cost_plus (active : ¬L.idle) (h : 0 ≤ c) : O.cost c 0 1 = O.c * c := by
  simp [Coat.cost,Shader.cost,radius_plus active h]

theorem due_mono_plus (active : ¬L.idle) (pos : 0 < O.c) (x) (n : 0 ≤ a) (le : a ≤ c) (m) :
    O.due x a 0 m ≤ O.due x c 0 m := by
  apply (Local.timer p _).monotone'
  unfold Coat.cost Shader.cost
  rw [radius_plus active n,radius_plus active (n.trans le)]
  gcongr

variable {S : Finset (Place ℚ)}

open Local

lemma rat_mem (sf : Armor.Safe p S) : (rat p).toPlace ∈ S :=
  sf.prime _ (by erw [rat,FinPlace.p_ratEquiv_symm])

lemma timer_toll (sf : Armor.Safe p S) (x) {a b : ℝ}
    (le : a * log p ≤ b) (nn : 0 ≤ b) :
    timer p (tack K x) a ≤ toll K S x b := by
  rw [timer_apply,Spot.tick_apply,Spot.pin_top]
  apply tack_mono
  intro z
  by_cases h : z.rational = (rat p).toPlace
  · simp [h,Pixel.stamp_apply,rat_mem sf,le]
  · simp [h,Pixel.stamp_apply]
    split <;> simp [nn]

lemma Budget.pos (b : Budget O k) : 0 < k := zero_lt_one.trans_le b.one

lemma Budget.double (b : Budget O k) (n : 0 ≤ c) :
    O.cost c 0 1 * log p * 2 ≤ k*c := by
  rw [cost_plus b.active n, mul_right_comm _ c, mul_right_comm _ c]
  exact mul_le_mul_of_nonneg_right b.time n

lemma Budget.single (b : Budget O k) (n : 0 ≤ c) :
    O.cost c 0 1 * log p ≤ k*c := by
  linarith [b.double n,mul_nonneg b.pos.le n]

lemma Budget.includes (b : Budget O k) (sf : Armor.Safe p S) (pos : 0 < O.c)
    (x) (n : 0 ≤ a) (le : a ≤ c) :
    O.due x c 0 1 + O.due x a 0 1 ≤ toll K S x (k*c) := by
  refine (add_le_add le_rfl (due_mono_plus b.active pos x n le 1)).trans ?_
  rw [Coat.due, ← map_add]
  exact timer_toll sf x (by rw [add_mul, ← mul_two]; exact b.double (n.trans le))
    (mul_nonneg b.pos.le (n.trans le))


open Fabric

private lemma bun_kernel {R P : Type} [Ring R] [AddCommGroup P] [PartialOrder P]
    [IsOrderedAddMonoid P] {A B C : Fabric R P} {I J} (s : I ⊆ J)
    {r : A.Op B I 0} {t : B.Op A I 0} {f : B.Op C I 0} {g : C.Op B I 0}
    (rt : t.putL r = Op.id _ _) (fg : g.putL f = Op.id _ _) :
    ((t.putR g).cut s).putL ((f.putR r).cut s) = Op.id _ _ := by
  rw [← Op.cut_putL,Op.putR_zeroFee,Op.putR_zeroFee,Op.putL_assoc,
    ← Op.putL_assoc g,fg,Op.id_putL,rt,Op.cut,Op.restrict_id]

lemma bun (crew : O.Crew (Shader.square ℚ p 1) S) (y J m) :
    let D := (⟨p,X,T⟩ : Day K E)
    ((D.dim y J).op m).putL ((D.lamp y J).op m) = Op.id _ _ ∧
    ((D.lamp y J).op m).putL ((D.dim y J).op m) = Op.id _ _ := by
  let s := (X.powSpokes Unit).sp m
  constructor
  · refine bun_kernel (Set.empty_subset J) (s.pr_inl _ ()) ?_
    exact congrArg (fun f => (Warp.CoOp.op f m)) (crew.bare_light y)
  · refine bun_kernel (Set.empty_subset J) ?_ ?_
    · exact congrArg (fun f => (Warp.CoOp.op f m)) (crew.light_bare y)
    · change (s.inl ∅ ()).putL (s.pr ∅ ()) = _
      simpa using s.sum_inl_pr ∅

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
