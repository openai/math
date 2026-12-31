module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Receiver
public import OAI.NumberTheory.Langlands.Rate
import OAI.NumberTheory.Langlands.EN.GeoBasic
public import OAI.NumberTheory.Langlands.EN.SwapBound

/-!
# Transfer of one compressed readout
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open EN Lab _root_.Filter

def cutRate (w : PosReal) : ℕ → PosReal
  | 0 => w
  | n+1 => ⟨(cutRate w n).val / 2, half_pos (cutRate w n).property⟩

lemma cutRate_add (w : PosReal) (n : ℕ) :
    cutRate w (n+1) + cutRate w (n+1) = cutRate w n :=
  Subtype.ext (add_halves _)

variable {I J Z : Type} {U : Ultrafilter I} {V : Ultrafilter J}
variable {K : LabelKit} {G : Geo K} {P : Pool G U}
variable {R : RateAtlas K} {A B : Lab finiteKit}

lemma Pool.split_rate [Split G] (sw : SwapBound G)
    (x : I → R.Family G (A.prod B))
    (hx : ∀ v, (P.pull (R v)).has (fun i => x i v)) (w : PosReal) :
    (P.pull (R w)).has (fun i => (split (x i w)).2) := by
  suffices (P.pull (R w)).has (fun i => splitProj (x i w)) from
    ((Pool.both ..).mp this).2
  exact P.splitSplice (swapBound_iff.mp sw) (fun n => R (cutRate w n))
    (fun n => R.splice G (cutRate_add w n))
    (fun n A => R.join (cutRate_add w n) A) (fun n _ z => R.repeated_joinState (cutRate_add w n) z z)
    (fun n i => x i (cutRate w n)) (fun _ => hx _) (fun _ i => (x i).coherence _)

namespace Receiver

def pull (S : Receiver.{0} P V Z) {L} (F : KitFun L K) :
    Receiver.{0} (P.pull F) V Z :=
  ⟨S.bridge.pull F, S.l, S.r⟩

def Heard (S : Receiver.{0} P V Z) {A : Lab K} (x : Z → State G A) (c : ℝ) : Prop :=
  S.bridge.Reach (x ∘ S.l) (x ∘ S.r) c

lemma pull_pass (S : Receiver.{0} P V Z) {L} (F : KitFun L K)
    {A : Lab L} (x : Z → State (G.pull F) A) :
    (S.pull F).Pass x ↔ S.Pass (fun z => repeated (x z)) :=
  S.bridge.pull_sends F (x ∘ S.l) (x ∘ S.r)

lemma pull_heard (S : Receiver.{0} P V Z) {L} (F : KitFun L K)
    {A : Lab L} (x : Z → State (G.pull F) A) (c : ℝ) :
    (S.pull F).Heard x c ↔ S.Heard (fun z => repeated (x z)) c :=
  S.bridge.pull_reach F (x ∘ S.l) (x ∘ S.r) c

/-- Data at one rate, but appealing to coherently heated transmitted inputs. -/
structure Spark (S : Receiver.{0} P V Z) (R : RateAtlas K)
    {B : Lab finiteKit} (w : PosReal) (y : Z → State (G.pull (R w)) B)
    (T C δ ε : ℝ) where
  A : Lab finiteKit
  x : ∀ v, Z → State (G.pull (R v)) (A.prod B)
  dir : ∀ v, Tits (State (G.pull (R v)) (A.prod B))
  anchor : State (G.pull (R w)) A
  fire (z : Z) : R.Family G (A.prod B)
  pass (v) : (S.pull (R v)).Pass (x v)
  eq (v z) : fire z v = (dir v).ray (x v z) (2*T)
  nominal : ℝ
  deficit (z) : nominal - (dir w).busemann 0 (x w z) ∈ Set.Icc 0 (δ+ε)
  activation (z) :
    dist (anchor ⊗ₑ (split (fire z w)).2) (fire z w)^2 ≤ C*T*(δ+ε)
  error (z) : dist (y z) (split (fire z w)).2 ≤ ε

namespace Spark

variable {S : Receiver.{0} P V Z} {w : PosReal} {y : Z → State (G.pull (R w)) B}
variable {T C δ ε : ℝ}
variable (s : S.Spark R w y T C δ ε)

lemma error_sq (z : Z) :
    dist (s.anchor ⊗ₑ y z) (s.fire z w)^2 ≤ 2 * (C*T*(δ+ε) + ε^2) := by
  have h := sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg) |>.mpr
    (dist_triangle (s.anchor ⊗ₑ y z) (s.anchor ⊗ₑ (split (s.fire z w)).2) (s.fire z w))
  have h2 : ∀ a b : ℝ, (a+b)^2 ≤ 2*(a^2+b^2) := by intro a b; linarith only [sq_nonneg (a-b)]
  have h3 := h.trans (h2 _ _)
  rw [dist_tens_sq, dist_self, zero_pow (by decide), zero_add] at h3
  apply h3.trans
  rw [add_comm (C*T*_)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (pow_le_pow_left₀ dist_nonneg (s.error z) _) (s.activation z))
    (by norm_num)

def trial (s : S.Spark R w y T C δ ε) : (S.bridge.pull (R w)).ReadTrial (y ∘ S.l) (y ∘ S.r) T C δ ε where
  aux := s.A
  anchor := s.anchor
  ξ := s.dir w
  gx := s.x w ∘ S.l
  gy := s.x w ∘ S.r
  K0 := s.nominal
  sends := s.pass w
  upper := .of_forall fun _ => sub_nonneg.mp (s.deficit _).1
  lower := .of_forall fun _ => (s.deficit _).2
  left := .of_forall fun i => by simpa only [s.eq, Function.comp_apply] using (s.error_sq (S.l i))
  right := .of_forall fun j => by simpa only [s.eq, Function.comp_apply] using (s.error_sq (S.r j))

lemma avail [Split G] (sw : SwapBound G) :
    (P.pull (R w)).has (fun i => (split (s.fire (S.l i) w)).2) :=
  Pool.split_rate sw (s.fire ∘ S.l)
    (fun v => by
      simp only [Function.comp_apply, s.eq]
      exact (s.pass v).has.ray _ _) w

lemma compressed [Split G] (sw : SwapBound G) (ht : 0 ≤ T)
    (h : ∀ ε : ℝ, 0 < ε → Nonempty (S.Spark R w y T C δ ε)) :
    (S.pull (R w)).Heard y (12 * (C+1) * T * δ) := by
  refine Bridge.reach_read ht ?_ (fun ε he => ⟨(h ε he).some.trial⟩)
  refine ((P.pull (R w)).shaded B).shade (fun ε he => ?_)
  obtain ⟨s⟩ := h ε he
  exact ⟨_, s.avail sw, .of_forall fun _ => s.error _⟩

end Spark
end Receiver
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
