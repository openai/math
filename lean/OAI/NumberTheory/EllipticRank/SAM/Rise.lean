module
public import OAI.NumberTheory.EllipticRank.SAM.Score
public import OAI.NumberTheory.EllipticRank.SAM.Temper
public import OAI.NumberTheory.EllipticRank.SAM.Supply
public import OAI.NumberTheory.EllipticRank.SAM.Embed

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open scoped Clock
open Barrier
variable {c : Clock G} {I D : NSA.Obj.{0}} {P : ℝˢ} {ε K : G.R}

/-- Phase payout invariant: trial draw and ray draw.
K is cost per unit of mean work in the shortfall bound. -/
structure Level (c : Clock G) (V : C.Obj) (I D : NSA.Obj.{0}) (P : ℝˢ) (ε K : G.R) where
  nn : 0 ≤ K
  mod : K ≼ₐ[c.d] 1
  T : Draw c (Play I D)
  R : Draw c (Ray I)
  B : ℝˢ
  room : Room c B
  pose (i) : Pose c P B (R.read i)
  bound {X Z : C.Obj} (r : Rig I D c X Z) {p h} :
    r.Laser P p h → Embeds X V →
    ∀ {F}, r.u.Oak F → r.mark T p F ≤ₐ[c.d] (h+ε) + K * r.effort R F

namespace Site
variable (s : Site c V)

theorem slim_trail {k : ℕˢ} (m : (k:ℝˢ) ≼ (c.q:ℝˢ)^3) : Slim c (Trail k s.J) :=
  (s.tiny.prod (tiny_bit c)).deck (by trop)

variable {A : NSA.Obj.{0}}

theorem slim_seed (a : Slim c A) : Slim c (Seed c.q s.I s.J A) :=
  s.slim.prod ((s.slim_trail (by trop)).prod a)

theorem test_split (a : Slim c A) : Testable (SplitDeck c.L s.J A) := by
  have b := (tiny_bit c).slim
  have t : Slim c (Ticket c.q s.J A) :=
    (b.prod b).prod ((s.slim_trail (by trop)).prod a)
  exact deck_test t (by trop)

end Site

namespace Level

variable (l : Level c V I D P ε K)
variable (s : Site c V) (g : s.I ⟶ᵢ l.R.U) {n : ℕˢ}
local notation "Zed" => Seed c.q s.I s.J (Coeff c n)

/-- Merge rays sampled along walk. Mean fee negligible at each position. -/
private theorem horizon (ok : OK c P) (e : Enough c l.B n)
    [Testable (Trail c.q s.J)]
    [Testable (Coeff c n)] [Nonempty (Coeff c n)] :
    ∃ w : Zed ⟶ᵢ Ray I,
      (∀ z, Pose c P (bigger c n l.B) (w z)) ∧
      ∀ {X Z : C.Obj} (r : Rig I D c X Z) {p h}, r.Laser P p h →
      ∀ {F : X.Flag}, F.Within 0 1 → ∀ i : HFin c.q,
        ravg (fun z =>
          r.fee (l.R.read (g (vertex s.p (hval i) z))) (r.spin (w z) F)) ≤ₐ[c.d] 0 := by
  obtain ⟨D,eD⟩ : ∃ D : s.I ⟶ᵢ Trail c.q s.J ⟶ᵢ Rays c I, ∀ x y i,
      D x y i = l.R.read (g (walk s.p y (hval i) x)) := by
    standardize; exact ⟨_,fun _ _ _ => rfl⟩
  have pose x y i : Pose c P l.B (D x y i) := by rw [eD]; exact l.pose _
  obtain ⟨w,ew⟩ : ∃ w : Zed ⟶ᵢ Ray I, ∀ z,
      w z = merge (D (ifst z) (ifst (isnd z))) (isnd (isnd z)) := by
    standardize; exact ⟨_,fun _ => rfl⟩
  refine ⟨w,fun z => by rw [ew]; exact merge_pose (pose _ _) _, ?_⟩
  intro X Z r p h L F f i
  rw [ravg_pair _]
  focus_sum; intro x; rw [ravg_pair _]; focus_sum; intro y

  simp only [vertex_walk,ew,ifst_ipair,isnd_ipair,←eD]
  exact temper ok L l.room e (D x y) (pose x y) i f

include l

/-- Merge (`horizon`). Twist (`push`) then `transfer` (on merge seeds,
starting at return flags), winning a factor on K. -/
theorem next [c.Fast] (ok : OK c P) (supply : Supply c V) :
    Nonempty (Level c V I D P ε (factor c * K)) := by
  obtain ⟨n,e⟩ := l.room.enough
  obtain ⟨s,g,bal⟩ := supply l.R.slim
  have room := l.room.bigger e.mod
  have := e.slim.testable
  have := e.slim.ne
  have := (s.slim_trail (k:=c.q) (by trop)).testable
  have := s.test_split e.slim
  obtain ⟨w,pose,diag⟩ := horizon l s g ok e
  let R : Draw c (Ray I) := ⟨_,s.slim_seed e.slim,w⟩
  obtain ⟨T,hT⟩ := push (C:=C) l.T R ok.mod room pose
  refine ⟨⟨?_,?_,T,R,_,room,pose,?_⟩⟩
  · exact mul_nonneg (factor_props c).1.le l.nn
  · trop only [(factor_props c).2.1,l.mod]
  intro X Z r p h L embed F oak
  apply (hT r L oak).trans
  have safe z := L.spin_oak (pose z) room oak
  have : Testable (Trail ((2 : ℕˢ)^c.L) s.J) := inferInstanceAs (Testable (Trail c.q s.J))
  refine transfer s.p (s.expands.base embed) (L.vol ok.mod)
    (fun z => r.spin (w z) F) (by legal) (fun z => (safe z).within)
    (r.mark l.T p) (r.legal_mark _ _) (L.mark_elastic ok.mod _)
    (fun i => r.work (l.R.read (g i))) (fun i => r.fee (l.R.read (g i)))
    (by legal) (by legal) (fun i => L.fee_elastic ok.mod l.room (l.pose (g i)))
    (diag r L oak.within) (fun i => (r.axis _).weak)
    (h+ε) K l.nn l.mod ?_ F

  intro Y hY holds
  rw [bal.reindex (fun i => r.work (l.R.read i) Y)]
  exact l.bound r L embed ⟨hY,fun a => holds _ (fun z => (safe z).via a)⟩

end Level
end OAI.NumberTheory.EllipticRank.SAM
