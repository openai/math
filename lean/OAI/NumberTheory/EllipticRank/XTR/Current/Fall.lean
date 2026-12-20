module
public import OAI.NumberTheory.EllipticRank.XTR.Current.Energy
public import OAI.NumberTheory.EllipticRank.XTR.Current.Cycle

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM

variable {n : ℕˢ} {I J : NSA.Obj.{0}} [Nonempty I] [Nonempty J]
variable [Testable I] [Testable J] [Testable (Draw n J)] [Testable (Toss n)]

/-- Midpoint gossip schedule. Randomness through `Draw`, using only
earlier draws in the current state; each step gossips with a new generator. -/
structure Trail (g : Net I J) (X : I → V.Flag) (ε : G.R)
    (Y : ℕˢ → Draw n J → I → V.Flag) : Prop where
  dim : V.dim = 1
  lx : Legal X
  ly : Legal Y
  unit : ∀ t x i, (Y t x i).Within 0 1
  wipe (t x) : Y t (wipe t x) = Y t x
  start (x) : Y 0 x = X
  step (t) (l : t < n) (x i) : (Y (t+1) x i).d
      ((Y t x i).mid (Y t x (g (peek t x) i))) ≤ ε

namespace Trail

variable {g : Net I J} {X : I → V.Flag} {ε : G.R} {Y : ℕˢ → Draw n J → I → V.Flag}
  (H : Trail g X ε Y)

omit [Nonempty I] [Testable J] [Testable (Toss n)] in
theorem install (dim : V.dim = 1) (go : Gossip V) (hn : n ≤ iterCap) (g : Net I J)
    (lx : Legal X) (wx : ∀ i, (X i).Within 0 1) (p : 0 < ε) :
    ∃ Y : ℕˢ → Draw n J → I → V.Flag, Trail g X ε Y := by
  obtain ⟨Z,lz,wz,z0,m,s⟩ := route go hn
    (fun t (z : Draw n J ×ᵢ I) => ipair (Current.wipe t (ifst z)) (isnd z))
    (fun _ z => z) (fun t z => ipair (ifst z) (g (peek t (ifst z)) (isnd z)))
    (fun z => X (isnd z)) (fun z => wx _) (by simp) p
  have e t x i : Z t (ipair (Current.wipe t x) i) = Z t (ipair x i) := by
    simpa using m t (ipair x i)
  refine ⟨fun t x i => Z t (ipair x i), dim, lx, by legal, fun _ _ _ => wz _ _,
    fun t x => funext (e t x), fun x => by funext; simp [z0], fun t l x i => ?_⟩
  have e' j : Z t (ipair (Current.wipe (t+1) x) j) = Z t (ipair x j) := by
    rw [← e, wipe_step,e]
  simpa [e'] using s t l (ipair x i)

include H

omit [Testable (Toss n)] in
theorem fall (t) (l : t < n) :
    ravg (fun x => variance (Y (t+1) x)) ≤
      ravg (fun x => variance (Y t x) - edge g (Y t x) / 2) + 4*ε := by
  have ly : Legal Y := H.ly
  have c : ravg (fun x => edge g (Y t x)) =
      ravg (fun x => cost (Y t x) (g (peek t x))) :=
    (refresh l (fun x j => cost (Y t x) (g j)) (by simp [H.wipe])).symm
  suffices ravg (fun x => variance (Y (t+1) x)) ≤
      ravg (fun x => variance (Y t x)) - ravg (fun x => edge g (Y t x)) / 2 + 4*ε from
    this.trans (by focus_sum; intro; exact le_rfl)
  rw [c]
  focus_sum; intro x
  exact variance_step H.dim (by legal) (by legal) (H.unit t x) (H.unit _ x) (H.step t l x)

omit [Nonempty I] [Testable J] [Testable (Draw n J)] in
theorem unfold_trail (m : G.Mod n) (w : V.Flag) (wx : w.Within 0 1)
    (x : Draw n J) (i : I) :
    e w (Y n x i) ≤ ravg (fun y => e w (X (walk g n x y i))) + G.res n * (2*ε) := by
  have ly : Legal Y := H.ly
  have lx : Legal X := H.lx
  have h := propagate m
    (f := fun t j => e w (Y t x j) - ravg (fun y => e w (X (walk g t x y j))))
    (a := 0) (r := 2*ε) (by simp [H.start]) ?_ n le_rfl i
  · linarith only [h]
  · intro t l j p hp
    rw [walk_mean g l x j (fun i => e w (X i))]
    have b := step_one H.dim (H.unit _ _ _) wx (H.step t l x j)
    simp only [← e_comm w] at b
    linarith only [b,hp j,hp (g (peek t x) j), e_nonneg (Y t x j) (Y t x (g (peek t x) j))]

theorem lag (m : G.Mod n) :
    variance X ≤ 4 * ravg (fun x => variance (Y n x)) +
      6 * (edge (power (n := n) g) X + G.res n * (2*ε)) := by
  have ly : Legal Y := H.ly
  have lx : Legal X := H.lx
  unfold edge
  simp only [power_eq]
  rw [ravg_pair _]
  simp only [ifst_ipair,isnd_ipair]
  focus_sum; intro x
  refine (variance_via lx (ly := by legal) (Y := Y n x)).trans ?_
  gcongr
  rw [ravg_swap (fun y i => (X i).d (X (walk g n x y i))^2)]
  focus_sum; intro i
  rw [e_comm]
  exact H.unfold_trail m _ (by rw [← H.start x]; exact H.unit _ _ _) _ _
