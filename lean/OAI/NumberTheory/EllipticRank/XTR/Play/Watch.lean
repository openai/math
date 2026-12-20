module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Melt
public import OAI.NumberTheory.EllipticRank.XTR.Play.Act

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Tally Gain

theorem singleton_avg {f g : Bank → G.R} (lf : Legal f) (lg : Legal g) (i)
    (m : f i ≼ₐ[jGoal G] 1) (n : g i ≼ₐ[jGoal G] 1)
    (h : ∀ j, j ≠ i → f j =ₐ[jGoal G] g j) :
    ravg f =ₐ[jGoal G] ravg g := by
  classical
  have k : ravg f - ravg g =ₐ[jGoal G]
      ravg (fun j => if i = j then f i - g i else 0) := by
    focus_sum
    intro j; split_ifs with b
    · subst j; trop
    · trop [h j (Ne.symm b)]
  conv_rhs at k => rw [Deck.bank_avg _ (by legal), Scale.sum_spike]
  rtrop

@[internal] def switch {I : NSA.Obj.{0}} (u v : I) : HPerm I := by
  classical
  exact ★(Equiv.swap u v)

variable {I : NSA.Obj.{0}}

@[simp] theorem switch_left (u v : I) : switch u v u = v := by
  standardize
  classical
  exact Equiv.swap_apply_left ..

theorem switch_other {w u v : I} (a : w ≠ u) (b : w ≠ v) : switch u v w = w := by
  standardize with a b
  classical
  exact Equiv.swap_apply_of_ne_of_ne a b

namespace Deck

variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
variable {d : Deck (room Ω pos)}

theorem Even.wind (e : d.Even) (u v w : Pairing) (s)
    (a : w ≠ u) (b : w ≠ v) :
    (d.Wind u s).pair (d.Wind w s) =ₐ[peak G] (d.Wind v s).pair (d.Wind w s) := by
  obtain ⟨g,move⟩ := e (switch v u)
  have mu := (move v).Wind s
  rw [switch_left] at mu
  have mw := (move w).Wind s
  rw [switch_other b a] at mw
  rw [←Ray.pull_pair g]
  exact mu.pair mw (pull_mild (d.Wind_beam ..).fst.mild _) (pull_mild (d.Wind_beam ..).fst.mild _)

theorem First.wind_pair (h : d.First) (u v s) :
    (d.Wind u s).pair (d.Wind v s) ≼ₐ[jGoal G] 1 := by
  rtrop only [(d.Wind u s).cs (d.Wind v s),d.wind_energy u s,d.wind_energy v s,
    h.mild u s,h.mild v s]

theorem First.vane (h : d.First) (p : d.Plays) (e : d.Even) (b c s) :
    d.Vane b s ≈ᵣ[jGoal G] d.Vane c s := by
  have test (w) :
      (d.Vane b s).pair (d.Wind w s) =ₐ[jGoal G] (d.Vane c s).pair (d.Wind w s) := by
    have z := (d.Wind_beam w s).fst
    have avg : ravg (fun i => (d.Wind (ipair b i) s).pair (d.Wind w s)) =ₐ[jGoal G]
        ravg (fun i => (d.Wind (ipair c i) s).pair (d.Wind w s)) := by
      refine singleton_avg (by legal) (by legal) (isnd w) (h.wind_pair ..) (h.wind_pair ..) ?_
      intro i ne
      have x (u : Bit) : w ≠ ipair u i := by
        intro eq; apply ne; rw [eq]; simp
      rtrop only [e.wind _ _ _ s (x b) (x c)]
    rtrop only [avg,p.V_pair b s z,p.V_pair c s z]
  have dual (a : Bit) :
      (d.Vane a s).pair (d.Vane b s) =ₐ[jGoal G] (d.Vane a s).pair (d.Vane c s) := by
    have avg : ravg (fun i => (d.Wind (ipair a i) s).pair (d.Vane b s)) =ₐ[jGoal G]
        ravg (fun i => (d.Wind (ipair a i) s).pair (d.Vane c s)) := by
      focus_sum; intro i
      rw [Ray.pair_comm,Ray.pair_comm _ (d.Vane c s)]
      exact test _
    rtrop only [avg,p.V_pair a s (d.Vane_beam b s).fst,p.V_pair a s (d.Vane_beam c s).fst]
  rw [Ray.Near,Ray.d2_formula]
  unfold Ray.energy; trop only [dual b,dual c,(d.Vane b s).pair_comm (d.Vane c s)]

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
