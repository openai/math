module
public import OAI.NumberTheory.EllipticRank.Oscillator.Stove.Bend
public import OAI.NumberTheory.EllipticRank.Oscillator.Cube.Slope

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

namespace Stove
open Arena.Pt

variable {A : Arena topS} {V : A.Obj} {I : Obj.{0}}

theorem drift
    (f : Peg I → topS.R) (lf : Legal f) {b s : topS.R} (hs : 0 ≤ s)
    (base : ∀ p, ¬ hot p → f p ≤ b)
    (step : ∀ p, hot p → f p ≤ max (f (west p)) (f (east p)) + s)
    (p) : f p ≤ b + topS.res short * s := by
  obtain ⟨i,u,rfl⟩ : ∃ i u, p = ipair i u := by standardize; exact ⟨p.1,p.2,rfl⟩
  refine Fork.drift short_full (fun v => f (ipair i v)) (by legal) hs ?_ ?_ u
  · intro v e; exact base _ (by simp [hot,spot,e])
  · intro v e
    simpa only [west,east,spot,ifst_ipair,isnd_ipair] using
      step (ipair i v) (by simpa only [hot,spot,isnd_ipair])

variable [Compact I] [Oven V]
variable {x : Peg I → V.Pt} {f : I → ℕˢ → V.Pt} {z : V.Pt} {ε : topS.R}

theorem Fit.watch (k : Fit f x ε) (lf : Legal f) (h : Close z f) (he : ε ≤ 1)
    (p : Peg I) :
    (x p).d (map f p) ≤ (cQ 945)⁻¹ := by
  have : Nonempty (Peg I) := ⟨p⟩
  have lx : Legal x := k.legal
  have : Legal (fun q => (x q).d z) := by legal
  obtain ⟨r,l⟩ := this.exists_max
  let R := max 1 ((x r).d z)

  have pr : 1 ≤ R := le_max_left ..
  have span q : (x q).d z ≤ R := (l q).trans (le_max_right ..)
  have pos : 0 < cQ 949 := by rtrop
  have e q : (x q).d (map f q) ≤ 0 + topS.res short * (R / cQ 949) := by
    refine drift (fun t => (x t).d (map f t)) (by legal) (by cash) ?_ ?_ q
    · intro t b
      rw [k.fixed _ b,(map_frame lf).fixed _ b,d_self]
    · intro t b
      refine (d_triangle _ (bisect x t) _).trans ?_
      rw [add_comm,map_step lf t b]
      exact add_le_add
        (le_trans (d_seg_diag _ _ _ _ (by cash) (by cash)) (by cash))
        (k.residual he span pr b)
  have bound : R ≤ cQ 939 := by
    have s := le_trans (d_triangle (x r) (map f r) z)
      (add_le_add (e r) (h.map_bound lf r))
    rtrop only [s,show R = max 1 ((x r).d z) from rfl]
  rtrop only [bound,pr,e p]
