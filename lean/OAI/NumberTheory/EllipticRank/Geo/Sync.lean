module

public import OAI.NumberTheory.EllipticRank.Geo.Rainbow
public import OAI.NumberTheory.EllipticRank.SAM.Sync

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

namespace Console

variable {p : ★(Stage)} {V : C.Obj} (a : Console p V)

open scoped SAM

/-- A legalized union bound via averaging rather than external bad sets. -/
private theorem shared {I J : NSA.Obj.{0}} [G.Small I] [Testable J] [Nonempty J]
    (f : J → I → G.R) (c : G.R) (h : ∀ i, (ravg fun j => f j i) ≤ c)
    (nn : ∀ j i, 0 ≤ f j i) (lf : Legal f := by legal) :
    ∃ j, ∀ i, f j i ≤ G.res (hcard I) * c := by
  cases isEmpty_or_nonempty I
  · exact ⟨Classical.arbitrary _,isEmptyElim⟩
  have : Testable I := Scale.Small.testable G _
  obtain ⟨j,m⟩ := (show Legal (fun j => ravg (f j)) from by legal).exists_min
  have e : ravg (f j) ≤ c :=
    calc
      _ = ravg (fun _ : J => ravg (f j)) := (ravg_const _).symm
      _ ≤ ravg (fun j => ravg (f j)) := ravg_mono (by legal) (by legal) m
      _ ≤ c := by
        rw [SAM.ravg_swap _]
        exact (ravg_mono (by legal) (by legal) h).trans_eq (ravg_const _)
  refine ⟨j, fun i => (Scale.single_le_sum (by legal) (nn j) i).trans ?_⟩
  rw [SAM.sum_eq_mul_ravg _]
  exact mul_le_mul_of_nonneg_left e (by rtrop only [G.small_mod I])

/-- Kernel length on head. -/
def loss (r : Stories p) (f : Steps p) := (a.head f ⊓ (a.run r f).ker).dim

@[legal] theorem legal_loss : Legal a.loss := by unfold loss head; legal

variable [track : Track p G]
open scoped Track SAM.Clock

/-- Own-slice loss controls expected loss after synchronization. -/
private theorem mean_loss (r : Stories p) (f : Steps p)
    (h : a.loss (oneSlice r f) f ≤ gap p G 25) :
    (ravg fun z : ((meter p G).Time ×ᵢ (meter p G).Time) => a.loss (rainbow r (ifst z) (isnd z)) f) ≤ gap p G 24 := by
  have : Testable (meter p G).Time := Scale.Small.testable G _
  have b := SAM.synchrony (meter p G) C a.beat a.beat (num p)
    (fun j => a.run (oneSlice r j) f) (a.head f)
    num_inj num_rate (by legal)
    (fun _ => a.run_lock _ _)
    (a.wave_stable (P:=front f) (by standardize; exact f.rotates_head))
    (by rtrop only [a.length,(a.head f).dim_nonneg,(a.head f).dim_le]) f
  have img (r) : ((a.run r f).image (a.head f)).dim = (a.head f).dim - a.loss r f :=
    eq_sub_of_add_eq' ((a.run r f).dim_inf_ker_add_image _)
  rw [SAM.ravg_pair' _] at b
  simp_rw [← a.rainbow_run,img] at b
  rw [ravg_sub (by legal) (by legal),ravg_const] at b
  rtrop only [b,h,Track.link p G]

variable [(meter p G).Fast]

include a in
private theorem menu (s : SAM.Sampling (meter p G) V) (h : SAM.Port (meter p G) V)
    (k : ℕ) (n : ℕˢ) [G.Small (HFin n)] (e : n = (meter p G).q ^ k) :
    ∃ M : SAM.Menu (Axes p) (Tests p) n, M.Solves V (meter p G) (reso p) (gap p G 50) := by
  subst n
  refine s h (by rtrop only [a.length]) _ _
    (by simpa only [Axes,hcard_hFin] using Track.bands_dyadic p)
    (by simpa only [Tests,hcard_hFin] using Track.tests_dyadic p)
    ?_ ?_ _ ?_ ?_ _ ?_ ?_ k
  · rw [Axes,hcard_hFin]; trop only [Track.link p G]
  · rw [Tests,hcard_hFin]; trop only [Track.link p G]
  · trop only [Track.link p G]
  · trop only [Track.link p G]
  · rtrop only [Track.link p G]
  · rtrop only [Track.link p G]

/-- One recipe with small loss on head in every step. This uses
the forbidden expansion property `Port` to activate Sampling. -/
theorem synthesize (s : SAM.Sampling (meter p G) V) (h : SAM.Port (meter p G) V) :
    ∃ r : Stories p, ∀ f, a.loss r f ≤ gap p G 19 := by
  obtain ⟨M,m⟩ := a.menu s h _ (Rows p) (Track.rows_pow p G)
  obtain ⟨t,b⟩ := a.select m
  have b' (f) : a.loss (oneSlice (tapestry t) f) f ≤ gap p G 25 := by
    rw [loss,a.diagonal]; exact b f
  have : Testable (meter p G).Time := Scale.Small.testable G _
  obtain ⟨z,q⟩ := shared
    (fun z : (meter p G).Time ×ᵢ (meter p G).Time =>
      a.loss (rainbow (tapestry t) (ifst z) (isnd z)))
    (gap p G 24) (fun f => a.mean_loss _ f (b' f)) (fun _ _ => Sub.dim_nonneg _)
  exact ⟨_,fun f => (q f).trans (by rtrop only [Track.link p G])⟩

end Console
end OAI.NumberTheory.EllipticRank.Geo
