module
public import OAI.NumberTheory.EllipticRank.Oscillator.Track.Pitch

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Track

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

@[internal] def bands (x : MVec) : Line := opack fun j => snap (x j)

theorem bands_val (x : MVec) (j) : bands x j = snap (x j) := by standardize; rfl

variable (c : Console E V)

/-- Playback used for the vector response. -/
def run (H : Shape) (x : MVec) := c.rise (peal (bands x) H)

variable [Oven V]

@[legal] theorem legal_run (H : Shape) : Legal (run c H) := by
  let k := opack fun x => peal (E:=E) (bands x) H
  have e : run c H = fun x => c.rise (k x) := by
    funext x
    rw [run,show k x = peal (bands x) H by standardize; rfl]
  rw [e]; legal

open Tune
variable {c} {H : Shape} {x : MVec} {p : Profile}

namespace Melody

private theorem bands_step {k : ℕˢ} {j : Marker} (e : hval j = k) (x : MVec) :
    bands (first x k) j = snap 0 ∧ bands (first x (k+1)) j = snap (x j) ∧
    ∀ l, l ≠ j → bands (first x k) l = bands (first x (k+1)) l := by
  obtain ⟨a,b,r⟩ := first_step x e
  simp only [bands_val,a,b]
  exact ⟨trivial,trivial,fun l ne => by rw [r l ne]⟩

variable (r : Melody c p) (k : Book c) (h : Briefly H) (b : ∀ j, |x j| ≤ U)
include r k h b

/-- Summed response. -/
theorem vector :
    ((run c H 0).d (run c H x)).val ^ 2 =ₐ[Q 790] p.sum x := by
  have step (i : ℕˢ) (t : i < markerCount) :
      ((run c H 0).d (run c H (first x (i+1))) ^ 2).val -
        ((run c H 0).d (run c H (first x i)) ^ 2).val =ₐ[(QS 790).v]
      total x p.sq (i+1) - total x p.sq i := by
    obtain ⟨j,e⟩ := marker_at t
    obtain ⟨z,y,w⟩ := bands_step e x
    have s := k.peal_increment j h w (Z:=bands 0) (by rw [z,bands_val]; simp)
    rw [z,y] at s
    rw [total_step x _ e]
    unfold sqd at s; unfold run
    rtrop [(r j (b j)).1]
  have s := march_approx (X:=fun i => (run c H 0).d (run c H (first x i)) ^ 2)
    (total x p.sq) (p:=QS 790) (n:=markerCount) (by trop) (by trop) (by legal)
    (by rw [first_zero,Arena.Pt.d_self,total_zero]; rtrop) step
  rw [first_all,profile_total] at s; rtrop

/-- With bounded ℓ¹ movement, UI via Bills at each step. -/
theorem ui (v : (hsum fun j => |x j|) ≼ 1) : (run c H 0).UI (run c H x) := by
  have f : total x Tune.fee markerCount ≼ 1 := by trop [fee_total x]
  have m (i : ℕˢ) : topS.Mod (total x Tune.fee i) := by trop [fee_bounds x i]
  suffices Bill (run c H (first x 0)) (run c H (first x markerCount))
      (topS.res (total x Tune.fee markerCount)).val by
    rw [first_zero, first_all] at this
    exact this.ui (by rtrop)
  refine march_bill (X:=fun i => run c H (first x i))
    (w:=fun i => topS.res (total x Tune.fee i))
    (by trop) (by legal) (topS.legal_res_of_mod (by legal) m)
    (by rw [total_zero,Scale.res_zero])
    (by rtrop [fee_lower x]) ?_
  intro i t
  obtain ⟨j,e⟩ := marker_at t
  obtain ⟨z,y,w⟩ := bands_step e x
  have ec := k.peal_echo j h w
  rw [z,y] at ec
  rw [← Scale.res_sub (m _) (m _),total_step x _ e, fee_eq]
  exact ⟨by rtrop [b j], ((r j (b j)).echo ec).2.weaken (by rtrop [b j])⟩
