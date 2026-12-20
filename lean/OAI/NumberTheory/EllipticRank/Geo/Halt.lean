module

public import OAI.NumberTheory.EllipticRank.Geo.Haze
public import OAI.NumberTheory.EllipticRank.Geo.Sync

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

namespace Console

variable {p : ★(Stage)} {V : C.Obj} (a : Console p V)

open FW

/-- Uniform head-kernel target for common recipe. -/
def Running (r : Stories p) := ∀ f, a.loss r f ≤ gap p G 19

def toll (p : ★(Stage)) (G : Scale) := G.res (mist p) / (G.res (Nbar p))^200

variable [track : Track p G]
open scoped Track SAM.Clock

theorem Running.allowance {r} (h : a.Running r) (f : Steps p) :
    a.loss r f + gap p G 30 ≤ toll p G := by
  unfold toll
  refine (add_le_add_left (h f) _).trans ?_
  rtrop only [Track.link p G]

theorem Running.single {r} (h : a.Running r) (f : Steps p) :
    a.loss r f ≤ toll p G :=
  le_trans (le_add_of_nonneg_right (by rtrop only [Track.link p G]))
    (Running.allowance a h f)

private theorem head_count (s : Scene p) (i : Color) (hi : s.Pending i) :
    (a.store (s.push i 1)).dim ≤ (a.head (move hi)).dim + gap p G 30 := by
  let m : Masks p := ★[f := move hi](f.head)
  have e : weight (stageMask (s.push i 1)) ≤ weight m + 1/(Abar p)^30 := by
    unfold m
    standardize; exact Step.head_stake ⟨s,i,hi⟩
  have one : gap p G 30 = G.res (1/(Abar p)^30) := by
    rw [gap,Scale.res_div,Scale.res_one,Scale.res_pow] <;> trop only [Track.link p G]
  rw [a.store_size,head,a.view_dim m (by unfold m; standardize; rfl),one,
    ← Scale.res_add,Scale.res_le_iff] <;> trop only [Track.link p G,e]

/-- Shortfall bound: head has nearly enough length already. -/
theorem short {r} (h : a.Running r) (s : Scene p) (i : Color) (hi : s.Pending i) :
    (a.store (s.push i 1)).dim - ((a.march r s i).image (a.store s)).dim ≤ toll p G := by
  let f := move hi
  have sub : a.head f ≤ a.store s := by
    unfold f
    apply a.view_mono
    standardize; exact fun _ h => ⟨h.1,h.2.1⟩
  have sm := Sub.dim_mono ((a.run r f).image_mono sub)
  have rk : a.loss r f + ((a.run r f).image (a.head f)).dim = (a.head f).dim :=
    Hom.dim_inf_ker_add_image ..
  rw [a.march_eq r _ _ hi]
  refine le_trans ?_ (Running.allowance a h f)
  linarith only [a.head_count s i hi,rk,sm]

end Console
end OAI.NumberTheory.EllipticRank.Geo
