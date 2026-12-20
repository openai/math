module

public import OAI.NumberTheory.EllipticRank.Geo.Halt
public import OAI.NumberTheory.EllipticRank.Geo.Trail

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

open FW Hue

private theorem escort {P Q R : Window p} (e : ★(∀ i, P i → ¬ Q i → R i)) :
    a.view P ⊓ (a.proj Q).ker ≤ a.view R := by
  rw [← a.view_not (Q:=★(fun i => ¬ Q i)) (by standardize; intro; rfl),
    ← a.view_inf (R:=★(fun i => P i ∧ ¬ Q i)) (by standardize; intro; rfl)]
  apply a.view_mono
  standardize with e; exact fun i h => e i h.1 h.2

@[internal] def trail (f : Steps p) : Window p := ★(f.tail)

abbrev Trials (p : ★(Stage)) := HFin ★(p.n^130)

@[internal] def sling {s : Scene p} (hr : s.Pending ★(red)) (i : Trials p) (k : ℕˢ) :
    Ferries p :=
  ★(Step.toss ⟨s,red,hr⟩ (by exact nofun : red ≠ blue) i k)

variable [Track p G]

/-- FW pack for red step: clip onto tail (so clip misses little
of step kernel); switches pack into state while intertwining
along blue chain. -/
def supply {r} (h : a.Running r) (s : Scene p) (hr : s.Pending ★(red))
    (hb : ★(s.n blue = 0)) : Pack (a.avatar r) s where
  toss i k := a.liftS (sling hr i k)
  read i := a.backS (sling hr i 0)
  clip := a.proj (trail (move hr))
  legal_toss := by legal
  keeps i := by
    apply le_trans (Hom.image_le_range ..)
    apply a.lift_range
    standardize; exact Step.toss_dst ⟨s,red,hr⟩ _ i
  recover i := a.back_lift _ (by standardize; exact Step.toss_src ..)
  separates i j ne := by
    apply a.separates
    standardize with ne
    exact fun x hx hz => ne (Step.toss_unique _ _ _ _ x hx hz)
  miss := by
    change (a.store s ⊓ (a.march r s _).ker ⊓ _).dim ≤ toll p G
    rw [a.march_eq r _ _ hr]
    refine le_trans (Sub.dim_mono ?_) (Running.single a h (move hr))
    refine le_inf ?_ (inf_le_left.trans inf_le_right)
    refine le_trans (inf_le_inf_right _ inf_le_left) ?_
    apply a.escort
    standardize; exact Step.no_tail ⟨s,red,hr⟩
  natural i k hk := by
    have next : (s.push ★(blue) k).Pending ★(blue) := by
      standardize with hk hb
      rw [Board.push_on,hb,zero_add]
      exact (min_le_left ..).trans_lt hk
    intro f
    have eq : f = a.run r (move next) := a.march_eq r _ _ next
    rw [eq]
    apply a.swap
    standardize
    refine ⟨Recipe.gate ..,Recipe.gate ..,Switch.scalar _,Switch.scalar _,?_⟩
    apply Step.toss_natural <;> rfl

end Console
end OAI.NumberTheory.EllipticRank.Geo
