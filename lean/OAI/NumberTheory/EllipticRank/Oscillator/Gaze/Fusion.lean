module
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Fruit
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Crazing
public import OAI.NumberTheory.RankCircuits.Ramp.Blink
public import OAI.NumberTheory.RankCircuits.Crystal.Flyer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

open Arena.Pt

variable {A : Arena topS} {V : A.Obj} {E : EC.Env}

private theorem reflect (x : MVec) : annotate (-x) = -annotate x := by
  apply arr_ext; intro i; simp [annotate_val,notate_neg]

private theorem uireflect {X Y X' Y' : V.Pt} (h : Echo rakuS X Y X' Y') (w : X'.UI Y') :
    X.UI Y := by
  constructor
  · intro a p q
    rtrop [w.pos p q,h.tail (-a)]
  · intro a p q
    rtrop [w.neg p q,h.flip (-a)]

namespace Console

variable [Oven V] (c : Console E V) (e : Enamel E)
  {x : MVec} {g : Move} {d : HMatrix Marker Bit ℝ} {b : Tile}

theorem fruit_snap (h : ∀ j, |x j| ≤ U)
    (r : Realizes g (blockGL (dil x) d 1))
    (n : HardNear gS (physical g b) (blockGL (dil x) d 1)) :
    (c.fruit (dil (annotate x) * frame b)).Near rakuS ((c.urn e).shifted g b) := by
  rw [Pot.shifted,urn_fruit]
  refine c.fruit_link (by brief [terse_annotate h]) (by brief) (by brief) (by standardize; rfl)
    (by trop) (by trop) fun j => (crazing ..).trans ?_
  obtain ⟨z,t,k⟩ := blink E r n (stamp j) (by trop [stamp_bounds j]) (by trop [stamp_bounds j])
  exact ⟨z,by trop,k⟩

theorem urn_chimes (p : c.Placed) : (c.urn e).Chimes where
  turn {g F d} r t {b} n := by
    rw [Pot.shifted,urn_fruit,urn_fruit]
    refine c.fruit_link (by brief) (by brief) (by brief) (by standardize; rfl) (by trop) (by trop)
      fun j => ?_
    rw [← beacon_turn E t]
    exact blink E r n _ (by trop [stamp_bounds j]) (by trop [stamp_bounds j])
  resonates := by
    obtain ⟨f,place⟩ := p
    refine ⟨f,?_⟩
    intro x g d b h r n
    rw [c.urn_fruit]
    obtain ⟨k,m⟩ := c.scat (F:=frame b) (G:=dil (annotate x) * frame b) (by brief)
      (by brief [terse_annotate h])
    have echo := (Echo.near (.refl _) (c.fruit_snap e h r n) (by trop [m])).symm.trans
      (k.weaken (by trop))
    have law := place (x := -x) (fun j => by simpa using h j) b
    rw [reflect,neg_neg] at law
    constructor
    · rw [← f.sum_neg]; trop [echo.dsq,law.1]
    · intro l; exact uireflect echo (law.2 (by simpa using l))

theorem fuse (t : c.Tested) (p : c.Placed) : Glost c.toHorn := by
  obtain ⟨e,k⟩ := t
  exact ⟨c.urn e,c.urn_rays e,c.urn_sings e,c.urn_chimes e p,k⟩
