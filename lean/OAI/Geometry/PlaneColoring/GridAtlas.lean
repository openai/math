module

public import OAI.Geometry.PlaneColoring.Grid.TilesGrid
public import OAI.Geometry.PlaneColoring.RegularCover

/-!
# The grid atlas

The atlas records an oriented triangle at each tricolor junction. Following a band
to its other end reverses the oriented pair of tiles. Diameter bounds on the grid
and marks at missing links let us split a closed cut cochain into a sum of closed
cochains of small support.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring

open Set Grid

namespace Atlas

structure Paving where
  δ : ℝ
  h : ℂ ≃ₜ ℂ
  Tile : Type
  label : Tile → Color
  tile : Grid.V → Tile

namespace Paving

variable (A : Paving)

def pos (v : V) : ℂ := A.h (pt v)

def Tri (f : Face) : Prop :=
  Function.Injective (fun i => A.label (A.tile (f.vert i)))

/-- Junctions: the tricolor triangles. -/
abbrev J := {f : Face // A.Tri f}

def corner (j : A.J) (i : Fin 3) := A.tile (j.1.vert i)

/-- Band darts: sides of junction triangles. -/
abbrev D := A.J × Fin 3

def src (d : A.D) := A.corner d.1 d.2
def tgt (d : A.D) := A.corner d.1 (d.2+1)

end Paving

structure Data extends Paving where
  Sys : Type
  sys : toPaving.J → Sys
  triple : Sys → Finset Color
  back : toPaving.D → toPaving.D
  Near : Tile → Tile → Prop
  Center : Tile → Prop

namespace Data

variable (A : Data)

/-- Through bands change the label triple. They give links of the skeleton. -/
def Through (d : A.D) : Prop :=
  A.triple (A.sys d.1) ≠ A.triple (A.sys (A.back d).1)

def Link (t u : A.Tile) : Prop :=
  ∃ d, A.Through d ∧ A.src d = t ∧ A.tgt d = u

/-- Tile incident to some through band. -/
def Active (t : A.Tile) : Prop := ∃ u, A.Link t u

def Occurs (S : A.Sys) (t : A.Tile) : Prop :=
  ∃ j, A.sys j = S ∧ ∃ i, A.corner j i = t

/-- Grid edge where the tiles differ and are *not* linked. -/
def Gap (v w : V) : Prop :=
  Adj v w ∧ A.tile v ≠ A.tile w ∧ ¬ A.Link (A.tile v) (A.tile w)

end Data

end Atlas

structure Atlas extends Atlas.Data where
  δ_pos : 0 < δ
  δ_small : δ < 1/100000
  h_radial (x) : ∃ t : ℝ, 0 < t ∧ h x = t • x
  mesh {x y} : dist x y ≤ 8 → dist (h x) (h y) < δ
  tile_surj : Function.Surjective tile
  /-- Tile fibers are connected subgraphs of the grid. -/
  tile_conn {v w} : tile v = tile w →
    Relation.ReflTransGen (fun x y => Adj x y ∧ tile x = tile y) v w
  tile_eq {v w} : Adj v w → label (tile v) = label (tile w) → tile v = tile w

  near_refl (t) : Near t t
  near_symm {t u} : Near t u → Near u t
  near_label {t u} : Near t u → label t = label u
  near_dist {v w} : Near (tile v) (tile w) →
    dist (toData.pos v) (toData.pos w) ≤ 1 + 5 * δ

  back_back (d) : back (back d) = d
  src_back (d) : toData.src (back d) = toData.tgt d

  sys_surj : Function.Surjective sys
  triple_spec (j) (a) : a ∈ triple (sys j) ↔ ∃ i, label (toData.corner j i) = a
  sys_back (d) : ¬ toData.Through d → sys (back d).1 = sys d.1
  sys_dist {j k} : sys j = sys k → ∀ i r,
    dist (toData.pos (j.1.vert i)) (toData.pos (k.1.vert r)) ≤ 1 + 5 * δ

  center_active {t} : Center t → toData.Active t
  center_near {t u} : Center t → Near t u → t = u
  center_link {t u} : Center t → toData.Link t u → ¬ Center u
  center_single {j i k} : Center (toData.corner j i) → sys j = sys k → j = k

  /-- Edge-Face Rule. For a mismatch in comparisons, this records the
  shared center; more information at centers comes with the sampling. -/
  compare {t u x y S} :
    toData.Link t u → toData.Occurs S x → toData.Occurs S y →
    toData.Active x → toData.Active y →
    label t = label x → label u = label y →
    Near t x → ¬ Near u y → Center t ∧ t = x
  /-- One-sided consistency even if there is no matching active tile
  on the other side. -/
  compare_left {t u x y S} :
    toData.Link t u → label u ∈ triple S →
    toData.Occurs S x → toData.Occurs S y →
    toData.Active x → toData.Active y →
    label t = label x → label t = label y →
    Near t x → Near t y

  /-- Marks split cuts with no through edge. Only values on gaps matter. -/
  Mark : Type
  mark : V → V → Mark
  pal : Mark → Finset Color
  mark_card (m) : (pal m).card ≤ 3
  mark_symm (v w) : mark v w = mark w v

  mark_triangle (f : Face) (i j) :
    toData.Gap (f.vert i) (f.vert (i+1)) →
    toData.Gap (f.vert j) (f.vert (j+1)) →
    mark (f.vert i) (f.vert (i+1)) = mark (f.vert j) (f.vert (j+1))
  mark_label {v w} : toData.Gap v w → label (tile v) ∈ pal (mark v w)
  mark_dist {v w v' w'} :
    toData.Gap v w → toData.Gap v' w' → mark v w = mark v' w' →
    dist (toData.pos v) (toData.pos v') ≤ 1 + 5 * δ

namespace Atlas
variable (A : Atlas)

theorem adj_dist {v w} (h : Adj v w) : dist (A.pos v) (A.pos w) < A.δ :=
  A.mesh ((dist_le_of_mem_box h.symm.pt_mem_box).trans (by norm_num))

theorem tile_dist {v w} (h : A.tile v = A.tile w) :
    dist (A.pos v) (A.pos w) ≤ 1 + 5 * A.δ :=
  A.near_dist (by rw [h]; exact A.near_refl _)

theorem finite_pos {s : Set ℂ} (hs : Bornology.IsBounded s) : {v | A.pos v ∈ s}.Finite := by
  have hc : IsCompact (A.h ⁻¹' closure s) := A.h.isCompact_preimage.mpr hs.isCompact_closure
  apply (Grid.finite_touching hc.isBounded).subset
  exact fun v hv => ⟨pt v, subset_closure hv, pt_mem_box v⟩

theorem corner_inj (j : A.J) : Function.Injective (fun i => A.label (A.corner j i)) := j.2

theorem dart_ne (d : A.D) : A.label (A.src d) ≠ A.label (A.tgt d) :=
  (A.corner_inj d.1).ne ((by decide : ∀ i : Fin 3, i ≠ i+1) d.2)

attribute [simp] back_back src_back

@[simp] theorem tgt_back (d : A.D) : A.tgt (A.back d) = A.src d := by
  rw [← A.src_back, A.back_back]

theorem back_ne (d : A.D) : A.back d ≠ d :=
  fun h => A.dart_ne d (by rw [← A.src_back, h])

@[simp] theorem through_back (d : A.D) : A.Through (A.back d) ↔ A.Through d := by
  unfold Data.Through
  rw [A.back_back]
  exact ne_comm

theorem through_iff (d : A.D) : A.Through d ↔ A.sys d.1 ≠ A.sys (A.back d).1 :=
  ⟨fun h e => h (congrArg _ e), fun h => by_contra fun hn => h (A.sys_back d hn).symm⟩

theorem through_link {d : A.D} (h : A.Through d) : A.Link (A.src d) (A.tgt d) :=
  ⟨d,h,rfl,rfl⟩

theorem link_symm {t u} (h : A.Link t u) : A.Link u t := by
  obtain ⟨d,hd,rfl,rfl⟩ := h
  exact ⟨_, (A.through_back d).mpr hd, A.src_back d, A.tgt_back d⟩

theorem link_label {t u} (h : A.Link t u) : A.label t ≠ A.label u := by
  obtain ⟨d,_,rfl,rfl⟩ := h; exact A.dart_ne d

theorem link_active {t u} (h : A.Link t u) : A.Active t := ⟨_,h⟩

theorem gap_symm {v w} (h : A.Gap v w) : A.Gap w v :=
  ⟨h.1.symm, h.2.1.symm, fun h' => h.2.2 (A.link_symm h')⟩

theorem gap_label {v w} (h : A.Gap v w) : A.label (A.tile v) ≠ A.label (A.tile w) :=
  fun e => h.2.1 (A.tile_eq h.1 e)

theorem back_fst_ne (d : A.D) : (A.back d).1 ≠ d.1 := by
  intro e
  have hs := A.src_back d
  have ht := A.tgt_back d
  unfold Paving.src Paving.tgt at hs ht
  rw [e] at hs ht
  have h1 : (A.back d).2 = d.2+1 := A.corner_inj _ (congrArg _ hs)
  have h2 : (A.back d).2+1 = d.2 := A.corner_inj _ (congrArg _ ht)
  rw [h1] at h2
  exact (by decide : ∀ i : Fin 3, i+1+1≠i) _ h2

theorem center_through {j i} (h : A.Center (A.corner j i)) (r) : A.Through (j,r) :=
  (A.through_iff _).mpr (fun e => A.back_fst_ne (j,r) (A.center_single h e).symm)

theorem occurs_corner (j : A.J) (i) : A.Occurs (A.sys j) (A.corner j i) :=
  ⟨_, rfl, _, rfl⟩

theorem occurs_label {S t} (h : A.Occurs S t) : A.label t ∈ A.triple S := by
  obtain ⟨j,rfl,i,rfl⟩ := h
  exact (A.triple_spec _ _).mpr ⟨_,rfl⟩

theorem triple_card (S : A.Sys) : (A.triple S).card = 3 := by
  obtain ⟨j,rfl⟩ := A.sys_surj S
  have e : A.triple (A.sys j) = Finset.univ.image (fun i => A.label (A.corner j i)) := by
    ext; simp [A.triple_spec]
  rw [e, Finset.card_image_of_injective _ (A.corner_inj j)]
  exact Finset.card_fin _

/-- A representative vertex of each tile. -/
def base (t : A.Tile) : V := (A.tile_surj t).choose

@[simp] theorem tile_base (t) : A.tile (A.base t) = t := (A.tile_surj t).choose_spec

theorem finite_fiber (t) : {v | A.tile v = t}.Finite := by
  refine (A.finite_pos (Metric.isBounded_closedBall (x := A.pos (A.base t))
    (r := 1 + 5 * A.δ))).subset ?_
  intro v hv
  exact A.tile_dist (by rw [A.tile_base]; exact hv)

theorem finite_near (t) : {u | A.Near t u}.Finite := by
  refine ((A.finite_pos (Metric.isBounded_closedBall (x := A.pos (A.base t))
    (r := 1 + 5 * A.δ))).image A.tile).subset ?_
  intro u hu
  exact ⟨_, A.near_dist (by simpa using A.near_symm hu), A.tile_base u⟩

theorem finite_junction (t) : {j : A.J | ∃ i, A.corner j i = t}.Finite :=
  ((Face.finite_incident (A.finite_fiber t)).preimage Subtype.val_injective.injOn).subset (fun _ h => h)

theorem finite_src (t) : {d | A.src d = t}.Finite :=
  ((A.finite_junction t).prod (toFinite (univ : Set (Fin 3)))).subset
    (fun _ hd => ⟨⟨_,hd⟩,trivial⟩)

theorem finite_link (t) : {u | A.Link t u}.Finite :=
  ((A.finite_src t).image A.tgt).subset
    (by rintro u ⟨d,_,e,e'⟩; exact ⟨d,e,e'⟩)

theorem finite_sys (S) : {j | A.sys j = S}.Finite := by
  obtain ⟨j,rfl⟩ := A.sys_surj S
  let ball := Metric.closedBall (A.pos (j.1.vert 0)) (1 + 5 * A.δ)
  have finite := Face.finite_incident (A.finite_pos (s := ball) Metric.isBounded_closedBall)
  refine (finite.preimage Subtype.val_injective.injOn).subset ?_
  exact fun _ h => ⟨0, A.sys_dist h 0 0⟩

theorem finite_occurs (S) : {t | A.Occurs S t}.Finite :=
  (((A.finite_sys S).prod (toFinite (univ : Set (Fin 3)))).image A.src).subset
    (by rintro _ ⟨j,h,i,rfl⟩; exact ⟨(j,i),⟨h,trivial⟩,rfl⟩)

theorem finite_systems (t) : {S | A.Occurs S t}.Finite :=
  ((A.finite_junction t).image A.sys).subset
    (by rintro _ ⟨j,e,h⟩; exact ⟨j,h,e⟩)

def sysJunctions (S : A.Sys) : Finset A.J := (A.finite_sys S).toFinset

@[simp] theorem mem_sysJunctions {S j} : j ∈ A.sysJunctions S ↔ A.sys j = S :=
  (A.finite_sys S).mem_toFinset

end Atlas
end OAI.Geometry.PlaneColoring
