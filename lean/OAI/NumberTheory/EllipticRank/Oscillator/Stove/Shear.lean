module
public import OAI.NumberTheory.EllipticRank.Oscillator.Stove.Cross
public import OAI.NumberTheory.EllipticRank.Oscillator.Cube.Time

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

namespace Stove
open Arena.Pt

variable {A : Arena topS} {V : A.Obj} {I : Obj.{0}}

/-- Vertical move (at one node in the vertical bake):
bake the corresponding subtree after adding x to each bump. -/
def shear (v : ℕˢ → V.Pt) (u : Fork short) (x : V.Pt) :=
  node short (fun j => x + v j) u.k u.j

/-- Joint bake, adding bumps to horizontal leaves. -/
def diagonal (f : I → ℕˢ → V.Pt) (i : I) (v : ℕˢ → V.Pt) :=
  bake short (fun j => f i j + v j)

/-- Vertical session. Ordinary small bumps at the leaves. Stable even
when experimenting with one sub-stroke instead of the whole. -/
structure Ready (f : I → ℕˢ → V.Pt) (v : ℕˢ → V.Pt) : Prop where
  legal : Legal v
  small (j) : j < 2^short → (v j).norm ≤ cQ 938
  safe (u : Fork short) : Stable f (shear v u)

variable [Oven V] {v : ℕˢ → V.Pt}

@[legal] theorem legal_shear : Legal (shear (V:=V)) := by unfold shear; legal

theorem dry_update (lv : Legal v) {d} (a : d ≤ full) : Dry (update d v) :=
  update_d a lv lv (fun _ _ => rfl)

omit [Oven V] in
theorem shear_eq (u : Fork short) :
    shear v u = update (short-u.k) (fun j => v (u.j+2^u.k*j)) := rfl

theorem dry_shear (lv : Legal v) (u : Fork short) : Dry (shear v u) := by
  rw [shear_eq]
  exact dry_update (by legal) (le_trans (by standardize; omega) short_full)

theorem shear_mix (lv : Legal v) (u : Fork short) (h : u.k < short) :
    shear v u = mix (shear v u.left) (shear v u.right) := by
  funext x
  have b := node_binary short_full (f:=fun j => x + v j) (by legal)
  obtain ⟨l,r,t,n⟩ := u.coords h
  unfold mix mid shear
  rw [b.step h u.lt,l,r,t,n]

variable {f : I → ℕˢ → V.Pt}

@[internal] def root (i : I) : Peg I := ipair i (Fork.pack short 0 0)

omit [Oven V] in
theorem map_root (f : I → ℕˢ → V.Pt) (i) : map f (root i) = bake short (f i) := by
  have h := Fork.proj (show (0:ℕˢ) ≤ short by standardize; omega) base_lt
  rw [map,root,ifst_ipair,spot,isnd_ipair,h.1,h.2,node_root]

theorem Ready.cross (r : Ready f v) (c : Chart f) (p) (h : hot p) :
    (shear v (spot p) (map f p)).Near stoveS
      (mid (shear v (spot (west p)) (map f (west p)))
        (shear v (spot (east p)) (map f (east p)))) := by
  have s := r.safe (spot p)
  rw [shear_mix r.legal _ h] at s ⊢
  rw [map_step c.legal p h]
  simpa only [west,east,spot,isnd_ipair] using
    s.cross (dry_shear r.legal _) (dry_shear r.legal _) c (west p) (east p)

theorem follow (lf : Legal f) {x} (b : Frame f x)
    (step : ∀ p, hot p → (x p).Near stoveS (mid (x (west p)) (x (east p))))
    (p) : (x p).Near stoveS (map f p) := by
  let d p := (x p).d (map f p)
  have lx : Legal x := b.legal
  have ld : Legal d := by unfold d; legal
  have s (q) (h : hot q) : (d q).val ≤ₐ[stoveS.v] (max (d (west q)) (d (east q))).val := by
    have t := step q h
    have u :
        (mid (x (west q)) (x (east q))).d (map f q) ≤ max (d (west q)) (d (east q)) := by
      rw [map_step lf _ h]
      unfold mid d
      exact le_trans (d_seg_diag _ _ _ _ (by cash) (by cash)) (by cash)
    unfold d at *
    rtrop [d_triangle (x q) (mid (x (west q)) (x (east q))) (map f q)]
  suffices e : (d p).val ≤ₐ[stoveS.v] 0 by unfold d at e; rtrop [d_nonneg (x p) (map f p)]
  obtain ⟨i,u,rfl⟩ : ∃ i u, p = ipair i u := by standardize; exact ⟨p.1,p.2,rfl⟩
  refine Fork.drift_tiny short_full stoveS (by trop)
    (fun v => d (ipair i v)) (by legal) ?_ ?_ u
  · intro v h
    have t : ¬ hot (ipair i v) := by simp [hot,spot,h]
    unfold d; rw [b.fixed _ t,(map_frame lf).fixed _ t,d_self]; rtrop

  · intro v h
    simpa only [west,east,spot,ifst_ipair,isnd_ipair] using
      s (ipair i v) (by simpa only [hot,spot,isnd_ipair])

theorem Ready.joint (r : Ready f v) (c : Chart f) (i) :
    (update short v (map f (root i))).Near stoveS (diagonal f i v) := by
  have lf : Legal f := c.legal; have lv : Legal v := r.legal
  have h : Frame (fun i j => f i j + v j) (fun p => shear v (spot p) (map f p)) := by
    refine ⟨by legal,fun p hp => ?_⟩
    rw [(map_frame lf).fixed _ hp,shear,eq_of_le_of_not_lt (spot p).le hp,node_leaf]
  have e := follow (by legal) h (r.cross c) (root i)
  rw [map_root (fun i j => f i j + v j),
    show shear v (spot (root i)) = update short v by
      funext z
      have t := Fork.proj (show (0:ℕˢ) ≤ short by standardize; omega) base_lt
      rw [root,spot,isnd_ipair,shear,t.1,t.2,node_root,update]] at e
  exact e
