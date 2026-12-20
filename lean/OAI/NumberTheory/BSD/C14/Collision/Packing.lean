module

public import OAI.NumberTheory.BSD.C14.Collision.Surrogate
import OAI.NumberTheory.ShaFiniteness.Thermal.Packing

/-!
# Applying thermal packing

Use the canonical cluster (of a near-maximizer) rounded to a centered
bounded step probe; use columns, each with infinitely many rows, as
blocks furnishing copies.

To bound the cost of reaching all endpoints in a sum of tiny-weight
copies, pass through the corresponding surrogate cluster (i.e., sum
before rounding), then through the canonical cluster of the combined
array. The former switches are controlled by a variance calculation at
tiny weights; the latter by exponential closeness plus subgaussian
controls. This lets us exploit the sector test for the **combined**
cluster.

Then `OAI.NumberTheory.ShaFiniteness.Thermal.packing` handles the rest of the packing argument
(see `OAI.NumberTheory.ShaFiniteness/Thermal/Packing.lean`, including a road map).
-/

noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open scoped BigOperators

namespace OAI.NumberTheory.BSD.C14.Collision

universe v

variable {σ : Type v} {K : Bank σ} {p : Param} {R : Type} [Fintype R] {m : ℕ}
namespace Problem
open Edge Weights

variable (D : Problem K p R m)

open Filter Topology

variable {c d : Weights} {I J : Set ℕ} {y z : K.X}
variable {X Y : Option (Vertex p) → K.X}

/-- Block of rounded probes with switches to a surrogate cluster. -/
structure Bundle (I : Set ℕ) (c : Weights) (y : K.X)
    (X : Option (Vertex p) → K.X) : Prop where
  small : c.Small (tiny p)
  model : D.Surrogate I c y
  over (l) : K.Over (D.patch I I) (X l)
  cap (l) : Capped (X l)
  there (l) : Bnd (X l) (D.leg c y l) (δ p) (δ p*c.budget)
  back (l) : Bnd (D.leg c y l) (X l) (δ p) (δ p*c.budget)

lemma bundle_zero (I) : D.Bundle I 0 0 (fun _ => 0) where
  small := small_zero
  model := D.surrogate_zero I
  over _ := over_zero K _
  cap _ := capped_zero
  there _ := by simpa using Bnd.self K.rate_eq (δ_pos p) 0
  back _ := by simpa using Bnd.self K.rate_eq (δ_pos p) 0

variable {D}

lemma Bundle.mono (h : D.Bundle I c y X) (le : I ⊆ J) : D.Bundle J c y X :=
  { h with model := h.model.mono le
           over := fun l => (h.over l).mono (D.patch_mono le le) }

lemma Bundle.add (h : D.Bundle I c y X) (k : D.Bundle J d z Y) (hd : Disjoint I J) :
    D.Bundle (I ∪ J) (c+d) (cadd y z) (fun l => cadd (X l) (Y l)) := by
  have a := h.model.here
  have b := k.model.here
  have s := a.sep b hd
  have ds := D.patch_disj hd hd
  refine ⟨s.small h.small k.small, h.model.add k.model hd,
    fun l => ((h.mono Set.subset_union_left).over l).cadd
      ((k.mono Set.subset_union_right).over l),
    fun l => (h.cap l).cadd (k.cap l), ?_, ?_⟩
  · intro l
    rw [D.leg_add hd a b, s.budget, mul_add]
    exact bnd_add ds (h.over l) (k.over l) (a.leg l).over (b.leg l).over
      (h.there l) (k.there l)
  · intro l
    rw [D.leg_add hd a b, s.budget, mul_add]
    exact bnd_add ds (a.leg l).over (b.leg l).over (h.over l) (k.over l)
      (h.back l) (k.back l)

variable [Nonempty R]

lemma Bundle.cost (h : D.Bundle I c y X) (hc : c.budget ≤ p.P^2000) :
    Bnd (X none) (peak fun i => X (some i)) 1 (c.budget/2 + p.P^2) := by
  have sw := h.model.switch hc
  have b := (((h.there none).trans (sw none).1).trans ((D.k_tests c).reach h.small)).trans
    (bnd_peak (y := fun i => X (some i)) fun i => (sw (some i)).2.trans (h.back _))
  rw [show δ p + δ p + (1-4*δ p) + (δ p+δ p) = 1 by ring] at b
  refine b.weaken ?_
  have overhead : 13*δ p*c.budget + p.P + 2*δ p
      + 2*δ p*Real.log (Nat.card (Vertex p)) ≤ p.P^2 := by
    money only [hc,c.budget_nonneg,log_vertices p]
  linear_combination overhead

variable (D)

/-! ## Probe -/

def probe (c : Weights) (l : Option (Vertex p)) : K.X :=
  mesh p (D.leg c (D.k c) l)

lemma regular (hc : c.budget = 1) (l) : Regular p (D.leg c (D.k c) l) := by
  have e := D.envelope_leg c (D.k_home c) (D.k_envelope c) l
  rw [hc,mul_one] at e
  have b : 2*p.X^2/1 ≤ p.P := by money
  exact ⟨K.rate_eq, by simp, (e.up one_pos).weaken b, (e.down one_pos).weaken b⟩

lemma dist_probe (hc : c.budget = 1) (l) :
    dist (D.leg c (D.k c) l) (D.probe c l) ≤ δ p :=
  (D.regular hc l).dist_mesh

lemma probe_radius (hc : c.budget = 1) (i) :
    1 - 1/p.P^1000 ≤ dist (D.probe c none) (D.probe c (some i)) ^ 2 := by
  let x := D.stem c (D.k c)
  let y := D.leaf c (D.k c) i
  let z := D.leaf c x i
  let x' := D.probe c none
  let y' := D.probe c (some i)
  have stab : dist z x ≤ δ p :=
    le_of_sq_le_sq (by simpa only [hc,mul_one] using (D.k_tests c).stable i) (δ_pos p).le
  have r : dist z y = 1 :=
    (sq_eq_sq₀ dist_nonneg zero_le_one).mp
      ((D.radius (D.k_home c) c i).trans (by simp [hc]))
  have a : dist x x' ≤ δ p := D.dist_probe hc none
  have b : dist y y' ≤ δ p := D.dist_probe hc (some i)
  have m : 1-3*δ p ≤ dist x' y' := by
    linear_combination stab + a + b - r
      + dist_triangle z x y + dist_triangle x x' y + dist_triangle_right x' y y'
  change _ ≤ dist x' y' ^ 2
  have f : 6*δ p ≤ 1/p.P^1000 := by money only
  linear_combination 2*m + sq_nonneg (dist x' y' - 1) + f

def Prepared (c : Weights) (t : ℝ) : Prop :=
  t ≤ tiny p ∧
  ∀ l,
    Bnd (dil t (D.leg c (D.k c) l)) (dil t (D.probe c l)) (δ p) (δ p*t^2) ∧
    Bnd (dil t (D.probe c l)) (dil t (D.leg c (D.k c) l)) (δ p) (δ p*t^2)

lemma probe_eta (hc : c.budget = 1) :
    ∃ η > 0, ∀ t, 0 < t → t ≤ η → D.Prepared c t := by
  have e := eventually_all.mpr (fun l => (D.regular hc l).cost_mesh)
  obtain ⟨η,hη,f⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (e.and (ge_mem_nhds (tiny_pos p)))
  refine ⟨η,hη,fun t ht h => ?_⟩
  have g := f (show t ∈ Metric.closedBall 0 η by simpa [abs_of_pos ht])
  exact ⟨g.2, fun l => g.1 l ht.le⟩

variable {π : Equiv.Perm ℕ}

lemma probe_over (hi : I.Infinite) (hπ : Set.MapsTo π c.rows I) (l) :
    K.Over (D.patch I I) (K.move (D.rowPerm π) (D.probe c l)) := by
  let S := π ⁻¹' I
  have hc : ↑c.rows ⊆ S := hπ
  have hs : S.Infinite := hi.preimage fun _ _ => π.surjective _
  have h := ((D.here_of hc (D.k_over hs hc)).leg l).over
  have k : K.Over (D.patch S S) (D.probe c l) :=
    mesh_cut (X := K.X) p _ (· ∈ K.sub (D.patch S S)) (K.sub _).top_mem (K.sub _).bot_mem h
  have m : Set.MapsTo π S I := fun _ h => h
  exact (k.move _).mono (D.rowPerm_patch m m).image_subset

omit [Nonempty R] in
lemma probe_capped (c π l) : Capped (K.move (D.rowPerm π) (D.probe c l)) := by
  have h : Bound (D.probe c l) (p.P^2) := mesh_cap p K.rate_eq _
  apply InCap.capped (a := -(p.P^2)) (b := p.P^2)
  exact ⟨by simpa using K.move_mono (D.rowPerm π) h.1,
    by simpa using K.move_mono (D.rowPerm π) h.2⟩

def Admits (I : Set ℕ) (b : ℝ) (X : Option (Vertex p) → K.X) : Prop :=
  ∃ c y, c.budget = b ∧ D.Bundle I c y X

lemma admits_probe (near : D.Near c) (hc : c.budget = 1)
    (hi : I.Infinite) (hπ : Set.MapsTo π c.rows I)
    {t} (ht : 0 < t) (pre : D.Prepared c t) :
    D.Admits I (t^2) (fun l => dil t (K.move (D.rowPerm π) (D.probe c l))) := by
  let d := (c.move π).scale t
  have hd : ↑d.rows ⊆ I := by
    unfold d
    rw [rows_scale,rows_move,Finset.coe_image]
    exact hπ.image_subset
  have b : d.budget = t^2 := by simp [d,budget_scale ht,hc]
  have leg (l) :
      D.leg d (D.k d) l = K.move (D.rowPerm π) (dil t (D.leg c (D.k c) l)) := by
    unfold d
    rw [D.k_scale ht,D.leg_scale ht,D.k_move,D.leg_move,K.move_dil]
  refine ⟨d,D.k d,b, small_scale (by simpa) ht pre.1,
    ((near.move π).scale ht).surrogate hi hd,
    fun l => (D.probe_over hi hπ l).dil _,
    fun l => (D.probe_capped _ _ _).dil _, ?_, ?_⟩
  · intro l
    rw [leg,b,← K.move_dil]
    exact bnd_move (pre.2 l).2 _
  · intro l
    rw [leg,b,← K.move_dil]
    exact bnd_move (pre.2 l).1 _

omit [Nonempty R] in
lemma admits_add {b e} (h : D.Admits I b X) (k : D.Admits J e Y)
    (hd : Disjoint I J) {S} (le : I ∪ J ⊆ S) :
    D.Admits S (b+e) (fun l => cadd (X l) (Y l)) := by
  obtain ⟨_,_,rfl,h⟩ := h
  obtain ⟨_,_,rfl,k⟩ := k
  exact ⟨_,_,(h.model.here.sep k.model.here hd).budget,(h.add k hd).mono le⟩

omit [Nonempty R] in
lemma on_columns {A : Set ℕ}
    (hy : K.Over (D.patch (column ⁻¹' A) (column ⁻¹' A)) y) :
    (K.blocks (column ∘ D.row)).On A y :=
  K.blocks_on _ hy (fun _ h => D.patch_row _ h)

lemma pack (near : D.Near c) (hc : c.budget = 1) :
    ∃ Q : Thermal.Input p (Vertex p) K.L, Q.probe = D.probe c := by
  obtain ⟨η,pos,pre⟩ := D.probe_eta hc
  choose π _ hπ using (fun j => move_rows (A := c.rows) (S := ∅)
    (column_infinite j) (by simp))
  refine ⟨{
    S := K.blocks (column ∘ D.row)
    probe := D.probe c
    centered := fun _ => mesh_len p K.rate_eq _
    bounded := fun _ => mesh_cap p K.rate_eq _
    step := fun _ => mesh_simple p _
    radius := D.probe_radius hc
    copy := fun j => K.rename (D.rowPerm (π j))
    copy_on := fun j l => D.on_columns (D.probe_over (column_infinite j) (hπ j) l)
    adm := fun b k X => b ≤ p.P^2000 ∧ D.Admits (column ⁻¹' Set.Iio k) b X
    eta := η
    eta_pos := pos
    empty := ⟨pow_nonneg p.P_pos.le _, _, _, budget_zero, D.bundle_zero _⟩
    extend := ?_
    data := ?_
  }, rfl⟩
  · intro b k X j t hx le ht ht' bnd
    refine ⟨bnd,D.admits_add hx.2
      (D.admits_probe near hc (column_infinite j) (hπ j) ht (pre t ht ht')) ?_ ?_⟩
    · exact Disjoint.preimage _ (by simpa)
    · rw [← Set.preimage_union]
      exact Set.preimage_mono (Set.union_subset
        (Set.Iio_subset_Iio (le.trans (Nat.le_succ j))) (by simp))
  · rintro b k X ⟨bnd,d,_,rfl,h⟩
    refine ⟨d.budget_nonneg, fun l => D.on_columns (h.over l), h.cap,
      peak (fun i => X (some i)), le_peak _, capped_peak (fun i => h.cap _), ?_⟩
    simpa using Bill.bound (h.cost bnd).moment

/-- Collision on the whole array. -/
public theorem full_collision (near : D.Near c) (hc : c.budget = 1) :
    ∃ i j, i ≠ j ∧ dist (D.leaf c (D.k c) i) (D.leaf c (D.k c) j) ≤ 2/p.P^6 := by
  obtain ⟨Q,hQ⟩ := D.pack near hc
  obtain ⟨i,j,ne,col⟩ := Thermal.packing.collision Q
    (by simpa only [Nat.card_eq_fintype_card] using log_vertices p)
  rw [hQ] at col
  refine ⟨i,j,ne,(dist_triangle4 _ _ _ _).trans
    ((add_le_add (add_le_add (D.dist_probe hc (some i)) col)
      ((dist_comm ..).trans_le (D.dist_probe hc (some j)))).trans ?_)⟩
  money only

end Problem
end OAI.NumberTheory.BSD.C14.Collision
