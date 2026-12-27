module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reflex.Billow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Seabed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Eye
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Represents

/-!
# Horizontal dust

Column calculations in the pupil of an edge. Subtract the vertex
difference of corrected columns from the edge's horizontal difference.
This gives a column whose evaluation on the edge is the engraved
probe cocycle. We prove it by detection where the relative color
is monochromatic at a finite level.

We use normalized signs on a single edge: root (x) with positive sign,
leaf (y) with negative sign.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

variable {τ : ℕ}
namespace BSD.P4.Reflex

open P2 P3 Common Hodge Surf SharedCat
open Sense
open scoped _root_.Matrix

section Matrix

variable {ι κ χ R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Matrix action on columns with module entries. -/
def actMat [Fintype ι] (A : Matrix κ ι R) : (ι → M) →+ (κ → M) :=
  .mk' (fun x k => ∑ i, A k i • x i) (by intros; funext; simp [Finset.sum_add_distrib])

lemma actMat_apply [Fintype ι] (A : Matrix κ ι R) (x : ι → M) (k) :
    actMat A x k = ∑ i, A k i • x i := rfl

lemma actMat_one [Fintype ι] [DecidableEq ι] (x : ι → M) :
    actMat (1 : Matrix ι ι R) x = x := by
  funext; simp [actMat_apply, Matrix.one_apply]

lemma actMat_mul [Fintype ι] [Fintype κ]
    (A : Matrix χ κ R) (B : Matrix κ ι R) (x : ι → M) :
    actMat (A * B) x = actMat A (actMat B x) := by
  funext
  simp only [actMat_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

/-- Columnwise postcomposition. -/
def dovetail (f : M →ₗ[R] N) : (ι → M) →+ (ι → N) :=
  .mk' (fun x => f ∘ x) (by intros; funext; exact map_add ..)

lemma dovetail_actMat [Fintype ι] (A : Matrix κ ι R) (f : M →ₗ[R] N) (x : ι → M) :
    dovetail f (actMat A x) = actMat A (dovetail f x) := by
  funext k
  change f _ = _
  rw [actMat_apply, actMat_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_smul ..

lemma dovetail_mulVec [Fintype ι] (A : Matrix κ ι R) (f : R →ₗ[R] M) (x : ι → R) :
    dovetail f (A *ᵥ x) = actMat A (dovetail f x) :=
  dovetail_actMat A f x

lemma actMat_mem [Fintype ι] (A : Matrix κ ι R) (L : Submodule R M) {x : ι → M}
    (h : ∀ i, x i ∈ L) (k) : actMat A x k ∈ L :=
  L.sum_mem fun _ _ => L.smul_mem _ (h _)

end Matrix

variable {p : Nat.Primes}

section

variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
variable (S : Sense R p I) {x y : I} {E E' : Cut Seam} {f : NNReal}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : LocalRep p ι}
variable (s : Springlet X)
variable {a b : ℝ}
variable (wx : X.DRWeights 0 τ) (we : s.E.DRWeights 0 τ)
variable (v : Wind x y E X a b f) (w : Wind x y E s.E a b f)

/-- Root minus transported leaf. -/
def driftOp (v : Wind x y E X a b f) (u u' : ι → Spume p S.n) :
    ι → S.Pupil x y E f :=
  dovetail (S.castP x y E f) u - S.sail v u'

lemma see_driftOp (l : E' ≤ E) (u u') :
    dovetail (Pupil.see l) (driftOp S v u u') =
      driftOp S (v.restrict l) u u' := by
  rw [driftOp, map_sub]
  have es : dovetail (Pupil.see l) (S.sail v u') = S.sail (v.restrict l) u' :=
    funext <| see_sail v l u'
  rw [es]; rfl

lemma driftOp_add (k : ℕ) (u u' t t') :
    driftOp S v (u + k • t) (u' + k • t') =
      driftOp S v u u' + k • driftOp S v t t' := by
  rw [driftOp, map_add, map_add, map_nsmul, map_nsmul, add_sub_add_comm, ← smul_sub]
  rfl

local notation "pp" => Mist.red p S.n

include wx we in
lemma driftOp_veil (u u') :
    driftOp S w ((s.veil a).map pp *ᵥ u) ((s.veil b).map pp *ᵥ u') =
      actMat ((s.veil a).map pp) (driftOp S v u u') := by
  rw [driftOp, driftOp, dovetail_mulVec, map_sub]
  congr 1
  exact funext (sail_prism v w s.inj (s.prism_veil wx we) (s.prism_veil wx we) u')

/-- Project back to the probe kernel representation
(without needing to know, at this level, that the pair
of columns lies there). -/
def driftDust (w : Wind x y E s.E a b f) (u u') :=
  actMat ((s.ken a).map pp) (driftOp S w u u')

include wx we in
lemma driftDust_veil (u u') :
    driftDust S s w ((s.veil a).map pp *ᵥ u) ((s.veil b).map pp *ᵥ u') =
      driftOp S v u u' := by
  rw [driftDust, driftOp_veil _ _ wx we v, ← actMat_mul, ← Matrix.map_mul,
    s.ken_veil wx we, Matrix.map_one _ (map_zero _) (map_one _), actMat_one]

/-- Column of the tag difference. -/
def dust (w : Wind x y E s.E a b f) :=
  driftDust S s w
    ((s.E.phaseShoot a).map pp *ᵥ s.flash S.n)
    ((s.E.phaseShoot b).map pp *ᵥ s.flash S.n)

lemma see_dust (l : E' ≤ E) :
    Pupil.see l ∘ dust S s w = dust S s (w.restrict l) := by
  change dovetail (Pupil.see l) (dust S s w) = _
  rw [dust, driftDust, dovetail_actMat, see_driftOp]
  rfl

/-- Candidate column for the normalized edge difference. -/
def dustTrail (w : Wind x y E s.E a b f) (j P z) :=
  driftDust S s w (vy pp (s.beam j a P z)) (vy pp (s.beam j b P z))

variable {j : ℤ}
variable (ha : ∀ θ, j ≤ freq p a θ) (hb : ∀ θ, j ≤ freq p b θ)
include ha hb

include wx we in
lemma dustTrail_eq (P z) :
    dustTrail S s w j P z =
      p.val ^ P • dust S s w +
      driftOp S v (s.blink j a P z S.n) (s.blink j b P z S.n) := by
  rw [dustTrail, s.beam_red wx we ha, s.beam_red wx we hb, driftDust,
    driftOp_add, map_add, map_nsmul,
    ← driftDust_veil S s wx we v w, add_comm]
  rfl

include we in
lemma dustTrail_dark {D N P z} (h : E.val.Horizon p D N) (t : s.Hit j N P z)
    (i) : dustTrail S s w j P z i ∈ Pupil.darkCone D := by
  unfold dustTrail driftDust
  apply actMat_mem
  intro k
  obtain ⟨d, hφ, r⟩ := t
  exact dark_shines w h hφ
    (we.shines_glance ha (r.mono h.le)) (we.shines_glance hb r) k

omit ha hb

lemma dust_beam {h} (mono : ∀ z, 0 < E.val z → s.tone S.n z.g⁻¹ = s.tone S.n h) :
    dust S s w =
      dovetail (S.castP x y E f) ((s.ken a).map pp *ᵥ
        ((s.E.phaseShoot a).map pp *ᵥ (s.flash S.n - s.gleam S.n h))) := by
  have es : S.sail w ((s.E.phaseShoot b).map pp *ᵥ s.flash S.n) =
      dovetail (S.castP x y E f) ((s.E.phaseShoot a).map pp *ᵥ s.gleam S.n h) :=
    funext (sail_glaze w (s.glaze E.val mono a b))
  rw [dust, driftDust, driftOp, es, ← map_sub, ← Matrix.mulVec_sub, ← dovetail_mulVec]

end

/-! ## Dust on a monochromatic spoke -/

open _root_.CategoryTheory CategoryTheory P3.Raw
attribute [local instance_reducible] Sheet.base Box.base powerTower Nat.Primes

variable {C : Context} {r : Cabin C} {D : Sheet C} {E : Cut Seam} {f : NNReal}
variable (Y : Primary) (s : Springlet (Y.obj.localRep p))

/-- Root-first edge seam at a leaf. -/
abbrev cuff (a : Spokes) (y : ℝ) : Cut Seam :=
  ⟨(a.spoke y).seam.transpose,
    (Profile.transpose_nonneg _).mpr (a.spoke y).seam_nonneg⟩

variable {a b : Spokes} {x y c d : ℝ}

lemma cuff_compact : (cuff a y).val.Compact :=
  (a.spoke y).compact.transpose

lemma cuff_le (ha : Valid C a) (hb : Valid C b) (i : b.spoke y ≤ a.spoke y) :
    cuff b y ≤ cuff a y :=
  (Profile.transpose_le_transpose ..).mpr (((hb.spoke y).profile_le (ha.spoke y)).mpr i)

lemma cuff_pos (ha : Valid C a) {z} (pos : 0 < (cuff a y).val z) :
    a.wind y z.g⁻¹ ≠ 0 := by
  change 0 < (a.spoke y).profile.transpose z at pos
  rw [Profile.transpose_apply, (ha.spoke y).apply, TimeType.inv_g] at pos
  intro e
  change (a.spoke y) _ = 0 at e
  rw [e] at pos
  change 0 < _ * 0 at pos
  simp at pos

/-- The monochrome condition. -/
def Tonal (a : Spokes) (y : ℝ) (n : ℕ) (h : GQ) : Prop :=
  ∀ g, a.wind y g ≠ 0 → s.tone n g = s.tone n h

lemma shadow_label (a : Spokes) (n h) :
    (Node.laur (.finite p)).Label a.face
      (fun t => ModPow.mk p n (s.shadow h (t a.root))) where
  lc := (IsLocallyConstant.iff_continuous _).mpr <|
    (ModPow.continuous_mk p n).comp ((s.continuous_shadow h).comp (continuous_paint a.root))
  eq_of e := by
    obtain ⟨g, hg⟩ := rel_eq e
    rw [← hg _ a.root_mem, s.shadow_loc]

private lemma mod_eq {ι : Type} {x y : ι → ℤ_[p]} {n}
    (e : vy (PadicInt.toZModPow n) x = vy (PadicInt.toZModPow n) y) :
    ModPow.mk p n x = ModPow.mk p n y := by
  have hd i : ∃ z, x i - y i = (p.val : ℤ_[p]) ^ n * z :=
    (PadicInt.toZModPow_eq_iff n _ _).mp (congrFun e i)
  choose z hz using hd
  refine (ModPow.mk_eq_mk ..).mpr ⟨z, funext fun i => ?_⟩
  rw [Pi.smul_apply, Pi.sub_apply, nsmul_eq_mul, Nat.cast_pow, hz]

lemma tonal_paint {n h} (m : Tonal Y s a y n h) (l : a.Leaf y)
    (t) (g : Good a t) :
    paintVal Y s n a.root a.root y t = ModPow.mk p n (s.shadow h (t a.root)) := by
  have hm := m (t y / t a.root) (by rw [div_eq_mul_inv]; exact g y l)
  exact mod_eq (s.shade_tone hm)

lemma tonal_fleck (k : r.Covers D a) {n h} (m : Tonal Y s a y n h) (l : a.Leaf y) :
    fleck Y s D k.valid a.root y c n =
      k.colL Y c p n ((Y.obj.matRep p).globalShoot n c *ᵥ s.silhouette n h) := by
  rw [← k.col_global Y c p n (s.shadow h) (s.continuous_shadow h)
    (s.shadow_loc h) _ (fun _ _ => rfl)]
  exact D.engrave_ext ⟨a, k.valid.ok _⟩ Y c
    (paint_label Y s n a.root_mem a.root_mem l.1) (shadow_label Y s a n h) (tonal_paint Y s m l)

variable (wx : (Y.obj.localRep p).DRWeights 0 τ) (we : s.E.DRWeights 0 τ)

include wx we in
lemma eye_dust_cuff (g : r.Looks D a x y (cuff a y))
    (w : Wind (r.axis x) (r.axis y) (cuff a y) s.E c d f)
    {n h} (m : Tonal Y s a y n h) :
    g.eye Y c p n f (dust (r.sonde p n) s w) =
      fleck Y s D g.valid x y c n := by
  erw [dust_beam _ _ _ (h := h) (fun z hz => m _ (cuff_pos g.valid hz)),
    s.silhouette_fee wx we]
  obtain rfl := g.center
  rw [tonal_fleck Y s g.toCovers m g.leaf]
  exact g.eye_castP ..

private lemma cuff_looks (g : r.Looks D a x y E) (hb : Valid C b)
    (e : b.root = a.root) (t : b.face = a.face) :
    r.Looks D b x y (cuff b y) where
  room := g.room
  face := t.symm ▸ g.face
  valid := hb
  center := e.trans g.center
  leaf := ⟨t.symm ▸ g.leaf.1, e.symm ▸ g.leaf.2⟩
  le := le_rfl

variable (g : r.Looks D a x y E) (w : Wind (r.axis x) (r.axis y) E s.E c d f)

include wx we in
/-- The projected operator column of tag lift differences
evaluates to the raw edge cocycle. -/
lemma eye_dust (n) :
    g.eye Y c p n f (dust (r.sonde p n) s w) =
      fleck Y s D g.valid x y c n := by
  refine Sheet.hull_detect g.valid g.leaf (s.lc_tone n)
    (fun b hb i root face sb h m => ?_)
  have t : cuff b y ≤ E := (cuff_le g.valid hb sb).trans g.le
  dsimp only
  rw [g.eye_res Y c p n f (cuff_looks g hb root face) t i, see_dust,
    eye_dust_cuff Y s wx we _ _ (h := h) m]
  exact (fleck_transfer Y s g.valid hb i root.symm le_rfl
    (g.center ▸ a.root_mem) g.leaf.1).symm

variable (v : Wind (r.axis x) (r.axis y) E (Y.obj.localRep p) c d f)
variable (t : r.Covers D (.single y))
variable (sw : (Stars.Aster.single y).CanSwitch a d c)

include sw in
lemma eye_driftOp (n) (u u') :
    g.eye Y c p n f (driftOp (r.sonde p n) v u u') =
      g.colL Y c p n u -
      t.colL Y d p n u' ≫ transfer D (.single y) a Y d c p n := by
  rw [driftOp, map_sub, g.eye_sail Y c p n f d t sw v, ← g.eye_castP]
  rfl

variable {j : ℤ}
variable (hc : ∀ θ, j ≤ freq p c θ) (hd : ∀ θ, j ≤ freq p d θ)

include v wx we sw hc hd in
lemma eye_dustTrail (P z n) :
    g.eye Y c p n f (dustTrail (r.sonde p n) s w j P z) =
      p.val ^ P • fleck Y s D g.valid x y c n +
      (g.colL Y c p n (s.blink j c P z n) -
       t.colL Y d p n (s.blink j d P z n) ≫ transfer D (.single y) a Y d c p n) := by
  rw [dustTrail_eq _ s wx we v w hc hd, map_add, map_nsmul, eye_dust Y s wx we,
    eye_driftOp Y g v t sw]

end BSD.P4.Reflex

/-!
# The edge estimate

Lift the horizontal column calculation to actual columns with depth.
Then return to the sign convention for arithmetic edges.
-/

namespace BSD.P4.Reflex

open _root_.CategoryTheory CategoryTheory Opposite Filter
open Common P2 P3 Raw Local Sense Surf SharedCat
attribute [local instance_reducible] Sheet.base Box.base

section

variable {C : Context} (Y : Primary) (p : Nat.Primes) {r : Cabin C}
variable {L R A : C.Coast} {x y : ℝ}

/-- Two leaf vertices and their edge, in a cabin. No restriction on the edge root. -/
structure Jib (r : Cabin C) (L R A : C.Coast) (x y : ℝ) : Prop where
  west : L.val.face = {x}
  east : R.val.face = {y}
  face : A.val.face = {x, y}
  ne : x ≠ y
  left : r.Seats L
  right : r.Seats R

variable {Y p}

namespace Jib
variable (j : Jib r L R A x y)
include j

lemma swap : Jib r R L A y x :=
  ⟨j.east, j.west, j.face.trans (Finset.pair_comm x y), j.ne.symm, j.right, j.left⟩

lemma mem : x ∈ A.val.face := by rw [j.face]; simp

lemma le : L ≤ A := Spiral.vertex_le j.west j.mem

lemma live : x ∈ r.range := (seat_single j.west).mp j.left

lemma fork : r.axis x ≠ r.axis y :=
  fun e => j.ne (r.axis_inj j.live j.swap.live e)

lemma seats : r.Seats A := by
  rw [Cabin.Seats, j.face, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  exact ⟨j.live, j.swap.live⟩

lemma seat : r.Seats (leafVertex j.swap.mem) := (seat_single rfl).mpr j.swap.live

abbrev seam (_ : Jib r L R A x y) : Cut Seam := cuff A.val.uniform y

lemma looks (hx : A.val.root = x) :
    r.Looks (.base C) A.val.uniform x y j.seam where
  toCovers := j.seats.covers
  center := hx
  leaf := ⟨j.swap.mem, (show A.val.uniform.root = x from hx).symm ▸ j.ne.symm⟩
  le := le_rfl

variable (Y p)

lemma send_west (hx : A.val.root = x) (c n u) :
    drop j.left Y p c n u ≫ send j.le Y p n =
      rain Y p A c n (j.seats.covers.colL Y c p n u) :=
  drop_send Y p _ ((root_single j.west).trans hx.symm) j.left j.seats ..

lemma send_east {c d : ℝ} (sw : (Stars.Aster.single y).CanSwitch A.val.uniform d c)
    (n u) :
    drop j.right Y p d n u ≫ send j.swap.le Y p n =
      rain Y p A c n (j.seat.covers.colL Y d p n u ≫
        transfer (.base C) (.single y) A.val.uniform Y d c p n) := by
  have i : R ≤ leafVertex j.swap.mem :=
    Spiral.vertex_le j.east (Finset.mem_singleton_self _)
  have k : leafVertex j.swap.mem ≤ A := Spiral.vertex_le rfl j.swap.mem
  rw [← send_trans Y p i k, ← Category.assoc,
    drop_send Y p i (root_single j.east) j.right j.seat,
    drop_apply, rain_send k sw]
  rfl

variable {p} (s : Springlet (Y.obj.localRep p))

/-- Edge after correction, with sign depending on choice of vertices. -/
def bead (n q P : ℕ) (z : PoleCol Y p) :
    Torch C p ⟶ (Rain Y p A).obj (op n) :=
  p.val ^ P • spritz Y s A x y n +
    ((sleet j.left Y s q P z ≫ scat p n _) ≫ send j.le Y p n -
     (sleet j.right Y s q P z ≫ scat p n _) ≫ send j.swap.le Y p n)

lemma bead_swap (n q P z) :
    j.swap.bead Y s n q P z = -j.bead Y s n q P z := by
  rw [bead, bead, spritz_swap Y s j.mem j.swap.mem, smul_neg, neg_add, neg_sub]

variable (wx : (Y.obj.localRep p).DRWeights 0 τ) (we : s.E.DRWeights 0 τ)
variable {q : ℕ}

/-- Cutoff d at leaf vertex, c at root vertex. -/
structure Reach (q : ℕ) (d c : ℝ) (f : NNReal) : Prop where
  center : A.val.root = x
  west : grid p q < c
  east : grid p q < d
  sw : (Stars.Aster.single y).CanSwitch A.val.uniform d c
  beam : Wind (r.axis x) (r.axis y) j.seam s.E c d f
  glint : Wind (r.axis x) (r.axis y) j.seam (Y.obj.localRep p) c d f

variable {Y s j} {d c : ℝ} {f : NNReal}
namespace Reach

variable (g : j.Reach Y s q d c f)
include g wx we

lemma bead (n P z) :
    j.bead Y s n q P z =
      rain Y p A c n ((j.looks g.center).eye Y c p n f
        (dustTrail (r.sonde p n) s g.beam (band q) P z)) := by
  erw [eye_dustTrail Y s wx we _ _ g.glint j.seat.covers g.sw
      (freq_gt_grid p g.west) (freq_gt_grid p g.east), map_add, map_nsmul, map_sub,
    rain_fleck Y s j.mem j.swap.mem, Jib.bead,
    sleet_π _ _ _ wx q g.west.le, sleet_π _ _ _ wx q g.east.le,
    j.send_west Y p g.center, j.send_east Y p g.sw]
  rfl

lemma bound (n P z) :
    ((Boat Y A).shingle p (.finite p) c (-f) (op n)).Factors (j.bead Y s n q P z) := by
  rw [g.bead wx we]
  exact rain_depth ((j.looks g.center).eye_depth ..)

lemma deep {D N P z} (h : j.seam.val.Horizon p D N) (t : s.Hit (band q) N P z)
    {l : ℝ} (hl : l ≤ (D : ℝ)/(p:ℕ) * Real.log (p:ℕ) - f)
    (n) :
    ((Boat Y A).shingle p (.finite p) c l (op n)).Factors (j.bead Y s n q P z) := by
  rw [g.bead wx we]
  exact rain_depth ((j.looks g.center).eye_dark Y c p n f _ D l hl
    (dustTrail_dark _ _ we _ (freq_gt_grid p g.west) (freq_gt_grid p g.east) h t))

end Reach

variable (Y j s)

include wx we in
lemma finds_reach (q : ℕ) (hx : A.val.root = x) :
    ∃ d f, ∀ᶠ c in atTop, j.Reach Y s q d c f := by
  obtain ⟨d, hd⟩ := exists_gt (grid p q)
  have compact : j.seam.val.Compact := cuff_compact
  obtain ⟨e, he⟩ := Job.exists_paid s.E compact
  obtain ⟨u, hu⟩ := Job.exists_paid (Y.obj.localRep p) compact
  let f := Real.toNNReal (max e u)
  have hf : max e u ≤ (f : ℝ) := Real.le_coe_toNNReal _
  have hv := (uniform_valid A).spoke y
  refine ⟨d, f, ?_⟩
  filter_upwards [eventually_gt_atTop (grid p q), hv.switch_eventually d] with c hc hdc
  exact ⟨hx, hc, hd,
    Stars.Aster.canSwitch_move ((j.looks hx).leaf.2) hdc,
    ⟨j.fork, compact, ⟨⟨τ, we⟩, hv.forward hdc⟩,
      f, (he ..).raise ((le_max_left ..).trans hf), le_rfl⟩,
    ⟨j.fork, compact, ⟨⟨τ, wx⟩, hv.forward hdc⟩,
      f, (hu ..).raise ((le_max_right ..).trans hf), le_rfl⟩⟩

def Dipped (q P : ℕ) (z : PoleCol Y p) (c l : ℝ) : Prop :=
  ∀ n, ((Boat Y A).shingle p (.finite p) c l (op n)).Factors (j.bead Y s n q P z)

structure Sprayable : Prop where
  bound : ∀ᶠ l in atBot, ∀ᶠ c in atTop, ∀ P z, j.Dipped Y s 0 P z c l
  deep (q : ℕ) (l : ℝ) : ∀ᶠ N in atTop, ∀ᶠ c in atTop,
    ∀ P z, s.Hit (band q) N P z → j.Dipped Y s q P z c l

open Subobject

include wx we in
lemma sprayable_center (hx : A.val.root = x) :
    j.Sprayable Y s := by
  constructor
  · obtain ⟨d, f, hf⟩ := j.finds_reach Y s wx we 0 hx
    filter_upwards [eventually_le_atBot (-(f : ℝ))] with l hl
    filter_upwards [hf] with c g
    intro P z n
    rw [← image_le_iff]
    exact le_trans (image_le_iff.mpr (g.bound wx we n P z))
      ((Boat Y A).shingle_anti _ _ _ _ hl)
  · intro q l
    obtain ⟨d, f, hf⟩ := j.finds_reach Y s wx we q hx
    obtain ⟨D, hD⟩ := (((tendsto_natCast_atTop_atTop.atTop_div_const
      (show 0 < ((p:ℕ):ℝ) by exact_mod_cast p.prop.pos)).atTop_mul_const
      (log_pos p)).eventually (eventually_ge_atTop (l + f))).exists
    have compact : j.seam.val.Compact := cuff_compact
    filter_upwards [Seam.eventually_horizon compact p D] with N h
    filter_upwards [hf] with c g
    exact fun _ _ t => g.deep wx we h t (le_sub_iff_add_le.mpr hD)

variable {Y j s}

omit j in
private lemma neg {M : Type*} [Category* M] [Abelian M]
    {X Z : M} {S : Subobject Z} {u : X ⟶ Z}
    (h : S.Factors (-u)) : S.Factors u := by
  rw [← neg_neg u, ← S.factorThru_arrow (-u) h, ← Preadditive.neg_comp]
  exact S.factors_comp_arrow _

lemma turn_dipped {P z l} (h : j.swap.Dipped Y s q P z c l) : j.Dipped Y s q P z c l := by
  intro n
  apply neg
  rw [← j.bead_swap]
  exact h n

lemma turn (h : j.swap.Sprayable Y s) : j.Sprayable Y s :=
  ⟨h.bound.mono fun _ e => e.mono fun _ k u v => turn_dipped (k u v),
    fun q l => (h.deep q l).mono fun _ e => e.mono fun _ k u v t => turn_dipped (k u v t)⟩

variable (Y j s)

include wx we in
lemma sprayable : j.Sprayable Y s := by
  have h := A.val.root_mem
  rw [j.face, Finset.mem_insert, Finset.mem_singleton] at h
  exact h.elim (sprayable_center Y j s wx we) (fun h =>
    turn (sprayable_center Y j.swap s wx we h))

end Jib

end

/-! ## Both edges -/

variable (B : Basin) (Y : Primary) {p : Nat.Primes}
variable (s : Springlet (Y.obj.localRep p))

variable {r : Cabin B.toContext}
variable (e : r.Seats (shoreTip B)) (g : r.Seats (shoreOther B))

include e g

private lemma arm (i : Rope.Center 2) :
    Jib r (shoreTip B) (shoreOther B) (shoreEdge B i) (B.axis 0) (B.axis 1) :=
  ⟨shoreTip_face _, shoreOther_face _, shoreEdge_face .., B.axis.injective.ne (by decide), e, g⟩

private lemma surface (c l q P z)
    (h : ∀ i, (arm B e g i).Dipped Y s q P z c l) :
    Surfaced B Y s e c l q P z :=
  fun n => ⟨sleet g Y s q P z ≫ scat p n _, fun i => h i n⟩

omit e g
private lemma share {ι α β : Type*} [Finite ι] {u : Filter α} {v : Filter β}
    [u.NeBot] [v.NeBot] {P : ι → α → β → Prop}
    (h : ∀ i, ∀ᶠ a in u, ∀ᶠ b in v, P i a b) : ∃ a b, ∀ i, P i a b := by
  obtain ⟨a, ha⟩ := (eventually_all.mpr h).exists
  exact ⟨a, (eventually_all.mpr ha).exists⟩

include e
/-- Edge estimate for the probe. -/
theorem billow (east : B.axis 1 ∈ r.range)
    (wx : (Y.obj.localRep p).DRWeights 0 τ) (we : s.E.DRWeights 0 τ) :
    Billow B Y s e := by
  let g := (seat_single (shoreOther_face B)).mpr east
  have h i := (arm B e g i).sprayable Y s wx we
  constructor
  · obtain ⟨l, c, t⟩ := share fun i => (h i).bound
    exact ⟨c, l, fun P z => surface B Y s e g c l _ P z (fun i => t i P z)⟩
  · intro q l
    obtain ⟨N, c, t⟩ := share fun i => (h i).deep q l
    exact ⟨c, N, fun P z hz => surface B Y s e g c l _ P z (fun i => t i P z hz)⟩

end BSD.P4.Reflex

end OAI.NumberTheory.BirchSwinnertonDyer
