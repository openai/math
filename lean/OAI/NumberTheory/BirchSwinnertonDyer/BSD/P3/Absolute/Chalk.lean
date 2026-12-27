module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Steam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Negative.Develop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Atelier.Key.Peak

/-!
# Interpretive results: description of slot relation spaces

Here we characterize the subobjects used by the pre-descent theorem;
in particular they are exactly sums over pairs of radial day-rims
in the formal input. Thus also a two-way sandwich with sums of
isolating edge ideals (all internal edges are by row inclusion
from a lower degree).

Critical point: the ind-pro *sum* of day-rims maps obviously to
the transferred thickness ideal, but we want equality. It isn't
automatic because viewing the Laurent sections in the formal
world takes intersections with pole-bounded parts! We use the
strictness/diamond calculation once again here to check that
the bounded relations can already be generated at the day level.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute

open P2 SharedCat Formal
open Raw (Curr Book)
open Mobile
open scoped Cut Classical FastTower FastRoll

variable {C : P4.Context} {J : Finset ℝ} {p : Nat.Primes} {I : Type}
variable {W : Coloring}

variable {P Q : Runs I p} {D E : T I p} {τ : Prop}
open Subobject


namespace Negative
open Mesh Radial

variable [Fintype I]
variable {Z : Curr C} (N : Negative J I p τ Z)
variable {s : Faces J} {a : ℝ → Tile p W} {d : Wind I} {i j : ℝ}

abbrev fr (s) (a : ℝ → Tile p W) := N.B.flag τ (N.atRow s a) N.D

def scratch (s) (a : ℝ → Tile p W) (i j : ℝ) (r : ℝ) (n) :=
  (N.B.rim _ _ (N.axis i) (N.axis j) (a i) (a j) r).push
    (N.B.ι τ (N.atRow s a) N.D n)

abbrev chalk (s) (a : ℝ → Tile p W) (d : Wind I) (i j n) :=
  N.scratch s a i j (N.sum a d i j) n

lemma chalk_lock (hi : i ∈ s.val) (hj : j ∈ s.val) (u : i ≠ j) (n) :
    N.chalk s a d i j n ≤ N.lock s a d :=
  (N.B.dust_stage n).trans (N.line_lock hi hj u)

lemma chalk_swap (s) (a : ℝ → Tile p W) (d i j n) :
    N.chalk s a d i j n = N.chalk s a d j i n := by
  rw [chalk,scratch,N.B.rim_swap,sum, add_comm]; rfl

attribute [local instance] Desk.mono_insert IsFiltered.isConnected

lemma scene_chalk (k : ℕ) {e : Edge I} (he : e ∈ edges (N.axes s)) :
    ∃ i ∈ s.val, ∃ j ∈ s.val, i ≠ j ∧ ∃ n,
      (N.desk a).box ((N.desk a).scene τ (N.axes s) k) ⊓
        (N.desk a).K e (thick (N.width a d) e) ≤
      (N.chalk s a d i j n).push ((N.desk a).insertFace τ (N.axes s)) := by
  let G := N.desk a
  let S : Set I := N.axes s
  obtain ⟨ei,ej⟩ := mem_edges.mp he
  have lit : (G.scene τ S k).Lit e := by rw [Shape.Lit,Shape.active_scene]; exact ⟨ei,ej⟩
  rw [G.trace lit (show 0 < thick (N.width a d) e from add_pos (N.width_pos ..) (N.width_pos ..)),
    (G.fits_jump ..).J_eq lit,Shape.active_scene]
  obtain ⟨n,h⟩ := G.jump_delay τ S k
  obtain ⟨i,hi,ie⟩ := Finset.mem_image.mp ei
  obtain ⟨j,hj,je⟩ := Finset.mem_image.mp ej
  refine ⟨i,hi,j,hj,ne_of_apply_ne N.axis (by rw [ie,je]; exact e.ne),n,
    (G.knot_mono Subset.rfl h ((G.N.good _).day ..) ei ej).trans ?_⟩
  have ag : G.tile e.i = a i := by rw [← ie]; exact congrArg a (N.name_at hi)
  have bg : G.tile e.j = a j := by rw [← je]; exact congrArg a (N.name_at hj)
  rw [Desk.knot,Desk.rim,ag,bg,thick,← ie,← je,chalk,scratch,← push_comp,G.ι_insert]
  exact le_rfl

variable (ok : N.Ok)

include ok in
theorem chalkable {U}
    (h : ∀ i ∈ s.val, ∀ j ∈ s.val, i < j → ∀ n,
      (N.chalk s a d i j n).fmap (incl C) ≤ U) :
    (N.lock s a d).fmap (incl C) ⊓ (N.fr s a).bs ≤ U := by
  let G := N.desk a
  rw [← push_le_push_iff ((incl C).map (G.insertFace τ (N.axes s))),
    push_inf, ← fmap_push,N.lock_room]
  refine ((G.insert_bs τ (N.axes s)).inf
      (fun e => fmap_mono _ (G.box_mono (Shape.scene_mono (leOfHom e)))) _).out
    (fun k => ?_)
  rw [inf_comm,← fmap_inf]
  refine le_trans (fmap_mono _ (inf_le_inf le_rfl G.mesh.rel_clique)) ?_
  let q := G.scene τ (N.axes s) k
  let w := N.width a d
  have tr : G.mesh.box q ⊓ G.mesh.clique w (N.axes s) =
      G.mesh.rel w (N.axes s) (G.mesh.box q) :=
    G.mesh.tail_box_trace (P := fun i => ⟨q.lo i,w i,N.width_pos ..⟩)
      (N.labFor ok a).h ok.card (fun _ hi => ⟨by rw [Shape.active_scene]; exact hi,rfl⟩)
  erw [tr,Mesh.rel,fmap_finset_sup]
  refine Finset.sup_le fun e he => ?_
  obtain ⟨i,hi,j,hj,n,m,l⟩ := N.scene_chalk (a := a) (d := d) k he
  refine (fmap_mono _ l).trans ?_
  rw [fmap_push]
  refine push_mono _ ?_
  rcases lt_or_gt_of_ne n with o|o
  · exact h i hi j hj o m
  · rw [N.chalk_swap]; exact h j hj i hi o m

end Negative

section
variable {A : Type*} [Category* A] [Abelian A] {x y : A}

lemma dim_iff (t : FTag x) (S : Subobject x) (V : Subobject t.f) :
    t.dim S ≤ V ↔ S ⊓ t.bs ≤ (V.pull t.bf).push t.ba := by
  rw [FTag.dim,push_le_iff_le_pull,← push_le_push_iff t.ba,push_pull,
    imageSubobject_mono,inf_comm]

lemma dim_lax (t : FTag x) (u : FTag y) {g : x ⟶ y} (h : t.Maps u g) :
    u.dim (t.bs.push g) = imageSubobject h.f := by
  rw [FTag.dim,FTag.bs, ← imageSubobject_mono,← Subobject.image_comp,← h.ba,
    Subobject.image_comp]
  rw [pull_push_of_mono,← Subobject.image_comp,← h.bf,Subobject.image_comp,
    image_eq_top_iff.mpr inferInstance,push_top]

end

namespace Negative
open _root_.CategoryTheory.Subobject hiding le_inf

variable [Fintype I]
variable {Z : Curr C} (N : Negative J I p τ Z)
variable {s : Faces J} {a : ℝ → Tile p W} {d : Wind I} {i j : ℝ}

abbrev part (s) (a : ℝ → Tile p W) (U) :=
  (N.fr s a).dim (fmap (incl C) U)

abbrev layer (s) (a : ℝ → Tile p W) (d) :=
  N.part s a (N.lock s a d)

/-- Description of the fixed-width relations in
`(N.coat r).form` as sum of images of day-rims (`part` on a
day-supported subobject just projects it; recall
`Ledger.flag_b`). -/
theorem chalk_exact (ok : N.Ok) {V} :
    N.layer s a d ≤ V ↔
    ∀ i ∈ s.val, ∀ j ∈ s.val, i < j → ∀ n, N.part s a (N.chalk s a d i j n) ≤ V := by
  refine ⟨fun h i hi j hj u n =>
    ((N.fr s a).dim_mono (fmap_mono _ (N.chalk_lock hi hj u.ne n))).trans h,
    fun h => (dim_iff ..).mpr (N.chalkable ok (fun i hi j hj u n => ?_))⟩
  refine le_trans (le_inf le_rfl ?_) ((dim_iff ..).mp (h i hi j hj u n))
  rw [chalk,scratch,fmap_push]
  exact (push_le_image ..).trans (N.B.flag_b.le n)

def rimSeam (s) (a : ℝ → Tile p W) (e : Cut (T I p)) :=
  imageSubobject (N.B.flag_tr (τ := τ) (le_refl (N.atRow s a))
    (sub_le_self N.D e.2)).f

lemma rimSeam_layer (e) (h : N.roll.ideal _ N.D e ≤ N.lock s a d) :
    N.rimSeam s a e ≤ N.layer s a d := by
  rw [rimSeam,← dim_lax]
  refine (N.fr s a).dim_mono ((push_le_image ..).trans ?_)
  rw [← fmap_image]
  exact fmap_mono _ h

lemma rimSeam_contains (e) (n) {U} (h : U ≤ N.B.finish.ideal _ _ e) :
    N.part s a (U.push (N.B.ι τ (N.atRow s a) N.D n)) ≤ N.rimSeam s a e := by
  rw [rimSeam,← dim_lax]
  refine (N.fr s a).dim_mono ?_
  refine le_trans ?_ (push_mono _ (N.B.flag_b.le n))
  rw [← Subobject.image_comp, ← Functor.map_comp,N.B.ι_tr,← fmap_image,Subobject.image_comp]
  refine fmap_mono _ (push_mono _ (h.trans ?_))
  exact (N.B.finish.image_up _ (sub_add_eq_add_sub ..)).ge

/-- Isolation: even on the closed sectors, every lift in the support
over a compatible label is direct (and there's a finite bound on the
thicknesses there, automatic for direct lifts). -/
def Isolates (x y : Tile p W) (E : Cut Seam) : Prop :=
  E.1.Compact ∧ ∃ r, Thin x y univ r E.1

private lemma choose_edge {U : Atelier J p} (hw : U.Allows W)
    (hi : i ∈ s.val) (hj : j ∈ s.val) (h : i < j)
    (x y : Tile p W) (r) :
    ∃ E, Isolates x y E ∧ Thick x y univ univ r E.1 := by
  obtain ⟨l,hl⟩ : ∃ l, Outer s l := by
    by_cases g : i = prong s
    · exact ⟨j,hj,g ▸ h.ne.symm⟩
    · exact ⟨i,hi,g⟩
  obtain ⟨A,k,m⟩ := Atelier.Key.centered hw s (fun u => if l = u then x else y)
    (fun _ => r)
  refine ⟨pencil A l, ⟨(A.edge_ok l).compact,?_⟩,?_⟩
  · simpa [hl.2] using k.fit.thin hl
  · simpa [hl.2] using m l

/-- Equivalent neighborhood basis in the tuple: finite sums over
pairs of formal isolating edge ideals, one per pair. -/
theorem isolated (ok : N.Ok) {U : Atelier J p} (hw : U.Allows W)
    {V} :
    (∃ d, N.layer s a d ≤ V) ↔
      ∀ i ∈ s.val, ∀ j ∈ s.val, i < j → ∃ E, Isolates (a i) (a j) E ∧
        N.rimSeam s a (seamCut (N.axis i) (N.axis j) E) ≤ V := by
  constructor
  · rintro ⟨d,m⟩ i hi j hj h
    obtain ⟨E,k,th⟩ := choose_edge hw hi hj h (a i) (a j) (N.sum a d i j)
    refine ⟨E,k,(N.rimSeam_layer _ ?_).trans m⟩
    exact (N.sound.dust_thick (N.base.good _) (N.here hi) (N.here hj) k.1 th).trans
      (N.line_lock hi hj h.ne)
  intro keep
  let T := {z : s.val × s.val // (z.1 : ℝ) < z.2}
  have high (i) (hi : i ∈ s.val) (j) (hj : j ∈ s.val) (h : i < j) :
      ∃ r, ∀ b ≥ r, ∀ n, N.part s a (N.scratch s a i j b n) ≤ V := by
    obtain ⟨E,⟨c,r,l⟩,k⟩ := keep i hi j hj h
    refine ⟨r,fun b e n => (N.rimSeam_contains _ n ?_).trans k⟩
    exact N.sound.rim_thin ((N.base.good _).day ..) (N.here hi) (N.here hj)
      (N.ne hi hj h.ne) (N.event_at hi) (N.event_at hj) c (l.mono e)
  choose r k using fun z : T => high z.1.1 z.1.1.2 z.1.2 z.1.2.2 z.2
  obtain ⟨m,e⟩ := Finite.exists_le r
  obtain ⟨n,mn⟩ := exists_nat_ge m
  let d : Wind I := Wind.ofFn fun _ => n
  exact ⟨d,(N.chalk_exact ok).mpr fun i hi j hj h =>
    k ⟨(⟨i,hi⟩,⟨j,hj⟩),h⟩ _ ((e _).trans (mn.trans (N.lt_sum a d i j).le))⟩

end Negative
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
