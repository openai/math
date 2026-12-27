module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Same
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.AccessMark
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster.Dazzle

/-!
# Factoring the stellar switch

* `pointMap_adm`: raw then phase on target.
* `glow`: assembled phase on qualitative families.
* `exists_tracks`: sawtooth test.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch

open _root_.CategoryTheory CategoryTheory SharedCat P3.Stars

variable {s : Finset ℝ} (e : Epoch) (hs : e.Zone s)

theorem pointMap_adm (k : Docking) {q r} {A B : Short s}
    {a} (h : Adm a q r A B) :
    e.pointMap hs k q r h.le = e.pointRaw hs k h ≫ e.phase hs k r B A.val.root := by
  rw [pointMap, atlas_eq, Pilot.atlas_eq _ _ _ h.can]
  exact (e.phase hs).go_adm k h

theorem phase_tracks (k : Docking) (r : ℝ) (B : Short s)
    {x} (hx : B.val.Leaf x) :
    Mirror.Tracks (e.y hs k r) B x
      (fun _ hz => e.pointMap hs k r r hz.le)
      (e.phase hs k r B x) := by
  exact Roster.tracks e hs k r B hx (fun _ => e.pointMap hs k r r)
    (fun _ h => e.pointMap_same hs k _ h.center le_rfl)

theorem exists_tracks (k : Docking) {q r} {A B : Short s}
    {a} (h : Adm a q r A B) (root : A.val.root ≠ B.val.root) :
    ∃ φ, e.pointMap hs k q r h.le = e.pointRaw hs k h ≫ φ ∧
      Mirror.Tracks (e.y hs k r) B A.val.root
        (fun _ hz => e.pointMap hs k r r hz.le) φ :=
  ⟨_, e.pointMap_adm hs k h,
   e.phase_tracks hs k r B ⟨h.le.1 A.val.root_mem, root⟩⟩

theorem pointMap_eq_pointRaw (k : Docking) {q r} {A B : Short s}
    {a} (h : Adm a q r A B) (root : A.val.root = B.val.root) :
    e.pointMap hs k q r h.le = e.pointRaw hs k h :=
  e.pointMap_same hs k _ root (h.can.same root)

theorem pointMap_eq_pointRaw_mono (k : Docking) {q r} {A B : Short s}
    (le : A ≤ B) (root : A.val.root = B.val.root) (cut : q ≤ r) :
    e.pointMap hs k q r le =
      e.pointRaw hs k (Adm.same (A := A.val) le root cut) :=
  e.pointMap_same hs k le root cut

variable {I : Type}

/-- Object with a fixed star and cutoff. -/
abbrev halo {b : Bgt I} {k : I → Docking} (hk : b.Orb k)
    (q : ℝ) (A : Short s) : PCat (e.base s b) :=
  (hk.good e q A).y hs

variable {b : Bgt I} {k : I → Docking} (hk : b.Orb k)
variable {A B : Short s}

/-- Single arrow at fixed source and target stars and cutoffs. -/
abbrev hop (q r : ℝ) (le : A ≤ B) : e.halo hs hk q A ⟶ e.halo hs hk r B :=
  (hk.good e q A).flux (hk.good e r B) hs (.fixed _ _ le)

/-- Raw version of hop, if admissible. -/
abbrev skip {a q r} (h : Adm a q r A B) :
    e.halo hs hk q A ⟶ e.halo hs hk r B :=
  (hk.good e q A).raw (hk.good e r B) hs (fun _ => h)

theorem phase_hasDel (r : ℝ) (le : A ≤ B) {a} (ha : A.val.Delay a B.val) :
    PCat.HasDel (e.halo hs hk r B) (e.halo hs hk r B) (min 0 a)
      (fun i => e.phase hs (k i) r B A.val.root) := by
  have ht : PCat.HasDel (e.halo hs hk r B) (e.halo hs hk r B) (min 0 a)
      (fun _ => PCat.time _ a) :=
    PCat.HasDel.of_arrow _ (PCat.del_time _ a) (fun _ => rfl)
  exact (ht.comp_zero ((e.glint hs).toBound.via_delay (hk.good e r B)
    (A := fun _ => A) (fun _ => le) (fun _ => ha))).congr
      (fun i => (e.phase hs).fromTime_shift a (k i) r B A.val.root)

/-- Phase on a fixed target, for a switch from A. -/
@[instance_reducible]
def glow (r : ℝ) (le : A ≤ B) :
    e.halo hs hk r B ⟶ e.halo hs hk r B :=
  (e.phase_hasDel hs hk r le (Short.exists_delay le).choose_spec).gather

theorem glow_point (r : ℝ) (le : A ≤ B) (i : I) :
    (PCat.point _ i).map (e.glow hs hk r le) =
      e.phase hs (k i) r B A.val.root := rfl

theorem glow_del (r : ℝ) (le : A ≤ B) {a} (ha : A.val.Delay a B.val) :
    Del (min 0 a) (e.glow hs hk r le) :=
  (e.phase_hasDel hs hk r le ha).del_gather

theorem hop_adm {a q r} (h : Adm a q r A B) :
    e.hop hs hk q r h.le = e.skip hs hk h ≫ e.glow hs hk r h.le := by
  apply PCat.point_ext
  intro i
  rw [Functor.map_comp, glow_point]
  exact e.pointMap_adm hs (k i) h

theorem scheme_hop (q : ℝ → ℝ) (f : A ⟶ B) :
    (e.scheme hs hk q).map f =
      e.hop hs hk (q A.val.root) (q B.val.root) (leOfHom f) := rfl

@[simp] theorem hop_refl (q : ℝ) (A : Short s) :
    e.hop hs hk q q (le_refl A) = 𝟙 _ :=
  Good.flux_id ..

@[reassoc] theorem hop_comp (q r t : ℝ) {D : Short s} (h : A ≤ B) (g : B ≤ D) :
    e.hop hs hk q r h ≫ e.hop hs hk r t g = e.hop hs hk q t (h.trans g) :=
  Good.flux_comp ..

theorem hop_same {a q r} (h : Adm a q r A B) (root : A.val.root = B.val.root) :
    e.hop hs hk q r h.le = e.skip hs hk h := by
  apply PCat.point_ext
  intro i
  exact e.pointMap_eq_pointRaw hs (k i) h root

theorem hop_del (q r) (le : A ≤ B) {a} (ha : A.val.Delay a B.val) :
    Del a (e.hop hs hk q r le) :=
  (hk.good e q A).flux_del (hk.good e r B) hs (.fixed _ _ le) (fun _ => ha)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch
