module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Arc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Immersion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Coordinate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Arc

/-!
# Realizing disks from controlled arcs
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter BSD.Common

namespace BSD.P4.Slicing

open BSD.P2 Topology

local notation "Ω" => AlgebraicClosure ℚ

open PowerSeries

variable {v : AbsPlace} {r s : ℝ} {X Y : Sch Ω}

namespace World

variable (W : World v)

/-- Test rings for a formal series and a disk respectively. -/
abbrev formal : Ω →+* W.K⟦X⟧ := (algebraMap W.K W.K⟦X⟧).comp W.σ
abbrev disk (r : ℝ) : Ω →+* DiskSeries W.K r :=
  (algebraMap W.K (DiskSeries W.K r)).comp W.σ

lemma disk_formal :
    DiskSeries.val.toRingHom.comp (W.disk r) = W.formal := rfl

lemma eval_disk {z : W.K} (h : ‖z‖ < r) :
    (DiskSeries.eval z h).toRingHom.comp (W.disk r) = W.σ :=
  RingHom.ext fun x => (DiskSeries.eval z h).commutes (W.σ x)

lemma res_disk (h : s ≤ r) :
    (DiskSeries.res h).toRingHom.comp (W.disk r) = W.disk s :=
  RingHom.ext fun x => (DiskSeries.res h).commutes (W.σ x)

/-- Restrict disk to formal arc. -/
def val (X : Sch Ω) : X.pt (W.disk r) → X.pt W.formal :=
  X.map _ W.disk_formal

/-- Specialize disk at z. -/
def eval (X : Sch Ω) (z : W.K) (hz : ‖z‖ < r) : X.pt (W.disk r) → X.pt W.σ :=
  X.map _ (W.eval_disk hz)

/-- Restrict to smaller radius. -/
def res (X : Sch Ω) (h : s ≤ r) : X.pt (W.disk r) → X.pt (W.disk s) :=
  X.map _ (W.res_disk h)


lemma val_res (h : s ≤ r) (d : X.pt (W.disk r)) :
    W.val X (W.res X h d) = W.val X d := by
  rw [val, res, X.map_map]
  rfl

lemma eval_res (h : s ≤ r) (z : W.K) (hz : ‖z‖ < s) (d : X.pt (W.disk r)) :
    W.eval X z hz (W.res X h d) = W.eval X z (hz.trans_le h) d := by
  unfold eval res
  rw [X.map_map]
  apply X.map_congr; exact RingHom.ext fun x => DiskSeries.eval_res x h z hz

lemma val_app (f : X ⟶ Y) (d : X.pt (W.disk r)) :
    W.val Y (f.app _ d) = f.app _ (W.val X d) :=
  (f.naturality ..).symm

lemma eval_app (f : X ⟶ Y) (z : W.K) (hz : ‖z‖ < r) (d : X.pt (W.disk r)) :
    W.eval Y z hz (f.app _ d) = f.app _ (W.eval X z hz d) :=
  (f.naturality ..).symm

lemma res_app (f : X ⟶ Y) (h : s ≤ r) (d : X.pt (W.disk r)) :
    W.res Y h (f.app _ d) = f.app _ (W.res X h d) :=
  (f.naturality ..).symm

/-- Disk realizes a given formal arc from Ω. -/
def Realizes (X : Sch Ω) (a : X.Arc) (d : X.pt (W.disk r)) : Prop :=
  W.val X d = X.map _ (Sch.power_triangle W.σ) a


namespace Realizes

variable {W} {a : X.Arc} {d : X.pt (W.disk r)}

lemma res (h : W.Realizes X a d) (e : s ≤ r) :
    W.Realizes X a (W.res X e d) :=
  (W.val_res e d).trans h

lemma map (h : W.Realizes X a d) (f : X ⟶ Y) :
    W.Realizes Y (f.onPts _ a) (f.app _ d) := by
  rw [Realizes] at h ⊢
  rw [val_app, h]
  exact f.naturality ..

lemma center (h : W.Realizes X a d) (hp : ‖(0 : W.K)‖ < r) :
    W.eval X 0 hp d = X.map W.σ rfl (X.center a) := by
  have e : constantCoeff.comp W.formal = W.σ :=
    RingHom.ext fun _ => constantCoeff_C _
  rw [Realizes] at h
  calc
    _ = X.map _ e (W.val X d) := by
      unfold eval val
      rw [X.map_map]
      exact X.map_congr (RingHom.ext fun _ => DiskSeries.eval_at_zero ..) _
    _ = _ := by rw [h]; exact Sch.center_bcArc ..

end Realizes


lemma val_injective (X : Sch Ω) [IsSeparated X.scheme.hom] :
    Function.Injective (W.val (r := r) X) :=
  X.map_injective_sep DiskSeries.val_injective _

lemma Realizes.unique {W : World v} [IsSeparated X.scheme.hom] {a : X.Arc}
    {d d' : X.pt (W.disk r)} (h : W.Realizes X a d) (k : W.Realizes X a d') :
    d = d' :=
  W.val_injective X ((show _ = _ from h).trans k.symm)


lemma realizes_spec {A : Type} [CommRing A] {p : Ω →+* A}
    {J : Type} {x : J → A} (hx : Sch.Generates p x)
    (a : (Sch.spec p).Arc)
    (h : ∀ j, DiskSeries.Converges ((a.1 (x j)).map W.σ) r) :
    ∃ d, W.Realizes (Sch.spec p) a (r := r) d :=
  (hx.mem_range_map _ W.disk_formal DiskSeries.val_injective
    ((Sch.spec p).map _ (Sch.power_triangle W.σ) a)).mpr
      (fun j => ⟨⟨_, h j⟩, rfl⟩)

end World

namespace Scene

variable {I : Type} (S : Scene I)

/-- Track arcs through an étale map knowing the arcs downstairs and centers upstairs. -/
lemma tracks_of_etale (f : X ⟶ Y) [Etale f.scheme.left]
    {a : X.Arc} {b : I → X.Arc}
    (center : S.scalar.Tracks X (X.center a) (fun i => X.center (b i)))
    (image : S.arc.Tracks Y (f.onPts _ a) (fun i => f.onPts _ (b i))) :
    S.arc.Tracks X a b := by
  obtain ⟨t, ht, e⟩ := S.arc_hasLift.etale f image
  have cc : S.scalar.Tracks X (X.center a) (fun i => X.center (t i)) :=
    S.tracks_cc ht
  have eq : (fun i => X.center (t i)) =ᶠ[S.base] fun i => X.center (b i) := by
    apply cc.etale_unique center f
    filter_upwards [e] with i hi
    change f.onPts _ _ = f.onPts _ _
    rw [← f.center_app, ← f.center_app]
    exact congrArg Y.center hi
  apply ht.congr
  filter_upwards [e, eq] with i hi hj
  exact f.arc_ext hj hi


lemma cost_disk_spec {A : Type} [CommRing A] {p : Ω →+* A} (hp : p.FiniteType)
    {a : (Sch.spec p).Arc} {b : I → (Sch.spec p).Arc}
    (h : S.arc.Tracks (Sch.spec p) a b) :
    ∀ᶠ t in S.cost, ∀ W : World t.v, ∃ d, W.Realizes (Sch.spec p) (b t.i) (r := t.c⁻¹) d := by
  obtain ⟨n, x, hx⟩ := Sch.exists_generates hp
  have e : ∀ᶠ t in S.cost, ∀ j, ∀ W : World t.v,
      DiskSeries.Bound (((b t.i).1 (x j)).map W.σ) t.c⁻¹ t.c := by
    apply eventually_all.mpr
    intro j
    exact S.arc_cost (x := fun i => (b i).1 (x j)) ((Control.tracks_spec (C := S.arc) p a b).mp h (x j))
  filter_upwards [e] with t ht W
  exact W.realizes_spec hx (b t.i) (fun j => (ht j W).converges)

/-- Realization of arcs on a disk, with simultaneous cost. -/
lemma cost_disk [LocallyOfFiniteType X.scheme.hom]
    {a : X.Arc} {b : I → X.Arc} (h : S.arc.Tracks X a b) :
    ∀ᶠ t in S.cost, ∀ W : World t.v, ∃ d, W.Realizes X (b t.i) (r := t.c⁻¹) d := by
  obtain ⟨c, hc⟩ := X.exists_affChart_contains a
  obtain ⟨u, rfl⟩ := (c.contains_iff_range _).mp hc
  obtain ⟨y, hy, e⟩ := Control.tracks_lift c.hom h
  filter_upwards [S.cost_disk_spec c.finiteType hy, S.cost_base e] with t ht he W
  obtain ⟨d, hd⟩ := ht W
  rw [← he]
  exact ⟨_, hd.map c.hom⟩

end Scene

namespace Scene

variable {I : Type} (S : Scene I)

/-- A family of non-degenerate arcs with visits back to the original center.
-/
structure Nib (X : Sch Ω) where
  anchor : X.Arc
  regular : X.RegularArc anchor
  arc : I → X.Arc
  regularArc (i : I) : X.RegularArc (arc i)
  tracks : S.arc.Tracks X anchor arc
  touch : I → Ω
  good : S.scalar.Good 0 touch
  visit : ∀ᶠ t in S.cost, ∀ W : World t.v,
    ∃ d, W.Realizes X (arc t.i) (r := t.c⁻¹) d ∧
      ∀ h, W.eval X (W.σ (touch t.i)) h d = X.map W.σ rfl (X.center anchor)

variable {S}

namespace Nib

variable (N : S.Nib X)

abbrev center : X.pts Ω := X.center N.anchor

abbrev pt (i : I) : X.pts Ω := X.center (N.arc i)

lemma tracks_center : S.scalar.Tracks X N.center N.pt :=
  S.tracks_cc N.tracks

def map (f : X ⟶ Y) [Etale f.scheme.left] : S.Nib Y where
  anchor := f.onPts _ N.anchor
  regular := (f.regularArc_iff _).mpr N.regular
  arc i := f.onPts _ (N.arc i)
  regularArc i := (f.regularArc_iff _).mpr (N.regularArc i)
  tracks := N.tracks.map f
  touch := N.touch
  good := N.good
  visit := by
    filter_upwards [N.visit] with t ht W
    obtain ⟨d, hd, e⟩ := ht W
    refine ⟨_, hd.map f, fun h => ?_⟩
    rw [W.eval_app, e, f.center_app]
    exact f.naturality ..


lemma center_map (f : X ⟶ Y) [Etale f.scheme.left] :
    (N.map f).center = f.onPts Ω N.center := f.center_app _

lemma pt_map (f : X ⟶ Y) [Etale f.scheme.left] (i : I) :
    (N.map f).pt i = f.onPts Ω (N.pt i) := f.center_app _

end Nib

local notation "A¹" => GS.space (GS.Ga (AlgebraicClosure ℚ))

lemma eval_linear (W : World v) {x : Ω} {d : DiskSeries W.K r}
    (h : W.Realizes (A¹) (C x + PowerSeries.X) d)
    (z : W.K) (hz : ‖z‖ < r) :
    W.eval (A¹) z hz d = W.σ x + z := by
  change DiskSeries.val d = PowerSeries.map W.σ _ at h
  rw [_root_.map_add, map_C, map_X] at h
  have e : d = algebraMap W.K _ (W.σ x) + DiskSeries.X :=
    DiskSeries.ext _ _ (by rw [h, _root_.map_add, DiskSeries.val_X]; rfl)
  change DiskSeries.eval z hz d = _
  rw [e, _root_.map_add, DiskSeries.eval_X, (DiskSeries.eval _ _).commutes]; rfl


lemma cost_disk_open [LocallyOfFiniteType X.scheme.hom]
    {a : X.Arc} {b : I → X.Arc} (h : S.arc.Tracks X a b)
    (U : X.OpenSub) (hu : U.contains (X.center a)) :
    ∀ᶠ t in S.cost, ∀ W : World t.v, ∃ d, W.Realizes X (b t.i) (r := t.c⁻¹) d ∧
      U.contains d := by
  have : IsLocalHom (constantCoeff (R := Ω)) := ⟨fun _ => isUnit_iff_constantCoeff.mpr⟩
  have hx : U.contains a := (U.contains_map_local_iff a _ _).mp hu
  have : LocallyOfFiniteType U.obj.scheme.hom := by
    rw [← Over.w U.ι.scheme]
    infer_instance
  obtain ⟨y, hy, e⟩ := Control.tracks_lift U.ι (x := ⟨a, hx⟩) h
  filter_upwards [S.cost_disk hy, S.cost_base e] with t ht he W
  obtain ⟨d, hd⟩ := ht W
  rw [← he]
  exact ⟨_, hd.map U.ι, d.2⟩

private def constant (x : X.pts Ω) : X ⟶ X where
  app f _ := X.map f rfl x
  naturality i h _ := by rw [X.map_map]; exact (X.map_congr h _).symm

lemma has_nib_ga (q : X ⟶ A¹) [Etale q.scheme.left]
    [LocallyOfFiniteType X.scheme.hom]
    {x : X.pts Ω} {y : I → X.pts Ω} (hy : S.scalar.Tracks X x y) :
    ∃ N : S.Nib X, N.center = x ∧ (∀ i, N.pt i = y i) ∧
      ∀ i, (q.onPts (PowerSeries Ω) (N.arc i) : PowerSeries Ω) =
        C (R := Ω) (q.onPts Ω (y i)) + PowerSeries.X := by

  let r : Ω := q.onPts Ω x
  let s (i) : Ω := q.onPts Ω (y i)
  have good : S.scalar.Good r s := (Control.tracks_ga ..).mp (hy.map q)
  have good' : S.scalar.Good 0 (fun i => r - s i) := by
    have h : S.scalar.Good r (fun _ => r) := S.scalar.const r
    rw [← sub_self r]
    exact h.sub good
  have tracks : S.arc.Tracks X (q.linearParam x).arc (fun i => (q.linearParam (y i)).arc) := by
    apply S.tracks_of_etale q
    · simpa only [Sch.Param.center] using hy
    · simp only [q.app_linearParam]
      exact (Control.tracks_ga ..).mpr ((S.arc_C good).add S.arc_X)
  refine ⟨⟨_, (q.linearParam x).regular, _, fun i => (q.linearParam (y i)).regular,
    tracks, _, good', ?_⟩, (q.linearParam x).center, (fun _ => (q.linearParam _).center),
    fun _ => q.app_linearParam _⟩
  obtain ⟨U, hu⟩ := Control.exists_eq_open q (𝟙 X) (constant x)
  have hx : U.contains (X.center (q.linearParam x).arc) := by
    rw [Sch.Param.center]
    have e : x = (constant x).onPts Ω x := (X.map_id x).symm
    exact (hu _ (congrArg (q.onPts Ω) e)).mpr e
  filter_upwards [cost_disk_open tracks U hx] with t ht W
  obtain ⟨d, hd, hd'⟩ := ht W
  refine ⟨d, hd, fun h => ?_⟩
  have hr := hd.map q
  rw [q.app_linearParam] at hr

  rw [Sch.Param.center]
  let z := W.σ (r - s t.i)
  refine (hu (W.eval X z h d) ?_).mp (U.contains_map hd' ..)
  change q.app _ (W.eval X z h d) = q.app _ (X.map _ _ x)
  rw [← W.eval_app, eval_linear W hr, q.naturality]
  change W.σ (s t.i) + W.σ (r - s t.i) = W.σ r
  rw [_root_.map_sub, add_sub_cancel]


/-- Controlled parameter arcs centered at a tracked family. -/
lemma has_nib [SmoothOfRelativeDimension 1 X.scheme.hom]
    {x : X.pts Ω} {y : I → X.pts Ω} (hy : S.scalar.Tracks X x y) :
    ∃ N : S.Nib X, N.center = x ∧ N.pt =ᶠ[S.base] y := by
  obtain ⟨c, q, hc, hq⟩ := X.exists_ga_chart x
  obtain ⟨z, rfl⟩ := (c.contains_iff_range _).mp hc
  have : LocallyOfFiniteType (Sch.spec c.a).scheme.hom := by
    have := SmoothOfRelativeDimension.smooth 1 X.scheme.hom
    rw [← Over.w c.hom.scheme]
    infer_instance
  obtain ⟨v, hv, e⟩ := Control.tracks_lift c.hom hy
  obtain ⟨N, h, k, -⟩ := has_nib_ga q hv
  refine ⟨N.map c.hom, ?_, ?_⟩
  · rw [Nib.center_map, h]
  · filter_upwards [e] with i hi
    rw [Nib.pt_map, k]
    exact hi

end Scene
end BSD.P4.Slicing

end OAI.NumberTheory.BirchSwinnertonDyer
