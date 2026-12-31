module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.DeskRaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsPinching

/-!
# Footprints of individual points; merging for raw
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk

open CategoryTheory Shadow Global Filter Topology

variable {k : Type} [Field k] [Points k] (X : Desk k)

namespace Window

variable {X} (V : X.Window)

private lemma tight (x : V.S) :
    ∀ᶠ J in atTop, ∀ {T : CommAlgCat.{0} k} (f g : V.S ⟶ T),
      (∀ r ∈ X.B.word J, f (V.map r) = g (V.map r)) → f x = g x := by
  classical
  obtain ⟨a,n,hx⟩ := principal_surj V.prin x
  obtain ⟨I,hu,ha⟩ := cover_pair V.u a
  refine eventually_atTop.mpr ⟨I, fun J h T f g e =>
    ((V.unit_pow n).map f.hom).mul_left_inj.mp ?_⟩
  change f x * f _ = g x * f _
  rw [← map_mul, hx, e _ (X.B.word_mono h (pow_mem hu n)), ← map_mul, hx,
    e _ (X.B.word_mono h ha)]

lemma on_word [Points.AccessAPI k] (p : Phi V.S) :
    ∃ J, V.toOpen.On (X.B.word J) p := by
  classical
  obtain ⟨s,hs,h⟩ := p.finite_supp
  obtain ⟨J,hJ⟩ := ((eventually_all_finite hs).mpr fun x _ => V.tight x).exists
  refine ⟨J,fun T f g e => ?_⟩
  let E := f.hom.equalizer g.hom
  let i := CommAlgCat.ofHom E.val
  obtain ⟨q,rfl⟩ := h i Subtype.val_injective fun x hx => ⟨⟨_, hJ x hx f g e⟩,rfl⟩
  have : i ≫ f = i ≫ g := CommAlgCat.hom_ext (AlgHom.ext fun x => x.2)
  rw [← Phi.map_comp, ← Phi.map_comp, this]

lemma fuse_on [Points.AccessAPI k] (I) (p : Phi V.S) :
    ∀ᶠ c in X.fuse I, ∀ (V' : X.Window) (i : V.S ⟶ V'.S),
      V.map ≫ i = X.fold c.f ≫ V'.map → V'.toOpen.On (X.B.word c.J) (Phi.map i p) := by
  obtain ⟨J,hJ⟩ := V.on_word p
  refine (Stage.image_coalesce X.Preserves I J).mono fun c hc V' i h T f g e => ?_
  rw [← Phi.map_comp, ← Phi.map_comp]
  apply hJ
  intro x hx
  have : i (V.map x) = V'.map (X.fold c.f x) := congrArg (fun j => j x) h
  change f (i (V.map x)) = g (i (V.map x))
  rw [this]
  exact e _ (X.B.word_mono hc (c.f.map_mem hx))

lemma val_mem [Points.AccessAPI k] (p) (hp : p ∈ V.toOpen.Pb) :
    V.toOpen.val p ∈ V.toOpen.D := by
  obtain ⟨J,hJ⟩ := V.on_word p
  exact V.mem_D J (V.footprint_of J ⟨hp,hJ⟩)

end Window

lemma Maps.travel_triangle {X Y Z : Desk k} [X.Valid] [Y.Valid] [Z.Valid]
    [Points.HeightAPI k] {f : X.R ⟶ Y.R} {g : Y.R ⟶ Z.R} {h : X.R ⟶ Z.R}
    {a b c} (hf : X.Maps Y a f) (hg : Y.Maps Z b g) (hh : X.Maps Z c h)
    (e : f ≫ g = h) (x : X.P) :
    hg.travel (hf.travel x) = hh.travel x := by
  have ef := hf.extends_total.comm; have eg := hg.extends_total.comm
  have : hf.total ≫ hg.total = hh.total := by
    have : Epi X.inc := by
      have aux {R : CommAlgCat.{0} k} (B : Probe R) : Epi B.inc := inferInstance
      exact aux X.probe
    rw [← cancel_epi X.inc, ← Category.assoc, ef, Category.assoc, eg,
      ← Category.assoc, e, hh.extends_total.comm]
  unfold travel
  rw [← this]
  exact (RatPSD.Sends.send_comp ⟨_, fun _ => (hf.q _).le⟩ ⟨_,fun _ => (hg.q _).le⟩ _).symm

variable [X.Geared] [Points.HeightAPI k] [Points.AccessAPI k]

private lemma fuse_D (I) {x} (hx : x ∈ X.board.whole.D) :
    ∀ᶠ c in X.fuse I, (X.fold_maps c.good).travel x ∈ X.whole.footprint c.J := by
  obtain ⟨J,hJ⟩ := X.whole.footprint_of_D hx
  obtain ⟨p,hp,lim⟩ := (X.whole.footprint_iff ..).mp hJ
  refine (eventually_countable_forall.mpr fun n => X.whole.fuse_on I (p n)).mono fun c hc => ?_
  have h := (X.fold_maps c.good).map.whole.repr (X.whole.represents J p hp lim)
  exact (X.whole.footprint_iff ..).mpr ⟨_,fun n => ⟨h.pb n, hc n X.whole _ rfl⟩,h.lim⟩

private lemma fuse_closure (I) {x} (hx : x ∈ X.board.whole.D.topologicalClosure) :
    ∀ᶠ c in X.fuse I, (X.fold_maps c.good).travel x ∈ X.whole.footprint c.J := by
  obtain ⟨y,hy,lim⟩ := mem_closure_iff_seq_limit.mp hx
  exact (eventually_countable_forall.mpr fun n => X.fuse_D I (hy n)).mono fun c hc =>
    (X.whole.closed _).mem_of_tendsto (((X.fold_maps c.good).travel.continuous.tendsto _).comp lim)
      (Eventually.of_forall hc)

variable [HaveOmega k] [HaveComponent k] [ClockRead k] [RatPSD.StepAction] [X.Working]

lemma merge (s : Finset X.pool.I) (J) (h : ∀ p : X.B.Rows, (∀ i ∈ s, p i = i) → p ∈ J) :
    Room.Merges X.move J := by
  intro x hx lim
  obtain ⟨c,hc⟩ := (eventually_countable_forall.mpr fun n => X.fuse_closure s (hx n)).exists
  refine ⟨(X.fold_maps c.good).move, fun n => ⟨_,X.whole.mem_D _ (hc n)⟩, fun _ => rfl,
    X.whole.small_raw hc ?_,?_⟩
  · simpa using! (((X.fold_maps c.good).travel.continuous.tendsto _).comp lim)
  obtain ⟨p,hp,hf⟩ := c.column
  refine ⟨p,h p hp,p,h p hp, (X.row_maps p).travel_triangle (X.fold_maps c.good) (X.row_maps p)
    (CommAlgCat.hom_ext (AlgHom.ext ?_))⟩
  exact hf.map_rowMap p le_rfl
