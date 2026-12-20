module

public import OAI.NumberTheory.BSD.Prob.Label.StageDefs
public import OAI.NumberTheory.BSD.Prob.Label.Map
public import OAI.NumberTheory.BSD.Cat.Arrow.Proj
public import OAI.NumberTheory.BSD.Cat.Arrow.Metric

/-!
# The projection associated to a cell

Also intertwining in Stage, as a relation compatible with generating
events.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

variable {C : ShaFiniteness.Stage} [C.Full] {X Y Z : C.Obj}

namespace Cell

/-- Projection onto `yes` along `no`. -/
def proj (p : Cell X.Cut) : X ⟶ₒ X :=
  p.yes.project p.no p.isCompl

lemma isProj (p : Cell X.Cut) : p.proj.IsProj p.yes :=
  Cut.isProj_project ..

@[simp] lemma proj_sq (p : Cell X.Cut) : p.proj * p.proj = p.proj := p.isProj.sq

@[simp] lemma range_proj (p : Cell X.Cut) : p.proj.range = p.yes := p.isProj.range

@[simp] lemma ker_proj (p : Cell X.Cut) : p.proj.ker = p.no :=
  Cut.ker_project ..

@[simp] lemma rk_proj (p : Cell X.Cut) : p.proj.rk = len p.yes := p.isProj.rk

variable {p q : Cell X.Cut} {e : X ⟶ₒ X}

lemma proj_injective : Function.Injective (proj : Cell X.Cut → X ⟶ₒ X) := by
  intro p q he
  exact Cell.ext (by rw [← range_proj, ← range_proj, he]) (by rw [← ker_proj, ← ker_proj, he])

@[simp] lemma proj_inj : p.proj = q.proj ↔ p = q := proj_injective.eq_iff

lemma proj_eq (he : e.IsProj p.yes) (hk : e.ker = p.no) : p.proj = e :=
  Cut.project_eq _ _ _ he hk

@[simp] lemma proj_bot : (⊥ : Cell X.Cut).proj = 0 :=
  proj_eq Hom.IsProj.zero (by ext; simp)

@[simp] lemma proj_top : (⊤ : Cell X.Cut).proj = 1 :=
  proj_eq Hom.IsProj.one (by ext; simp)

lemma proj_compl (p : Cell X.Cut) : pᶜ.proj = 1 - p.proj :=
  (Cut.one_sub_project ..).symm

/-- Cell from idempotent. -/
def ofProj (e : X ⟶ₒ X) : Cell X.Cut := split e.range e.ker

lemma proj_ofProj (he : e * e = e) : (ofProj e).proj = e := by
  have h : e.IsProj e.range := ⟨he,rfl⟩
  rw [ofProj, split_eq h.isCompl]
  exact proj_eq h rfl

@[simp] lemma ofProj_proj (p : Cell X.Cut) : ofProj p.proj = p := by simp [ofProj]

lemma range_proj_set :
    range (proj : Cell X.Cut → X ⟶ₒ X) = {e | e * e = e} :=
  Set.ext fun _ => ⟨by rintro ⟨p,rfl⟩; exact p.proj_sq, fun h => ⟨_,proj_ofProj h⟩⟩

lemma comap_proj (p : Cell X.Cut) (u : X.Cut) :
    p.proj.comap u = (u ⊓ p.yes) ⊔ p.no := by
  rw [p.isProj.comap_eq, ker_proj, inf_comm]

lemma map_proj (p : Cell X.Cut) (u : X.Cut) : p.proj.map u = p.image u :=
  eq_of_forall_ge_iff fun v => by rw [p.proj.gc .., comap_proj, image_le_iff]

lemma preserves_iff_stable {u : X.Cut} : p.Preserves u ↔ p.proj.Stable u := by
  rw [p.isProj.stable_iff, ker_proj]; rfl

lemma comm_iff_commute : p.Comm q ↔ Commute p.proj q.proj := by
  rw [q.isProj.commute_iff, q.ker_proj, ← preserves_iff_stable, ← preserves_iff_stable]
  rfl

lemma Comm.commute (h : p.Comm q) : Commute p.proj q.proj := comm_iff_commute.mp h

lemma proj_mul_eq_zero : p.proj * q.proj = 0 ↔ q.yes ≤ p.no := by
  rw [q.isProj.mul_eq_zero_iff, p.ker_proj]

lemma Comm.proj_meet (h : p.Comm q) : (p.meet q).proj = p.proj * q.proj := by
  refine proj_eq ?_ ?_
  · rw [h.yes_meet]
    exact p.isProj.mul_of_commute q.isProj h.commute
  · rw [← ker_proj]
    refine eq_of_forall_le_iff fun u => ?_
    rw [← Hom.comap_bot, ← Hom.comap_bot, ← Hom.gc _ _ _, ← Hom.gc _ _ _,
      Hom.mul_map, map_proj, map_proj, map_proj, h.image_meet]

lemma Comm.proj_join (h : p.Comm q) :
    (p.join q).proj = p.proj + q.proj - p.proj * q.proj := by
  rw [join, proj_compl, h.compl_left.compl_right.proj_meet, proj_compl, proj_compl,
    sub_mul, mul_sub, one_mul, one_mul, mul_sub, mul_one]
  abel

lemma proj_join_disjoint (h : p ≤ qᶜ) : (p.join q).proj = p.proj + q.proj := by
  rw [(comm_compl.mp (comm_of_le h)).proj_join, proj_mul_eq_zero.mpr h.2, sub_zero]

lemma dist_proj (p q : Cell X.Cut) :
    dist p.proj q.proj = (dist p.yes q.yes + dist p.no q.no) / 2 := by
  have e (p q : Cell X.Cut) :
      dist p.proj q.proj = gap p.yes q.yes + gap p.no q.no := by
    rw [Hom.dist_eq, p.isProj.rk_sub q.isProj, ker_proj, ker_proj]
  have e' := e q p
  rw [dist_comm] at e'
  rw [dist_eq_d1 p.yes, dist_eq_d1 p.no, d1_eq, d1_eq]
  linarith [e p q]

lemma Comm.dist_proj (h : p.Comm q) : dist p.proj q.proj = dist p q := by
  rw [Cell.dist_proj, h.dist_no, h.dist_eq]
  ring

lemma lipschitz_proj : LipschitzWith 1 (proj : Cell X.Cut → X ⟶ₒ X) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [dist_proj, NNReal.coe_one]
  linarith [dist_yes_le p q, dist_no_le p q]

@[fun_prop] lemma continuous_proj : Continuous (proj : Cell X.Cut → X ⟶ₒ X) :=
  lipschitz_proj.continuous

lemma antilipschitz_proj : AntilipschitzWith 2 (proj : Cell X.Cut → X ⟶ₒ X) := by
  refine AntilipschitzWith.of_le_mul_dist fun p q => ?_
  rw [dist_proj, NNReal.coe_ofNat, mul_div_cancel₀ _ (by norm_num), dist_eq_max]
  exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)

variable {f : X ⟶ₒ Y} {r : Cell Y.Cut}

lemma intertwines_iff : p.Intertwines f r ↔ f.comp p.proj = r.proj.comp f :=
  (Cut.project_intertwines_iff ..).symm

lemma Intertwines.square (h : p.Intertwines f r) :
    f.comp p.proj = r.proj.comp f := intertwines_iff.mp h

lemma Intertwines.map_image (h : p.Intertwines f r) (u : X.Cut) :
    f.map (p.image u) = r.image (f.map u) := by
  rw [← map_proj, ← map_proj, ← Hom.comp_map, h.square, Hom.comp_map]

lemma Intertwines.compl (h : p.Intertwines f r) : pᶜ.Intertwines f rᶜ := h.symm

lemma Intertwines.preserves_map (h : p.Intertwines f r) {u : X.Cut} (hu : p.Preserves u) :
    r.Preserves (f.map u) := by
  rw [preserves_iff_image, ← h.map_image]
  exact f.map_mono hu.image_le

lemma Intertwines.preserves_comap (h : p.Intertwines f r) {v : Y.Cut} (hv : r.Preserves v) :
    p.Preserves (f.comap v) := by
  rw [preserves_iff_image, ← Hom.gc _ _ _, h.map_image]
  exact (r.image_mono (f.gc.l_u_le v)).trans hv.image_le

lemma Intertwines.preserves_range (h : p.Intertwines f r) : r.Preserves f.range :=
  h.preserves_map p.preserves_top

lemma Intertwines.preserves_ker (h : p.Intertwines f r) : p.Preserves f.ker :=
  h.preserves_comap r.preserves_bot

lemma Intertwines.map_inf_yes (h : p.Intertwines f r) {u : X.Cut} (hu : p.Preserves u) :
    f.map (u ⊓ p.yes) = (f.map u ⊓ r.yes) := by
  rw [← hu.image_eq, h.map_image, (h.preserves_map hu).image_eq]

lemma Intertwines.map_yes (h : p.Intertwines f r) : f.map p.yes = f.range ⊓ r.yes := by
  simpa using h.map_inf_yes p.preserves_top

lemma Intertwines.comap_yes (h : p.Intertwines f r) : f.comap r.yes = f.ker ⊔ p.yes := by
  rw [← f.comap_map, h.map_yes, f.comap_inf]
  exact (inf_eq_right.mpr ((f.gc ..).mp (f.map_le_range _))).symm

lemma Intertwines.comp {g : Y ⟶ₒ Z} {s : Cell Z.Cut}
    (h : r.Intertwines g s) (k : p.Intertwines f r) : p.Intertwines (g.comp f) s := by
  unfold Intertwines
  rw [Hom.comp_map, Hom.comp_map]
  exact ⟨(g.map_mono k.1).trans h.1, (g.map_mono k.2).trans h.2⟩

lemma closed_intertwines (f : X ⟶ₒ Y) : ClosedRel (fun p r => Intertwines p f r) where
  top := ⟨le_top, f.map_bot.le⟩
  compl := Intertwines.compl
  meet h k u v := by
    unfold Intertwines
    rw [h.yes_meet, k.yes_meet, h.no_meet, k.no_meet, f.map_sup]
    exact ⟨le_inf ((f.map_mono inf_le_left).trans u.1) ((f.map_mono inf_le_right).trans v.1),
      sup_le_sup u.2 v.2⟩
  isClosed := by
    simp only [intertwines_iff]
    apply isClosed_eq <;> fun_prop

end Cell

namespace Label

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {x : Label X.Cut α} {y : Label Y.Cut α} {z : Label Z.Cut α}
variable {f : X ⟶ₒ Y}

/-- Projection assigned to an event. -/
def proj (x : Label X.Cut α) (s : Set α) : X ⟶ₒ X := (x.cell s).proj

@[simp] lemma range_proj (x : Label X.Cut α) (s : Set α) : (x.proj s).range = x.ev s :=
  Cell.range_proj _

@[simp] lemma proj_univ (x : Label X.Cut α) : x.proj univ = 1 := by simp [proj]
@[simp] lemma proj_empty (x : Label X.Cut α) : x.proj ∅ = 0 := by simp [proj]

lemma proj_compl (x : Label X.Cut α) {s : Set α} (hs : MeasurableSet s) :
    x.proj sᶜ = 1 - x.proj s := by rw [proj, x.cell_compl hs, Cell.proj_compl]; rfl

lemma proj_inter (x : Label X.Cut α) {s t : Set α} (ht : MeasurableSet t) :
    x.proj (s ∩ t) = x.proj s * x.proj t := by
  rw [proj, x.cell_inter ht, (x.cell_comm ..).proj_meet]; rfl

lemma proj_union (x : Label X.Cut α) {s t : Set α}
    (hd : Disjoint s t) (ht : MeasurableSet t) :
    x.proj (s ∪ t) = x.proj s + x.proj t := by
  rw [proj, x.cell_union]
  apply Cell.proj_join_disjoint
  rw [← x.cell_compl ht]
  exact x.cell_mono hd.subset_compl_right

lemma preserves_iff_proj {u : X.Cut} :
    x.Preserves u ↔ ∀ s, MeasurableSet s → (x.proj s).Stable u :=
  ⟨fun h s _ => Cell.preserves_iff_stable.mp (h s),
    fun h => preserves_of_meas fun s hs => Cell.preserves_iff_stable.mpr (h s hs)⟩

lemma comm_iff_proj {z : Label X.Cut β} :
    x.Comm z ↔ ∀ s t, MeasurableSet s → MeasurableSet t →
      Commute (x.proj s) (z.proj t) :=
  ⟨fun h s t _ _ => (h s t).commute, fun h => comm_of_meas fun s t hs ht =>
    Cell.comm_iff_commute.mpr (h s t hs ht)⟩

lemma intertwines_iff_rel :
    x.Intertwines f y ↔ x.Rel (fun p q => p.Intertwines f q) y := by
  refine ⟨fun h s hs => ⟨h s hs, ?_⟩, fun h s hs => (h s hs).1⟩
  rw [x.no_cell hs, y.no_cell hs]
  exact h _ hs.compl

lemma Intertwines.cell (h : x.Intertwines f y) (s : Set α) :
    (x.cell s).Intertwines f (y.cell s) :=
  (intertwines_iff_rel.mp h).all s

lemma Intertwines.ev (h : x.Intertwines f y) (s : Set α) :
    f.map (x.ev s) ≤ y.ev s := (h.cell s).1

lemma Intertwines.square (h : x.Intertwines f y) (s : Set α) :
    f.comp (x.proj s) = (y.proj s).comp f := (h.cell s).square

lemma intertwines_iff_proj :
    x.Intertwines f y ↔
      ∀ s, MeasurableSet s → f.comp (x.proj s) = (y.proj s).comp f :=
  ⟨fun h s _ => h.square s, fun h => intertwines_iff_rel.mpr fun s hs =>
    Cell.intertwines_iff.mpr (h s hs)⟩

lemma Intertwines.preserves_ker (h : x.Intertwines f y) : x.Preserves f.ker :=
  fun s => (h.cell s).preserves_ker

lemma Intertwines.preserves_range (h : x.Intertwines f y) : y.Preserves f.range :=
  fun s => (h.cell s).preserves_range

lemma Intertwines.preserves_map (h : x.Intertwines f y) {u : X.Cut} (hu : x.Preserves u) :
    y.Preserves (f.map u) := fun s => (h.cell s).preserves_map (hu s)

lemma Intertwines.preserves_comap (h : x.Intertwines f y) {v : Y.Cut} (hv : y.Preserves v) :
    x.Preserves (f.comap v) := fun s => (h.cell s).preserves_comap (hv s)

lemma Intertwines.map_ev (h : x.Intertwines f y) (s : Set α) :
    f.map (x.ev s) = f.range ⊓ y.ev s := (h.cell s).map_yes

lemma Intertwines.comap_ev (h : x.Intertwines f y) (s : Set α) :
    f.comap (y.ev s) = f.ker ⊔ x.ev s := (h.cell s).comap_yes

lemma Intertwines.comp {g : Y ⟶ₒ Z} (h : y.Intertwines g z) (k : x.Intertwines f y) :
    x.Intertwines (g.comp f) z :=
  fun s _ => ((h.cell s).comp (k.cell s)).1

lemma intertwines_id (x : Label X.Cut α) : x.Intertwines X.id x :=
  fun _ _ => (Hom.id_map _).le

lemma Intertwines.map' (h : x.Intertwines f y) {g : α → β}
    (hx : AEMeasurable g x.mass) (hy : AEMeasurable g y.mass) :
    (x.map g).Intertwines f (y.map g) :=
  intertwines_iff_rel.mpr ((intertwines_iff_rel.mp h).map' hx hy)

lemma Intertwines.map (h : x.Intertwines f y) {g : α → β} (hg : Measurable g) :
    (x.map g).Intertwines f (y.map g) :=
  h.map' hg.aemeasurable hg.aemeasurable

lemma intertwines_of_generateFrom {D : Set (Set α)}
    (hD : ‹MeasurableSpace α› = MeasurableSpace.generateFrom D)
    (h : ∀ s ∈ D, (x.cell s).Intertwines f (y.cell s)) : x.Intertwines f y :=
  intertwines_iff_rel.mpr (rel_of_generateFrom hD (Cell.closed_intertwines f) h)

/-- Intertwining arrows form a closed set. -/
lemma isClosed_intertwines (x : Label X.Cut α) (y : Label Y.Cut α) :
    IsClosed {f | x.Intertwines f y} := by
  simp only [intertwines_iff_proj, ofPred_forall]
  refine isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq ?_ ?_ <;> fun_prop

end Label
end OAI.NumberTheory.BSD
