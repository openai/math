module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Pair

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

section Abstract
open HX HX.Knobs
variable {G : Scale} {S : Sig G} {C : HX G S} {a b : S.Wire}

/-- `(x,y) ↦ x - f y`. -/
@[internal] def delta (f : S.Arr b a) : S.Arr (prod a b) a :=
  fst _ _ - f.comp (snd _ _)

theorem image_delta (U : C.Zone a) (V : C.Zone b) (f : S.Arr b a) :
    (U.prod V).image (delta f) = U ⊔ V.image f := by
  ext
  simp [delta,hx_mem,Pin.exists_pair]
  constructor
  · rintro ⟨x,y,⟨u,v⟩,rfl⟩
    exact ⟨x,u,-y,V.neg_mem v,by simp [sub_eq_add_neg]⟩
  · rintro ⟨x,u,y,v,rfl⟩
    exact ⟨x,-y,⟨u,V.neg_mem v⟩,by simp⟩

theorem sup_dim_test {U V : C.Zone a} :
    (U ⊔ V).dim ≤ U.dim ↔ V ≤ U :=
  ⟨fun h => sup_eq_left.mp (Zone.eq_of_le_of_dim_ge le_sup_left h).symm,
    fun h => by rw [sup_eq_left.mpr h]⟩

end Abstract

set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod FQ.Input.pair FQ.Input.pairShape FQ.Input.reg HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

namespace Batch
variable (x : Batch a) (y : Batch b)

@[internal] def fringe (f : z.sig.Arr b a) : Scan (x.pair y).stage :=
  (x.pair y).scan (delta f)

/-- Extract y slots. -/
@[internal] def Project (f : z.sig.Arr a b) :=
  ★(x.ctx.Project y.ctx (liftHom f))

variable {x y} (ω : Oracle.Eye)

/-- Length of sum by difference read. -/
theorem fringe_record (v : Mode z) (h : x.Ready) (k : y.Ready) (f : z.sig.Arr b a) :
    Record ω ((x.fringe y f).tap v (span v))
      (x.pane ω v h ⊔ (y.pane ω v k).image f).dim := by
  rw [← image_delta,← pane_pair]
  exact image_record ..

theorem fringe_sale (h : x.Ready) (k : y.Ready) (f : z.sig.Arr b a) :
    Record ω (x.fringe y f).one (x.sale ω h ⊔ (y.sale ω k).image f).dim := by
  simpa only [span_cold] using! fringe_record ω (cold z) h k f

@[internal] def diffRead (x t : Batch a) : Oracle.Read :=
  ★[F := z.f](fun w => (F.reader.table w).diff x t)

theorem diff_reads (h : x.Ready) {t : Batch a} (k : t.Ready) :
    Reads z ω (x.diffRead t) (x.sale ω h ⊔ t.sale ω k).dim := by
  have r := (fringe_sale ω h k (HX.Knobs.id _)).reads
  rwa [HX.Zone.image_id, show (x.fringe t (HX.Knobs.id _)).one.reader = x.diffRead t
    from by standardize; rfl] at r

/-- Local hot pane transports arrows that respect cold panes. -/
theorem vectors (h : x.Ready) (k : y.Ready) (f : z.sig.Arr a b)
    (le : (x.sale ω h).image f ≤ y.sale ω k) (v : Mode z) :
    (x.pane ω v h).image f ≤ y.pane ω v k := by
  rw [← sup_dim_test, ← (fringe_record ω v k h f).fare, pane_dim,
    ← sale_dim ω _ k, ← sup_eq_left.mpr le]
  rw [← (fringe_sale ω k h f).fare]
  exact (y.fringe x f).cool ω (k.pair h) v (span_size v).2 (span_size v).1

theorem pane_le (h : x.Ready) {u : Batch a} (k : u.Ready)
    (le : x.sale ω h ≤ u.sale ω k) (v : Mode z) :
    x.pane ω v h ≤ u.pane ω v k := by
  simpa using vectors ω h k (HX.Knobs.id _) (by simpa) v

theorem pane_eq (h : x.Ready) {u : Batch a} (k : u.Ready)
    (e : x.sale ω h = u.sale ω k) (v : Mode z) :
    x.pane ω v h = u.pane ω v k :=
  le_antisymm (pane_le ω h k e.le v) (pane_le ω k h e.ge v)

variable {f : z.sig.Arr a b}

theorem Project.ready (p : x.Project y f) (h : x.Ready) : y.Ready :=
  h.project (by standardize with p; exact ⟨_,p⟩)

/-- Sublot gives image: compare lengths and length of sum by marginals. -/
theorem Project.image (p : x.Project y f) (h : x.Ready) :
    (x.sale ω h).image f = y.sale ω (p.ready h) := by
  have k := p.ready h
  apply HX.Zone.eq_of_le_of_dim_ge
  · rw [← sup_dim_test]
    apply le_of_eq
    let g := HX.Knobs.id b
    have e := Scan.marginal ω (y.fringe x f) (y.fringe y g) (k.pair h) (by
      standardize with p
      exact ⟨_,(Ctx.Project.of_reindex (y.prodView y).symm).comp
        (((Ctx.Project.refl _).prod p).comp (.of_reindex (y.prodView x))),fun _ _ => Iff.rfl⟩)
    rw [Scan.h,Scan.h,(fringe_sale ω k h f).fare,(fringe_sale ω k k _).fare] at e
    simpa [g] using e
  · have e := Scan.marginal ω (x.scan f) (y.scan (HX.Knobs.id _)) h (by
      standardize with p; exact ⟨_,p,fun _ _ => Iff.rfl⟩)
    rw [x.scan_eq ω h,y.scan_eq ω k,HX.Zone.image_id] at e
    exact e.ge
