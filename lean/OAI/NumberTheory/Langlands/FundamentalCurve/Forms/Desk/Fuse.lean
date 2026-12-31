module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Whole
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.DeskMerge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.DeskPb

/-!
# Simultaneous approximation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk

open CategoryTheory Shadow Global Filter Topology

variable {k : Type} [Field k] [Points k] (X : Desk k)
  [Points.AccessAPI k]
private lemma factor_point {R S : CommAlgCat.{0} k} (p : Phi R) :
    ∃ t : Set R, t.Finite ∧
      ∀ (f : R ⟶ S) (A : Subalgebra k S), Set.MapsTo f t A →
        ∃ a, Phi.map f p = Phi.map (CommAlgCat.ofHom A.val) a := by
  obtain ⟨t,fin,g⟩ := p.finite_supp
  refine ⟨t, fin, fun f A h => ?_⟩
  let U := A.comap f.hom
  let i := CommAlgCat.ofHom U.val
  obtain ⟨q,rfl⟩ := g i Subtype.val_injective fun x hx => ⟨⟨x,h hx⟩,rfl⟩
  refine ⟨Phi.map (CommAlgCat.ofHom ((i ≫ f).hom.codRestrict A fun x => x.2)) q, ?_⟩
  rw [← Phi.map_comp, ← Phi.map_comp]; rfl

variable [X.Geared] [HaveComponent k] [ClockRead k]

private lemma fuse_available (s) {p} (hp : p ∈ X.board.whole.Pb) :
    ∀ᶠ c in X.fuse s,
      X.board.whole.val (Phi.map (X.fold c.f) p) ∈ X.Available c.J := by
  obtain ⟨q,rfl⟩ := hp
  obtain ⟨t,fin,h⟩ := factor_point (S := X.R) q
  obtain ⟨B,hB,hb⟩ := X.whole.shelf_finite (fin.image X.d.inc) (by rintro _ ⟨x,_,rfl⟩; exact x.2)
  obtain ⟨u,hu,clear⟩ := hB.bounded
  obtain ⟨d,rfl⟩ := hu.unit
  have folds (x) := Stage.map_coalesce X.Preserves s x
  filter_upwards [folds d.val, folds d⁻¹.val,
    (eventually_all_finite fin).mpr fun x _ => folds (X.d.inc x)] with c hd hi ht
  let A := X.B.word c.J ⊓ B.map c.f.map
  obtain ⟨a,ha⟩ := h (X.d.inc ≫ X.fold c.f) A fun x hx =>
    ⟨ht x hx, _, hb ⟨x,hx,rfl⟩, rfl⟩
  refine ⟨A, inf_le_left, ⟨Units.map c.f.map.toMonoidHom d, hd, hi, ?_⟩, a, ?_⟩
  · rintro _ ⟨_,x,hx,rfl⟩
    change X.strict (c.f.map d.val * c.f.map x)
    rw [← map_mul]
    apply c.good.strict
    obtain ⟨y,hy,e⟩ := clear x hx
    change y = d.val * x at e
    exact e ▸ hy
  rw [← Phi.map_comp]
  exact congrArg X.board.whole.val ha

variable [Points.HeightAPI k] [HaveOmega k] [RatPSD.StepAction]

private lemma fuse_word [X.Working] {s y} (hy : X.Held s y) :
    ∀ᶠ c in X.fuse s, X.OnWord c.J y := by
  obtain ⟨a,ha⟩ := X.raw.base.repr ⟨y,hy.1⟩
  refine (eventually_countable_forall.mpr fun n =>
    X.fuse_available s (ha.pb n)).mono fun c hc => ?_
  have m := X.fold_maps c.good
  have hy' : m.travel y = y := by
    obtain ⟨p,hp,f⟩ := c.column
    have e : X.row p ≫ X.fold c.f = X.row p :=
      CommAlgCat.hom_ext (AlgHom.ext (f.map_rowMap p le_rfl))
    have h : (X.row_maps p).travel y = y := hy.2 p hp
    rw [← h, (X.row_maps p).travel_triangle m (X.row_maps p) e]
  rw [← hy']
  exact mem_closure_of_tendsto (m.map.whole.repr ha).lim (Eventually.of_forall hc)

theorem holds_words : HoldsWords k := by
  intro X _ eqp ι _ s y hy
  have : X.Geared := ⟨eqp⟩
  obtain ⟨c,h⟩ := (eventually_countable_forall.mpr fun i => X.fuse_word (hy i)).exists
  exact ⟨_, c.subset, h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk
