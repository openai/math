module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Studio.Studio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Mirror
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress.Res
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Hub

/-!
# Gauge choices on ribbons

The band reference is always a pane (star with no edges) and we
give the pane its hub gauge. The comparison for setting all the
gauges is through their common raise; the activation theorem will
guarantee it works.

Then, on that band gauge, we choose section gauges by the selector
and the default long read. No activation theorem needed yet.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Choice

open Studio Log _root_.CategoryTheory CategoryTheory

section

variable (r : Ribbon) (C : Context)

abbrev base (v : Site) (k l : ℝ) : Dress C :=
  ((r.wireData C).cellB v k l).dress C (r.axes C)

abbrev raised (v : Site) (k l : ℝ) : Dress C :=
  base (r.raise v.spare) C v k l

/-- The desired comparison across the raise. -/
@[expose] def Match (b t : Dress C) (M : Dress C) (g : Gauge b.raw) : Prop :=
  ∃ e : M.raw = g.raw, eqToHom e ≫ g.inv ≫ b.res t = M.res t

abbrev Target (v k l) (g : Gauge (base r C v k l).raw) : Prop :=
  g.Over (C.inBlock (r.axes C)) ∧
  Match C (base r C v k l) (raised r C v k l) ((r.mirror v).hubDress C v k l) g

open Classical in
def band (v k l) : Gauge (base r C v k l).raw :=
  if r.pane = r then r.hub C v k l
  else if h : ∃ g, Target r C v k l g then h.choose
  else Gauge.id _

lemma band_pane (hp : r.pane = r) (v k l) :
    band r C v k l = r.hub C v k l := by rw [band,ite_eq_left hp]

lemma band_target (hp : r.pane ≠ r) (v k l)
    (h : ∃ g, Target r C v k l g) :
    Target r C v k l (band r C v k l) := by
  rw [band,ite_eq_right hp,dite_eq_left h]
  exact h.choose_spec

variable {r C}

lemma band_over (hr : r.Valid C) (d : (r.wireData C).Valid C) (v k l) :
    (band r C v k l).Over (C.inBlock (r.axes C)) := by
  unfold band
  split
  · rename_i h
    exact (hr.hub (by rw [← h,leaves_pane]) v k l).basis
  split
  · rename_i h
    exact h.choose_spec.1
  exact Gauge.over_id (d.band v k l).over

end

section

variable {C : Context}

abbrev seed (X : Dress C) := X.cell.dress C X.support

/-- Rephrase a commuting comparison against default gauges. -/
private lemma seed_square {A T M : Dress C}
    (ha : A.Valid) (ht : T.Valid) (hm : M.Valid)
    (i : A.cell.Refines T.cell) (j : M.cell.Refines T.cell)
    (f : M.raw ⟶ A.raw) :
    f ≫ A.basis.inv ≫ (seed A).res (seed T) = M.res (seed T) ↔
    f ≫ A.res T = M.res T := by
  have da := ha.good.valid
  have dt := ht.good.valid
  have : IsIso ((seed T).res T) := dt.res_isIso ht (.refl _) (.refl _)
  rw [← cancel_mono ((seed T).res T), Category.assoc, Category.assoc,
    ← ha.res_dress,
    da.res_comp dt ht i (.refl _),
    hm.res_comp dt ht j (.refl _),
    ha.res_comp da ht (.refl _) i]

/-- If there exists supported iso comparing the two restrictions, a
successfully chosen Match gauge makes that comparison coordinate identity. -/
theorem exact_match {A T M : Dress C}
    (ha : A.Valid) (ht : T.Valid) (hm : M.Valid)
    (i : A.cell.Refines T.cell) (j : M.cell.Refines T.cell)
    (pick : (∃ g : Gauge (seed A).raw,
        g.Over (C.inBlock A.support) ∧ Match C (seed A) (seed T) M g) →
      Match C (seed A) (seed T) M A.basis)
    (f : M.raw ⟶ A.raw) [IsIso f] [Mono (A.res T)]
    (hf : f.over (C.inBlock A.support))
    (hi : (inv f).over (C.inBlock A.support))
    (comm : f ≫ A.res T = M.res T) :
    ∃ e : M.raw = A.raw, f = eqToHom e := by
  let g := Gauge.ofIso _ (asIso f).symm
  have og : g.Over (C.inBlock A.support) := ⟨Gauge.valid_ofIso ..,hi,hf⟩
  have aux : Match C (seed A) (seed T) M (A.basis.trans g) := by
    refine ⟨rfl, ?_⟩
    rw [eqToHom_refl,Category.id_comp]
    change (f ≫ A.basis.inv) ≫ _ = _
    rw [Category.assoc,seed_square ha ht hm i j f]
    exact comm
  obtain ⟨e,h⟩ := pick ⟨_,ha.basis.trans og,aux⟩
  exact ⟨e, (cancel_mono (A.res T)).mp
    (comm.trans ((seed_square ha ht hm i j _).mp h).symm)⟩

end

variable (r : Ribbon) (C : Context)

/-- Preliminary, with final band gauges. -/
abbrev pilot : TreeWire C :=
  ⟨r.wireData C,fun _ => Gauge.id _,band r C⟩

lemma pilot_valid (hr : r.Valid C) (d : (r.wireData C).Valid C) :
    (pilot r C).Valid :=
  ⟨d, fun a ha => Gauge.over_id (d.high a ha).over, band_over hr d⟩

abbrev raw (a : Height) :=
  ((r.wireData C).cellE a).raw C (r.axes C)

abbrev dstop (a : Height) := desk (pilot r C).wide a

abbrev price (a : Height) := vol (dstop r C a) (dstop r C a).clip

abbrev row {a : Height} (ha : (pilot r C).High a) :
    raw r C a ⟶ (dstop r C a).B (pilot r C).wide :=
  ((pilot r C).dressE a).basis.hom ≫ (dstop r C a).read (X:=(pilot r C).wide) ha

open Classical in
def sectionGauge (a : Height) : Gauge (raw r C a) :=
  if ha : (pilot r C).High a then encode C r (price r C a) (row r C ha)
  else Gauge.id _

lemma section_high {a : Height} (ha : (pilot r C).High a) :
    sectionGauge r C a = encode C r (price r C a) (row r C ha) := by
  rw [sectionGauge,dite_eq_left ha]

lemma section_low {a : Height} (ha : ¬ (pilot r C).High a) :
    sectionGauge r C a = Gauge.id _ := by
  rw [sectionGauge,dite_eq_right ha]

abbrev finalWire : TreeWire C := ⟨r.wireData C,sectionGauge r C,band r C⟩

lemma valid (hr : r.Valid C) (d : (r.wireData C).Valid C) :
    (finalWire r C).Valid := by
  refine ⟨d,fun a ha => ?_,band_over hr d⟩
  change (sectionGauge r C a).Over _
  rw [section_high _ _ ha]
  exact encode_over _ _ _ _ (d.high a ha).over

/-- Read compatibility for these two choices of gauges. -/
@[expose] def Law : Prop :=
  let P := pilot r C
  let X := finalWire r C
  ∀ {a} (ha : P.High a) (v k l) (hk : k ≤ -a v),
    (P.dressE a).res (X.dressE a) ≫ X.wide.read v l ha hk =
      P.wide.read v l ha hk ≫ (P.dressB v k l).res (X.dressB v k l)

lemma dress_eq (hr : r.Valid C) (d : (r.wireData C).Valid C) (v k l) :
    (pilot r C).dressB v k l = (finalWire r C).dressB v k l := by
  unfold TreeWire.dressB
  rw [Gauge.mask_eq _ (pilot_valid r C hr d),Gauge.mask_eq _ (valid r C hr d)]

private lemma equal_res {A B : Dress C} (h : A.Valid) (e : A = B) :
    A.res B = eqToHom (congrArg Dress.raw e) := by
  cases e
  exact h.res_id

lemma calibrated (hr : r.Valid C) (d : (r.wireData C).Valid C) (law : Law r C)
    (split : ∀ Z : TreeWire C, Z.Valid → ∃ F : Z.wide.Frame, F.Over (C.inBlock Z.support)) :
    Online r (finalWire r C).wide := by
  have pv := pilot_valid r C hr d
  have xv := valid r C hr d
  refine ⟨split _ xv, ?_⟩
  intro b hb
  let P := pilot r C
  let X := finalWire r C
  let s := dstop r C b
  have h : Eligible P.wide s .long := aisle_eligible _ hb
  obtain ⟨F,hF⟩ := split _ pv
  have pa := pv.validE hb
  have xa := xv.validE hb
  have xo := (xv.basis_E b).trans (section_high r C hb)
  let e : s.B P.wide = s.B X.wide := congrArg Dress.raw (dress_eq r C hr d _ _ _)
  refine encode_after C r _ (row r C hb) (y:=s.read (X:=X.wide) hb)
    (pa.basis.hom.comp (hF.obj.read _ _ hb le_rfl)) ?_ xo e ?_
  · refine ⟨_,?_,(hF.detect h.start hb h.bump).comp pa.basis.inv⟩
    rw [row,Category.assoc,← Category.assoc (s.read _),
      (F.detect h.start hb h.bump).id,Category.id_comp]
    exact pa.basis.hom_inv
  · let x := s.v
    let k := s.clip.k
    let l := s.clip.l
    have e₁ : (P.dressB x k l).res (X.dressB x k l) = eqToHom e :=
      equal_res C (pv.validB ..) (dress_eq r C hr d ..)
    have e₂ : (P.dressE b).basis.hom ≫ (P.dressE b).res (X.dressE b) =
        (X.dressE b).basis.hom := by
      rw [← pa.dress_res, ← xa.dress_res]
      exact pa.good.valid.res_comp pa xa (.refl _) (.refl _)
    rw [← e₂,Category.assoc,law hb x k l le_rfl,e₁,row,Category.assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Choice
