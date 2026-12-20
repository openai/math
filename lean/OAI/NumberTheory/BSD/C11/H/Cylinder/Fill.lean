module

public import OAI.NumberTheory.BSD.C11.H.Cylinder.API
public import OAI.NumberTheory.BSD.AG.Rel.Serre
public import OAI.NumberTheory.BSD.AG.Rel.XP
public import OAI.NumberTheory.BSD.C06.XP.Existence
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
import OAI.NumberTheory.BSD.C06.XP.Density
import OAI.NumberTheory.BSD.C11.H.Cylinder.Column
import OAI.NumberTheory.BSD.C11.H.ForwardRep
import OAI.NumberTheory.BSD.C12.Action.Link
import OAI.NumberTheory.BSD.C06.Split.LabelAction
import OAI.NumberTheory.BSD.C11.F.Resolve.Basic
import OAI.NumberTheory.BSD.AG.Rel.Linear
import OAI.NumberTheory.BSD.Cat.NVol
import OAI.NumberTheory.BSD.C12.Amp.Lex
import OAI.NumberTheory.BSD.C11.C.Lift.Propagate
import OAI.NumberTheory.BSD.C06.XP.Pre
import OAI.NumberTheory.BSD.C06.XP.Map
import OAI.NumberTheory.BSD.C06.XP.BinaryOps
import OAI.NumberTheory.BSD.C06.XP.Curry
import OAI.NumberTheory.BSD.C11.C.Inputs.PowerGauge
import OAI.NumberTheory.BSD.Cat.NaryBasic

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.Cylinder
open AG AuxGeom ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj
open scoped Quaternion

/-! ## Transfer of readings

Two acting labels with both-sign slope resolutions (for the same tests)
agree on all thresholds. We apply this uniqueness principle to compare
readings after passage along word inclusions, given suitable geometric
input (correspondence).
-/

section Transfer
open Palette
open scoped TapeFast

variable {S T : LexChart} {C : Stage} [C.Full]

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [Nonempty α] [Nonempty β]
variable {F : LexMod S C} {X : C.Obj} {R : (sheets X).Domain}

/-- An acting label resolving both sign tests on a represented family,
with a fixed identification of the base value with carrier (full single window). -/
private structure Focus (D : Chart R.palette) (e : F.base ≅ₒ X)
    (L : Line S.X) (x : Label F.base.Cut α) (f : α → ℝ) : Prop where
  act : F.Act x
  meas : Measurable f
  witness : ∃ a : F.Rep R,
    a.Valid D ∧
    D.Isom a.base.expr (Palette.Window.full R (.one X)).expr e ∧
    (D.d (a.sec L).expr).Resolved (F.label x (.ofVB L.vb)) f ∧
    (D.d (a.sec (-L)).expr).Resolved (F.label x (.ofVB (-L).vb)) (fun s => -f s)

namespace Focus

variable {e : F.base ≅ₒ X} {L : Line S.X} {x : Label F.base.Cut α} {f : α → ℝ}

/-- Threshold images agree on the two actions by comparing with the strict
prefix at the positive test; similarly their complement images agree by
the negative test. Hence equality of cells at base. -/
private theorem compare (hs : S.X.HasLines) {D : Chart R.palette} {y : Label F.base.Cut β} {g : β → ℝ}
    (hx : Focus D e L x f) (hy : Focus D e L y g) (r : ℝ) :
    x.cell {s | r < f s} = y.cell {s | r < g s} := by
  obtain ⟨a, ha, hae, hap, han⟩ := hx.witness
  obtain ⟨b, hb, hbe, hbp, hbn⟩ := hy.witness
  have he := Iso.trans_symm e
  have hi := ha.unique hb hs 0 (he ▸ hae.trans hbe.symm)
  have hu (M : Line S.X) : D.d (a.sec M).expr = D.d (b.sec M).expr :=
    (hi (.ofVB M.vb)).pull.symm.trans (D.isom_refl _).pull
  rw [hu L] at hap
  rw [hu (-L)] at han
  have hr (M : Line S.X) : (LexChart.Obj.ofVB (S := S) M.vb).vb.rank ≠ 0 :=
    (Line.rank_vb _).trans_ne one_ne_zero
  have step (M : Line S.X) := hx.act.label_ev_eq_iff hy.act (ha.exact.homRank hs) (hr M)
  apply Cell.ext
  · exact (step L _ _).mp ((hap.strict r).symm.trans (hbp.strict r))
  · rw [x.no_cell (measurableSet_lt measurable_const hx.meas),
        y.no_cell (measurableSet_lt measurable_const hy.meas)]
    simp only [Set.compl_ofPred, not_lt]
    apply (step (-L) _ _).mp
    have hneg := (han.weak (-r)).symm.trans (hbn.weak (-r))
    simp only [neg_le_neg_iff] at hneg
    exact hneg

/-- Restrict a focus along pullback of bundles. -/
private theorem pull (hs : S.X.HasLines) (ht : T.X.HasLines) {D : Chart R.palette}
    (p : AG.Hom S.X T.X) (M : Line T.X)
    (hx : Focus D e (M.pull p) x f) :
    Focus (F := F.pull T p) D e M x f := by
  let k := LexChart.Pre.pull T S p
  obtain ⟨a, ha, he, hp, hn⟩ := hx.witness
  let b : (F.pre k).Rep R := ⟨fun U => a.obj (k.obj U)⟩
  have hb : b.Valid D :=
    { integral := fun U V g => ha.integral _ _ (k.map U V g)
      satMono := fun _ _ _ hg => ha.satMono_hom (hg.pull p)
      strictEpi := fun _ _ _ hg => ha.strictEpi_hom (hg.pull p) }
  have hr : F.HomRank := ha.exact.homRank hs
  have hbase : F.label x (k.obj (.ofVB (Line.vb 0))) = x := hx.act.label_base hr
  suffices Focus (F := F.pre k) D e M (F.label x (k.obj (.ofVB (Line.vb 0)))) f from hbase ▸ this
  have hh := hx.act.label_pre k hr (hb.exact.homRank ht)
  refine ⟨hx.act.pre k hr, hx.meas, b, hb, he, ?_, ?_⟩
  · rw [hh]
    exact hp
  · rw [hh]
    exact hn

/-- Transport a focus along a family link and corresponding carrier link.
Transmit both representation validity and test resolutions. -/
private theorem forward (hs : S.X.HasLines)
    {P : AddFun C C} [P.LExact] [P.RExact] [P.Scaling] (hv : P.Scales 1)
    {Y : C.Obj} {D : ColumnChart X} {E : ColumnChart Y}
    {l : P.Link X Y} (hl : D.CallForward E l)
    {G : LexMod S C} (k : LexMod.Link P F G)
    {e' : G.base ≅ₒ Y} (he : k.eventBaseLink.relIso l e e')
    (hx : Focus D.chart.win e L x f) :
    Focus E.chart.win e' L (k.eventBaseLink.label x) f := by
  obtain ⟨a, ha, hae, hp, hn⟩ := hx.witness
  let b := a.forward k hl.forward.domain
  have hab : k.relRep l a b := a.rel_forward k _
  have hb : b.Valid E.chart.win := ha.forward le_rfl hl.forward hab
  have ht (U : S.Obj) (g : α → ℝ)
      (h : (D.chart.win.d (a.obj U).expr).Resolved (F.label x U) g) :
      (E.chart.win.d (b.obj U).expr).Resolved (G.label (k.eventBaseLink.label x) U) g :=
    h.forward (hl.windows le_rfl le_rfl (hab U))
      (hx.act.label_link_rel (ha.exact.homRank hs) (hb.exact.homRank hs) k
        (k.eventBaseLink.rel_label _) U).push
      (fun u => ((k.link U).len_cut_of_scales hv u).trans (one_mul _))
  refine ⟨hx.act.link k, hx.meas, b, hb, ?_, ht _ _ hp, ht _ _ hn⟩
  exact hl.forward.isom le_rfl (hab _) (l.rel_full_one _ _) he hae

end Focus

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {Y : C.Obj}

omit [C.Full] in
/-- The carrier link is induced on base values by a family link (with bundle
pullback on the second family). No compatibility on non-base gauges required. -/
private def Correspond
    {P : AddFun C C} [P.LExact] (G : Gauge X ι) (H : Gauge Y κ)
    (p : AG.Hom (pow κ).sp (pow ι).sp) (l : P.Link X Y) : Prop :=
  ∃ k : LexMod.Link P G.F (H.F.pull (powChart ι) p),
    (k.link (.ofVB (Line.vb 0))).relIso l G.gaugeBase H.gaugeBase

variable {D : QColumn (ι × Fin 2) X} {φ : TapeLeaf D} {s : C.Scalars Kalg}

private theorem focus (h : φ.Good s) (z : ι → ℍ) (t : ι → ℤ) :
    Focus (D.probe (col1 z)).chart.win φ.g.gaugeBase (frontLine t) φ.x (tapeScore z t) := by
  have hs : Focus (D.win.probe (col1 z)) φ.g.gaugeBase (frontLine t) φ.x (tapeScore z t) :=
    ⟨h.act, (Tape.continuous_eval z (fun i => ↑(t i))).measurable, φ.rep,
     (h.framed _).valid, (h.framed _).base, h.pos t z, h.neg t z⟩
  rw [QColumn.probe_win] at hs
  exact hs

private theorem lines [Serre] (ι : Type) [Fintype ι] : (powChart ι).X.HasLines := by
  classical
  intro V
  obtain ⟨n, r, f, h⟩ := ((Serre.standard ι).embed V).exists
  exact ⟨_, r, f, h⟩

/-- Transfer of threshold readings of tape leaves: it suffices that

* family link realizes carrier link on base values;
* column chart (at probe) transfers forward on carrier link, including calls;
* test line pulls to test line. -/
private theorem transfer [Serre]
    {P : AddFun C C} [P.LExact] [P.RExact] (hv : P.Scales 1)
    {E : QColumn (κ × Fin 2) Y} {ψ : TapeLeaf E}
    (hφ : φ.Good s) (hψ : ψ.Good s)
    {p : AG.Hom (pow (κ × Fin 2)).sp (pow (ι × Fin 2)).sp} {l : P.Link X Y}
    (hk : Correspond φ.g ψ.g p l)
    {z : ι → ℍ} {z' : κ → ℍ}
    (hl : (D.probe (col1 z)).CallForward (E.probe (col1 z')) l)
    {t : ι → ℤ} {t' : κ → ℤ} (he : (frontLine t).pull p = frontLine t')
    (r : ℝ) :
    l.relCell (φ.reading z t r) (ψ.reading z' t' r) := by
  have hs := lines (ι × Fin 2)
  have ht := lines (κ × Fin 2)
  let := hv.scaling
  obtain ⟨k, hk⟩ := hk
  have hx := (focus hφ z t).forward hs hv hl k hk
  have hy := focus hψ z' t'
  rw [← he] at hy
  have heq := Focus.compare hs hx (Focus.pull ht hs p (frontLine t) hy) r
  rw [TapeLeaf.reading_eq_iso, TapeLeaf.reading_eq_iso]
  erw [← heq]
  exact ((k.eventBaseLink.rel_label φ.x).cell _).iso hk

end Transfer

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-! ## Transfer for permutation and extension by zero -/

private theorem equiv_test (e : ι ≃ κ) :
    (frontLine (1 : ι → ℤ)).pull (selectRows e).hom = frontLine 1 := by
  simp [frontLine, front_row, Map.sum_comp, proj_selectRows]
  exact congrArg θ (e.sum_comp fun j => Map.proj (j, (0 : Fin 2)))

private theorem left_test :
    (frontLine (1 : ι → ℤ)).pull (selectRows Sum.inl).hom =
      frontLine (Sum.elim 1 (0 : κ → ℤ)) := by
  rw [frontLine, frontLine, θ_pull, front_row_sum,
      front_row (0 : κ → ℤ)]
  simp

variable {C : Stage} [C.Tensor] {Y : C.Obj}

section Reading
variable [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
variable [C.Full] {S : Script Y (Fin 2)} {F : Folios S}

private theorem equiv_read [Serre]
    (hc : S.Covariant) {s : C.Scalars Kalg} (h : F.Good s)
    (e : ι ≃ κ) (z : ι → ℍ) (r : ℝ)
    (hk : Correspond (F.on ι).g (F.on κ).g (selectRows e).hom
      (tensorEquiv e (fun _ => Y)).toLink) :
    ((F.on ι).reading z 1 r).iso (tensorEquiv e (fun _ => Y)) =
      (F.on κ).reading (z ∘ e.symm) 1 r :=
  (Cell.rel_iso ..).unique
    (transfer (AddFun.scales_id C) (h.good _) (h.good _) hk
      (hc.front_equiv e z).callForward (equiv_test e) r)

private theorem cell_left
    {X Z : C.Obj} (e : Z ≅ₒ X ⊗ₒ Y) {p : Cell X.Cut} {q : Cell Z.Cut}
    (hr : (⟨e.symm⟩ : Y.tensRight.Link X Z).relCell p q) :
    q.iso e = p.left Y := by
  have he : (⟨e.symm⟩ : Y.tensRight.Link X Z) = (Y.tensRight.root X).relink e.symm := rfl
  rw [he] at hr
  exact (Cell.iso_eq_iff ..).mpr (hr.unique ((p.rel_left Y).relink e.symm))

private theorem left_read [Serre] [C.TensorFlat] [C.TensorVol]
    (hy : Y.vol = 1) (hw : S.Warps) (hs : S.Spect)
    {s : C.Scalars Kalg} (h : F.Good s)
    (z : ι → ℍ) (r : ℝ)
    (hk : Correspond (F.on ι).g (F.on (ι ⊕ κ)).g (selectRows Sum.inl).hom
      (show (tapeObj Y κ).tensRight.Link _ _ from ⟨(tensorSum fun _ : ι ⊕ κ => Y).symm⟩)) :
    ((F.on (ι ⊕ κ)).reading (Sum.elim z 0) (Sum.elim 1 0) r).iso
        (tensorSum fun _ : ι ⊕ κ => Y) =
      ((F.on ι).reading z 1 r).left (tapeObj Y κ) := by
  have hv : (tapeObj Y κ).vol = 1 := by simp [tapeObj, hy]
  have hr := transfer (hv ▸ (tapeObj Y κ).scales_tensRight)
    (h.good _) (h.good _) hk (hs.front_left hw hv z) left_test r
  exact cell_left _ hr

end Reading

/-! ## Geometry of product families -/

open LexMod (XP XP₂ PreSplit)

section Families

/-- Change of product chart on the output of an XP. At base it
is the same iso. -/
private theorem retarget {ι : Type} [Finite ι] {R : ι → LexChart} {T' : LexChart}
    {G : ∀ i, LexMod (R i) C} {H : LexMod T' C}
    {p' : ∀ i, AG.Hom T'.X (R i).X}
    (x : XP p' G H) (T : LexChart)
    (p : ∀ i, AG.Hom T.X (R i).X) (v : AG.Hom T'.X T.X)
    (hp : ∀ i, (p i).comp v = p' i) :
    ∃ y : XP p G (H.pull T v), y.base = x.base := by
  let b := PreSplit.pull R R T T' p p' (fun _ => .id _) v hp
  let a : PreSplit p p' (fun i => .id (R i)) (.pull T T' v) :=
    ⟨b.via, b.naturality⟩
  have ha : a.Perm := PreSplit.perm_pull R R T T' p p' (fun _ => .id _) v hp
  have h : (x.pre a).base = x.base := by
    rw [XP.base, XP.pre_via]
    exact (x.base_eq_via _ (ha _ _ _ (Line.basePartsFrame p).iso_isPerm)).symm
  exact ⟨x.pre a, h⟩

variable {G : Gauge Y (Fin 2)}
  {I : Gauge (tapeObj Y ι) (ι × Fin 2)}
  {J : Gauge (tapeObj Y κ) (κ × Fin 2)}

private theorem gauge_eq (x : G.Power I) :
    I.gaugeBase = x.toXP.base.trans (Iso.tensor (fun _ => G.gaugeBase)) :=
  Iso.ext_hom x.gaugeBase_eq

/-- Retargeting a power XP along a permutation gives a power XP as well,
at base compatible with tensor permutation. -/
private theorem perm_power (x : G.Power J) (e : ι ≃ κ) :
    ∃ y : XP (fun i => (rowMap i).hom) (fun _ : ι => G.F)
        (J.F.pull (powChart (ι × Fin 2)) (selectRows e).hom),
      y.base.trans ((Iso.tensor fun _ => G.gaugeBase).trans (tensorEquiv e fun _ => Y)) =
        J.gaugeBase := by
  obtain ⟨y, hy⟩ := retarget (x.toXP.reindex e)
    (powChart (ι × Fin 2)) (fun i => (rowMap i).hom) (selectRows e).hom (fun _ => rfl)
  have h :
      (Iso.tensor fun _ => G.gaugeBase).trans (tensorEquiv e fun _ => Y) =
        (tensorEquiv e fun _ => _).trans (Iso.tensor fun _ => G.gaugeBase) :=
    Iso.ext_hom (tensorEquiv_sq e (fun _ => G.gaugeBase.hom)).w
  refine ⟨y, ?_⟩
  erw [hy, XP.reindex_base, h, Iso.trans_assoc, ← Iso.trans_assoc _ (tensorEquiv e _) _,
      Iso.symm_trans_self, Iso.refl_trans, ← gauge_eq]

/-- Comparison with the power XP. Positive number of rows allows direct density. -/
private theorem cmp [XPGeom] [LexCogenAPI] [Nonempty ι] (x : G.Power I)
    {H : LexMod (powChart (ι × Fin 2)) C}
    (y : XP (fun i => (rowMap i).hom) (fun _ : ι => G.F) H) :
    ∃ t : I.F.Iso H, t.base.trans y.base = x.toXP.base := by
  have d : LexMod.DenseFor (fun i => (rowMap i).hom) I.F H :=
    (XPGeom.ok (isPi_rows ι (Fin 2))).dense.denseFor
  refine ⟨x.toXP.compare y d, Iso.ext_hom ?_⟩
  refine (x.toXP.isMap_compare y d).base.trans ?_
  change (Obj.Hom.tensor fun _ : ι => G.F.base.id).comp _ = _
  rw [tensor_id, Obj.Hom.id_comp]

/-- A permutation has a family correspondence. -/
private theorem perm [XPGeom] [LexCogenAPI] [Nonempty ι]
    (x : G.Power I) (y : G.Power J) (e : ι ≃ κ) :
    Correspond I J (selectRows e).hom (tensorEquiv e (fun _ => Y)).toLink := by
  obtain ⟨z, hz⟩ := perm_power y e
  obtain ⟨t, ht⟩ := cmp x z
  have he : I.gaugeBase.trans (tensorEquiv e (fun _ => Y)) = t.base.trans J.gaugeBase := by
    rw [gauge_eq x, Iso.trans_assoc]
    erw [← hz, ← Iso.trans_assoc t.base, ht]
  exact ⟨t, (AddFun.Link.relHom_iff ..).mpr (congrArg Iso.hom he)⟩

variable {K : Gauge (tapeObj Y (ι ⊕ κ)) ((ι ⊕ κ) × Fin 2)}

/-- Binary product structure aligned with tensor sum. -/
private def Paired
    (I : Gauge (tapeObj Y ι) (ι × Fin 2)) (J : Gauge (tapeObj Y κ) (κ × Fin 2))
    (K : Gauge (tapeObj Y (ι ⊕ κ)) ((ι ⊕ κ) × Fin 2)) : Prop :=
  ∃ x : XP₂ (selectRows Sum.inl).hom (selectRows Sum.inr).hom I.F J.F K.F,
    x.base.trans (I.gaugeBase.tens J.gaugeBase) =
      K.gaugeBase.trans (tensorSum fun _ : ι ⊕ κ => Y)

/-- Criterion: the concatenation family is isomorphic to some product,
with matching base maps down to individual letters. This ensures alignment
with tensor sum by power gauge compatibility. -/
private theorem congr_pair
    (x : G.Power I) (y : G.Power J) (z : G.Power K)
    {H : LexMod (powChart ((ι ⊕ κ) × Fin 2)) C}
    (u : XP₂ (selectRows Sum.inl).hom (selectRows Sum.inr).hom I.F J.F H)
    (t : K.F.Iso H)
    (ht : t.base.trans (u.base.trans ((x.toXP.base.tens y.toXP.base).trans
      (tensorSum fun _ : ι ⊕ κ => G.F.base).symm)) = z.toXP.base) :
    Paired I J K := by
  have hcomm :
      (Iso.tensor fun _ => G.gaugeBase).trans (tensorSum fun _ : ι ⊕ κ => Y) =
        (tensorSum fun _ => _).trans
          ((Iso.tensor fun _ => G.gaugeBase).tens (Iso.tensor fun _ => G.gaugeBase)) :=
    Iso.ext_hom (tensorSum_sq (fun _ : ι ⊕ κ => G.gaugeBase.hom)).w
  refine ⟨u.congr (.refl _) (.refl _) t.symm, ?_⟩
  rw [XP₂.congr_base]
  change (t.base.symm.symm.trans (u.base.trans ((Iso.refl _).tens (.refl _)))).trans _ = _
  rw [Iso.symm_symm, Iso.refl_tens_refl, Iso.trans_refl, gauge_eq x, gauge_eq y, gauge_eq z, ← ht]
  simp only [Iso.trans_tens, Iso.trans_assoc, hcomm]
  rw [← Iso.trans_assoc (tensorSum _).symm, Iso.symm_trans_self, Iso.refl_trans]

private def spectator {A B : C.Obj} (e : A ≅ₒ B) : A.tensRight.NatIso B.tensRight where
  app X := (Iso.refl X).tens e
  naturality f := by
    simp only [Iso.tens_hom, Iso.refl_hom, tensRight_map, ← Obj.Hom.tens_comp,
               Obj.Hom.id_comp, Obj.Hom.comp_id]

/-- After restricting a binary product to the first variable, we have a
link of base values. Changing its spectator to the carrier makes it
correspond to the carrier link. -/
private theorem align
    {A B D X Y Z : C.Obj}
    {u : D ≅ₒ A ⊗ₒ B} {a : A ≅ₒ X} {b : B ≅ₒ Y} {c : D ≅ₒ Z} {e : Z ≅ₒ X ⊗ₒ Y}
    (h : u.trans (a.tens b) = c.trans e)
    {k : B.tensRight.Link A D} (hk : k.iso = u.symm) :
    (k.pull (spectator b.symm)).relIso (⟨e.symm⟩ : Y.tensRight.Link X Z) a c := by
  apply (AddFun.Link.relHom_iff _ _).mpr
  rw [tensRight_map]
  suffices (a.tens (.refl Y)).trans e.symm =
      (((Iso.refl A).tens b.symm).trans k.iso).trans c from congrArg Iso.hom this
  rw [hk]
  have hc : c = (u.trans (a.tens b)).trans e.symm := by
    rw [h, Iso.trans_assoc, Iso.trans_symm, Iso.trans_refl]
  rw [hc]
  simp only [← Iso.trans_assoc]
  rw [Iso.trans_assoc _ u.symm, Iso.symm_trans_self, Iso.trans_refl,
      ← Iso.trans_tens, Iso.refl_trans, Iso.symm_trans_self]

private theorem prod_OK [XPGeom] (ι κ : Type) [Fintype ι] [Fintype κ] :
    LexMod.ProductOK₂ Kalg (selectRows (Sum.inl : ι → ι ⊕ κ)).hom (selectRows Sum.inr).hom :=
  XPGeom.ok₂ (selectRows_prod ι κ)

/-- Any linear pair admits an XP. -/
private theorem some_pair [XPGeom] [LexMod.XPAPI] [C.TensorFlat]
    (k : C.KLin Kalg) (hi : I.F.IsLinear k.toScalars) (hj : J.F.IsLinear k.toScalars) :
    LexMod.CanXP₂ (powChart ((ι ⊕ κ) × Fin 2)) (selectRows Sum.inl).hom
      (selectRows Sum.inr).hom I.F J.F :=
  (prod_OK ι κ).canXP k hi hj (fun _ => Obj.flat _) (fun _ => Obj.flat _)

variable [C.TensorFlat]

set_option backward.isDefEq.respectTransparency false in
/-- Concatenated family realizes the binary product: form an arbitrary
binary product, which by ungrouping is also a power, then apply comparison. -/
private theorem pair [XPGeom] [LexMod.XPAPI] [LexCogenAPI] [Nonempty ι]
    (x : G.Power I) (y : G.Power J) (z : G.Power K)
    (k : C.KLin Kalg) (hi : I.F.IsLinear k.toScalars) (hj : J.F.IsLinear k.toScalars) :
    Paired I J K := by
  obtain ⟨H, ⟨u⟩⟩ := some_pair k hi hj
  obtain ⟨t, ht⟩ := cmp z (u.combine _ _ x.toXP y.toXP (fun _ => rfl) (fun _ => rfl))
  rw [XP₂.combine_base] at ht
  exact congr_pair x y z u t ht

/-- Appending spectator has a family correspondence via binary product. -/
private theorem Paired.left (hp : Paired I J K) :
    Correspond I K (selectRows Sum.inl).hom
      (show (tapeObj Y κ).tensRight.Link _ _ from ⟨(tensorSum fun _ : ι ⊕ κ => Y).symm⟩) := by
  obtain ⟨u, hu⟩ := hp
  let k : LexMod.Link J.F.base.tensRight I.F
      (K.F.pull (powChart (ι × Fin 2)) (selectRows Sum.inl).hom) :=
    u.pullLeft.symm
  refine ⟨k.pull (spectator J.gaugeBase.symm), ?_⟩
  rw [LexMod.Link.pull_link]
  exact align hu (congrArg Iso.symm u.pullLeft_base)

end Families

/-! ## Assembly -/

private theorem folio_pair [XPGeom] [LexMod.XPAPI] [LexCogenAPI]
    [C.Full] [C.TensorFlat] {S : Script Y (Fin 2)} {F : Folios S}
    (k : C.KLin Kalg) (h : F.Good k.toScalars)
    (ι κ : Type)
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] :
    Paired (F.on ι).g (F.on κ).g (F.on (ι ⊕ κ)).g :=
  pair (h.power ι).some (h.power κ).some (h.power _).some k
    (h.good ι).good.linear (h.good κ).good.linear

public theorem fill [XPGeom] [LexMod.XPAPI] [LexCogenAPI] [Serre] : CylinderAPI where
  ok₂ := prod_OK
  pair k h ι κ _ _ _ _ _ _ := folio_pair k h ι κ
  compatible hy _ hw hs _ k h :=
    { perm ι κ _ _ _ _ _ _ e z r :=
        equiv_read hw.toCovariant h e z r
          (perm (h.power ι).some (h.power κ).some e)
      left ι κ _ _ _ _ _ _ z r :=
        left_read hy hw hs h z r (folio_pair k h ι κ).left }

end OAI.NumberTheory.BSD.C11.Cylinder
