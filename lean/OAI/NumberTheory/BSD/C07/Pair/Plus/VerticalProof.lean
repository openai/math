module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Vertical
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Chorus
public import OAI.NumberTheory.BSD.C04.Packet.Shortening
public import OAI.NumberTheory.BSD.C06.Lex.WidthSite
import OAI.NumberTheory.BSD.C07.Pair.Plus.DiagGrid
import OAI.NumberTheory.BSD.C07.Pair.Plus.Marker
import OAI.NumberTheory.BSD.C06.Lex.WidthLinear
import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.C04.Herm.Order
import Mathlib.Data.Rat.Star

/-!
# The vertical section module

Proof of `VerticalAPI`.

Diagonal construction from marker laws (including axial shortening),
via Chorus in a view. GoodPD by diagonal criterion.

In full case, construct also on a larger grid of real valid widths in
the view, via full marker and the same shortening. (For this second
realization, only left exactness of the pencils is needed; can even
use all such widths, not just positive definite.) Axial agreement
then identifies the modules.
-/

-- Speed synthesis
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)
open scoped ComplexOrder

namespace OAI.NumberTheory.BSD.C07

section

variable {κ : Type} {E : Geo} {cv : Color} {Y : Scope} {v : View κ Y}

abbrev positive (Y : Scope) : Set (Y → ℚ) := {r | ∀ i, 0 < r i}

theorem positive_ne : (positive Y).Nonempty :=
  ⟨fun _ => 1, fun _ => zero_lt_one⟩

theorem positive_upper : IsUpperSet (positive Y) :=
  fun _ _ h g i => lt_of_lt_of_le (g i) (h i)

theorem from_positive {a} (h : v.Fit a) :
    ∃ r ∈ positive Y, a = v.fill r :=
  ⟨_, fun _ => h.pos _, h.fill.symm⟩

theorem fill_inj : Function.Injective v.fill := by
  intro a b e
  funext i
  rw [← v.fill_e a, ← v.fill_e b, e]

theorem fill_axis {a b : Y → ℚ} {i : Y} (step : AxisStep (v.e i) (v.fill a) (v.fill b)) :
    AxisStep i a b := by
  intro j hj
  rw [← v.fill_e a, ← v.fill_e b]
  exact step _ (v.e.injective.ne hj)

theorem detect_iso [ChorusAPI] (hv : v.Valid cv)
    {C : Stage} {F F' : LexMod (widthChart E Y) C} {K : C.Scalars Kalg}
    (hF : F.IsLinear K) (hF' : F'.IsLinear K)
    (i : ∀ a, v.Fit a → F.eval (v.wt a) ≅ₒ F'.eval (v.wt a))
    (c : ∀ {a b} (ha : v.Fit a) (hb : v.Fit b)
      {y : Y} (_step : AxisStep (v.e y) a b)
      {s}, s ∈ marks E (y.val.w (b (v.e y) - a (v.e y))) →
      (i b hb).hom ∘ₒ F.act _ _ s = F'.act _ _ s ∘ₒ (i a ha).hom) :
    ∃ g : F.Iso F', ∀ a ha, g.hom.eval (v.wt a) = (i a ha).hom := by
  classical
  let f (r) := if h : r ∈ positive Y then (i _ (hv.fit_fill h)).hom else 0
  have D := Chorus.detector hv.uni.2 positive_ne positive_upper
  obtain ⟨g,e⟩ := (D.extend_weight (fun _ => ⟨_,hF,hF'⟩) (fun r => (v.wt_fill r).symm) f (by
    intro a ha b hb y step s hs
    simp only [f, dite_eq_left ha, dite_eq_left hb]
    exact c _ _ (step.fill v) (by rwa [v.fill_e,v.fill_e]))).2 (by
      intro r hr; simp only [f,dite_eq_left hr]; exact (i _ _).bijective)
  refine ⟨g, fun a ha => ?_⟩
  obtain ⟨r,hr,rfl⟩ := from_positive ha
  exact (e r hr).trans (dite_eq_left hr)

theorem is_fit {a} (hv : v.Valid cv) (ha : v.Fit a) :
    v.FullFit (v.wt a) (Herm.diag a) :=
  ⟨hv.good_wt, ha.pd, .diagW, ha.full_wt.symm⟩

variable [RFClosed] {S : ArithSys} {G : Geo} [Finite κ]
variable {pkt : PacketSys S G κ} {M : Marks pkt E cv}

namespace Marks

section Diagonal

def cho (M : Marks pkt E cv) (v : View κ Y) :
    Chorus (fun a : Y → ℚ => pkt.W (Herm.diag (v.fill a))) where
  op y _ _ := M.arrow y (v.e y) _ _

variable [PacketSys.Shortening] [MarkAPI] [GeoMarkAlg]
variable (h : M.Valid) {m : PktMode} {d : ℝ} (hp : pkt.Base m d) (hv : v.Valid cv)
include h hp hv

theorem valid_cho : (M.cho v).Valid E (S.kRF G) (positive Y) where
  div := hv.uni.2
  nonempty := positive_ne
  upper := positive_upper
  one y _ _ := M.arrow_one (hv.uni.fits y.property) _ _
  add {y} _ _ _ _ _ _ _ hs ht :=
    M.arrow_add (hv.uni.fits y.property)
      (by rwa [v.fill_e,v.fill_e]) (by rwa [v.fill_e,v.fill_e])
  smul {y} _ _ _ _ _ r _ hs :=
    h.arrow_smul (hv.uni.fits y.property) r (by rwa [v.fill_e,v.fill_e])
  mul {y} _ _ _ _ _ _ ab _ _ _ ht hs :=
    M.arrow_mul (hv.uni.fits y.property) (ab.fill v)
      (by rwa [v.fill_e,v.fill_e]) (by rwa [v.fill_e,v.fill_e])
  basic {y} _ _ _ ha _ _ ab bc eb ec :=
    h.arrow_short hp (hv.uni.fits y.property) (ab.fill v) (bc.fill v)
      (by rw [v.fill_e,v.fill_e,eb,add_sub_cancel_left])
      (by rw [v.fill_e,v.fill_e,ec,add_sub_cancel_left])
      (Herm.pd_diag_iff.mpr (hv.fit_fill ha).pos)
  comm ne _ _ _ _ _ _ _ _ ab ac bd cd _ _ _ _ :=
    h.arrow_comm (v.e.injective.ne ne) (ab.fill v) (ac.fill v) (bd.fill v) (cd.fill v)

theorem score [ChorusAPI] [AG.stage.GradeAPI] [AG.stage.SetupAPI] [AG.stage.PDDAPI] [LexSiteAPI] :
    M.Scored v := by
  obtain ⟨F,f,hF,hg,hb,hc⟩ :=
    Chorus.realize_weight (fun r => (v.wt_fill r).symm) (valid_cho h hp hv)
  obtain ⟨g,rfl⟩ := strictize fill_inj
    (fun a => F.eval (v.wt a) ⟶ₒ pkt.W (Herm.diag a)) (fun _ => 0) f
  refine M.vertical_spec v ⟨F,g,hF, F.goodPD_of_diagonal ?_, ?_, ?_⟩
  · intro W hw pd
    obtain ⟨r,_,rfl⟩ := hw.1.exists_diagW hw.2
    rw [← v.wt_fill]
    exact (hg r (diagW_pd.mp pd)).isAcyclic
  · intro a ha
    obtain ⟨r,hr,rfl⟩ := from_positive ha
    exact hb r hr
  · intro a b ha hb' y step s hs
    obtain ⟨r,hr,rfl⟩ := from_positive ha
    obtain ⟨t,ht,rfl⟩ := from_positive hb'
    rw [v.fill_e,v.fill_e] at hs
    exact hc r hr t ht y (fill_axis step) s hs

end Diagonal

/-- Transfer from another realization. -/
theorem transfer [ChorusAPI] (hv : v.Valid cv) (sc : M.Scored v)
    {F : LexMod (widthChart E Y) (S.R G)} (hF : F.IsLinear (S.kRF G))
    (i : ∀ {W A}, v.FullFit W A → F.eval W ≅ₒ pkt.W A)
    (r : ∀ {W W' A A'} (h : v.FullFit W A) (h' : v.FullFit W' A')
      {s}, s ∈ marks E (W'-W) →
      ∃ f, (i h').hom ∘ₒ F.act _ _ s = f ∘ₒ (i h).hom ∧ pkt.Respects f)
    (c : ∀ {a b} (ha : v.Fit a) (hb : v.Fit b) {y : Y},
      AxisStep (v.e y) a b → ∀ {s}, s ∈ marks E (y.val.w (b (v.e y)-a (v.e y))) →
      (i (is_fit hv hb)).hom ∘ₒ F.act _ _ s =
        M.arrow y (v.e y) a b s ∘ₒ (i (is_fit hv ha)).hom) :
    Nonempty (M.Realization v) := by
  let j a (ha : v.Fit a) := (sc.iso ha).trans (i (is_fit hv ha)).symm
  have eq a (ha : v.Fit a) : (i (is_fit hv ha)).hom ∘ₒ (j a ha).hom = M.vertMap v a :=
    Hom.ext (fun x => (i (is_fit hv ha)).apply_symm_apply _)
  obtain ⟨g,eg⟩ := detect_iso hv sc.linear hF j (by
    intro a b ha hb y step s hs
    apply (Hom.cancel_left (i (is_fit hv hb)).injective).mp
    rw [← Hom.assoc, eq, sc.act ha hb step hs, ← Hom.assoc, c ha hb step hs, Hom.assoc, eq])
  let k {W A} (h : v.FullFit W A) := (g.eval W).trans (i h)
  refine ⟨k, ?_, ?_⟩
  · intro a ha h
    change (i h).hom ∘ₒ g.hom.eval _ = _
    rw [eg a ha, eq]
  · intro W W' A A' h h' s hs
    obtain ⟨f,e,r⟩ := r h h' hs
    have ek : (k h').hom ∘ₒ (M.vertical v).act _ _ s = f ∘ₒ (k h).hom := by
      change ((i h').hom ∘ₒ g.hom.eval _) ∘ₒ _ = _
      rw [Hom.assoc, g.hom.naturality_act, ← Hom.assoc, e, Hom.assoc]
      rfl
    rw [← Hom.assoc, ek, Hom.assoc, Iso.hom_symm_comp]
    exact r

end Marks

namespace Large

open MarkPlace

variable {U V W : Width} {s t : MarkVal} {q : ℚ}

section Labels

omit [RFClosed] [Finite κ]

def region (Y : Scope) : Set Width :=
  {W | GoodWidthIn Y W ∧ RealMatrix W}

theorem grid : IsGrid Y (region Y) where
  nonempty := ⟨0,.zero,.zero⟩
  valid _ hw := hw.1
  step _ _ hw hi := ⟨hw.1.add (.step hi), hw.2.add (by rw [← Axis.w_two]; exact .w)⟩

theorem put (hu : U ∈ region Y) (hv : V ∈ region Y) :
    (ofScope Y).put ((ofScope Y).get (V-U)) = V-U :=
  (ofScope Y).put_get (hv.1.sub hu.1).1 (hv.2.sub hu.2)
    (by rw [scope_ofScope]; exact (hv.1.sub hu.1).2)

theorem get_axis (i : Y) (q : ℚ) :
    (ofScope Y).get (i.val.w q) = axisInc i (unitWt q) := by
  rw [← diagW_single, get_diagW, axisInc_unitWt]

def label (E : Geo) (cv : Color) (Y : Scope) (W : Width) :=
  (ofScope Y).write E cv ((ofScope Y).get W)

variable (hv : v.Valid cv)
include hv

theorem uniform : (ofScope Y).Uniform cv := by
  rw [MarkPlace.Uniform, scope_ofScope]
  exact hv.uni

theorem of_read (a : (geoMarkAlg E cv).Lbl Y) (hw : a.wt = (ofScope Y).get W)
    (hs : (ofScope Y).read a = s) :
    label E cv Y W s = a := by
  rw [label, ← hw, ← hs, (uniform hv).write_read]

theorem label_one :
    label E cv Y 0 1 = 1 :=
  of_read hv 1 (by simp) (by simp)

theorem label_scalar (r : Kalg) :
    label E cv Y 0 (r • 1) = (geoMarkAlg E cv).scalar Y r :=
  of_read hv _ (by simp) (by rw [read_scalar, Algebra.algebraMap_eq_smul_one])

variable [GeoMarkAlg]

theorem read_label (hU : U ∈ region Y) (hV : V ∈ region Y)
    (hs : s ∈ marks E (V-U)) :
    (ofScope Y).read (label E cv Y (V-U) s) = s :=
  (uniform hv).read_write (by rwa [put hU hV])

theorem label_add (hU : U ∈ region Y) (hV : V ∈ region Y)
    (hs : s ∈ marks E (V-U)) (ht : t ∈ marks E (V-U)) :
    let l := label E cv Y (V-U)
    (l s).AddRel (l t) (l (s+t)) := by
  dsimp only
  refine (uniform hv).addRel_iff.mpr ⟨rfl,rfl,?_⟩
  rw [read_label hv hU hV hs, read_label hv hU hV ht,
    read_label hv hU hV ((marks _ _).add_mem hs ht)]

theorem label_mul (hU : U ∈ region Y) (hV : V ∈ region Y) (hW : W ∈ region Y)
    (ht : t ∈ marks E (W-V)) (hs : s ∈ marks E (V-U)) :
    label E cv Y (W-U) (t*s) =
      label E cv Y (W-V) t * label E cv Y (V-U) s :=
  of_read hv _ (by simp [label]) (by rw [read_mul, read_label hv hV hW ht, read_label hv hU hV hs])

theorem label_axis (y : Y) (hs : s ∈ marks E (y.val.w q)) :
    label E cv Y (y.val.w q) s = (keyOut E cv y q s).pad (axisEmb y) := by
  refine of_read hv _ ?_ ?_
  · rw [MarkAlg.Lbl.wt_pad, wt_keyOut, get_axis]; rfl
  rw [(uniform hv).read_pad]
  exact (hv.uni.fits y.property).key_keyOut hs

end Labels

/-! ### Larger grid action -/

variable (m : pkt.Mark (geoMarkAlg E cv))

def fullOp (v : View κ Y) (W : Width) (s : MarkVal) :=
  m ((label E cv Y W s).pad v.e)

def data (v : View κ Y) : LexMod.GridData (S.R G) where
  obj W := pkt.W (v.full W)
  act U V s := (fullOp m v (V-U) s).run _ _

theorem degree :
    v.full U + (fullOp m v (V-U) s).deg = v.full V := by
  rw [fullOp, MarkerAct.deg, AddMonoidHom.id_apply, MarkAlg.Lbl.wt_pad, label, wt_write,
    ← v.full_add, add_sub_cancel]

variable (hv : v.Valid cv)
include hv

theorem scalar (h : pkt.MarkValid m) (U : Width) (r : Kalg) :
    (data m v).act U U (r • 1) = (S.kRF G).map ((data m v).obj U) r := by
  simp only [data,fullOp]
  rw [sub_self, label_scalar hv, MarkAlg.Lbl.scalar_pad]
  exact h.linear ..

variable [GeoMarkAlg]

theorem laws : (data m v).Laws E (region Y) where
  act_add hU hV hs ht := m.add ((label_add hv hU hV hs ht).pad _) ..
  act_one _ := by
    simp only [data,fullOp]
    rw [sub_self, label_one hv, MarkAlg.Lbl.one_pad, MarkerAct.one, GOp.run_one]
  act_mul hU hV hW ht hs := by
    simp only [data,fullOp]
    rw [label_mul hv hU hV hW ht hs, MarkAlg.Lbl.mul_pad, MarkerAct.mul]
    exact GOp.run_mul_right _ _ (degree m) _

theorem axis (y : Y) (e : W = y.val.w q) (hs : s ∈ marks E (y.val.w q)) :
    fullOp m v W s = (Marks.ofFull pkt m).axes (v.e y) (keyOut E cv y q s) := by
  rw [fullOp, e, label_axis hv y hs, MarkAlg.Lbl.pad_pad]
  rfl

theorem act_step (y : Y) (U : Width) (hs : s ∈ marks E (2 • y.val.sq)) :
    (data m v).act U (U+2 • y.val.sq) s =
      ((Marks.ofFull pkt m).keyOp y (v.e y) s).run _ _ := by
  simp only [data]
  rw [axis m hv y (q := 2) (by rw [add_sub_cancel_left, Axis.w_two]) (by rwa [Axis.w_two])]
  rfl

omit hv [RFClosed] [GeoMarkAlg] [Finite κ] in
theorem full_step (y : Y) (U : Width) :
    v.full (U+2 • y.val.sq) - v.full U = axisInc (v.e y) (unitWt 2) := by
  rw [v.full_add, add_sub_cancel_left, ← Axis.w_two, get_axis]
  change ((unitWt 2).pad (axisEmb y)).pad v.e = _
  rw [Herm.pad_pad]; rfl

variable {m} (h : pkt.MarkValid m)

include h in
theorem lex [PacketSys.Shortening] [MarkAPI] {d} (hp : pkt.Base .full d)
    (hU : U ∈ region Y) (y : Y) :
    (data m v).StepLex E U y := by
  have z : markZ E y ^ 2 ∈ marks E (2 • y.val.sq) :=
    pow_mem_sections (markZ_mem ..) _
  have x : markX E y ∈ marks E (2 • y.val.sq) := markX_mem ..
  have hV := grid.step hU y.property
  unfold LexMod.GridData.StepLex LexMod.GridData.stepCol LexMod.GridData.stepRow
  rw [(laws m hv).act_neg hV (grid.step hV y.property) (s := markX E y) (by rwa [add_sub_cancel_left]),
    act_step m hv y _ z, act_step m hv y _ x, act_step m hv y _ x, act_step m hv y _ z]
  exact ((Marks.valid_ofFull h).pencil hp (hv.uni.fits y.property)
    (full_step y U) (full_step y _)).1

end Large

namespace Large

variable {m : pkt.Mark (geoMarkAlg E cv)} {F : LexMod (widthChart E Y) (S.R G)}
variable (r : (data m v).Realization (region Y) F)

def iso {W A} (h : v.FullFit W A) : F.eval W ≅ₒ pkt.W A :=
  h.eq.symm ▸ (show F.eval W ≅ₒ pkt.W (v.full W) from r.eval W ⟨h.valid, h.real⟩)

theorem natural {W W' A A'} (h : v.FullFit W A) (h' : v.FullFit W' A')
    {s} (hs : s ∈ marks E (W'-W)) :
    (iso r h').hom ∘ₒ F.act _ _ s = (fullOp m v (W'-W) s).run A A' ∘ₒ (iso r h).hom := by
  obtain rfl := h.eq
  obtain rfl := h'.eq
  exact r.naturality ⟨h.valid,h.real⟩ ⟨h'.valid,h'.real⟩ hs

end Large

variable [PacketSys.Shortening] [MarkAPI] [GeoMarkAlg] [ChorusAPI]
variable [AG.stage.GradeAPI] [AG.stage.SetupAPI] [AG.stage.PDDAPI]
variable [LexSiteAPI] [LexCogenAPI] [AG.EncodeAPI] [AG.Curve.CoordAPI] [AG.Curve.ThetaAPI]

open Large in
theorem realize (full : M.IsFull) {d} (hp : pkt.Base .full d) (hv : v.Valid cv) :
    Nonempty (M.Realization v) := by
  have sc := Marks.score full.valid hp hv
  obtain ⟨m,h,rfl⟩ := full
  obtain ⟨F,⟨r⟩⟩ := (data m v).realize grid (laws m hv)
    (fun _ hw i hi => lex hv h hp hw ⟨i,hi⟩)
  refine Marks.transfer hv sc (r.isLinear grid (fun W _ => scalar m hv h W)) (iso r) ?_ ?_
  · intro W W' A A' h₁ h₂ s hs
    exact ⟨_, natural r h₁ h₂ hs, h.respects _ _ _⟩
  · intro a b ha hb y step s hs
    rw [natural r (is_fit hv ha) (is_fit hv hb) (by rwa [step.wt_sub]),
      axis m hv y step.wt_sub hs]
    rfl

end

public theorem fillVerticalAPI
    [RFClosed] [PacketSys.Shortening] [MarkAPI] [GeoMarkAlg] [ChorusAPI]
    [AG.stage.GradeAPI] [AG.stage.SetupAPI] [AG.stage.PDDAPI]
    [LexSiteAPI] [LexCogenAPI] [AG.EncodeAPI] [AG.Curve.CoordAPI] [AG.Curve.ThetaAPI] :
    VerticalAPI where
  scored h _ _ hp _ hv := Marks.score h hp hv
  realized h _ hp _ hv := realize h hp hv

end OAI.NumberTheory.BSD.C07
