module

public import OAI.NumberTheory.BSD.C11.F.Opt.Drift
public import OAI.NumberTheory.BSD.C11.F.Opt.CutPrice
import OAI.NumberTheory.BSD.C11.F.Built.Chart
import OAI.NumberTheory.BSD.AG.Pos.Koszul
import OAI.NumberTheory.BSD.AG.Pos.Setup
import OAI.NumberTheory.BSD.C06.LexCut.Exact
import OAI.NumberTheory.ShaFiniteness.Flags.Sub

/-!
# Invariant flats

Rank lattice and scalar mass valuations. Evaluates at each line,
with bonus-call preservation on the degree tests corresponding to
these masses. Four-grade EI applied to bounded intervals, giving
the splitting criterion.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage AG C11 AuxGeom HeckeWeil.AR Pad
open scoped Quaternion AuxFast RealInnerProductSpace

variable {G : Stage} [G.Full]

private theorem LexMod.Exact.closed_base
    {S : LexChart} {F : LexMod S G}
    (h : F.Exact) (hl : S.X.HasLines) :
    IsClosed (Set.range fun X : F.Cut => X.base) := by
  refine (CompleteSublattice.mk' _ ?_ ?_).isClosed
  · intro s hs
    choose X hX using fun j : s => hs j.property
    refine ⟨⨆ j, X j, (h.iSup_obj hl X _).trans ?_⟩
    rw [sSup_eq_iSup']
    exact iSup_congr hX
  · intro s hs
    choose X hX using fun j : s => hs j.property
    refine ⟨⨅ j, X j, (Cut.iInf_obj X _).trans ?_⟩
    rw [sInf_eq_iInf']
    exact iInf_congr hX

variable {ι : Type} [Fintype ι] {P : Palette G} {β : Set.Ioc (0 : ℝ) 1}
    {D : QChart (ι × Fin 2) P} {F : LexMod (powChart (ι × Fin 2)) G} {A : F.Rep D.domain}

namespace C11.Serene

/-- The invariant-flat lattice. -/
@[ext] structure Flat (h : Serene β D A) where
  cut : F.Cut
  still : D.Still A cut

variable {h : Serene β D A}

namespace Flat

lemma cut_injective : Function.Injective (cut (h := h)) :=
  fun _ _ => Flat.ext

lemma reg (x : h.Flat) : A.Reg x.cut :=
  x.still.reg

instance : PartialOrder h.Flat := PartialOrder.lift cut cut_injective

end Flat

variable (h)
include h

/-- Evaluation. -/
abbrev eval (L) (x : h.Flat) : (F.sec L).Cut := x.cut.sec L

lemma eval_le {x y : h.Flat} (L) : h.eval L x ≤ h.eval L y ↔ x ≤ y :=
  (h.exact.le_iff_sec h.lines L).symm

lemma eval_injective (L) : Function.Injective (h.eval L) :=
  fun _ _ e => Flat.ext ((h.exact.eq_iff_sec h.lines L).mpr e)

lemma still_iff (X) : D.Still A X ↔ (D.wd A.base).reg X.base ∧ (D.wd A.base).d X.base = 0 :=
  ⟨fun k => ⟨k.reg.sec 0,k.base⟩, fun k => ⟨h.reg (L := 0) k.1,k.2⟩⟩

lemma closed_eval_range : IsClosed (Set.range (h.eval 0)) := by
  have eq : Set.range (h.eval 0) =
      Set.range (fun X : F.Cut => X.base) ∩
      ((fun x => (x,0)) ⁻¹' (D.wd A.base).hypograph) := by
    ext x
    constructor
    · rintro ⟨⟨X,k⟩,rfl⟩
      obtain ⟨a,b⟩ := (h.still_iff X).mp k
      exact ⟨⟨X,rfl⟩,a,b.ge⟩
    · rintro ⟨⟨X,rfl⟩,a,b⟩
      exact ⟨⟨X,(h.still_iff X).mpr ⟨a,(h.level.neutral.nonpos _).antisymm b⟩⟩,rfl⟩
  rw [eq]
  exact (h.exact.closed_base h.lines).inter
    (h.level.closed.isClosed.preimage (continuous_id.prodMk continuous_const))

lemma still_inf {X Y} (hx : D.Still A X) (hy : D.Still A Y) : D.Still A (X ⊓ Y) := by
  rw [h.still_iff] at hx hy ⊢
  exact ⟨(D.wd A.base).reg_inf hx.1 hy.1,
    h.level.neutral.zero_inf hx.1 hy.1 hx.2 hy.2⟩

lemma still_sup {X Y} (hx : D.Still A X) (hy : D.Still A Y) : D.Still A (X ⊔ Y) := by
  rw [h.still_iff] at hx hy ⊢
  rw [show (X ⊔ Y).base = X.base ⊔ Y.base from h.exact.sup_obj h.lines ..]
  exact ⟨(D.wd A.base).reg_sup hx.1 hy.1,
    h.level.neutral.zero_sup hx.1 hy.1 hx.2 hy.2⟩

instance : BoundedOrder h.Flat where
  bot := ⟨⊥,D.still_bot A⟩
  top := ⟨⊤,h.still_top⟩
  bot_le x := bot_le (a := x.cut)
  le_top x := le_top (a := x.cut)

instance : Lattice h.Flat where
  sup x y := ⟨x.cut ⊔ y.cut,h.still_sup x.still y.still⟩
  le_sup_left x _ := le_sup_left (a := x.cut)
  le_sup_right x _ := le_sup_right (a := x.cut)
  sup_le _ _ _ hx hy := sup_le (α := F.Cut) hx hy
  inf x y := ⟨x.cut ⊓ y.cut,h.still_inf x.still y.still⟩
  inf_le_left x _ := inf_le_left (a := x.cut)
  inf_le_right x _ := inf_le_right (a := x.cut)
  le_inf _ _ _ hx hy := le_inf (α := F.Cut) hx hy

lemma eval_inf (L) (x y) : h.eval L (x ⊓ y) = h.eval L x ⊓ h.eval L y := rfl

lemma eval_sup (L) (x y) : h.eval L (x ⊔ y) = h.eval L x ⊔ h.eval L y :=
  h.exact.sup_obj h.lines ..

instance : ValLat h.Flat where
  len x := len (h.eval 0 x)
  len_mono _ _ hab := len_mono ((h.eval_le 0).mpr hab)
  len_val x y := by rw [h.eval_inf,h.eval_sup,len_val]

instance : MetricSpace h.Flat :=
  MetricSpace.induced _ (h.eval_injective 0) inferInstance

instance : RankLat h.Flat := by
  have hi : Isometry (h.eval 0) := fun _ _ => rfl
  haveI : CompleteSpace h.Flat :=
    (completeSpace_iff_isComplete_range hi.isUniformInducing).mpr h.closed_eval_range.isComplete
  haveI : Strict h.Flat :=
    ⟨fun _ _ hab => strictMono_len (L := F.base.Cut) ((h.eval_le 0).mpr hab.le |>.lt_of_not_ge
      (mt (h.eval_le 0).mp hab.not_ge))⟩
  exact RankLat.of _ (len_bot (L := F.base.Cut))
    (fun x y => dist_eq_d1 (h.eval 0 x) (h.eval 0 y))

lemma eval_len (L) (x) : len (h.eval L x) = len x :=
  h.len_sec x.cut L

lemma eval_embed (L) : Embed 1 (h.eval L) where
  top := rfl
  inf := h.eval_inf L
  nonneg := zero_le_one
  mono _ _ := (h.eval_le L).mpr
  len_eq x := (h.eval_len L x).trans (one_mul _).symm

lemma eval_reg (L) (x : h.Flat) : (D.wd (A.sec L)).reg (h.eval L x) :=
  (D.reg_wd ..).mpr (x.reg.sec L)

def value (x : h.Flat) : Score ι := D.score A x.cut

lemma score (x : h.Flat) : IsScore (h.value x) :=
  (h.law x.reg).score

variable [DecidableEq ι] (z : ι → ℍ)

abbrev valueAt (M : Double ι) (x : h.Flat) : ℝ :=
  weighted z M (h.value x)

lemma valueAt_neg (M) : h.valueAt z (-M) = -h.valueAt z M := by
  ext x
  rw [valueAt, map_neg]
  rfl

omit h in
private lemma reflects_aux {L M : Type*} [RankLat L] [RankLat M] {d : Degree M}
    (hc : d.Closed) {f : L → M} (hf : Embed 1 f)
    (hr : ∀ x, d.reg (f x)) {b : L → ℝ} (hb : ∀ x, d.d (f x) = b x) :
    UpperSemicontinuous b ∧ ∀ x y, b x + b y ≤ b (x ⊓ y) + b (x ⊔ y) := by
  constructor
  · refine upperSemicontinuous_iff_isClosed_preimage.mpr fun t => ?_
    convert (Degree.closed_iff_levels.mp hc t).preimage hf.toPush.continuous using 1
    ext x
    simp [hr, hb]
  · intro x y
    simp only [← hb, hf.inf, hf.sup]
    exact d.supermod (hr x) (hr y)

private lemma valueAt_upper (M) :
    UpperSemicontinuous (h.valueAt z M) ∧
    ∀ x y, h.valueAt z M x + h.valueAt z M y ≤ h.valueAt z M (x ⊓ y) + h.valueAt z M (x ⊔ y) := by
  let L := Double.line (Double.col Frame2.std.a M)
  have hc : (D.wd (A.sec L)).Closed := h.closed.window ..
  exact reflects_aux (hc.scalar (padded_pd z .std)) (h.eval_embed L) (h.eval_reg L)
    (fun x => h.pd_sum x.still z .std M)

lemma valueAt_continuous (M) : Continuous (h.valueAt z M) := by
  refine continuous_iff_lower_upperSemicontinuous.mpr ⟨?_,(h.valueAt_upper z M).1⟩
  simpa [valueAt_neg] using (h.valueAt_upper z (-M)).1.neg

lemma valueAt_val (M x y) :
    h.valueAt z M x + h.valueAt z M y = h.valueAt z M (x ⊓ y) + h.valueAt z M (x ⊔ y) := by
  apply le_antisymm ((h.valueAt_upper z M).2 x y)
  have hn := (h.valueAt_upper z (-M)).2 x y
  rw [valueAt_neg] at hn
  simpa only [Pi.neg_apply, ← neg_add, neg_le_neg_iff] using hn

def mass (u : ι → ZI) : MassTest h.Flat where
  b := h.valueAt z (.of u)
  bot := h.weighted_bot ..
  mono {x y} := h.weighted_mono z u x.reg y.reg
  val := h.valueAt_val z _
  continuous := h.valueAt_continuous ..

end C11.Serene

namespace Degree

variable {L M : Type*} [RankLat L] [RankLat M]

lemma SeenAt.of_opt {f : L → M} {d : Degree L} {e : Degree M}
    (hf : Embed 1 f) (easy : ∀ x, d.reg x) (hr : ∀ x, e.reg (f x))
    (hd : ∀ x, e.d (f x) = d.d x)
    (ho : ∀ s k t, ∃ x, (e.bonus s (f k)).Opt t (f x)) :
    SeenAt f d e := by
  refine ⟨hf,easy,hr,hd, fun s k => funext fun t => ?_⟩
  have eq x :
      (e.bonus s (f k)).d (f x) - t * len (f x) =
      (d.bonus s k).d x - t * len x := by
    simp only [d_bonus _ _ _ (hr x), d_bonus _ _ _ (easy x), hd,
      ← hf.inf, hf.len_eq, one_mul]
  refine le_antisymm ?_ (call_le _ fun x _ => ?_)
  · obtain ⟨x,hx⟩ := ho s k t
    rw [← hx.eq, eq]
    exact (d.bonus s k).le_call (easy x) _
  · rw [← eq]
    exact (e.bonus s (f k)).le_call (hr x) _

end Degree

namespace C11

def Double.letter (u : ι → ZI) (σ : Bool) : Double ι :=
  if σ then .of u else -(.of u)

namespace Serene

open Double

variable [DecidableEq ι] (h : Serene β D A) (z : ι → ℍ)

lemma mass_letter (u σ x) :
    ((h.mass z u).deg σ).d x = h.valueAt z (letter u σ) x := by
  cases σ
  · rw [MassTest.d_false, letter, ite_eq_right (by decide), valueAt_neg]
    rfl
  · rw [MassTest.d_true]
    rfl

lemma eval_pdg (f : Frame2) (M N x) :
    (D.pdg A z f.x (f.pure M N).line).d (h.eval _ x) = h.valueAt z M x :=
  h.pdg_still x.still z f M N

lemma eval_pdg_opt (f : Frame2) (M N s k t) :
    let L := (f.pure M N).line
    ∃ x, ((D.pdg A z f.x L).bonus s (h.eval L k)).Opt t (h.eval L x) := by
  obtain ⟨X,hx,o⟩ := h.exists_pure_opt z s f M k.still N t
  exact ⟨⟨X,hx⟩,o⟩

/-! ## Passage to interval families -/
open Set

variable {F' : LexMod (powChart (ι × Fin 2)) G} {B : F'.Rep D.domain}
  (k : Serene β D B)

/-- Child family in which invariant flats match an interval of parent. -/
structure View (h : Serene β D A) (a c : h.Flat) [Fact (a ≤ c)] (k : Serene β D B) where
  e : RIso (Icc a c) k.Flat
  value (z M x) : k.valueAt z M (e x) = h.valueAt z M x.val - h.valueAt z M a

variable {a c : h.Flat} [Fact (a ≤ c)]

lemma view_of_interval {g} (i : LexMod.Rep.Interval D A B g)
    (ha : g ⊥ = a.cut) (hc : g ⊤ = c.cut) : Nonempty (View h a c k) := by
  have st {X} : D.Still A (g X) ↔ D.Still B X := i.still (ha.symm ▸ a.still)
  let lift (x : k.Flat) : Icc a c :=
    ⟨⟨g x.cut,st.mpr x.still⟩,
      show a.cut ≤ _ from ha.ge.trans (i.mono bot_le),
      show _ ≤ c.cut from (i.mono le_top).trans hc.le⟩
  have surj : Function.Surjective lift := by
    intro y
    obtain ⟨X,hX⟩ := i.onto (Y := y.val.cut) (ha.le.trans y.property.1)
      (le_trans y.property.2 hc.ge)
    exact ⟨⟨X,st.mp (hX.symm ▸ y.val.still)⟩,Subtype.ext (Flat.ext hX)⟩
  have rk X U : len ((g X).obj U) - len ((g ⊥).obj U) = len (X.obj U) := by
    obtain ⟨f,hf,e⟩ := i.obj U
    rw [e X,e ⊥,(hf.scalar le_rfl).rank]
    exact add_sub_cancel_left _ _
  let r : RIso k.Flat (Icc a c) :=
    ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff lift (fun _ _ => i.le_iff)) surj,
      fun x => by
        rw [len_Icc]
        change len (g x.cut).base - len a.cut.base = _
        rw [← ha]
        exact rk _ _⟩
  refine ⟨r.symm, fun v M y => ?_⟩
  obtain ⟨x,rfl⟩ := r.toOrderIso.surjective y
  rw [r.symm_apply_apply]
  have e := h.weighted_interval k i x.reg v M
  rw [ha] at e
  exact (sub_eq_iff_eq_add'.mpr e).symm

namespace View
variable {h k} (v : View h a c k)

lemma deg (u σ x) :
    k.valueAt z (letter u σ) (v.e x) =
      ((h.mass z u).relative a c σ).d x := by
  rw [MassTest.relative_d, mass_letter, mass_letter, v.value]

lemma seen (f : Frame2) (u σ N) :
    let L := (f.pure (letter u σ) N).line
    Degree.SeenAt (k.eval L ∘ v.e) ((h.mass z u).relative a c σ)
      (D.pdg B z f.x L) := by
  intro L
  refine .of_opt ?_ ((h.mass z u).relative_easy σ) (fun x => k.eval_reg L _)
    (fun x => (k.eval_pdg z f _ _ _).trans (v.deg z u σ x)) ?_
  · simpa only [one_mul] using (k.eval_embed L).comp v.e.embed
  · intro s x t
    obtain ⟨y,ho⟩ := k.eval_pdg_opt z f (letter u σ) N s (v.e x) t
    obtain ⟨w,rfl⟩ := v.e.toOrderIso.surjective y
    exact ⟨w,ho⟩

lemma seen_y (f : Frame2) (u σ M) :
    let L := (f.pure M (letter u σ)).line
    Degree.SeenAt (k.eval L ∘ v.e) ((h.mass z u).relative a c σ)
      (D.pdg B z f.y L) := by
  rw [← Frame2.pure_swap]
  exact v.seen z f.swap u σ M

end View

lemma exists_view [Nonempty ι] [TransverseLift] [Paints.GradeTheory]
    [Curve.CoordAPI] [Curve.ThetaAPI] [Curve.CubeAPI] [Curve.TurnAPI]
    (a c : h.Flat) [Fact (a ≤ c)] :
    ∃ (F' : LexMod (powChart (ι × Fin 2)) G) (B : F'.Rep D.domain)
      (k : Serene β D B), Nonempty (View h a c k) := by
  obtain ⟨F',B,g,ht,i,ha,hc⟩ := h.tv.exists_interval
    (show a.cut ≤ c.cut from (Fact.out : a ≤ c)) a.reg c.reg
  have hc' := h.interval i ht
    (by rw [ha]; exact a.still.base)
    (by rw [hc]; exact c.still.base)
  exact ⟨F',B,hc'.serene, h.view_of_interval _ i ha hc⟩

end Serene
end C11

/-! ## Four grades -/

namespace AG.VB

variable {X : Space}

private abbrev two (V : VB X) : VB X := V.prod V

private abbrev four (X : Space) : VB X := two (two (Line.vb 0))

private lemma four_iso_aux (V : VB X) :
    Nonempty (two (two V) ≃ᵥ pi (fun _ : Bool × Bool => V)) := by
  let p (U : VB X) (b : Bool) : two U ⟶ᵥ U := if b then snd _ _ else fst _ _
  let q := proj (fun _ : Bool × Bool => V)
  let r i := (q (i,false)).prod (q (i,true))
  refine ⟨Hom.pi (fun ij => (p _ ij.2).comp (p _ ij.1)), (r false).prod (r true),
    ?_,?_⟩
  · apply prod_ext <;> apply prod_ext <;>
      simp -implicitDefEqProofs [r,q,p,Hom.prod_comp]
  · apply pi_ext
    rintro ⟨i,j⟩
    cases i <;> cases j <;> simp -implicitDefEqProofs [r,q,p,Hom.pi_comp, Hom.assoc]

private def Piece (U V W : VB X) := ∃ (f : U ⟶ᵥ V) (g : V ⟶ᵥ W), SES f g

private lemma Piece.two {U V W : VB X} (h : Piece U V W) :
    Piece (two U) (two V) (two W) :=
  let ⟨_,_,hs⟩ := h; ⟨_,_,hs.prod hs⟩

private lemma piece_pencil {L : Line X} (p : L.Pencil) (M : Line X) :
    Piece (M-L).vb (two M.vb) (M+L).vb := by
  have s (V : VB X) : Piece V (two (V.twist L)) ((V.twist L).twist L) :=
    ⟨_,_,p.ses V⟩
  simpa only [line_twist, sub_add_cancel] using s (M-L).vb

end AG.VB

namespace C11.Double

private lemma piece_letter (u : ι → ZI) (a) (L : Line (pow (ι × Fin 2)).sp) :
    VB.Piece (L + line (col a (letter u false))).vb (VB.two L.vb)
      (L + line (col a (letter u true))).vb := by
  rw [letter, letter, ite_eq_right (by decide), ite_eq_left rfl, map_neg, map_neg, ← sub_eq_add_neg,
    col_of, line_of, θ, ← Line.nsmul_pull]
  exact VB.piece_pencil ((Curve.pencil _).pull _) _

end C11.Double

namespace LexMod.Rep
open Degree

variable {S : LexChart} {T : LexMod S G} {R : P.Domain}
    {J : Type} (d : J → Chart R.palette) (B : T.Rep R)

private abbrev tests (V : VB S.X) (j : J) : Degree (T.on V).Cut :=
  (d j).d (B.on V).expr

private lemma tests_piece (hv : ∀ j, B.Valid (d j))
    {U V W : VB S.X} (p : VB.Piece U V W)
    {l r} (hl : BuiltFrom (tests d B U) l) (hr : BuiltFrom (tests d B W) r) :
    BuiltFrom (tests d B V) (l ++ r) :=
  let ⟨_,_,hs⟩ := p
  hl.chart_append hr (fun j => (hv j).satMono_hom hs.inj)
    (fun j => (hv j).strictEpi_hom hs.surj) (T.hom_ses hs).2

end LexMod.Rep

namespace C11.Serene

open Double Degree

variable [DecidableEq ι] (D) (z : ι → ℍ)

private abbrev charts (x : Fin 2 → ℝ) : Chart D.domain.palette :=
  D.win.scalar _ (padded_nonneg z x)

private abbrev corner (A : F.Rep D.domain) (f : Frame2) (u : ι → ZI)
    (i : Bool × Bool) : Profile (Fin 2 → ℝ) :=
  profile (A.tests (charts D z) (f.pure (letter u i.1) (letter u i.2)).line.vb)

variable {D} (h : Serene β D A)

include h in
private lemma corner_build (f : Frame2) (u : ι → ZI) :
    BuiltFrom (A.tests (charts D z) (VB.four _)) (pencilSquare.map (corner D z A f u)) := by
  let L σ := line (col f.a (letter u σ))
  have hv x : A.Valid (charts D z x) := h.valid.scalar _ _
  have side σ :
      BuiltFrom (A.tests (charts D z) (VB.two (L σ).vb))
        [corner D z A f u (σ,false), corner D z A f u (σ,true)] := by
    have p := piece_letter u f.b (L σ)
    dsimp only [L] at p
    rw [← map_add, ← map_add] at p
    exact A.tests_piece _ hv p (.single _) (.single _)
  have p := piece_letter u f.a 0
  rw [zero_add,zero_add] at p
  exact A.tests_piece _ hv p.two (side false) (side true)

variable [Paints.GradeTheory]

include h in
omit [DecidableEq ι] in
private lemma level_four : (D.win.d (A.on (VB.four _)).expr).Level β := by
  obtain ⟨e⟩ := VB.four_iso_aux (Line.vb (X := (powChart (ι × Fin 2)).X) 0)
  exact QChart.level_of_isom (fun p => (h.valid p).isom_homIso e) (h.copies _)

include h in
private lemma corner_pay (f : Frame2) :
    PaysGraded (A.tests (charts D z) (VB.four _) f.x) (A.tests (charts D z) (VB.four _) f.y) :=
  h.level_four.paysGraded (padded_nonneg z _) (padded_nonneg z _) (padded_pd z f)

variable {F' : LexMod (powChart (ι × Fin 2)) G} {B : F'.Rep D.domain}

private lemma pencil_pay {a c : h.Flat} [Fact (a ≤ c)]
    {k : Serene β D B} (v : View h a c k) (f : Frame2) (u : ι → ZI)
    {r} (hb : (h.mass z u).Bounded a c r) :
    PaysSquare ((h.mass z u).relative a c) := by
  refine (k.corner_pay z f).paysSquare hb _ (k.corner_build z f u) ?_
  intro i
  exact ⟨_,v.seen z f u i.1 (letter u i.2),v.seen_y z f u i.2 (letter u i.1)⟩

/-- Every padded-generator mass on invariant flats satisfies
the splitting criterion. Uses EI on interval families. -/
lemma checked [Nonempty ι] [TransverseLift]
    [Curve.CoordAPI] [Curve.ThetaAPI] [Curve.CubeAPI] [Curve.TurnAPI]
    (u : ι → ZI) :
    (h.mass z u).Checked := by
  apply MassTest.checked_of_paysSquare
  intro a c _ r hb
  obtain ⟨T,C,k,⟨v⟩⟩ := h.exists_view a c
  exact h.pencil_pay z v .std u hb

end C11.Serene
end OAI.NumberTheory.BSD
