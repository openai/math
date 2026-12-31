module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eiger.Round.Scope
public import OAI.NumberTheory.Langlands.AG.HeightModel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VistaProof
import OAI.NumberTheory.Langlands.MeadowIso
import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.PerfectMorph
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.PerfectionPullback
import OAI.NumberTheory.Langlands.AG.AffineLocus
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.ChartedDimension
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.Fibers

/-!
# Restriction to a pivotal slice
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open Space _root_.CategoryTheory
variable {k : Type} [Field k] {X Y Z : Space k}

/-- Integral over an open. -/
def Porthole (f : X ⟶ Z) : Prop :=
  ∃ (U : Space k) (a : X ⟶ U) (i : U ⟶ Z), IntegralMap a ∧ OpenImm i ∧ a ≫ i = f

namespace Porthole

open Langlands

variable {f : X ⟶ Z}

lemma pre (h : Porthole f) {g : Y ⟶ X} (v : IntegralMap g) :
    Porthole (g ≫ f) := by
  obtain ⟨U, a, i, ha, hi, rfl⟩ := h
  exact ⟨U, g ≫ a, i, v.comp ha, hi, Category.assoc ..⟩

lemma base {W : Space k} {g : Y ⟶ Z} {u : W ⟶ X} {v : W ⟶ Y}
    (h : Porthole f) (sq : IsPullback u v f g) : Porthole v := by
  obtain ⟨U, a, i, ha, hi, rfl⟩ := h
  let b := pb.lift (u ≫ a) v ((Category.assoc ..).trans sq.w)
  exact ⟨pb i g, b, pb.snd ..,
    ha.base (sq.of_bot rfl (pb.isPullback ..)), hi.base (pb.isPullback ..), rfl⟩

variable [ChartedAPI k]

lemma _root_.OAI.NumberTheory.Langlands.AG.IntegralMap.dimCl_atlas (h : IntegralMap f)
    (hx : Charted X) (hz : Charted Z) (x : X.Pt) :
    dimCl (ptMap f x) = dimCl x := by
  obtain ⟨U, i, hi, hs⟩ := hz.atlas
  obtain ⟨z, e⟩ := hs (ptMap f x)
  have sq := pb.isPullback f i
  obtain ⟨y, rfl, rfl⟩ := sq.exists_pt _ _ e.symm
  have hu := hi.domain.charted
  have hy := hx.pb hu hz f i
  rw [← e, hu.hasDimAtlas.dimCl_etale hz.hasDimAtlas hi.etale,
    hy.hasDimAtlas.dimCl_etale hx.hasDimAtlas (hi.etale.base sq.flip)]
  exact (h.base sq).dimCl_eq hi.domain.locallyFiniteExpansion _

lemma dimCl_map (h : Porthole f)
    (hx : Charted X) (hz : Charted Z) (x : X.Pt) :
    dimCl (ptMap f x) = dimCl x := by
  obtain ⟨U, a, i, ha, hi, rfl⟩ := h
  have hu := hz.openImm hi
  rw [ptMap_comp, hu.hasDimAtlas.dimCl_etale hz.hasDimAtlas hi.etale,
    ha.dimCl_atlas hx hu]

end Porthole
end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

open Space Crewed Filter
namespace Eiger.Round

variable {f : Fan S}

class LensAPI (S : Shape R) : Prop where
  pure : PureDim (Slice S) S.dim
  lenses (f : Fan S) (i : Key S) : ∃ v : Slice S ⟶ f.land,
    Porthole v ∧ ∀ {A} (b : Slice S A), f.Represents (vec i b) (v.app b)

def windowJob (O : Layer S) : Job R.toGround :=
  ⟨O.space ×ₛ Slice S, prod.fst ≫ O.t⟩

variable {O : Layer S} {Y : (f.baseJob O).Lift}

abbrev window (v : Slice S ⟶ f.land) :
    (windowJob O).space ⟶ (f.baseJob O).space :=
  prod.map (𝟙 _) v

variable {v : Slice S ⟶ f.land}

lemma window_porthole (h : Porthole v) : Porthole (window (O := O) v) :=
  h.base (IsPullback.of_bot (prod.isPullback ..).flip rfl (prod.isPullback ..).flip)

lemma window_away (v : Slice S ⟶ f.land) :
    (windowJob O).param.Away (f.baseJob O).param (window v) :=
  Job.away_of_t _ _ _ rfl

variable {Z : (windowJob O).Lift} {g : Z.space ⟶ Y.space}

namespace Watch

variable (p : Pulled (window v) Z Y g)

def scope : Scope Y v where
  space := Z.space
  project := g
  coord := Z.map ≫ prod.snd
  over := congrArg (· ≫ prod.snd) p.over

lemma t : (scope p).job.t = Z.job.t :=
  congrArg (· ≫ (f.baseJob O).t) p.over

lemma clean (z : Z.Noble) : (scope p).job.Clean where
  charted := z.charted
  normal := z.normal
  dense := by
    rw [← Job.preimage_nz (X := (scope p).job) (X' := Z.job) (f := 𝟙 _) (t p).symm]
    erw [show ptMap (𝟙 Z.space) = id from funext ptMap_id, Set.preimage_id]; exact z.dense

end Watch

variable [ChartedAPI R.k] [FloatAPI R.toGround]

lemma slice_chart : Charted (Slice S) :=
  (R.meadow_buoyant (Key S) |>.floats
    ((PerfectQP.pt R.p).charted)).charted

variable [LandAPI S] [TerrainAPI S]

omit [ChartedAPI R.k] in
lemma window_clean (o : O.Valid) : (windowJob O).Clean := by
  have h := ((R.meadow_buoyant (Key S)).prod_fst O.space).floats o.charted
  refine ⟨h.charted, h.normal o.habit.normal, ?_⟩
  rw [TerrainAPI.nz (S := S)]
  change Dense (ptMap (prod.fst ≫ _) ⁻¹' _)
  rw [ptMap_comp', Set.preimage_comp]
  exact o.habit.dense.preimage h.isOpenMap

lemma window_pure [LensAPI S] (o : O.Valid) :
    PureDim (windowJob O).space (O.raw + S.dim + 1) := by
  rw [add_right_comm]
  exact TerrainAPI.pure (S := S) o.charted slice_chart o.habit.pure LensAPI.pure

variable [VistaAPI S] [LensAPI S] [HeightTransportAPI R.k] [DeltaAPI R.toGround]

open Watch in
lemma watch_clear (o : O.Valid) (y : Y.Noble) (z : Z.Noble)
    (p : Pulled (window v) Z Y g) (h : Porthole v) :
    (scope p).Clear := by
  have w := window_clean o
  have b := f.base_clean o
  have c := clean p z
  have av := window_away (O := O) v
  refine ⟨c, ?_, ?_, ?_⟩
  · have i := p.integral w b z y.modest av
    have pole : Porthole g :=
      ((window_porthole h).base (pb.isPullback _ _)).pre i
    intro x hx
    rw [c.dim_root (z.pure_dim w (window_pure o))] at hx
    rw [y.toClean.dim_root (y.pure_dim b (f.base_pure o))]
    refine ⟨?_, (pole.dimCl_map z.charted y.charted x).trans hx.2⟩
    change x ∉ ptMap g ⁻¹' Y.job.nz
    exact ((Job.preimage_nz (X := (scope p).job) (X':=Y.job) (f := g) rfl).symm ▸ hx.1)
  · intro W cw a d e hr
    let u : W.space ⟶ (windowJob O).space := prod.lift (a ≫ base Y) d
    have sq : a ≫ Y.map = u ≫ window v := prod.hom_ext rfl hr
    obtain ⟨m, em, eg⟩ := p.square b y.modest av cw (Job.away_of_t _ _ u e) sq
    exact ⟨m, eg, congrArg (· ≫ prod.snd) em⟩
  · intro V a d nz e
    let u : (windowJob O).space V.R := ((base Y).app a, d)
    obtain ⟨m, em, -⟩ := z.proper.transport z.charted w.charted z.iso V u nz
    refine ⟨m, ?_, congrArg Prod.snd em⟩
    have ey := y.proper.transport y.charted b.charted y.iso V (Y.map.app a) nz
    refine ey.unique ?_ rfl
    change (g ≫ Y.map).app m = _
    rw [p.over, comp_app, em]
    exact Prod.ext rfl e.symm

lemma scope_exists (h : Porthole v) (Y : (f.baseJob O).Lift) :
    ∃ s : Scope Y v, O.Valid → Y.Noble → s.Clear := by
  by_cases g : O.Valid ∧ Y.Noble
  · obtain ⟨Z, a, z, p⟩ := g.2.modest.pull (window_clean g.1)
      (f.base_clean g.1) (window_away v)
    exact ⟨Watch.scope p, fun _ _ => watch_clear g.1 g.2 z p h⟩
  · exact ⟨Classical.ofNonempty, fun o y => (g ⟨o, y⟩).elim⟩

theorem scopeAPI : ScopeAPI S where
  exists_tele f := by
    choose v h e using LensAPI.lenses f
    exact ⟨⟨v, e, fun Y i => (scope_exists (h i) Y).choose,
      fun i => (scope_exists (h i) _).choose_spec⟩⟩

end Eiger.Round
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

end
end

section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

open Space Crewed Filter
namespace Eiger.Round

variable {f : Fan S}

namespace Lens

variable (i : Key S) {A : R.Alg}
open Classical

def axis : WP.Pivot S.landForms :=
  .v i.1 (QC.freeGen _ i.2)

lemma pack_entry (a : Key S → A) (n : Key S) :
    landCoord (pack i a) n.1 n.2 = if n = i then 1 else a n :=
  landCoord_vec ..

def asSlice : R.unitFlat (Key S) ⟶ (axis i).slice.space where
  app x := ⟨⟨(), pack i x.2⟩, (pack_entry i x.2 i).trans (ite_eq_left rfl)⟩
  naturality φ x := by
    apply Subtype.ext
    suffices pack i (fun n => φ (x.2 n)) = (pack i x.2).map φ rfl from
      congrArg (Sigma.mk ()) this
    apply land_ext
    · rfl
    intro j k
    erw [landCoord_map (pack i x.2) φ, pack_entry i _ ⟨j, k⟩, pack_entry i _ ⟨j, k⟩]
    split
    · exact (map_one φ.hom).symm
    · rfl

instance : IsIso (asSlice i) := by
  rw [Space.isIso_iff_bijective]
  intro A
  constructor
  · intro x y e
    have h : pack i x.2 = pack i y.2 :=
      congrArg (fun z => show S.LandVec A from z.val.2) e
    refine Prod.ext rfl (funext fun n => ?_)
    by_cases g : n = i
    · subst n; exact congrArg WP.Vec.u h
    · have p := congrArg (fun z => landCoord z n.1 n.2) h
      rwa [pack_entry, pack_entry, ite_eq_right g, ite_eq_right g] at p
  · rintro ⟨⟨_, z⟩, e⟩
    let a : Key S → A := fun n => if n = i then z.u else landCoord z n.1 n.2
    have eq : pack i a = z := by
      refine land_ext (ite_eq_left rfl) ?_
      intro j k
      rw [pack_entry i _ ⟨j, k⟩]
      unfold a
      split
      · subst i; exact e.symm
      · rfl
    exact ⟨((), a), Subtype.ext (congrArg (Sigma.mk ()) eq)⟩

lemma meadow_pure (G : Ground) (ι : Type) [Finite ι] :
    PureDim (G.meadow ι) (Nat.card ι) := by
  let e : G.unitFlat ι ≅ AffSpace (Spec (baseAlg G.k)) ι :=
    { hom := AffSpace.map (ptIso G.k).hom ι
      inv := AffSpace.map (ptIso G.k).inv ι
      hom_inv_id := by rw [← AffSpace.map_comp, Iso.hom_inv_id, AffSpace.map_id]
      inv_hom_id := by rw [← AffSpace.map_comp, Iso.inv_hom_id, AffSpace.map_id] }
  have h : PureDim (G.unitFlat ι) (Nat.card ι) :=
    (AffSpace.pureDim _ (show IsField (baseAlg G.k) from Field.toIsField G.k)).of_homeo
      (ptHomeo e).symm
  exact (h.of_homeo
    (PerfectEquiv.proj G.p _).isHomeomorph.homeomorph.symm).of_homeo
      (ptHomeo (asIso (G.meadowPerf ι))).symm

variable (f)

abbrev lot := (axis i).chart f.w

def plot : R.unitFlat (Key S) ⟶ (lot f i).space :=
  asSlice i ≫ (axis i).cover f.w

def view : Slice S ⟶ f.land :=
  (R.meadowPerf (Key S) ≫ (plot f i).perfection R.p) ≫
    (lot f i).ι.perfection R.p

lemma port [WP.API] : Porthole (view f i) := by
  have c : IsAffine (lot f i).space :=
    (f.wp_geometry.chart_affine _).isAffine IsAffine.pt
  have fin : FiniteMap (plot f i) :=
    (FiniteMap.of_isIso _).comp (f.wp_geometry.finite_cover _)
  have aff := ((affSpacePt_isAffine _).perfection R.p).affine
    (c.perfection R.p) ((plot f i).perfection R.p)
  have o : OpenImm (lot f i).ι := QC.Sec.awayOpenImm _
  exact ⟨_, _, _, (IntegralMap.of_isIso _).comp
      ((fin.universallyClosed.perfection R.p).integralMap aff),
    o.perfection R.p, rfl⟩

lemma view_γ :
    view f i ≫ f.γ =
      (R.meadowPerf _ ≫ perfection.proj _ _) ≫ plot f i ≫ (lot f i).ι := by
  unfold view Fan.γ
  erw [Category.assoc, (lot f i).ι.perfection_proj R.p, Category.assoc,
    ← Category.assoc ((plot f i).perfection R.p),
    (plot f i).perfection_proj R.p]

lemma cover_rep {k : Type} [CommRing k] {X : Space k} {I : Type} [Finite I]
    (w : WP.Weights I) {E : I → QC X} (d : WP.Pivot E)
    {B} (x : d.slice.space B) :
    ∃ h : x.val.2.Regular w, x.val.2.pt h = (d.chart w).ι.app ((d.cover w).app x) :=
  ⟨d.slice_le w x.property, rfl⟩

lemma plot_rep (x : R.unitFlat (Key S) A) :
    ∃ h : (pack i x.2).Regular f.w,
      (pack i x.2).pt h = (plot f i ≫ (lot f i).ι).app x :=
  cover_rep f.w (axis i) ((asSlice i).app x)

lemma rep (b : Slice S A) : f.Represents (vec i b) ((view f i).app b) := by
  let x : R.unitFlat (Key S) A := ((), fun n => core.proj _ _ (b n))
  obtain ⟨h, e⟩ := plot_rep f i x
  refine ⟨h, ?_⟩
  change _ = (view f i ≫ f.γ).app b
  rw [view_γ, comp_app, R.meadowPerf_app]
  exact e

end Lens

public theorem lensAPI [WP.API] : LensAPI S where
  pure := by
    have e : Nat.card (Key S) = S.dim := by
      rw [Key, Nat.card_sigma]
      exact Fan.seat_sum S
    rw [← e]
    exact Lens.meadow_pure R.toGround (Key S)
  lenses f i := ⟨_, Lens.port f i, Lens.rep f i⟩

end Eiger.Round
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
