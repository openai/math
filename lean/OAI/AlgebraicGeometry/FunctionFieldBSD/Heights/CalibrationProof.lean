module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Identity
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Pic

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.CalibrationSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.RigidSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Valuation
import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Variants
import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Point
import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.SkeinFrame

/-!
# The local order formula for Selmer conditions
-/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open Line La Depth Sel

variable {p : ℕ} [Fact p.Prime]
  {f : Family (win p)} (I : IdentityModel (B p) f.N)
  {c : Cart (win p).j f.A I.G}
  (sq : c.Comm f.aU (𝟙 _) I.ι)

include sq

private lemma factor :
    I.cart.alg.hom = f.aη.alg.hom ≫ c.alg.hom := by
  have := I.imm
  rw [← cancel_mono I.ι.alg.hom, ← I.comm,Category.assoc, ← sq]
  rw [id_alg,id_alg,SFT.id_hom,SFT.id_hom]
  rw [Category.id_comp,Category.id_comp, ← f.aη_comp, Cart.cast_alg,SFT.Cart.cast_hom]
  rfl

private lemma sec (z : Sec I.G (𝟙 _)) :
    f.secA (Sec.base c z) = secEval I.cart z := by
  apply Sec.ofRat.injective
  rw [f.ofRat_secA,ofRat_secEval]
  apply (Sec.cart I.cart (Category.id_comp _)).injective
  rw [Sec.cart_base]
  apply Sec.ext
  rw [Sec.cart_hom,factor I sq, ← Category.assoc,Sec.base_hom,
    Category.assoc,Sec.base_hom, ← Category.assoc,(win p).triangle,Sec.res_hom]

omit sq in
private lemma lift {T U : Type} [CommRing T] [CommRing U] [IsLocalRing T] [IsLocalRing U]
    {s : (B p).X.pt T} (z : f.N.G.pt s) (φ : T →+* U) [IsLocalHom φ]
    (hz : f.N.G.map φ rfl z = 0) :
    ∃ y, I.ι.pt s y = z := by
  have := I.imm
  have e : z.val.support ∈ Set.range I.ι.alg.hom := by
    rw [← z.val.support_map φ, ← val_map φ rfl z,hz, ← map_zero (I.ι.pt _),
      ← alg_val,Scheme.pt.support_pt]
    exact Set.mem_range_self _
  have hs : I.G.alg.π.pt (z.val.lift I.ι.alg.hom e) = s := by
    rw [← I.ι.alg.over, Scheme.pt.pt_comp, Scheme.pt.pt_lift]
    exact z.property
  let y : I.G.pt s := I.G.mkPt (z.val.lift I.ι.alg.hom e) hs
  exact ⟨y, AGp.pt.ext ((alg_val I.ι y).symm.trans (Scheme.pt.pt_lift _ _ e))⟩

variable {C : Condition f.A} (hc : NearZero f C)
include hc

private lemma integral (v : Bool) (x : f.A.pt (tipg p v)) (h : x ∈ C.geo v) :
    c.Extends (geo p v) (f.expandDisk v x) := by
  obtain ⟨s,z,e,hz,r⟩ := hc v x h
  have e' : ((win p).j.pt (tipg p v)).map (lg p).subtype =
      (geo p v).s.map (invU _) := by
    rw [← Scheme.pt.pt_map,Family.tipg_full]
    exact (geo p v).comm
  obtain rfl : s = (geo p v).s := by
    have : (B p).X.IsSeparated := by
      constructor
      rw [← Limits.terminal.comp_from (B p).π]; infer_instance
    exact (Joint.of_one (f := fun _ => invU (k p)) () (IsFractionRing.injective ..)).abs
      (fun _ => e.trans e')
  have : IsLocalHom (PowerSeries.constantCoeff (R := k p)) :=
    ⟨fun _ => PowerSeries.isUnit_iff_constantCoeff.mpr⟩
  obtain ⟨y,rfl⟩ := lift I z (PowerSeries.constantCoeff (R := k p)) r
  have := I.imm
  refine ⟨y,AGp.pt.ext (I.ι.alg.hom.pt_injective ?_)⟩
  rw [alg_val,alg_val, ← sq.pt,id_pt,AddMonoidHom.id_apply,Family.expandDisk,
    f.aU.pt_map rfl _ _ _ e', I.ι.naturality]
  have t := congrArg AGp.pt.val hz
  rw [val_map,val_map]
  rw [val_map,val_map] at t
  exact t.symm

omit sq hc

variable (J : IdentityModel (B p) f.M)
  {h : f.Aη.ratPt →+ f.Dη.ratPt →+ ℚ} (hh : IsHeight _ _ _ f.Pη h)
  {Q : Biext f.A f.D} (hp : Q.pic = f.P) {y : f.D.ratPt}
  (E : Depot.Skein Q.flip y) (L : RowLaw Q.flip y c)

private def locVal (v : Bool) (a : E.G.pt (tipg p v)) : ℤ :=
  L.val E (geo p v) (E.G.map _ (Family.tipg_full p v) a)

private lemma toric (v : Bool) (z : (GmGroup (G p)).pt (tipg p v)) :
    locVal I E L v (E.i.pt _ z) = HahnSeries.order (Ink.toric _ z).val.val := by
  rw [locVal, ← E.i.naturality, L.val_toric, Ink.toric_map]
  rfl

include sq hc

private lemma adds (v : Bool) (a b : E.G.pt (tipg p v))
    (ha : E.p.pt _ a ∈ C.geo v) (hb : E.p.pt _ b ∈ C.geo v) :
    locVal I E L v (a+b) = locVal I E L v a + locVal I E L v b := by
  unfold locVal
  rw [map_add]
  refine L.val_add E _ _ _ ?_ ?_
  · rw [E.p.naturality]; exact integral I sq hc v _ ha
  · rw [E.p.naturality]; exact integral I sq hc v _ hb

private lemma nsmul (v : Bool) (a : E.G.pt (tipg p v)) (ha : E.p.pt _ a ∈ C.geo v) (n : ℕ) :
    locVal I E L v (n • a) = n • locVal I E L v a := by
  induction n with
  | zero =>
    rw [zero_smul,zero_smul]
    simpa using adds I sq hc E L v a 0 ha (by simp)
  | succ n ih =>
    rw [succ_nsmul,succ_nsmul,adds I sq hc E L _ _ _ _ ha,ih]
    rw [map_nsmul]
    exact nsmul_mem ha n

private lemma frob (v : Bool) (a : E.G.pt (tipg p v)) (ha : E.p.pt _ a ∈ C.geo v) :
    locVal I E L v (E.G.map _ (tipg_map_φL p v) a) = locVal I E L v a := by
  have e : E.G.map _ (Family.tipg_full p v) (E.G.map _ (tipg_map_φL p v) a) =
      E.G.map _ (geo_φ p v).pt (E.G.map _ (Family.tipg_full p v) a) := by
    rw [map_map,map_map]
    rfl -- as for expandDisk_frob
  rw [locVal,locVal,e,L.val_map E _ (geo_φ p v)]
  rw [E.p.naturality]; exact integral I sq hc v _ ha

include J hp hh

omit hc in
private lemma height_small (a : E.G.ratPt) (z : Sec I.G (𝟙 _))
    (hz : secEval I.cart z = f.ratA (E.p.pt _ a)) :
    ((∑ v, locVal I E L v (E.G.ratMap _ a) : ℤ) : ℚ) =
      h (secEval I.cart z) (f.ratD y) := by
  have ez : Sec.base c z = Sec.ofRat (E.p.pt _ a) :=
    f.secA.injective (by rw [sec I sq,hz,Family.ratA,AddEquiv.trans_apply])
  simp only [locVal,map_ratMap]
  rw [L.sum E a z ez, Base.absDeg_rat]
  refine (hh.row I J (f.dual.bi.base _ _) _ _ ?_ L.origin z).symm
  rw [factor I sq, ← Scheme.Hom.picMap_picMap,L.class_base,Q.flip_pic,
    Bi.swap_swap,hp,f.ofRat_ratD,Family.Pη,Bi.row_base]

private lemma height (a : E.G.ratPt) (ha : C.loc (E.p.pt _ a) = 0) :
    ((∑ v, locVal I E L v (E.G.ratMap _ a) : ℤ) : ℚ) =
      h (f.ratA (E.p.pt _ a)) (f.ratD y) := by
  obtain ⟨n,hn,ex⟩ := I.multiples
  obtain ⟨z,hz⟩ := ex (f.ratA (E.p.pt _ a))
  have cast (i : ℤ) : n • (i : ℚ) = ((n • i : ℤ) : ℚ) := (map_nsmul (Int.castAddHom ℚ) n i).symm
  apply nsmul_right_injective hn.ne'
  dsimp only
  rw [← AddMonoidHom.smul_apply, ← map_nsmul, ← hz, ← height_small I sq J hh hp E L (n • a)
    z (by rw [map_nsmul,map_nsmul,hz]), cast, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_nsmul,nsmul I sq hc E L]
  have hm := C.base_mem v ((C.loc_eq_zero_iff _).mp ha v)
  rwa [pt_ratMap, ← map_ratMap _ (tip_map_cL ..)]

omit sq J

omit hc hp hh in
private lemma noeth (p : ℕ) [Fact p.Prime] :
    AlgebraicGeometry.IsNoetherian (Sp (G p)) :=
  have := (B p).noetherian
  have : IsLocallyNoetherian (Sp (G p)) :=
    LocallyOfFiniteType.isLocallyNoetherian (j p)
  { toIsLocallyNoetherian := ‹_› }

private theorem calibrate [NeronIdentity] [RigidTheory] :
    Nonempty (Calibration f h C E) := by
  obtain ⟨I⟩ := NeronIdentity.nonempty _ f.isDual.left f.N
  obtain ⟨J⟩ := NeronIdentity.nonempty _ f.isDual.right f.M
  obtain ⟨c,sq⟩ := I.liftCart f.dual.left.toGood f.aU
  have := noeth p
  have := (B p).noetherian
  have hX (B : Base) : AlgebraicGeometry.IsIntegral B.X := inferInstance
  have := hX (B p)
  obtain ⟨L⟩ := RowLaw.exists_law Q.flip y c (B p).π.isRegularLocalRing f.dual.left I.good
  exact ⟨locVal I E L, adds I sq hc E L, toric I E L, frob I sq hc E L,
    height I sq hc J hh hp E L⟩

omit hc hp hh

public instance heightCalibration [NeronIdentity] [RigidTheory] : HeightCalibration where
  exists_calibration _ _ hh _ hc _ hp _ E := calibrate hc hh hp E
  surjective {p} _ _ _ _ _ E x := by
    have := noeth p
    have := G_principal (ZMod p)
    rw [E.lift_point_iff, ← Scheme.pic_eq_zero]
    exact (Flat.pic_sp_pid (G p)).elim _ _

end OAI.AlgebraicGeometry.FunctionFieldBSD
