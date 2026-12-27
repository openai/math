module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TroveWick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Waterline.Basin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.ChipEll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Crossing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Canopy.Fade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.AdicSing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Runoff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Connected
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.MatLattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Reef
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Flood.Wall
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace

/-!
# Trove IV: adjusting the edge

To adjust a Kummer edge within its class, one needs degree-one
Betti classes to be available on canopies. Clearing denominators
goes through degree one as well.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
namespace BSD.P6.Spray
open Plate Filter _root_.CategoryTheory CategoryTheory
open scoped Common.Analytic

variable {k : Type} [Field k] {B : Vista k} {X : QP k}
    {A : Type} [CommRing A] [Finite A]

lemma Canopy.reads_one {x : X.B B.emb A} (hx : (X.B B.emb A).Deg 1 x) :
    ∀ᶠ P : Canopy B X in atTop, ∃ a, (P.net A).Deg 1 a ∧ P.Reads a x := by
  obtain ⟨P,hP⟩ := fade B X A
  obtain ⟨u,du,eu⟩ := (readout.image_one P.full A x hx).mpr (hP x hx)

  obtain ⟨a,ca,da,rfl⟩ := du.exists_cl
  have h : P.Reads a x := ⟨ca,eu⟩
  filter_upwards [P.eventually_to]
  rintro Q ⟨v⟩
  exact ⟨_,(v.pull A).graded da,h.refine v⟩

lemma Scint.Sends.bend {c : Scint B X A} {e e'}
    (h : c.Sends e) (hc : c.deg = 2) {x}
    (hx : (X.B B.emb A).Deg 1 x)
    (d : ∀ g, e' g - e g = c.tw g • B.act X A g x - x) :
    c.Sends e' := by
  obtain ⟨P,⟨a,b,h⟩,z,dz,k⟩ := (h.actually.and (Canopy.reads_one hx)).exists
  refine ⟨P,a,z+b,h.mark,(dz.cast (by omega)).add h.deg,
    by rw [map_add,k.cycle.eq,h.db,zero_add],fun g => ?_⟩
  rw [sub_eq_iff_eq_add.mp (d g),map_add,smul_add,add_sub_add_comm]
  exact (((k.act g).smul _).sub k).add (h.reads g)

end BSD.P6.Spray

namespace BSD.P6.Tame.Trove
open _root_.CategoryTheory CategoryTheory Plate Sing Esis Spray Scint Mesh
open scoped Common.Analytic

variable {X Y : QP ℚ} {p : Nat.Primes}

/-- Family of classes in H²(_,2); no compatibility. -/
abbrev Fleet (X : QP ℚ) (p : Nat.Primes) :=
  ∀ j : ℕ, Scint Vista.qq X (ZMod (p.val^j))

structure Plays (c : Fleet X p) (z : GalAbs ℚ → X.B here ℤ_[p]) : Prop where
  degree (j) : (c j).deg = 2
  twist (j g) : PadicInt.toZModPow j (tau p g) = (c j).tw g
  sends (j) : (c j).Sends (fun g => modU j (z g))

lemma Flits.plays {a b} {z : GalAbs ℚ → X.B here ℤ_[p]} (h : Flits p a b z) :
    Plays (fun _ => pulse _ a b) z :=
  ⟨fun _ => rfl,tw_pulse _ _ _,h⟩

private lemma fit (X : QP ℚ) (p : Nat.Primes) :
    ((Dia.of X).pt here).AdicFit p :=
  (Et.ft (Dia.of X) _).adic p

namespace Plays
variable {c : Fleet X p} {z z' : GalAbs ℚ → X.B here ℤ_[p]}

lemma z_deg (h : Plays c z) (g) : (X.B here ℤ_[p]).Deg 1 (z g) := by
  apply (fit X p).red_ext
  intro j
  erw [← DG.Hom.part_apply₀]
  exact (((h.sends j).deg g).cast (by rw [h.degree]; rfl)).eq

lemma scale (h : Plays c z) (d : ℤ) :
    Plays (fun j => iscale d (c j)) (fun g => d • z g) := by
  refine ⟨h.degree,h.twist,fun j => ?_⟩
  unfold modU
  simp_rw [map_zsmul]
  exact (h.sends j).iscale d

lemma pull (h : Plays c z) (f : Y ⟶ X) :
    Plays (fun j => (c j).pull f) (fun g => f.B here _ (z g)) := by
  refine ⟨h.degree,h.twist,fun j => ?_⟩
  unfold modU
  simp_rw [← QP.Hom.B_bCoeff]
  exact (h.sends j).pull f

lemma tr (h : Plays c z) {f : X ⟶ Y} (hf : f.IsEtCover) :
    Plays (fun j => (c j).tr hf) (fun g => (hf.top here).bTransfer _ (z g)) := by
  refine ⟨h.degree,h.twist,fun j => ?_⟩
  exact ((congrArg ((c j).tr hf).Sends (funext (fun g =>
    (hf.top here).bTransfer_bCoeff (PadicInt.toZModPow j).toAddMonoidHom (z g))))).mp
      ((h.sends j).tr hf)

lemma bend (h : Plays c z) {x} (hx : (X.B here ℤ_[p]).Deg 1 x)
    (d : ∀ g, z' g - z g = tau p g • X.gact (placeQ ()) ℤ_[p] g x - x) :
    Plays c z' := by
  refine ⟨h.degree,h.twist,fun j =>
    (h.sends j).bend (h.degree j) (x := modU j x) ((bCoeff ..).deg₀ hx) (fun g => ?_)⟩
  rw [← h.twist, Vista.act_qq, modU,modU,modU]
  erw [← map_sub,d,map_sub,
    bCoeff_semilinear _ _ (PadicInt.toZModPow j) (fun _ _ => map_mul (PadicInt.toZModPow j) ..), QP.bCoeff_gact]
  rfl

private lemma bend_rat (h : Plays c z) {x} (hx : (X.B here ℤ_[p]).Deg 1 x)
    (hz : ∀ g, (X.B here ℤ_[p]).Deg 1 (z' g))
    (d : ∀ g, rat (z' g) - rat (z g) =
      cycl p g ^ 2 • X.gact (placeQ ()) ℚ_[p] g (rat x) - rat x) :
    Plays c z' := by
  refine h.bend hx (fun g => ?_)
  let y := tau p g • X.gact (placeQ ()) ℤ_[p] g x - x
  have hy : (X.B here ℤ_[p]).Deg 1 y := (((X.gact _ _ g).deg₀ hx).smul _).sub hx
  let i := algebraMap ℤ_[p] ℚ_[p]
  refine congrArg Subtype.val ((bCoeff_one_injective (X.pt here) i.toAddMonoidHom
    (IsFractionRing.injective ..)) (a₁ := ⟨_,(hz g).sub (h.z_deg g)⟩) (a₂ := ⟨_,hy⟩) ?_)
  apply Subtype.ext
  change rat (z' g - z g) = rat y
  dsimp only [y]
  conv_lhs => rw [rat,map_sub, ← rat, ← rat, d]
  rw [rat, rat, map_sub,bCoeff_semilinear _ _ i (fun _ _ => map_mul i ..),
      QP.bCoeff_gact, tau, map_pow]
  rfl


private lemma bend_all (h : Plays c z) {x : X.B here ℤ_[p]}
    (hz : ∀ g, (X.B here ℤ_[p]).Deg 1 (z' g))
    (d : ∀ g, rat (z' g) - rat (z g) =
      cycl p g ^ 2 • X.gact (placeQ ()) ℚ_[p] g (rat x) - rat x) :
    Plays c z' := by
  refine h.bend_rat ((X.B here ℤ_[p]).deg_part 1 x) hz (fun g => ?_)
  have e : (X.B here ℚ_[p]).Deg 1 (rat (z' g) - rat (z g)) :=
    ((bCoeff ..).deg₀ (hz g)).sub ((bCoeff ..).deg₀ (h.z_deg g))
  rw [← e.eq,d,map_sub,DG.part_smul,DG.Hom.part_apply₀,rat,DG.Hom.part_apply₀]

private lemma balance (A : ℚ) : ∃ (d : ℤ) (m : ℕ), d ≠ 0 ∧ d * A = m := by
  have ne : (A.den : ℤ) ≠ 0 := by exact_mod_cast A.den_ne_zero
  have mul : (A.den : ℚ) * A = A.num := by rw [mul_comm,Rat.mul_den_eq_num]
  obtain pos|neg := le_total 0 A.num
  · refine ⟨A.den,A.num.toNat,ne,?_⟩
    rw [Int.cast_natCast,mul]; exact_mod_cast (Int.toNat_of_nonneg pos).symm
  refine ⟨-A.den,(-A.num).toNat,neg_ne_zero.mpr ne,?_⟩
  rw [Int.cast_neg,Int.cast_natCast,_root_.neg_mul,mul]; exact_mod_cast (Int.toNat_of_nonneg (neg_nonneg.mpr neg)).symm

/-- Change the played edge within its ℚ_p-class and change scale. -/
lemma clear (h : Plays c z) (hz : ∀ g, (X.B here ℤ_[p]).Deg 1 (z' g))
    (A : ℚ) (t)
    (e : ∀ g, rat (z' g) - A • rat (z g) =
      cycl p g ^ 2 • X.gact (placeQ ()) ℚ_[p] g t - t) :
    ∃ (d : ℤ) (m : ℕ), d ≠ 0 ∧ d * A = m ∧ Plays (fun j => iscale m (c j)) (fun g => d • z' g) := by
  obtain ⟨v,r,nv,eq⟩ := balance A
  obtain ⟨n,x,hx⟩ := (fit X p).rat_span (v • t)
  let d : ℤ := ↑(p.val^n) * v
  let m := p.val^n * r
  have rel : (d : ℚ)*A = m := by dsimp only [d,m]; push_cast; rw [mul_assoc,eq]
  change X.B here ℤ_[p] at x
  have xt : rat x = d • t := hx.trans (by dsimp only [d]; erw [mul_smul,natCast_zsmul])
  refine ⟨d,m,mul_ne_zero (by exact_mod_cast pow_ne_zero n p.prop.ne_zero) nv,rel,
    (h.scale m).bend_all (x := x) (fun g => (hz g).smul _) (fun g => ?_)⟩
  have rt : (m : ℤ) • rat (z g) = d • A • rat (z g) := by
    rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, ← rel,mul_smul, Int.cast_smul_eq_zsmul]
  rw [xt,rat,map_zsmul,rat,map_zsmul, ← rat, ← rat,rt,← smul_sub,e,smul_sub,smul_comm d, map_zsmul]

end Plays
end BSD.P6.Tame.Trove
end

/-!
# Trove V: comparison over split sheets

Suppose c has, on a splitting cover, an expression as transfer
of a symbol. Along any realization of its edge, pullback
reads the Kummer edge of that symbol. Taking a transfer back,
we get the edge equation up to clearing denominators.
-/

@[expose] public noncomputable section
namespace BSD.P6.Tame.Trove
open _root_.CategoryTheory CategoryTheory Common Plate Sing Spray Scint PathMark Waterline Esis
open scoped Analytic TensorProduct

variable {X U W : QP ℚ} {E : EC ℚ} {p : Nat.Primes}

lemma basin_seen (o : W ⟶ E.sap.obj) (c : VB.K E.sap.obj 2) :
    ((see_hom o).twist 2).push (basin E 1 c) = rail 2 (VB.K.pull o c) := by
  have low : Thin E.sap.obj 2 2 := sap_le E
  rw [basin, out_eq, rail_pull low]
  erw [Cord.Hom.push_push]
  exact rail_congr low c _ _ (see_back o)

/-- Reading of a K class, already valued in E. -/
def Imprint (p : Nat.Primes) (c : VB.K E.sap.obj 2) (y : GalAbs ℚ → E.qp.B here ℚ_[p]) : Prop :=
  ∃ v, Cord.Realizes p (basin E 1 c) v ∧ ∀ g, (inflateN _ _ 1 (v g)).val = y g


lemma Imprint.linked {c : VB.K E.sap.obj 2} {y}
    (h : Imprint p c y) (o : W ⟶ E.sap.obj) :
    Linked p (VB.K.pull o c) (fun g => (o ≫ E.sap.ι).B here _ (y g)) := by
  obtain ⟨v,hv,e⟩ := h
  rw [Linked,← basin_seen]
  refine ⟨_,hv.push ((see_hom o).twist 2),fun g => ?_⟩
  have i : see o = (o ≫ E.sap.ι).BQ.overQ ∘ₗ (E.qp.BQ.sliceIn ℚ 1) := by
    rw [QP.Hom.BQ_comp]
    rfl
  rw [← e,coe_inflateN,i,LinearMap.baseChange_comp]
  exact inflate_bPull _ ((o ≫ E.sap.ι).pt here).hom.continuous _

lemma trace_pulled {u : W ⟶ U} (hu : u.IsEtCover)
    {d : ℕ} (card : ∀ x, (u.pt here ⁻¹' {x}).ncard = d)
    {R : Type} [CommRing R] (c : Scint Vista.qq U R) :
    (c.pull u).tr hu = iscale d c := by
  have e : (1 : Scint Vista.qq W R).tr hu = iscale d 1 := by
    refine ((ink_one.tr hu).congr ?_).eq (ink_one.iscale _) rfl
    intro x
    have : Finite (Vista.qq.map u ⁻¹' {x}) := (hu.top here).finite x
    let := Fintype.ofFinite (Vista.qq.map u ⁻¹' {x})
    have e : Nat.card (Vista.qq.map u ⁻¹' {x}) = d := (Nat.card_coe_set_eq _).trans (card x)
    rw [Nat.card_eq_fintype_card] at e
    simp [finsum_eq_sum_of_fintype,e]
  rw [← one_mul (c.pull u), ← tr_mul,e,iscale_mul,one_mul]


lemma Plays.uncap {u : W ⟶ U} (hu : u.IsEtCover)
    (surj : Function.Surjective (u.pt here))
    [ConnectedSpace (U.space.pt here)]
    {c : Fleet U p} {z : GalAbs ℚ → U.B here ℤ_[p]}
    {d : ℤ} (ne : d ≠ 0) {m : ℕ} {A : ℚ} (rel : d * A = m)
    (h : Plays (fun j => iscale m ((c j).pull u)) (fun g => d • u.B here _ (z g))) :
    ∃ (d : ℤ) (m : ℕ), d ≠ 0 ∧ d * A = m ∧ Plays (fun j => iscale m (c j)) (fun g => d • z g) := by
  let x : U.space.pt here := Classical.ofNonempty
  let n := (u.pt here ⁻¹' {x}).ncard
  have pos : n ≠ 0 := ((Set.ncard_pos ((hu.top here).finite x)).mpr (surj x)).ne'
  have card (y) : (u.pt here ⁻¹' {y}).ncard = n :=
    (hu.top here).ncard_fiber_eq y x
  refine ⟨d*n,m*n,mul_ne_zero ne (by exact_mod_cast pos),?_,?_⟩
  · push_cast; rw [← rel]; ring
  have e (y : U.B here ℤ_[p]) :
      (hu.top here).bTransfer _ (u.B here _ y) = n • y :=
    (hu.top here).bTransfer_bPull card y
  simpa only [tr_iscale,trace_pulled hu card,iscale_iscale,map_zsmul,e,
    Nat.cast_mul,mul_smul,natCast_zsmul] using h.tr hu


section Sheet
open Comb (G)
variable {j : U ⟶ E.sap.obj} {m : X ⟶ U} {a b : X ⟶ G}

/-- The expression for c on a framing cover. -/
def Charted (c : VB.K E.sap.obj 2) (j : U ⟶ E.sap.obj) (m : X ⟶ U) (a b : X ⟶ G) (A : ℚ) : Prop :=
  ∃ D : QP.Framer m here, Function.Surjective (D.q.pt here) ∧
    VB.K.pull (D.q ≫ j) c = A • ∑ i, VB.K.pull (D.v i) (symbol a b)

lemma Charted.smul {c A} (h : Charted c j m a b A) (q : ℚ) : Charted (q • c) j m a b (q*A) := by
  obtain ⟨D,s,e⟩ := h
  exact ⟨D,s,by rw [map_smul,e,smul_smul]⟩

lemma Flits.sheets {z} (h : Flits p a b z)
    (low : Thin X 2 2) (hm : m.IsEtCover) (D : QP.Framer m here) :
    Linked p (∑ i, VB.K.pull (D.v i) (symbol a b))
      (fun g => rat (D.q.B here _ ((hm.top here).bTransfer _ (z g)))) := by
  have tr (x : X.B here ℤ_[p]) :
      D.q.B here _ ((hm.top here).bTransfer _ x) = ∑ i, (D.v i).B here _ x := by
    refine (hm.top here).bPull_bTransfer_split _ (fun i => (D.v i).hom.continuous_app here)
      (fun w => ⟨fun _ _ => D.app ..,(D.inj w).injOn,fun y hy => ?_⟩) x
    obtain ⟨i,rfl⟩ := D.hit w y hy
    exact ⟨i,trivial,rfl⟩
  simp_rw [tr, rat, map_sum, ← QP.Hom.B_bCoeff]
  exact Linked.sum (fun i => (h.linked low).pull low (D.v i))

lemma Charted.pulse
    {c A} (h : Charted c j m a b A) (hm : m.IsEtCover)
    [ConnectedSpace (U.space.pt here)]
    {y : GalAbs ℚ → E.qp.B here ℤ_[p]}
    (hy : ∀ g, (E.qp.B here ℤ_[p]).Deg 1 (y g))
    (imp : Imprint p c (fun g => rat (y g)))
    {z} (fl : Flits p a b z) (low : Thin X 2 2) :
    ∃ (d : ℤ) (n : ℕ), d ≠ 0 ∧ d * A = n ∧
      Plays (fun _ => iscale n ((Trove.pulse _ a b).tr hm))
        (fun g => d • (j ≫ E.sap.ι).B here _ (y g)) := by
  obtain ⟨D,s,e⟩ := h
  let Y (g) := D.q.B here _ ((j ≫ E.sap.ι).B here _ (y g))
  have link : Linked p (VB.K.pull (D.q ≫ j) c) (fun g => rat (Y g)) := by
    have u := imp.linked (D.q ≫ j)
    simp_rw [rat, QP.Hom.B_bCoeff, Category.assoc, QP.Hom.B_comp _ _ D.q] at u
    exact u
  rw [e] at link
  obtain ⟨t,ht⟩ := link.compare ((fl.sheets low hm D).smul A)
  obtain ⟨d,n,ne,rel,pf⟩ := ((fl.plays.tr hm).pull D.q).clear
    (fun g => (D.q.B here _).deg₀ (((j ≫ E.sap.ι).B here _).deg₀ (hy g))) A t ht
  exact pf.uncap D.cov s ne rel

open AlgebraicGeometry

private lemma compose {U' : QP ℚ} (u : X ⟶ U) (v : U ⟶ U') :
    (u ≫ v).hom.scheme.left = u.hom.scheme.left ≫ v.hom.scheme.left :=
  congrArg Over.Hom.left (Sch.scheme_comp u.hom v.hom)

lemma unbounded (o : X ⟶ E.sap.obj) [Etale o.hom.scheme.left]
    (x : X.space.pt here) : ¬ IsCompact (connectedComponent x) := by
  intro h
  let j := o ≫ E.sap.ι
  have : Etale j.hom.scheme.left := by rw [compose]; infer_instance
  have : ConnectedSpace (E.qp.space.pt here) := E.connected_pt here
  have := E.qp.space.t2Space_pt here
  have := X.space.locallyPathConnected_pt here
  have eq := IsClopen.eq_univ (s := j.hom.app here '' connectedComponent x)
    ⟨(h.image (j.hom.continuous_app here)).isClosed, j.hom.isOpenMap_app here _ isOpen_connectedComponent⟩
    (Set.Nonempty.image _ ⟨_, mem_connectedComponent⟩)
  obtain ⟨y,_,e⟩ := Set.eq_univ_iff_forall.mp eq (0 : E.pt here)
  exact sap_miss E ⟨_,e⟩


lemma Charted.settle
    {c A} (h : Charted c j m a b A) (hm : m.IsEtCover)
    [Etale j.hom.scheme.left] [ConnectedSpace (U.space.pt here)]
    {y : GalAbs ℚ → E.qp.B here ℤ_[p]}
    (hy : ∀ g, (E.qp.B here ℤ_[p]).Deg 1 (y g))
    (imp : Imprint p c (fun g => rat (y g))) :
    ∃ (d : ℤ) (n : ℕ), d ≠ 0 ∧ d * A = n ∧
      Plays (fun _ => (Trove.pulse _ (a ≫ gmPower ℚ n) b).tr hm)
        (fun g => (j ≫ E.sap.ι).B here _ (d • y g)) := by
  have : Etale (m ≫ j).hom.scheme.left := by
    have := hm.etale; rw [compose]; infer_instance
  have dim := ((E.qp_dim.of_etale E.sap.ι).of_etale (m ≫ j)).cdim (r := here)
  obtain ⟨z,fl⟩ := exists_flits p
    (fun _ _ => Scene.top_zero_finite dim (unbounded (m ≫ j)) le_rfl) a b
  obtain ⟨d,n,ne,rel,s⟩ := h.pulse hm hy imp fl
    (fun _ hi _ => Scene.top_zero_field dim (unbounded (m ≫ j)) (by omega))
  refine ⟨d,n,ne,rel,?_⟩
  simp_rw [Trove.pulse,map_zsmul,kum_power,iscale_mul,tr_iscale]
  exact s

end Sheet
end BSD.P6.Tame.Trove
end


@[expose] public noncomputable section
namespace BSD.Plate.Cord.Coordinates
open Common

lemma cocycle {V : Cord meshQ} {A : P4.Coeff} (f : V.Coordinates A) (C : V.Chip) (p : Nat.Primes) :
    (f.mark C.col).z p ∈ (A.matRep p).V.cocycles := by
  have c := C.good.cocycle p
  constructor
  · exact continuous_pi (fun i => c.cont (LinearMap.proj i ∘ₗ (f.send _).toLinearMap))
  · intro g h
    rw [mark_z,c.mul,map_add,f.send_gal]
    rfl

end BSD.Plate.Cord.Coordinates

namespace BSD.P6.Tame.Trove
open _root_.CategoryTheory CategoryTheory Common Plate Spray PathMark Waterline Esis
open scoped Analytic TensorProduct

variable {E : EC ℚ} {p : Nat.Primes} {c : VB.K E.sap.obj 2}

private abbrev A (E : EC ℚ) := E.cof.shift 1

private abbrev AChip (E : EC ℚ) := (E.qp.cordOne.twist 2).Chip

private abbrev data (C : AChip E) : P4.Symbol (A E) :=
  (E.coordinates 1).mark C.col


private abbrev LZ (E : EC ℚ) (p : Nat.Primes) := ((A E).rep p).Z1

private abbrev col (z : LZ E p) := (A E).rowCast p z.val

private lemma clear (C : AChip E) (p : Nat.Primes) :
    ∃ (z : LZ E p) (d : ℚ), d ≠ 0 ∧ col z = d • (data C).z p := by
  obtain ⟨n,z,e⟩ := ((A E).matRep p).zLattice.invertsP_Z1.surj ⟨_, (E.coordinates 1).cocycle C p⟩
  refine ⟨z,↑(p.val^n),Nat.cast_ne_zero.mpr (pow_ne_zero n p.prop.ne_zero), ?_⟩
  rw [Nat.cast_smul_eq_nsmul]
  exact congrArg Subtype.val e

private abbrev colB (z : LZ E p) (g : GalAbs ℚ) : E.qp.B here ℤ_[p] :=
  E.port here _ (z g)

private abbrev Stamped (c : VB.K E.sap.obj 2) (z : LZ E p) :=
  Imprint p c (fun g => rat (colB z g))

private lemma stamp (C : AChip E) (h : C.cls = basin E 1 c)
    {z : LZ E p} {d : ℚ} (e : col z = d • (data C).z p) :
    Stamped (d • c) z := by
  unfold Stamped Imprint
  rw [map_smul, ← h]
  refine ⟨_,(C.realizes p).smul d,fun g => ?_⟩
  refine E.fetch_ext here (Subtype.property _) ((Sing.bCoeff ..).deg₀ (E.deg_port ..)) ?_
  erw [← E.coordinates_send 1, EC.fetch_bCoeff, EC.fetch_port,map_rat_smul]
  exact congrFun e.symm g


open AlgebraicGeometry
open Comb (G)

/-- A symbol presentation on an open-set cover, with the
integrality certificate (vanishing of two-step residues).
Here c lives on E minus {0}. -/
def Relic (c : VB.K E.sap.obj 2) : Prop :=
  ∃ (U X : QP ℚ) (j : U ⟶ E.sap.obj) (m : X ⟶ U) (a b : X ⟶ G),
    IsOpenImmersion j.hom.scheme.left ∧ ConnectedSpace (U.pt here) ∧ m.IsEtCover ∧
    (∃ A, Charted c j m a b A) ∧ (∀ q, Bare q m a b)

theorem Relic.smul (h : Relic c) (r : ℚ) : Relic (r • c) := by
  obtain ⟨U,X,j,m,a,b,j',C,M,⟨_,d⟩,T⟩ := h
  exact ⟨U,X,j,m,a,b,j',C,M,⟨_,d.smul r⟩,T⟩


private lemma powered {U X : QP ℚ} {q} {m : X ⟶ U} {a b : X ⟶ G}
    (h : Bare q m a b) (n : ℕ) : Bare q m (a ≫ gmPower ℚ n) b := by
  intro V v i k I K y
  have e (x) : det i k (pointVal (a ≫ gmPower ℚ n) x, pointVal b x) =
      n * det i k (pointVal a x,pointVal b x) := by
    have eq : pointVal (a ≫ gmPower ℚ n) x = pointVal a x ^ n := rfl
    rw [eq]
    simp [det]
    ring
  simp_rw [e]
  rw [← mul_finsum,h V v i k I K y,mul_zero]


private lemma floats {z : LZ E p} {U X : QP ℚ}
    {o : U ⟶ E.qp} {m : X ⟶ U} {a b : X ⟶ G} {M : m.IsEtCover} {d : ℤ}
    (h : Plays (fun _ => (pulse _ a b).tr M)
      (fun g => o.B here _ (d • colB z g))) :
    Floats o M a b (d • z).val := by
  intro n
  refine (congrArg _ (funext ?_)).mp (h.sends n)
  intro g
  rw [modU, ← QP.Hom.B_bCoeff, colB]
  erw [← map_zsmul (E.port here ℤ_[p])]
  exact congrArg _ (E.bCoeff_port ..)

open _root_.Matrix Matrix in
private lemma flood (z : LZ E p) (q) : Flood E p q (z.val ∘ (ratPlace q).loc) := by
  refine ⟨z.prop.1.comp (ratPlace q).loc.continuous,fun g h => ?_⟩
  simp only [Function.comp_apply,map_mul]
  refine (z.prop.2 ..).trans ?_
  congr 1
  change (E.cof.shift 1).act p _ *ᵥ _ = _
  rw [P4.Coeff.shift_act,pow_one,cyc_loc,Matrix.smul_mulVec]
  rfl

private lemma relic_dwell (h : Relic c) {z : LZ E p} (s : Stamped c z) :
    col z ∈ (A E).dwells p := by
  obtain ⟨U,X,j,m,a,b,j',C,M,⟨_,k⟩,t⟩ := h
  have : ConnectedSpace (U.space.pt here) := C
  obtain ⟨d,n,ne,rel,plays⟩ := k.settle M (fun _ => E.deg_port ..) s
  let o := j ≫ E.sap.ι
  have : IsOpenImmersion o.hom.scheme.left := by
    change IsOpenImmersion (j.hom ≫ E.sap.ι.hom).scheme.left
    rw [Sch.scheme_comp,Over.comp_left]
    infer_instance
  obtain ⟨σ,hσ⟩ := reef (i:=o) (hf:=M) (a:=a ≫ gmPower ℚ n) (b:=b) C
  have w : col (d • z) ∈ (A E).dwells p := by
    refine ((A E).mem_dwells ..).mpr fun q => ?_
    have f := flood (d • z) q
    exact f.sponge (.inr ⟨σ,hσ q (powered (t q) n) p _ f (floats plays)⟩)
  rw [← Submodule.smul_mem_iff _ (show (d : ℚ) ≠ 0 by exact_mod_cast ne),
      Int.cast_smul_eq_zsmul,col, ← map_zsmul]
  exact w

/-- Local conditions for the first twist. -/
theorem Relic.bk (h : Relic c) (C : (E.qp.cordOne.twist 2).Chip)
    (e : C.cls = basin E 1 c) :
    ((E.coordinates 1).mark C.col).BK := by
  intro p
  obtain ⟨z,d,ne,i⟩ := clear C p
  rw [← Submodule.smul_mem_iff _ ne]
  exact i ▸ relic_dwell (h.smul d) (stamp C e i)

end BSD.P6.Tame.Trove
end

end OAI.NumberTheory.BirchSwinnertonDyer
