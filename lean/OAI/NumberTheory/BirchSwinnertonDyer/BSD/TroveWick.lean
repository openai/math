module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.UnitExt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Waterline.Garden
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.UnitSlant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.InflateSing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Flight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.QPFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Kunneth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CircleMark.Circle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Scint.KummerBetti
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.CabinSing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeoTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.InflateBij

/-!
# Trove I: Read the ℓ-adic column of an extension

For an arbitrary extension in cords the Galois-edge part after
an ℓ-adic shift may or may not be readable over ℚ_ℓ. We use a
relation `Realizes` to record such readings; it adds and pushes
without any honesty assumption.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
namespace BSD.Plate.Cord
open ExtQ Mesh
open scoped TensorProduct

variable {V U W : Cord meshQ} {ℓ : Nat.Primes}

/-- An ℓ-adic column, up to coboundary, of an Ext class.
No continuity or cocycle conditions here. -/
def Realizes (ℓ : Nat.Primes) (ξ : (unit meshQ).Ext V)
    (z : GalAbs ℚ → ℚ_[ℓ.val] ⊗[ℚ] V.space) : Prop :=
  ∃ R : (unit meshQ).Edge V, Ext.mk _ _ R = ξ ∧ ∃ t,
    ∀ g, changeV (padArch ℓ) (z g) =
      Edge.note R (.gal ℓ g (joinsQ g)) +
      (V.fly (.gal ℓ g (joinsQ g)) (changeV (padArch ℓ) t) - changeV (padArch ℓ) t)

namespace Realizes
variable {ξ ξ' : (unit meshQ).Ext V}
  {z z' : GalAbs ℚ → ℚ_[ℓ.val] ⊗[ℚ] V.space}

theorem zero : Realizes (V := V) ℓ 0 (fun _ => 0) :=
  ⟨0,map_zero _,0,by simp⟩

theorem add (h : Realizes ℓ ξ z) (h' : Realizes ℓ ξ' z') :
    Realizes ℓ (ξ + ξ') (fun g => z g + z' g) := by
  obtain ⟨R,rfl,t,ht⟩ := h
  obtain ⟨S,rfl,u,hu⟩ := h'
  refine ⟨R+S, map_add .., t+u, fun g => ?_⟩
  simp only [map_add, ht, hu, Pi.add_apply]
  abel

theorem sum {ι : Type*} {s : Finset ι} {ξ : ι → (unit meshQ).Ext V}
    {z : ι → GalAbs ℚ → ℚ_[ℓ.val] ⊗[ℚ] V.space}
    (h : ∀ i ∈ s, Realizes ℓ (ξ i) (z i)) :
    Realizes ℓ (∑ i ∈ s, ξ i) (fun g => ∑ i ∈ s, z i g) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (zero (V := V) (ℓ := ℓ))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem smul (h : Realizes ℓ ξ z) (q : ℚ) :
    Realizes ℓ (q • ξ) (fun g => q • z g) := by
  obtain ⟨R,rfl,t,ht⟩ := h
  refine ⟨q • R,map_smul ..,q • t,fun g => ?_⟩
  simp only [map_rat_smul, ht, smul_add, smul_sub]
  rfl

theorem push (h : Realizes ℓ ξ z) {f} (hf : V.HomQ U f) :
    Realizes ℓ (hf.push ξ) (fun g => f.baseChange _ (z g)) := by
  obtain ⟨R,rfl,t,ht⟩ := h
  rw [hf.push_mk]
  refine ⟨_, rfl, f.baseChange _ t,fun g => ?_⟩
  rw [changeV_baseChange, ht, Edge.note_post, map_add, map_sub, hf.comm, changeV_baseChange]

/-- Given underlying honest kernel, any two columns differ by coboundary. -/
theorem compare (h : Realizes ℓ ξ z) (h' : Realizes ℓ ξ z') (hv : V.Honest) :
    ∃ v, ∀ g, z g - z' g = V.gal ℓ g v - v := by
  obtain ⟨R,hR,t,ht⟩ := h
  obtain ⟨S,hS,u,hu⟩ := h'
  obtain ⟨v,e⟩ := (Ext.mk_unit_zero (R-S)).mp (by rw [map_sub, hR,hS,sub_self])
  refine ⟨emb _ (v ()) + t - u,fun g => changeV_injective (padArch ℓ) ?_⟩
  rw [map_sub, ht, hu, map_sub, ← (hv.flight ℓ g).change, map_sub, map_sub,
      map_add, map_add, changeV_emb]
  have a := e (.gal ℓ g (joinsQ g))
  simp only [map_sub, Pi.sub_apply] at a
  linear_combination (norm := abel) -a

end Realizes

/-- Read a pullback sequence using any lift of the distinguished vector. -/
theorem SeqQ.realizes {i p} (h : V.SeqQ U W i p) {b} (hb : (unit meshQ).HomQ W b)
    (hu : U.Honest) {x : ℚ_[ℓ.val] ⊗[ℚ] U.space}
    (hx : p.baseChange _ x = emb _ (b (1 : ℚ)))
    {z} (hz : ∀ g, U.gal ℓ g x - x = i.baseChange _ (z g)) :
    Realizes ℓ (hb.pull h.cls) z := by
  obtain ⟨R,hR⟩ := Ext.mk_surj _ _ (hb.pull h.cls)
  obtain ⟨f,hf,e⟩ := (h.pull_cls_iff hb R).mp hR.symm
  obtain ⟨t,ht⟩ := (h.bc_ex _ () (x - emb _ (f () (1 : ℚ)))).mp (by
    rw [map_sub, baseChange_emb, hx,hf,sub_self])
  refine ⟨R,hR,t,fun g => h.bc_inj ℂ () ?_⟩
  rw [map_add, ← changeV_baseChange, ← hz, ← Edge.note_post R U (fun _ => i), e, Edge.note_delta,
      map_sub, map_sub, h.left.comm, ← changeV_baseChange, ht, ← (hu.flight ℓ g).change,
      map_sub, changeV_emb, map_sub]
  abel!

theorem SeqQ.lift_realizes {i p} (h : V.SeqQ U W i p) {b} (hb : (unit meshQ).HomQ W b)
    (hu : U.Honest) {z} (hz : Realizes ℓ (hb.pull h.cls) z) :
    ∃ x : ℚ_[ℓ.val] ⊗[ℚ] U.space, p.baseChange _ x = emb _ (b (1 : ℚ)) ∧
      ∀ g, U.gal ℓ g x - x = i.baseChange _ (z g) := by
  obtain ⟨R,hR,t,ht⟩ := hz
  obtain ⟨f,hf,e⟩ := (h.pull_cls_iff hb R).mp hR.symm
  refine ⟨emb _ (f () (1 : ℚ)) + i.baseChange _ t, ?_, fun g => changeV_injective (padArch ℓ) ?_⟩
  · rw [map_add, baseChange_emb, hf,(h.bc_ex _ () _).mpr ⟨_,rfl⟩,add_zero]
  rw [changeV_baseChange, ht, map_add (i.baseChange ℂ), ← Edge.note_post R U (fun _ => i), e,Edge.note_delta,
      map_sub, map_sub,h.left.comm, ← (hu.flight ℓ g).change,map_add,changeV_emb,changeV_baseChange,map_add]
  abel!

theorem Chip.realizes (C : V.Chip) (ℓ : Nat.Primes) :
    Realizes ℓ C.cls (C.col.z ℓ) := by
  rw [← Hom.pull_id C.cls]
  exact C.seq.realizes (b := LinearMap.id) (hom_id _) C.honest
    (by rw [baseChange_emb]; exact congrArg _ C.p_lift) (C.gal ℓ)

end BSD.Plate.Cord
end

/-!
# Trove II: universal symbol

We reduce to a single fixed target for the cone calculation: pull
the cup on the two-torus along a formal difference of four maps.
-/

@[expose] public noncomputable section
open CategoryTheory

/-! ### Loops of units -/
namespace BSD.P6.PathMark.Paint
open Rail

variable {C : Type 1} [Category.{0} C] {X : C}

private def anchor (e f : X ≅ X) : Rail × Rail → (X ≅ X)
  | (west,_) => .refl _
  | (east,west) => e
  | (east,east) => e ≪≫ f

private def grid (e f : X ≅ X) : Rail × Rail ⥤ C where
  obj _ := X
  map {p q} _ := (anchor e f p).inv ≫ (anchor e f q).hom
  map_id _ := by simp
  map_comp _ _ := by simp

/-- Triangle relation: bd square = (f - id) - (ef - e). -/
theorem spin_comp (e f : X ≅ X) :
    spin (e ≪≫ f) = spin e + spin f := by
  have c (i : Rail) : (grid e f).mapIso ((Prod.sectR i Rail).mapIso span) =
      (anchor e f (i,west)).symm ≪≫ anchor e f (i,east) := Iso.ext rfl
  have d (i : Rail) : (grid e f).mapIso ((Prod.sectL Rail i).mapIso span) =
      (anchor e f (west,i)).symm ≪≫ anchor e f (east,i) := Iso.ext rfl
  symm
  rw [spin, spin, spin, ← map_add, mark_eq]
  refine ⟨push (grid e f) (cross (edge span) (edge span)), ((at_edge _).cross (at_edge _)).push _, ?_⟩
  rw [← push_bd, bd_cross (at_edge _)]
  simp [crimp, point_cross, cross_point, c, d, anchor]
  change edge f - edge (Iso.refl X) + (edge e - edge (e ≪≫ f)) = _
  abel

end BSD.P6.PathMark.Paint

namespace BSD.P6.PathMark.VB.K
open Plate
theorem loop_comp {X : QP ℚ} {E : VB X} (e f : E ≅ E) :
    loop (e ≪≫ f) = loop e + loop f := by
  unfold loop Aces.loop
  rw [← map_add]
  exact congrArg _ (Subtype.ext (Paint.spin_comp e f))
end BSD.P6.PathMark.VB.K

namespace BSD.P6.Tame.Trove
open Common Sch Plate Esis Spray Sing PathMark Waterline
open scoped Analytic

variable {X Y : QP ℚ}

def key (a : X ⟶ QP.gm ℚ) : VB.K X 1 :=
  VB.K.pull a (VB.K.loop VB.gm)

lemma pull_key (f : X ⟶ Y) (a : Y ⟶ QP.gm ℚ) :
    VB.K.pull f (key a) = key (f ≫ a) :=
  VB.K.pull_pull ..

lemma value_key (a : X ⟶ QP.gm ℚ) :
    valueB (key a) = antiwind a ℚ := by
  rw [key,valueB_pull,valueB_loop,map_neg]; rfl

def keyIso (a : X ⟶ QP.gm ℚ) : VB.one X ≅ VB.one X :=
  VB.pullIso VB.gm a

lemma key_loop (a : X ⟶ QP.gm ℚ) :
    key a = VB.K.loop (keyIso a) :=
  VB.K.pull_loop ..

open Coupon in
lemma key_mul (a b c : X ⟶ QP.gm ℚ)
    (h : ∀ x, gmVal here (c.pt here x) = gmVal here (a.pt here x) * gmVal here (b.pt here x)) :
    key c = key a + key b := by
  have e : keyIso c = keyIso a ≪≫ keyIso b := by
    refine Iso.ext (VB.hom_ext fun y z => ?_)
    obtain ⟨x,rfl⟩ := surj_all y
    change ℂ at z
    change z * gmVal here (c.pt here x) = (z * gmVal here (a.pt here x)) * gmVal here (b.pt here x)
    rw [h, mul_assoc]
  rw [key_loop, key_loop,key_loop, e, VB.K.loop_comp]

lemma key_one (a : X ⟶ QP.gm ℚ)
    (h : ∀ x, gmVal here (a.pt here x) = 1) :
    key a = 0 :=
  (left_eq_add.mp (key_mul a a a (by simp [h])))

def symbol (a b : X ⟶ QP.gm ℚ) : VB.K X 2 :=
  VB.K.mul (by decide) (key a) (key b)

lemma pull_symbol (f : X ⟶ Y) (a b : Y ⟶ QP.gm ℚ) :
    VB.K.pull f (symbol a b) = symbol (f ≫ a) (f ≫ b) := by
  rw [symbol,VB.K.pull_mul,pull_key,pull_key]; rfl

/-! ### The torus slant -/
namespace Comb

abbrev G := QP.gm ℚ
abbrev T := G ×ᶜ G
abbrev L : T ⟶ G := ProdCat.fst _ _
abbrev R : T ⟶ G := ProdCat.snd _ _

variable (a b : X ⟶ G)

def mute : X ⟶ G := a ≫ gmPower ℚ 0

lemma key_mute : key (mute a) = 0 := key_one _ fun _ => pow_zero _

def tap (p : Bool × Bool) : X ⟶ T :=
  ProdCat.fork (if p.1 then a else mute a) (if p.2 then b else mute b)

def weight (p : Bool × Bool) : ℤ := if p.1 == p.2 then 1 else -1

/-- Pullback null on total rational Betti. -/
def f : Dia.of X ⟶ᵈ Dia.of T :=
  ∑ p, weight p • Dia.ofHom (tap a b p)

lemma song :
    ∑ p, weight p • VB.K.pull (tap a b p) (symbol L R) = symbol a b := by
  simp [Fintype.sum_prod_type, weight, pull_symbol, tap, L,R, ProdCat.fork_fst, ProdCat.fork_snd]
  simp [symbol, key_mute]

private lemma delta_deg (a b : X ⟶ G) (x : G.B here ℚ) :
    (X.B here ℚ).Deg 1 (a.B here ℚ x - b.B here ℚ x) := by
  rw [← (QP.gmMark here).decomp x, map_add,map_add]
  have h (a : X ⟶ G) y :
      a.B here ℚ (bCnst _ _ y) = bCnst _ _ y := bPull_bCnst ..
  erw [h a, h b, add_sub_add_left_eq_sub]
  exact ((a.B here ℚ).deg₀ ((QP.gmMark here).deg_wind _)).sub
    ((b.B here ℚ).deg₀ ((QP.gmMark here).deg_wind _))

private abbrev home : T.pt here ≃ₜ (G.pt here × G.pt here) := G.space.prodHomeo G.space here

private lemma radio (a b : X ⟶ G) (x y : G.B here ℚ) :
    (Dia.ofHom (ProdCat.fork a b)).BQ
      (bPull home.continuous ℚ (bOuter _ _ ℚ x y)) =
    bCup _ ℚ (a.B here ℚ x) (b.B here ℚ y) := by
  change bPull ((ProdCat.fork a b).pt here).hom.continuous ℚ _ = _
  rw [bPull_bPull,bPull_bOuter]

lemma ghost (low : Thin X 2 2) : (f a b).BQ = 0 := by
  ext z
  change (f a b).BQ z = 0
  have hb : Function.Bijective (bPull home.continuous ℚ) := pull_qi_homeomorph home ℚ
  obtain ⟨z,rfl⟩ := hb.surjective z
  induction z using ((G.finiteType_pt here).kunneth (G.pt here) ℚ).induction with
  | add => simp [*]
  | pair x y =>
    have van := low (show (2*2-2-1:ℤ) < 1+1 by decide)
      ((bCup _ _).deg (delta_deg a (mute a) x) (delta_deg b (mute b) y))
    simp [f, Fintype.sum_prod_type, tap, weight, Dia.Hom.BQ_add, Dia.Hom.BQ_neg,radio]

    rw [neg_add_eq_sub, ← neg_sub, ← sub_eq_add_neg, ← sub_eq_add_neg]
    simp at van
    exact van

/-- Cup on the two-torus. -/
def pin (A : Type) [CommRing A] : T.B here A :=
  bCup _ A (antiwind L A) (antiwind R A)

lemma coeff_pin {A A' : Type} [CommRing A] [CommRing A'] (i : A →+* A') :
    bCoeff _ i.toAddMonoidHom (pin A) = pin A' := by
  rw [pin,bCoeff_bCup,bCoeff_antiwind,bCoeff_antiwind]; rfl

lemma pin_degree : T.BQ.Deg 2 (pin ℚ) := by
  have h (a : T ⟶ G) : (T.B here ℚ).Deg 1 (antiwind a ℚ) :=
    ((a.B here ℚ).deg₀ (QP.gmMark here).deg_winding).neg
  exact (bCup _ ℚ).deg (h L) (h R)

lemma pin_value :
    valueB (symbol L R) = pin ℚ := by
  rw [symbol,valueB_mul,value_key,value_key]; rfl

theorem pinned : (Cord.unit meshQ).HomQ (Hull T 2)
    (LinearMap.toSpanSingleton ℚ _ (pin ℚ)) := by
  have e : (part 2 (symbol L R)).eval = pin ℚ := by
    rw [eval_part, show value (symbol L R) = pin ℚ from pin_value]
    exact pin_degree.eq
  rw [← e]
  exact (pure_part ..).eval_fixed.hom

theorem pulled (low : Thin X 2 2) :
    pinned.pull (((f a b).coneSeq (ghost a b low)).twist 2).cls =
      rail 2 (symbol a b) := by
  have h := slant (f a b) (ghost a b low) weight (tap a b) rfl (symbol L R) _ pin_degree
    pinned (Cord.hom_id _) pin_value
  rw [song,out_eq,Cord.Hom.push_id,Cord.Hom.push_id] at h
  exact h.symm

end Comb
end BSD.P6.Tame.Trove
end

/-!
# Trove III: cone comparison for one symbol

A Kummer edge cocycle for `{a,b}`, on an open curve, realizes
the extension of the symbol via the M-valued Chern character.
We compare using pull from the torus along (a,b), with both
coordinates projected so that the total formal pull kills total
cohomology.
-/

@[expose] public noncomputable section
namespace BSD.P6.Tame.Trove
open CategoryTheory Common Plate Sing Esis Spray Scint PathMark Waterline Mesh
open scoped Analytic TensorProduct

variable {X Y : QP ℚ} {p : Nat.Primes}

abbrev rat (x : X.B here ℤ_[p]) : X.B here ℚ_[p] :=
  bCoeff _ (algebraMap ℤ_[p] ℚ_[p]).toAddMonoidHom x

abbrev modU (j : ℕ) (x : X.B here ℤ_[p]) : X.B here (ZMod (p.val^j)) :=
  bCoeff _ (PadicInt.toZModPow j).toAddMonoidHom x

open Comb (G)

def pulse (n : ℕ) [NeZero n] (a b : X ⟶ G) :=
  kum Vista.qq n a * kum Vista.qq n b

/-- Compatible integral edge, read via reduction. -/
def Flits (p : Nat.Primes) (a b : X ⟶ G) (z : GalAbs ℚ → X.B here ℤ_[p]) :=
  ∀ j, (pulse (p.val^j) a b).Sends (fun g => modU j (z g))

/-- A value over ℚ_p of the rail (M extension) of a K class. -/
def Linked (p : Nat.Primes) (c : VB.K X 2) (y : GalAbs ℚ → X.B here ℚ_[p]) : Prop :=
  ∃ v, Cord.Realizes p (rail 2 c) v ∧ ∀ g, inflate _ _ (v g) = y g

/-! ### Reading a symbol -/
namespace Comb
variable {a b : X ⟶ G} {n : ℕ} [NeZero n]

lemma betti_pulse : (pulse n L R).betti = pin _ := by
  rw [pulse,betti_mul,betti_kum,betti_kum]; rfl

lemma muted (n : ℕ) [NeZero n] (a : X ⟶ G) :
    kum Vista.qq n (mute a) = iscale 0 (kum Vista.qq n a) := by
  rw [mute,kum_power]; rfl

lemma stage {z} (hz : (pulse n a b).Sends z) :
    (pulse n L R).CanCone (f a b) z := by
  let edges (i : Bool × Bool) (g) := if i = (true,true) then z g else 0
  have h : ∀ i, ((pulse n L R).pull (tap a b i)).Sends (edges i) := by
    rintro ⟨i,k⟩
    rw [pulse,pull_mul,pull_kum,pull_kum,tap,L,R,ProdCat.fork_fst,ProdCat.fork_snd]
    have H : (iscale 0 (pulse n a b)).Sends (fun _ => 0) := by simpa using hz.iscale 0
    cases i <;> cases k
    · simp [muted,iscale_mul,mul_iscale,iscale_iscale]; exact H
    · simp [muted,iscale_mul]; exact H
    · simp [muted,mul_iscale]; exact H
    · exact hz
  simpa [Fintype.sum_prod_type,edges,weight] using (pulse n L R).canCone weight (tap a b)
    (f := f a b) rfl edges h

end Comb

abbrev tau (p : Nat.Primes) (g : GalAbs ℚ) : ℤ_[p] := (cyc ℚ p g).val ^ 2

lemma tw_pulse (a b : X ⟶ G) (p : Nat.Primes) (j : ℕ) (g) :
    PadicInt.toZModPow j (tau p g) = (pulse (p.val^j) a b).tw g := by
  rw [tau,map_pow,cyc_toZModPow,sq,pulse,tw_mul]
  rfl

namespace Comb
variable {a b : X ⟶ G} {z}

lemma whole (h : Flits p a b z) :
    ∃ u, ((f a b).ι.pt here).B ℤ_[p] u = pin _ ∧
      ∀ g, tau p g • (f a b).cone.gact (placeQ ()) _ g u - u =
        ((f a b).π.pt here).B _ (z g) := by
  choose v _ out inc using fun j => stage (h j)
  obtain ⟨u,hu⟩ := exists_print _ p v
  refine ⟨u,(hu.pull ((f a b).ι.pt here)).unique (Et.ft _ _) (print_self p _) (fun j => ?_),
    fun g => ?_⟩
  · exact (out j).trans (betti_pulse.trans (coeff_pin (PadicInt.toZModPow j)).symm)
  refine (((hu.gact g).smul (tau p g)).sub hu).unique (Et.ft _ _)
    ((print_self p (z g)).pull ((f a b).π.pt here)) (fun j => ?_)
  rw [tw_pulse L R]
  specialize inc j g
  rw [Vista.ga_qq] at inc
  exact inc

lemma glass (h : Flits p a b z) :
    ∃ u, ((f a b).ι.pt here).B ℚ_[p] u = pin _ ∧
      ∀ g, cycl p g ^ 2 • (f a b).cone.gact (placeQ ()) _ g u - u =
        ((f a b).π.pt here).B _ (rat (z g)) := by
  obtain ⟨u,hu,e⟩ := whole h
  let m := ((f a b).cone.pt here).extB (algebraMap ℤ_[p] ℚ_[p])
  refine ⟨m u,?_,fun g => ?_⟩
  · dsimp only [m]
    rw [ ← Dia.extB_B, hu]
    exact coeff_pin _
  have i := congrArg m (e g)
  dsimp only [m] at i
  rw [map_sub,Dia.extB_smul,tau,map_pow,Dia.extB_B,Dia.extB_gact] at i
  exact i


end Comb

lemma inflate_gal (D : Dia (QP ℚ)) (p : Nat.Primes) (g v) :
    (D.pt here).inflate ℚ_[p] ((D.cordQ.twist 2).gal p g v) =
     cycl p g ^ 2 • D.gact (placeQ ()) ℚ_[p] g ((D.pt here).inflate ℚ_[p] v) := by
  erw [((D.cordQ_honest.flight p g).twist 2).eq, LinearMap.smul_apply,map_smul,D.inflate_cordQ_gal,
      zpow_ofNat]

open Comb in
theorem Flits.linked {a b : X ⟶ G} {z} (h : Flits p a b z) (low : Thin X 2 2) :
    Linked p (symbol a b) (fun g => rat (z g)) := by
  choose v hv using fun g => ((Dia.of X).inflate_bijective ℚ_[p] here).surjective (rat (z g))
  obtain ⟨y,ey,dy⟩ := glass h
  obtain ⟨u,rfl⟩ := ((f a b).cone.inflate_bijective ℚ_[p] here).surjective y
  refine ⟨v,?_,hv⟩
  rw [← pulled a b low]
  refine Cord.SeqQ.realizes (((f a b).coneSeq (Comb.ghost a b low)).twist 2) pinned
    ((f a b).cone.cordQ_honest.twist _) (x := u) ?_ (fun g => ?_)
  · apply Dia.inflate_injective ((Dia.of T).pt here) _
    refine (Dia.inflate_B _ ((f a b).ι.pt here) u).trans (ey.trans ?_)
    erw [Dia.inflate_emb, LinearMap.toSpanSingleton_apply, one_smul]
    exact (coeff_pin _).symm
  apply Dia.inflate_injective ((f a b).cone.pt here) _
  rw [map_sub,inflate_gal,dy, ← hv]
  exact (Dia.inflate_B _ _ _).symm

theorem exists_flits (p : Nat.Primes)
    (low : ∀ j : ℕ, ∀ x, (X.B here (ZMod (p.val^j))).Deg 2 x → x = 0) (a b : X ⟶ G) :
    ∃ z, Flits p a b z := by
  let c (j : ℕ) := pulse (p.val^j) a b
  choose e he using fun j => (c j).exists_sends le_rfl (low j _ (c j).deg_betti)
  choose z hz using fun g => Print.exists X p (fun j => e j g)
  refine ⟨z,fun j => Tint.reduce_functions (S := (Dia.of X).pt here)
    (p := p) (y := e) hz j (c j).finite_sends (fun i hi => ?_)⟩
  have h := (he i).coeff (ZMod.castHom (pow_dvd_pow p.val hi) (ZMod (p.val^j)))
  unfold c pulse at h
  rw [Scint.coeff_mul, coeff_kum, coeff_kum] at h
  exact h


namespace Linked

variable {c : VB.K X 2} {y y' : GalAbs ℚ → X.B here ℚ_[p]}

lemma smul (h : Linked p c y) (q : ℚ) : Linked p (q • c) (fun g => q • y g) := by
  obtain ⟨v,hv,e⟩ := h
  rw [Linked,map_smul]
  exact ⟨_,hv.smul q,fun g => by rw [map_rat_smul,e]⟩

lemma sum {ι : Type*} [Fintype ι] {c : ι → VB.K X 2}
    {y : ι → GalAbs ℚ → X.B here ℚ_[p]} (h : ∀ i, Linked p (c i) (y i)) :
    Linked p (∑ i, c i) (fun g => ∑ i, y i g) := by
  choose v hv e using h
  rw [Linked,map_sum]
  exact ⟨_,Cord.Realizes.sum (fun i _ => hv i),fun g => by simp [e]⟩

lemma pull (h : Linked p c y) (low : Thin X 2 2) (f : Y ⟶ X) :
    Linked p (VB.K.pull f c) (fun g => f.B here _ (y g)) := by
  obtain ⟨v,hv,e⟩ := h
  rw [Linked,rail_pull low]
  refine ⟨_,hv.push ((Dia.ofHom f).cordBQL.twist 2),fun g => ?_⟩
  rw [← e]
  exact inflate_bPull _ (f.pt here).hom.continuous _

lemma compare (h : Linked p c y) (k : Linked p c y') :
    ∃ t, ∀ g, y g - y' g = cycl p g ^ 2 • X.gact (placeQ ()) ℚ_[p] g t - t := by
  obtain ⟨v,hv,e⟩ := h
  obtain ⟨u,hu,d⟩ := k
  obtain ⟨x,s⟩ := hv.compare hu ((Dia.of X).cordQ_honest.twist 2)
  refine ⟨inflate _ _ x,fun g => ?_⟩
  erw [← e, ← d, ← map_sub,s,map_sub]
  exact congrArg (· - _) (inflate_gal (Dia.of X) p g x)

end Linked
end BSD.P6.Tame.Trove
end

end OAI.NumberTheory.BirchSwinnertonDyer
