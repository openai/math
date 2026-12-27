module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PanelJoin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.GridMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid.Interchange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cube

/-!
# From lines to pairing cocycles: geometry

We will prove alternation of a CT pairing pulled along a homomorphism induced by
an actual line bundle L. Here we set up the geometric tool: a `Patch` presenting
the identification of the biextension with the cross-effect, on frames.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory

namespace LineBundle
/-! ## Loose labels

Labels are like recipes; we keep the frame as an element of the *total* space.
-/

variable {R S : Type} [CommRing R] [CommRing S] {X Y : Sch R}
variable (L : LineBundle Y) (C : Ctx X) (a : X ⟶ Y)

structure Label where
  val {p : X.Arg} : C p → L.Total p.ι
  pt {p : X.Arg} (s : C p) : (val s).point = a.app _ p.x
  naturality {p q : X.Arg} (i : p ⟶ q) (s : C p) :
    L.mapTotal i.φ i.base.w (val s) = val (C.map i s)

@[instance_reducible]
def loose : Ctx X where
  obj p := {v : L.Total p.ι // v.point = a.app _ p.x}
  map i v := ⟨L.mapTotal i.φ i.base.w v, by rw [point_mapTotal,v.prop]; exact Sch.Arg.naturality a i⟩
  map_id v := Subtype.ext (mapTotal_id v.val)
  map_map _ _ v := Subtype.ext (mapTotal_mapTotal v.val ..)
  cover p := by
    obtain ⟨q,i,h,⟨v⟩⟩ := (L.pull a).frameCtx.cover p
    exact ⟨q,i,h,⟨⟨_,v⟩,rfl⟩⟩

@[instance_reducible]
def label {C} (j : C ⟶ L.loose a) : L.Label C a where
  val s := (j.app s).val
  pt s := (j.app s).prop
  naturality i s := congrArg Subtype.val (j.naturality i s).symm

variable {L C a}

lemma unpack {f : R →+* S} (v : L.Total f) {y} (e : v.point = y) :
    ∃ u, v = ⟨y,u⟩ := by subst y; exact ⟨_,rfl⟩

lemma total_smul_injective {f : R →+* S} (v : L.Total f) :
    Function.Injective (fun r : Sˣ => r • v) :=
  fun _ _ h => v.frame.smul_injective (TotalRaw.mk.inj h).2.eq

namespace Label

variable (x : L.Label C a)

def recipe : C.Recipe (L.pull a) where
  app s := (unpack _ (x.pt s)).choose
  naturality i s := by
    have h := x.naturality i s
    rw [(unpack _ (x.pt s)).choose_spec,
      (unpack _ (x.pt (C.map i s))).choose_spec,
      ← Total.mapTo_eq _ _ _ (Sch.Arg.naturality a i)] at h
    exact (TotalRaw.mk.inj h).2.eq

abbrev weight := x.recipe.weight

lemma val_eq {p : X.Arg} (s : C p) : x.val s = ⟨_,x.recipe.app s⟩ :=
  (unpack _ (x.pt s)).choose_spec

lemma weight_smul {p : X.Arg} (s t : C p) : x.weight.app s t • x.val t = x.val s := by
  rw [val_eq, val_eq x s]
  exact congrArg (TotalRaw.mk _) (x.recipe.weight_smul s t)

lemma weight_val {p : X.Arg} {s t : C p} {r : pˣ} (h : r • x.val t = x.val s) :
    x.weight.app s t = r :=
  total_smul_injective (x.val t) ((x.weight_smul s t).trans h.symm)

end Label

end LineBundle

namespace Biext
open GS.Var

variable {K S : Type} [Field K] [CommRing S] {f : K →+* S}
variable {A B : GS K} (P : Biext A B) (u : A ⟶ B) (L : LineBundle A.space)

abbrev pin {L : LineBundle A.space} (x : L.Total f) : A.pt f := x.point

/-- A presentation of P(x,u y) as the cross-effect of L. -/
structure Patch where
  app {S : Type} [CommRing S] {f : K →+* S} : L.Total f → L.Total f → L.Total f → (P.obj f).E
  pt {S : Type} [CommRing S] {f : K →+* S} {x y z : L.Total f} :
    pin z = pin x + pin y →
    (P.obj f).fst (app x y z) = x.point ∧ (P.obj f).snd (app x y z) = u.app f y.point
  weight {S : Type} [CommRing S] {f : K →+* S} {x y z : L.Total f} (a b c : Sˣ) :
    pin z = pin x + pin y →
    app (a • x) (b • y) (c • z) = (c / (a * b)) • app x y z
  naturality {S T : Type} [CommRing S] [CommRing T] {f : K →+* S} {g : K →+* T}
      (i : S →+* T) (h : i.comp f = g) {x y z : L.Total f} :
    pin z = pin x + pin y →
    P.map i h (app x y z) = app (L.mapTotal i h x) (L.mapTotal i h y) (L.mapTotal i h z)


namespace Patch

section

variable {P u L} (d : P.Patch u L)
variable {X : Sch K} {C : Ctx X} {a b c : A.Var X}
variable (x : L.Label C a.mor) (y : L.Label C b.mor) (z : L.Label C c.mor)
variable (hc : c = a + b)
include hc

lemma slot {p : X.Arg} (s : C p) :
    pin (z.val s) = pin (x.val s) + pin (y.val s) := by
  rw [pin,pin,pin,x.pt,y.pt,z.pt]
  subst c; rfl

def token : P.panel.Token C a (push u b) where
  val s := d.app (x.val s) (y.val s) (z.val s)
  fst s := (d.pt (slot x y z hc s)).1.trans (x.pt s)
  snd s := (d.pt (slot x y z hc s)).2.trans (congrArg (u.app _) (y.pt s))
  naturality i s := (d.naturality _ _ (slot x y z hc s)).trans
    (by rw [x.naturality,y.naturality,z.naturality])

lemma token_weight :
    (d.token x y z hc).weight = z.weight / (x.weight * y.weight) := by
  apply Panel.Token.weight_eq
  intro p s t
  exact (d.weight _ _ _ (slot x y z hc t)).symm.trans (by
    rw [x.weight_smul,y.weight_smul,z.weight_smul]; rfl)

end

abbrev left (A : GS K) := GS.Var.fst A A.space
abbrev right (A : GS K) := GS.Var.snd A.space A
abbrev both (A : GS K) := left A + right A

abbrev total : Ctx (A.space.prod A.space) :=
  (L.loose (left A).mor).prod ((L.loose (right A).mor).prod (L.loose (both A).mor))

abbrev first : L.Label (total L) (left A).mor := L.label _ (Ctx.fst ..)
abbrev second : L.Label (total L) (right A).mor := L.label _ (Ctx.snd .. ≫ Ctx.fst ..)
abbrev third : L.Label (total L) (both A).mor := L.label _ (Ctx.snd .. ≫ Ctx.snd ..)

abbrev Tokens := P.panel.Token (total L) (left A) (push u (right A))

abbrev code := (third L).weight / ((first L).weight * (second L).weight)

section
variable {P u L}
variable (v : Tokens P u L)

abbrev corners {x y z : L.Total f} (e : pin z = pin x + pin y) :
    total L (.of (x.point,y.point)) :=
  (⟨x,rfl⟩, ⟨y,rfl⟩, ⟨z,e⟩)

open Classical in
def eval (x y z : L.Total f) : (P.obj f).E :=
  if e : pin z = pin x + pin y then v.val (corners e)
  else (P.obj f).h.zero 0

lemma eval_eq {x y z : L.Total f} (e : pin z = pin x + pin y) :
    eval v x y z = v.val (corners e) := _root_.dite_eq_left e

def ofToken (h : v.weight = code L) : P.Patch u L where
  app := eval v
  pt e := by rw [eval_eq _ e]; exact ⟨v.fst (corners e),v.snd (corners e)⟩
  weight {S} _ {f x y z} a b c e := by
    have e' : pin (c • z) = pin (a • x) + pin (b • y) := e
    rw [eval_eq _ e', eval_eq _ e]
    let p : (A.space.prod A.space).Arg := .of (x.point,y.point)
    let s : total L p := corners (x := a • x) (y := b • y) (z := c • z) e'
    let t : total L p := corners e
    have hw : v.weight.app s t = c / (a * b) := by
      have hx : (first L).weight.app s t = a := (first L).weight_val rfl
      have hy : (second L).weight.app s t = b := (second L).weight_val rfl
      have hz : (third L).weight.app s t = c := (third L).weight_val rfl
      rw [h, ← hx, ← hy, ← hz]; rfl
    rw [← hw]; exact (v.weight_smul s t).symm
  naturality _ _ _ _ _ _ i hi {x y z} e := by
    have e' : pin (L.mapTotal i hi z) = pin (L.mapTotal i hi x) + pin (L.mapTotal i hi y) :=
      (congrArg (A.map i hi) e).trans (map_add ..)
    rw [eval_eq _ e, eval_eq _ e']
    exact v.naturality (Sch.Arg.hom i hi rfl) (corners e)

end

end Patch

open Patch

lemma patch_iff :
    Nonempty (P.Patch u L) ↔ GS.prodPull (𝟙 A) u P.line.cl = A.crossCls L.cl := by
  let M := L.pull (both A).mor * (L.pull (left A).mor * L.pull (right A).mor)⁻¹
  let N := P.panel.onPair (left A) (push u (right A))
  have hc : A.crossCls L.cl = M.cl := by
    change (both A).pullCls _ - (left A).pullCls _ - (right A).pullCls _ +
      (0 : A.Var _).pullCls _ = _
    rw [GS.zero_pullCls_local,add_zero]
    unfold M
    rw [LineBundle.cl_mul,LineBundle.cl_inv,LineBundle.cl_mul,← sub_eq_add_neg, sub_sub]
    rfl
  rw [hc]
  change _ ↔ N.cl = M.cl
  let w : (total L).Recipe M :=
    (third L).recipe.mul ((first L).recipe.mul (second L).recipe).dual
  have hw : w.weight = code L := by
    unfold w
    rw [Ctx.Recipe.weight_mul,Ctx.Recipe.weight_dual,Ctx.Recipe.weight_mul]
    exact (div_eq_mul_inv ..).symm
  constructor
  · rintro ⟨d⟩
    exact (d.token (first L) (second L) (third L) rfl).recipe.cl_eq w
      ((d.token_weight ..).trans hw.symm)
  · intro e
    obtain ⟨i⟩ := LineBundle.cl_eq.mp e.symm
    exact ⟨ofToken (P.panel.token _ _ (w.map i))
      (by rw [Panel.Token.weight_token,Ctx.Recipe.weight_map,hw])⟩

namespace Patch

section

variable {X : Sch K} {C : Ctx X} {a : A.Var X} {b : B.Var X}
variable (x : P.panel.Token C a b)

def neg : P.panel.Token C (-a) b where
  val s := (P.obj _).h.neg (x.val s)
  fst s := ((P.obj _).h.proj_neg _).trans (congrArg Neg.neg (x.fst s))
  snd s := ((P.obj _).h.idx_neg _).trans (x.snd s)
  naturality i s := (P.map_h_neg ..).trans (congrArg _ (x.naturality i s))

lemma neg_weight : (neg P x).weight = x.weight⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, mul_comm, ← P.join.weight_token]
  apply Panel.Token.weight_eq
  intro p s t
  change (1 : pˣ) • _ = _
  rw [one_smul]
  exact ((P.obj _).h.add_neg (x.val t)).trans
    ((congrArg _ ((x.snd t).trans (x.snd s).symm)).trans
     ((P.obj _).h.add_neg (x.val s)).symm)

end

open GS.Rows

variable {P u L} (d : P.Patch u L)
private lemma ratio {M : Type*} [CommGroup M] (a b c ab bc w : M) :
    w / (ab * c) * (bc / (b * c))⁻¹ = w / (a * bc) * (ab / (a * b))⁻¹ := by
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  calc
    _ = (c⁻¹ * c) * (w * b * ab⁻¹ * bc⁻¹) := by ac_rfl
    _ = (a⁻¹ * a) * (w * b * ab⁻¹ * bc⁻¹) := by simp
    _ = _ := by ac_rfl

lemma assoc [A.IsAV] (r s t rs st h : L.Total f)
    (e : pin rs = pin r + pin s) (g : pin st = pin s + pin t)
    (k : pin h = pin rs + pin t) :
    (P.obj f).h.add (d.app rs t h) ((P.obj f).h.neg (d.app s t st)) =
    (P.obj f).v.add (d.app r st h) ((P.obj f).v.neg (d.app r s rs)) := by
  let a := x A A
  let b := y A A
  let c := GS.Rows.b A A
  let G := A.prod (A.prod A)
  let C := ((L.loose a.mor).prod ((L.loose b.mor).prod (L.loose c.mor))).prod
    ((L.loose (a+b).mor).prod ((L.loose (b+c).mor).prod (L.loose (a+b+c).mor)))
  let a1 : L.Label C (a).mor := L.label _ (Ctx.fst .. ≫ Ctx.fst ..)
  let b1 : L.Label C (b).mor := L.label _ (Ctx.fst .. ≫ Ctx.snd .. ≫ Ctx.fst ..)
  let c1 : L.Label C (c).mor := L.label _ (Ctx.fst .. ≫ Ctx.snd .. ≫ Ctx.snd ..)
  let ab : L.Label C (a+b).mor := L.label _ (Ctx.snd .. ≫ Ctx.fst ..)
  let bc : L.Label C (b+c).mor := L.label _ (Ctx.snd .. ≫ Ctx.snd .. ≫ Ctx.fst ..)
  let w : L.Label C (a+b+c).mor := L.label _ (Ctx.snd .. ≫ Ctx.snd .. ≫ Ctx.snd ..)
  let F := P.join.token (d.token ab c1 w rfl) (neg P (d.token b1 c1 bc rfl))
  let H := (P.flip.join.token (d.token a1 bc w (add_assoc ..)).flip
    (neg P.flip (d.token a1 b1 ab rfl).flip)).flip
  have hw : F.weight = H.weight := by
    unfold F H
    simp only [Panel.Join.weight_token, Panel.Token.weight_flip, neg_weight, token_weight]
    exact ratio ..
  let z : A.pt (.id K) := 0
  let o : L.Total (.id K) := ⟨z,Classical.ofNonempty⟩
  let p : (A.rows A).Arg := .of (z,z,z)
  let v : C p :=
    ((⟨o,rfl⟩, ⟨o,rfl⟩, ⟨o,rfl⟩),
     ⟨o,(zero_add z).symm⟩, ⟨o,(zero_add z).symm⟩,
     ⟨o,show z = z+z+z from by simp [z]⟩)
  let m := d.app o o o
  let D := P.obj (.id K)
  have hv : F.val v = H.val v := by
    change D.h.add m (D.h.neg m) = D.v.add m (D.v.neg m)
    have hm : D.fst m = 0 ∧ D.snd m = u.app _ 0 := d.pt (zero_add z).symm
    rw [D.h.add_neg,D.v.add_neg,hm.1,hm.2,map_zero,D.zero_eq]
  let q : (A.rows A).Arg := .of (pin r,pin s,pin t)
  let i : C q :=
    ((⟨r,rfl⟩, ⟨s,rfl⟩, ⟨t,rfl⟩),
     ⟨rs,e⟩, ⟨st,g⟩, ⟨h,k.trans (congrArg (· + pin t) e)⟩)
  exact F.coincide H (by abel) (by rw [map_add]; abel) hw (G.rigid_eval p) v hv i

end Patch
end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
