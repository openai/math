module

public import OAI.NumberTheory.BSD.C02.Fence.API
import OAI.NumberTheory.BSD.C02.Fence.Cast
import OAI.NumberTheory.BSD.C02.Fence.Give
import OAI.NumberTheory.BSD.Cat.SMC.Zip
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.HeckeWeil.AR.Strike
import OAI.NumberTheory.BSD.Cat.SMC.Comp
import OAI.NumberTheory.BSD.C05.Sep.Transfer
import OAI.NumberTheory.BSD.Cat.LinkCoherence
import OAI.NumberTheory.HeckeWeil.G.Height
import OAI.NumberTheory.BSD.Cat.SMC.Unit
import OAI.NumberTheory.BSD.C02.Fence.Range
import OAI.NumberTheory.BSD.C05.Sep.FlagLink
import OAI.NumberTheory.BSD.C05.Sep.FlagTensor
import OAI.NumberTheory.BSD.C02.Win.Matrix

/-!
## Binary system from entropy anchors
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Fence.Player

open HeckeWeil G Ent AR
open Cat SMC
open ShaFiniteness.Stage.Obj

private lemma reverse {C : SMC} {a b : C.Obj} {f : a ≅ˢ b}
    {g : a ≅ˢ a} {h : b ≅ˢ b} (hs : g.trans f = f.trans h) :
    f.symm.trans g = h.trans f.symm := by
  have u : Sq f.hom f.hom g.hom h.hom := ⟨congrArg Obj.Iso.hom hs⟩
  exact Obj.Iso.ext u.vinv.w.symm

variable {s : C02.Scale} {G : Geo s.ent}
variable {C : ShaFiniteness.Stage} [C.Tensor] [C.Full] (P : Player G C)
variable {ι κ ν : Type} [Finite ι] [Finite κ] [Finite ν]

variable (e : ι ⊕ κ ≃ ν)

/-- State of a two-temperature flag. -/
def warm (G : Geo s.ent) (t u : ℝ) : G (Word s ν) :=
  (halve s e).symm.hom.down.act (anchor t ⊗ₑ anchor u)

private lemma down_trans {a b c : (entFrame s).smc.Obj} {f : a ≅ˢ b}
    {g : b ≅ˢ c} (x : G a) :
    (f.trans g).hom.down.act x = g.hom.down.act (f.hom.down.act x) :=
  G.on_trans ..

lemma warm_ctrl (g : Equiv.Perm (ν → Bool))
    (hg : ∀ x i, g x (e (.inl i)) = x (e (.inl i)))
    {t u : ℝ} (h : u ≤ t) :
    (perm s g).hom.down.act (warm e G t u) = warm e G t u := by
  obtain ⟨p,hp⟩ := perm_ctrl s e g hg
  unfold warm
  rw [← down_trans, reverse hp, down_trans]
  exact congrArg _ (G.control p h)

def merge : P.Row ι ⊗ₒ P.Row κ ≅ₒ P.Row ν :=
  (tensorSum (fun _ => P.cell)).symm.trans (tensorEquiv e (fun _ => P.cell))

lemma par_addr (e : ι ≃ κ) :
    P.Par (P.link ι) (P.link κ)
      (Obj.tensorEquiv e (fun _ => letter s)) (tensorEquiv e (fun _ => P.cell)) := by
  have h := P.r.rel_tensorEquiv e (fun _ => (P.r.obj (letter s)).id)
  rw [P.r.zipTensor_id, P.r.zipTensor_id] at h
  exact h

lemma par_merge :
    P.Par ((P.r.tensIso ..).trans ((P.link ι).tens (P.link κ))) (P.link ν)
      (halve s e).symm (P.merge e) := by
  have h :
      P.Par (P.link (ι ⊕ κ)) ((P.r.tensIso ..).trans ((P.link ι).tens (P.link κ)))
        (Obj.tensorSum (fun _ => letter s)) (tensorSum (fun _ => P.cell)) :=
    by
      have h := P.r.rel_tensorSum (fun _ : ι ⊕ κ => (P.r.obj (letter s)).id)
      rw [P.r.zipTensor_id, P.r.zipTensor_id, P.r.zipTensor_id] at h
      exact h
  exact h.symm.trans (P.par_addr e)

lemma castPerm_addr (e : Equiv.Perm ι) :
    P.castPerm (Equiv.arrowCongr e (Equiv.refl Bool)) = tensorEquiv e (fun _ => P.cell) := by
  refine (P.par_perm _).unique ?_
  rw [perm_addr]
  exact P.par_addr _

lemma castPerm_merge (g : Equiv.Perm (ν → Bool))
    (g₁ : Equiv.Perm (ι → Bool)) (g₂ : Equiv.Perm (κ → Bool))
    (h₁ : ∀ x i, g x (e (.inl i)) = g₁ (fun i => x (e (.inl i))) i)
    (h₂ : ∀ x j, g x (e (.inr j)) = g₂ (fun j => x (e (.inr j))) j) :
    (P.merge e).trans (P.castPerm g) =
      ((P.castPerm g₁).tens (P.castPerm g₂)).trans (P.merge e) := by
  refine ((P.par_merge e).trans (P.par_perm _)).unique ?_
  rw [reverse (perm_halve s e g g₁ g₂ h₁ h₂)]
  exact ((P.par_perm _).tens (P.par_perm _)).trans (P.par_merge e)

def two (t u : ℝ) : (P.Row ν).Flt :=
  (P.merge e).mapF (patch (P.flag ι t) (P.flag κ u))

lemma two_same (t : ℝ) : P.two e t t = P.flag ν t := by
  unfold two flag
  rw [hot_ten]
  exact (P.par_merge e).hot t

lemma plays_two (t u : ℝ) :
    P.Plays (P.link ν) (warm e G t u) (P.two e t u) :=
  (P.par_merge e).act (P.ten (P.plays_flag ..) (P.plays_flag ..))

lemma ctrl (g : Equiv.Perm (ν → Bool))
    (hg : ∀ x i, g x (e (.inl i)) = x (e (.inl i)))
    {t u : ℝ} (h : u ≤ t) :
    (P.castPerm g).mapF (P.two e t u) = P.two e t u := by
  have hv := (P.par_perm g).act (P.plays_two e t u)
  rw [warm_ctrl e g hg h] at hv
  exact P.unique hv (P.plays_two ..)

/-!
### Packaging
-/

open ProbabilityTheory BinaryData
open MeasureTheory

/-- Opposite temperatures supply P and M flags. -/
@[implicit_reducible] def bits : BinaryData C where
  bit := P.cell
  act _ g := P.castPerm g
  P S := P.flag S 1
  M S := P.flag S (-1)

lemma antipode (ι : Type) [Finite ι] :
    cadd (P.flag ι 1) (P.flag ι (-1)) = 0 := by
  have h (t : ℝ) : size (P.flag ι t) =
      Real.sqrt (Nat.card ι * Real.log 2) * |t| := by
    rw [size, ← P.flag_zero ι, dist_flag, sub_zero]
  rw [← size_eq_zero, ← sq_eq_zero_iff, size_sq_cadd, pair,
    h, h, dist_flag]
  norm_num
  ring

attribute [local instance] strikeAPI in
omit [C.Tensor] in
private lemma law {X : C.Obj} {x y : X.Flt} (h : RelativeGaussian x y) :
    displ x y = gaussianReal 0 (dist x y ^ 2).toNNReal :=
  displ_unique (memLp_one_iff_integrable.mp (memLp_id_gaussianReal' _ (by simp))) h

lemma law_flag (S : Finset ℕ) {t : ℝ} (ht : |t| = 1) :
    displ 0 (P.flag S t) = gaussianReal 0 (var S).toNNReal := by
  have h : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  rw [← flag_zero P S, law (P.relative_flag S 0 t), dist_flag,
    zero_sub, abs_neg, ht, mul_one, Real.sq_sqrt (by positivity), var, mul_comm,
    Nat.card_eq_fintype_card, Fintype.card_coe]

variable [C.TensorVol]

private lemma push_left (X Y : C.Obj) :
    ShaFiniteness.Push Y.vol (fun U : X.Cut => U ⊗ₛ (⊤ : Y.Cut)) where
  nonneg := Y.vol_nonneg
  top := by simp
  bot := by simp
  gap_le U V := by rw [Cut.gap_tens_left, mul_comm]; simp

private lemma push_right (X Y : C.Obj) :
    ShaFiniteness.Push X.vol (fun V : Y.Cut => (⊤ : X.Cut) ⊗ₛ V) where
  nonneg := X.vol_nonneg
  top := by simp
  bot := by simp
  gap_le U V := by rw [Cut.gap_tens_right]; simp

private lemma patch_map {X Y Z : C.Obj} (p : X.Flt) (q : Y.Flt)
    (m : X ⊗ₒ Y ≅ₒ Z) :
    m.mapF (patch p q) =
      cadd (ShaFiniteness.pushF (m.hom.map ∘ (· ⊗ₛ ⊤)) p)
        (ShaFiniteness.pushF (m.hom.map ∘ (⊤ ⊗ₛ ·)) q) := by
  have hm := m.embed_map
  rw [ShaFiniteness.pushF, ShaFiniteness.pushF, (push_left X Y).push_comp (Z := Z.Flt)
    (Y := (X ⊗ₒ Y).Flt) hm.toPush, (push_right X Y).push_comp
    (Z := Z.Flt) (Y := (X ⊗ₒ Y).Flt) hm.toPush]
  exact hm.push_cadd (Y := Z.Flt) (X := (X ⊗ₒ Y).Flt) ..

variable {S T U : Finset ℕ} (d : Disjoint S T) (h : S ∪ T = U)

lemma two_by_parts (t u : ℝ) :
    P.two (unionEquiv d h) t u =
      cadd (P.bits.left d h (P.flag S t)) (P.bits.right d h (P.flag T u)) :=
  patch_map _ _ (P.merge _)

lemma bits_left :
    P.bits.left d h (P.bits.P S) = P.two (unionEquiv d h) 1 0 := by
  have hy : P.bits.right d h 0 = 0 :=
    ((P.merge (unionEquiv d h)).embed_map.toPush.comp
      (push_right (P.Row S) (P.Row T))).push_zero (X := (P.Row T).Flt) (Y := (P.Row U).Flt)
  rw [two_by_parts, flag_zero, hy, cadd_zero]
  rfl

lemma bits_union (t : ℝ) :
    cadd (P.bits.left d h (P.flag S t)) (P.bits.right d h (P.flag T t)) =
      P.flag U t := by
  rw [← two_by_parts, two_same]

lemma bits_good : P.bits.Good where
  vol_bit := P.vol_cell
  act_one _ := P.castPerm_one
  act_mul _ := P.castPerm_mul
  act_addr S g e hg := by
    have he : g = Equiv.arrowCongr e (Equiv.refl Bool) := by
      refine Equiv.ext fun x => funext fun i => ?_
      change _ = x (e.symm i)
      rw [← hg x (e.symm i), e.apply_symm_apply]
    rw [he]
    exact P.castPerm_addr e
  act_union d h g k h₁ h₂ := by
    have t := P.castPerm_merge (unionEquiv d h) k g 1
      (fun x i => congrFun (h₁ x) i) (fun x j => congrFun (h₂ x) j)
    rw [P.castPerm_one] at t
    exact t.symm
  P_law S := P.law_flag S (t := 1) (by simp)
  M_law S := P.law_flag S (t := -1) (by simp)
  antipode S := P.antipode S
  P_act S g := P.castPerm_flag g 1
  M_act S g := P.castPerm_flag g (-1)
  P_union d h := P.bits_union d h 1
  M_union d h := P.bits_union d h (-1)
  P_control d h g hg := by
    rw [bits_left]
    exact P.ctrl (unionEquiv d h) g (fun x i => congrFun (hg x) i) zero_le_one
  P_displ d h g := by
    rw [bits_left]
    have hp := P.plays_two (unionEquiv d h) 1 0
    exact law (P.relative hp ((P.par_perm g).act hp))

/-- Any Player gives a binary system. -/
def binary : Binary C where
  toBinaryData := P.bits
  good := P.bits_good

end OAI.NumberTheory.BSD.C02.Fence.Player
end

/-!
## Clean flag realization spec suffices to realize entropy anchors
-/

noncomputable section

open OAI.NumberTheory.HeckeWeil G Ent AR
open OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.C02.Fence

open Cat SMC

variable {P : Type} {ν : P → ℝ}

structure Relay (S : Stage ν) (C : ShaFiniteness.Stage) [C.Tensor] [C.Full] where
  r : Fun S.F.smc C.smc
  [mon : r.Monoidal]
  vol (a) : (show C.Obj from r.obj a).vol = 1
  Draws {a} {X : C.Obj} (j : r.obj a ≅ˢ X.sObj) (x : S.X a) (p : X.Flt) : Prop
  zero {a} {X : C.Obj} (j : r.obj a ≅ˢ X.sObj) : Draws j 0 0
  clean {a} {X : C.Obj} (j : r.obj a ≅ˢ X.sObj) {x : S.X a} :
    S.h x = 0 → ∃ p, Draws j x p
  distance {a} {X : C.Obj} {j : r.obj a ≅ˢ X.sObj} {x y p q} :
    Draws j x p → Draws j y q → dist p q = dist x y
  bill {a} {X : C.Obj} {j : r.obj a ≅ˢ X.sObj} {x y p q} :
    Draws j x p → Draws j y q → ∀ t, call p q t = call x y t
  act {a b} {X Y : C.Obj} {i : r.obj a ≅ˢ X.sObj} {j : r.obj b ≅ˢ Y.sObj}
      (g : a ⟶ᵍ b) (f : X ≅ₒ Y)
      (h : Sq i.hom j.hom (r.map g) f.hom) {x p} :
    Draws i x p → Draws j (g ▷ᵍ x) (f.mapF p)
  ten {a b} {X Y : C.Obj} {i : r.obj a ≅ˢ X.sObj} {j : r.obj b ≅ˢ Y.sObj}
      {x y p q} :
    Draws i x p → Draws j y q →
      Draws (X := X ⊗ₒ Y) ((r.tensIso a b).trans (i.tens j)) (x ⊗ᵍ y) (patch p q)

attribute [instance] Relay.mon

namespace Relay

variable {S : Stage ν} {C : ShaFiniteness.Stage} [C.Tensor] [C.Full] (R : Relay S C)
variable {s : HeckeWeil.Ent.Scale} {M : Sys s ν} (e : Beacon M S)

def player : Player M.G C where
  r := R.r.comp e.r.smc
  vol a := R.vol (e.r a)
  Plays j x p := R.Draws j (e.gen x) p
  zero j := by
    rw [e.gen.zero]
    exact R.zero _
  heat j t := R.clean _ <| by rw [e.height, (M.good _).anchor]
  distance h k := (R.distance h k).trans (e.gen.dist ..)
  relative h k t := by
    rw [R.bill h k, R.distance h k]
    exact e.relative ..
  act g f hs _ _ h := by
    rw [e.gen.act]
    exact R.act _ _ hs h
  ten {a b X Y i j} {_ _ p q} h k := by
    rw [e.gen.tensor, ← Iso.mapF_refl (patch ..)]
    refine R.act _ _ ?_ (R.ten h k)
    let g := Frame.iso (e.r.zip a b)
    constructor
    change ((i.tens j).hom ∘ˢ (R.r.tensIso ..).hom ∘ˢ R.r.map g.inv) ∘ˢ R.r.map g.hom =
      Obj.id _ ∘ˢ (i.tens j).hom ∘ˢ (R.r.tensIso ..).hom
    rw [Obj.Hom.assoc, Obj.Hom.assoc, ← R.r.map_comp,
      g.inv_hom, R.r.map_id, Obj.Hom.comp_id, Obj.Hom.id_comp]

end Relay
end OAI.NumberTheory.BSD.C02.Fence
end

/-!
## Launch supplies separating flags and clean flag realization
-/

noncomputable section

open OAI.NumberTheory.HeckeWeil AR G
open OAI.NumberTheory.ShaFiniteness.Stage (AddFun)
open OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.C02.Launch
open AC BSD.Sep

variable {P : Type} {ν : P → ℝ} {S : Stage ν}
variable {A : AC} [A.Tensor] {Λ : ℝ} (L : Launch S Λ A)

abbrev core (a : S.F) : A.N.Obj :=
  (L.B a).nobj (L.badge a).neutral

lemma vol_core (a : S.F) : (L.core a).vol = 1 := L.rank a

lemma Badge.clear {place : P → A.Place} {B : A.Bundle} {a : S.F}
    {p : Pixel S a B.fiber} (b : Badge Λ place B p)
    {x : S.X a} (hx : S.h x = 0) (t : ℝ) :
    B.Clear (p (cut x t)) := by
  refine ⟨b.neutral, ?_⟩
  rw [b.deg, S.clean_ind_cut hx, mul_zero, negTop_zero]

omit [A.Tensor] in
private lemma nG_root_copies (X : A.N.Obj) (I : Type) [Finite I] :
    A.nG.root (A.N.copies I X) = AddFun.Link.pi (fun _ : I => A.nG.root X) :=
  AddFun.Link.eq_pi (fun _ => A.nG.root_rel_map _)

omit [A.Tensor] in
private lemma rel_clear (X : A.N.Obj) (I : Type) [Finite I]
    (U : (A.N.copies I X).Cut) :
    (AddFun.Link.pi (fun _ : I => A.nG.root X)).relCut U (A.clearCut U) := by
  rw [← nG_root_copies X I, ← A.nG_cut]
  exact A.nG.root_rel_cut U

include L in
theorem separate [A.G.Rational] [A.N.Rational] {s : Schedule} (h : MSeparates s S) :
    Sep.Good A.N s := by
  intro r hr n hn
  obtain ⟨a,x,hx,px⟩ := h r hr
  have hx := hx.antisymm (S.h_nonneg x)
  let X := L.core a
  let p := L.arr a r.D.slots
  let t (i : Fin n) : ℝ := -s.K + i.succ.val * (2 * s.K / n)
  let V i := p (cut x (t i))
  let U i : (A.N.copies r.D X).Cut :=
    A.ofClearCut _ (V i) ((L.badge_arr ..).clear hx _)
  have bound (g : Gate r.D) :
      |g.disp s U - g.mDisp x| ≤ 4 * s.K / n := by
    have he : g.disp s V = g.disp s U :=
      g.disp_map (A.nG.root X) (fun i => rel_clear X r.D (U i))
    rw [← he]
    exact g.disp_arr_approx L.toLaunchBase s ⟨px.lower, px.upper⟩ hn
  refine ⟨X,U,L.vol_core a,?_,?_,?_⟩
  · intro i j hij
    apply (A.clearCut_le_clearCut).mp
    change V j ≤ V i
    apply p.mono
    apply antitone_cut
    have hs := s.pos
    exact add_le_add_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_succ hij)) (by positivity)) _
  · exact px.swap.trans (by linarith [(abs_le.mp (bound (Gate.swap _))).1])
  · intro i
    linarith [(abs_le.mp (bound (r.gate i))).2, px.gate i]

end OAI.NumberTheory.BSD.C02.Launch

namespace OAI.NumberTheory.BSD.C02.Launch

open Cat SMC Fence

private lemma leftLaw {C D : SMC} [C.Tensor] [D.Tensor] (F : Fun C D)
    (tens : ∀ X Y, F.obj (X ⊗ˢ Y) ≅ˢ F.obj X ⊗ˢ F.obj Y)
    (unit : F.obj C.unit ≅ˢ D.unit) (X)
    (u : F.map X.unitRight.hom =
      (F.obj X).unitRight.hom ∘ˢ (F.obj X).id ⊗ʰ unit.hom ∘ˢ (tens X C.unit).hom)
    (b : (tens X C.unit).hom ∘ˢ F.map (C.unit.braid X).hom =
      ((F.obj C.unit).braid (F.obj X)).hom ∘ˢ (tens C.unit X).hom) :
    F.map X.unitLeft.hom =
      (F.obj X).unitLeft.hom ∘ˢ unit.hom ⊗ʰ (F.obj X).id ∘ˢ (tens C.unit X).hom := by
  rw [← Obj.unit_braid, ← Obj.unit_braid (F.obj X), F.map_comp, u]
  rw [Obj.Hom.assoc, Obj.Hom.assoc, b, ← Obj.Hom.assoc ((F.obj X).id ⊗ʰ _),
    ← Obj.braid_nat, Obj.Hom.assoc, Obj.Hom.assoc]

variable {P : Type} {ν : P → ℝ} {S : Stage ν}
variable {A : AC} [A.Tensor] {Λ : ℝ} (L : Launch S Λ A)

abbrev coreGate {a b : S.F} (g : a ⟶ᵍ b) : L.core a ≅ₒ L.core b :=
  A.ofNbIso _ _ (L.gateIso g)

def coreFun : Fun S.F.smc A.N.smc where
  obj := L.core
  map g := (L.coreGate g).hom
  map_id a := A.nG.injective_map (L.gate_id a)
  map_comp g h := A.nG.injective_map (L.gate_seq h g)

variable {a b : S.F} {X Y : A.N.Obj}

def over (j : (L.core a).sObj ≅ˢ X.sObj) : L.obj a ≅ₒ A.nG.obj X :=
  A.nG.mapIso (Iso.ofSMC j)

lemma over_act {i : (L.core a).sObj ≅ˢ X.sObj} {j : (L.core b).sObj ≅ˢ Y.sObj}
    {g : a ⟶ᵍ b} {f : X ≅ₒ Y}
    (h : Sq i.hom j.hom (L.coreFun.map g) f.hom) (x) :
    (A.nG.mapIso f).mapF ((L.over i).mapF (L.genF x)) =
      (L.over j).mapF (L.genF (g ▷ᵍ x)) := by
  have e : (L.gate g).trans (L.over j) = (L.over i).trans (A.nG.mapIso f) :=
    Iso.ext_hom (congrArg A.nG.map h.w)
  rw [L.genF_act, ← Iso.mapF_trans, ← Iso.mapF_trans, e]

variable [A.Ntensor]

abbrev coreTens (a b : S.F) : L.core (a ▣ b) ≅ₒ L.core a ⊗ₒ L.core b :=
  A.ofNbIso _ _ (L.tensIso a b)

abbrev coreUnit : L.core S.F.unit ≅ₒ A.N.unit :=
  A.ofNbIso _ _ L.unitIso

instance : L.coreFun.Monoidal where
  tens a b := (L.coreTens a b).toSMC
  unit := L.coreUnit.toSMC
  naturality f g := A.nG.injective_map (L.naturality f g)
  assoc a b c := A.nG.injective_map (L.assoc a b c)
  braid a b := A.nG.injective_map (L.swap a b)
  unitRight a := A.nG.injective_map (L.unitor a)
  unitLeft a :=
    leftLaw L.coreFun (fun x y => (L.coreTens x y).toSMC) L.coreUnit.toSMC a
      (A.nG.injective_map (L.unitor a))
      (A.nG.injective_map (L.swap S.F.unit a))

private lemma callIso {C : ShaFiniteness.Stage} [C.Full] {X Y : C.Obj}
    (e : X ≅ₒ Y) (x y : X.Flt) (t : ℝ) :
    call (e.mapF x) (e.mapF y) t = call x y t :=
  (e.embed_map.call_push (Y := Y.Flt) x y t).trans (one_mul _)

private lemma callMap {C D : ShaFiniteness.Stage} [C.Full] [D.Full] (F : AddFun C D)
    [F.RExact] [F.Vol] {X : C.Obj} (x y : X.Flt) (t : ℝ) :
    call (F.mapF x) (F.mapF y) t = call x y t :=
  ((F.embed X).call_push (Y := (F.obj X).Flt) x y t).trans (one_mul _)

private lemma mapIso {C D : ShaFiniteness.Stage} [C.Full] [D.Full] (F : AddFun C D)
    [F.RExact] [F.Vol] {X Y : C.Obj} (e : X ≅ₒ Y) (p : X.Flt) :
    F.mapF (e.mapF p) = (F.mapIso e).mapF (F.mapF p) :=
  F.mapF_mapF e.surjective p

private lemma nG_tens (p : X.Flt) (q : Y.Flt) :
    A.nG.mapF (p ⊗𝒻 q) = A.nG.mapF p ⊗𝒻 A.nG.mapF q := by
  rw [← A.nG.mapF_tensIso_tens, A.nG_tensIso, Iso.mapF_refl]

set_option backward.isDefEq.respectTransparency false in
def relay : Relay S A.N where
  r := L.coreFun
  vol := L.vol_core
  Draws j x p := A.nG.mapF p = (L.over j).mapF (L.genF x)
  zero j := by rw [L.genF_zero, Iso.mapF_zero, AddFun.mapF_zero]
  clean {a X} j {x} hx := by
    have : L.genF x ∈ Set.range (A.nG.mapF (X := L.core a)) := by
      refine (A.nG.embed (L.core a)).mem_range_push_iff (X := (L.core a).Flt) (L.genF x) |>.mpr ?_
      intro t
      rw [L.cut_genF, A.range_nG_cut]
      exact (L.badge a).clear hx t
    obtain ⟨p,hp⟩ := this
    refine ⟨(Iso.ofSMC j).mapF p, ?_⟩
    rw [mapIso]
    exact congrArg (L.over j).mapF hp
  distance hp hq := by
    rw [← A.nG.dist_mapF, hp, hq, Iso.dist_mapF, L.dist_genF]
  bill hp hq t := by
    rw [← callMap A.nG, hp, hq, callIso, L.call_genF]
  act g f h _ _ hp := by
    rw [mapIso, hp]
    exact L.over_act h _
  ten {a b X Y i j x y p q} hp hq := by
    change A.nG.mapF (p ⊗𝒻 q) =
      ((L.tens a b).trans ((L.over i).tens (L.over j))).mapF (L.genF (x ⊗ᵍ y))
    rw [nG_tens, hp, hq, ← Iso.mapF_tens, Iso.mapF_trans]
    exact congrArg _ (L.genF_ten x y).symm

end OAI.NumberTheory.BSD.C02.Launch
end

/-!
## Passing to the reversed metric stage
-/

noncomputable section

namespace OAI.NumberTheory.BSD
open HeckeWeil AR G
open C02

namespace Sep

namespace Gate

variable {D : Slot} (g : Gate D)

def turn : Gate D where
  k := g.k
  small := g.small
  mat := Win.mat _ (Win.contra _ g.glq)
  bij := by
    suffices h : ∀ (I : Slots) (g : I.GLQ), Function.Bijective (Win.mat I g).mulVec from
      h ..
    intro I g
    rw [funext (Win.mat_mulVec I g)]
    exact g.bijective

lemma glq_turn : g.turn.glq = Win.contra _ g.glq :=
  Win.mat_injective _ (g.turn.mat_glq)

lemma swap_self_dual (D : Slot) :
    Win.contra _ (swap D).glq = (swap D).glq := by
  classical
  have h : (swap D).glq.symm = (swap D).glq := by
    apply LinearEquiv.ext
    intro x
    apply (swap D).glq.injective
    rw [LinearEquiv.apply_symm_apply]
    funext i
    change x i = (swap D).mat.mulVec ((swap D).mat.mulVec x) i
    rw [swap_mulVec, swap_mulVec, Prod.swap_swap]
  apply Win.mat_injective
  rw [Win.mat_contra, h, mat_glq]
  ext i j
  rw [Matrix.transpose_apply, swap_mat, swap_mat]
  refine if_congr ?_ rfl rfl
  constructor <;> rintro rfl <;> rw [Prod.swap_swap]

end Gate

def Request.turn (r : Request) : Request := { r with gate := fun i => (r.gate i).turn }

end Sep

namespace C02

private lemma relativeRev {F : Frame} (W : Web F) [Lat W] {A : F}
    (x y : W A) (h : RelativeGaussian y x) :
    RelativeGaussian (W.mirror x) (W.mirror y) := by
  intro t
  rw [W.dist_mirror, dist_comm, ← h, call_left y, call, W.shift_mirror,
    gap_eq, ← W.mirror_sup, W.len_mirror, W.len_mirror, gap_eq_sup, sup_comm y]
  ring

variable {P : Type} {ν : P → ℝ} {S : Stage ν} [Windowed S.toBare]

/-- The entropy frame, including its labels, need not be reversed:
only the ambient order changes. -/
def Beacon.rev {s : Ent.Scale} {M : Ent.Sys s ν} (e : Beacon M S) :
    Beacon M S.rev where
  r := e.r
  gen := e.gen
  height := e.height
  relative x y := relativeRev S.X _ _ (e.relative y x)

open BSD.Sep

private lemma disp_rev {D : Slot} (g : Sep.Gate D) {a : S.F}
    (x : S.X (S.F.copy D.slots ▣ a)) :
    g.mDisp (S.X.mirror x) = g.turn.mDisp x := by
  rw [Sep.Gate.mDisp, Sep.Gate.mDisp, g.glq_turn]
  rfl

private lemma disp_swap_rev (D : Slot) {a : S.F}
    (x : S.X (S.F.copy D.slots ▣ a)) :
    (Gate.swap D).mDisp (S.X.mirror x) = (Gate.swap D).mDisp x := by
  rw [disp_rev, Gate.mDisp, Gate.glq_turn, Gate.swap_self_dual]
  rfl

/-- The dual tests are the tests on the contragredient gates. Thus the
same schedule works; the special copy swap is self-contragredient. -/
lemma MSeparates.rev {s : Schedule} (h : MSeparates s S) :
    MSeparates s S.rev := by
  intro r hr
  obtain ⟨a, x, hx, mp⟩ := h r.turn hr
  refine ⟨a, S.X.mirror x, hx, ?_, mp.lower, ?_, ?_⟩
  · change x ≤ shift 0 (- -s.K)
    rw [neg_neg]
    exact mp.upper
  · exact mp.swap.trans_eq (disp_swap_rev r.D x).symm
  · intro i
    exact (disp_rev (r.gate i) x).trans_le (mp.gate i)

end C02
end OAI.NumberTheory.BSD
end

namespace OAI.NumberTheory.BSD.C02.Fence

public theorem realized : API where
  deliver sep lift L := ⟨L.separate sep.rev, ⟨(L.relay.player lift.beacon.rev).binary⟩⟩

end OAI.NumberTheory.BSD.C02.Fence
