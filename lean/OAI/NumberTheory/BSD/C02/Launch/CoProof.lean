module

public import OAI.NumberTheory.BSD.C02.Launch.CoGraphsAPI
import OAI.NumberTheory.BSD.C02.Launch.Mirror
import OAI.NumberTheory.BSD.C02.Launch.Lift
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.Cat.Mat.Biproduct
import OAI.NumberTheory.BSD.Cat.Mat.ReindexCut
import OAI.NumberTheory.BSD.Cat.Mat.Scalars
import OAI.NumberTheory.BSD.C02.Launch.Badge
import OAI.NumberTheory.BSD.C03.Place.Spec
import OAI.NumberTheory.BSD.C02.Win.Matrix
import OAI.NumberTheory.BSD.Cat.CutProd
import OAI.NumberTheory.HeckeWeil.AR.Idempotent

noncomputable section

/-!
## Two-slot and four-slot arithmetic of a realization

Here we specialize the general array operations in `Launch` to
pair registers: interpret them on bundle binary products instead of
pi, spell out transpose and shear operations explicitly. Also spell
out tensor coherence with a system of power registers.
-/

namespace OAI.NumberTheory.BSD.C02.Launch
open HeckeWeil AR G Slots
open ShaFiniteness.Stage.Obj
open AC Graphs

section Metric
variable {F : Frame} {a b : F}

def gateMount (g : a ⟶ᵍ b) : Mount a b := ⟨_, F.unitor a ≫ᵍ g⟩

theorem gateMount_cut {W : Web F} [Lat W] [Conic W] [AllTight W]
    (g : a ⟶ᵍ b) (x : Obj (W a)) : (gateMount g).cut x = objAct g x :=
  ind_inj.mp (by simp [Mount.pt, gateMount])

variable [Copies F]

theorem ctrl_const (I : Slots) (g : a ⟶ᵍ b) :
    F.ctrl I (fun _ => g) = F.id _ ⊠ᵍ g := by
  apply F.faithful; intro ω
  rw [Frame.forall_pack]; intro x y
  obtain ⟨i,rfl⟩ := (F.write I ω).surjective x
  simp

theorem transpose_fuse (a : F) :
    transposeGate a ≫ᵍ Win.fuse two two a =
      Win.fuse two two a ≫ᵍ F.perm _ _ (Equiv.prodComm ..) ⊠ᵍ F.id a := by
  apply F.faithful; intro ω
  rw [Frame.forall_pack]; intro x
  rw [Frame.forall_pack]; intro y z
  obtain ⟨i,rfl⟩ := (F.write two ω).surjective x
  obtain ⟨j,rfl⟩ := (F.write two ω).surjective y
  simp [transposeGate, Win.fuse]
  rw [Copies.eval_fuse, Copies.eval_fuse, Copies.eval_perm]
  rfl

end Metric

variable {P : Type} {ν : P → ℝ} {S : Stage ν} {A : AC}

def split (B : Bool → A.Bundle) : Bundle.pi B ≅ᵦ B false ×ᵦ B true :=
  ((Bundle.eval B false).prod (Bundle.eval B true)).toIso
    (piBool (fun i => (B i).obj)).bijective

def curry {I J : Type} [Finite I] [Finite J] (B : I × J → A.Bundle) :
    Bundle.pi B ≅ᵦ Bundle.pi (fun i => Bundle.pi fun j => B (i,j)) :=
  (Bundle.Hom.pi (fun i => Bundle.Hom.pi (fun j => Bundle.eval B (i,j)))).toIso
    (piProd (fun ij => (B ij).obj)).bijective

variable [A.Tensor] {Λ : ℝ} (L : Launch S Λ A)

abbrev duoB (a) := L.B a ×ᵦ L.B a
abbrev quadB (a) := L.duoB a ×ᵦ L.duoB a

def duoIso (a) : L.arrB a two ≅ᵦ L.duoB a := split _

def quadIso (a) : L.arrB a (two.prod two) ≅ᵦ L.quadB a :=
  (curry _).trans ((Bundle.Iso.pi (fun _ => L.duoIso a)).trans (split _))

def duo (a : S.F) : Pixel S (pairReg a) (L.duoB a).fiber :=
  (L.arr a two).reindex (L.duoIso a).fiber

def quad (a : S.F) : Pixel S (pairReg (pairReg a)) (L.quadB a).fiber :=
  ((L.arr a _).pre (gateMount (Win.fuse two two a))).reindex (L.quadIso a).fiber

lemma duo_badge (a) : Badge Λ L.place (L.duoB a) (L.duo a) :=
  (L.badge_arr a two).reindex _

lemma quad_badge (a) : Badge Λ L.place (L.quadB a) (L.quad a) :=
  ((L.badge_arr a _).pre _).reindex _

lemma duo_def (a x) : L.duo a x = (L.duoIso a).fiber.hom.map (L.arr a two x) := rfl

lemma quad_def (a x) : L.quad a x =
    (L.quadIso a).fiber.hom.map (L.arr a _ (objAct (Win.fuse two two a) x)) := by
  simp [quad, gateMount_cut]

lemma duo_stack (a x) :
    L.duo a (objStack two x) = (L.gen a (x false)).prod (L.gen a (x true)) := by
  rw [duo_def, L.arr_stack]
  exact piBool_map_pi _

lemma quad_stack (a x) :
    L.quad a (objStack two x) = (L.duo a (x false)).prod (L.duo a (x true)) := by
  rw [quad_def, L.arr_block, ← Hom.comp_map]
  change ((piBool _).hom ∘ₒ (Iso.pi fun _ : Bool => (L.duoIso a).fiber).hom).map _ = _
  rw [Hom.comp_map, Iso.pi_map_pi, piBool_map_pi]
  rfl

variable {a b : S.F}

lemma duo_ctrl (g : two → (a ⟶ᵍ b)) (x) :
    L.duo b (objAct (S.F.ctrl two g) x) =
      ((L.gate (g false)).hom.prodMap (L.gate (g true)).hom).map (L.duo a x) := by
  rw [duo_def, L.arr_ctrl, duo_def, ← Hom.comp_map, ← Hom.comp_map]
  rfl

lemma duo_sndGate (g : a ⟶ᵍ a) (x) :
    L.duo a (objAct (sndGate g) x) =
      ((L.obj a).id.prodMap (L.gate g).hom).map (L.duo a x) := by
  rw [sndGate, L.duo_ctrl, ← L.gate_id]

section Ops
variable {G : ShaFiniteness.Stage}

def flipMid (X : G.Obj) : ((X ×ₒ X) ×ₒ (X ×ₒ X)).End :=
  ((fst .. ∘ₒ fst ..).prod (fst .. ∘ₒ snd ..)).prod
    ((snd .. ∘ₒ fst ..).prod (snd .. ∘ₒ snd ..))

def up (X : G.Obj) : (X ×ₒ X).End :=
  (fst .. - snd ..).prod (snd ..)

theorem up_apply (X : G.Obj) (p) : up X p = (p.1 - p.2, p.2) := rfl

theorem up_injective (X : G.Obj) : Function.Injective (up X) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  obtain ⟨h,rfl⟩ := Prod.mk.inj (show (a-b,b) = (c-d,d) from e)
  rw [sub_left_inj] at h
  rw [h]

end Ops

theorem quad_transpose (a x) :
    L.quad a (objAct (transposeGate a) x) =
      (flipMid (L.obj a)).map (L.quad a x) := by
  have e : objAct (Win.fuse two two a) (objAct (transposeGate a) x) =
      objAct (S.F.perm _ _ (Equiv.prodComm ..) ⊠ᵍ S.F.id a) (objAct (Win.fuse two two a) x) :=
    ind_inj.mp (by simp only [ind_objAct, ← Web.act_seq, transpose_fuse])
  rw [quad_def, e, L.arr_perm, quad_def, ← Hom.comp_map, ← Hom.comp_map]
  rfl

def Up (g : two.GLQ) : Prop :=
  ∀ x, g x false = x false - x true ∧ g x true = x true

lemma Up.act {g : two.GLQ} (h : Up g) {V : Type*} [AddCommGroup V] [Module ℚ V]
    (x : two → V) :
    Win.act V (Win.mat two g) x false = x false - x true ∧
      Win.act V (Win.mat two g) x true = x true := by
  constructor <;> apply Win.dual_ext <;> intro f
  · rw [Win.act_mat_dual, (h _).1, map_sub]
  · rw [Win.act_mat_dual, (h _).2]

section Shear

variable [A.G.Rational] {g : two.GLQ}

theorem duo_mix (h : Up g) (a x) :
    L.duo a (objMix two g x) = (up (L.obj a)).map (L.duo a x) := by
  rw [duo_def, L.arr_mix, duo_def, ← Hom.comp_map, ← Hom.comp_map]
  congr 1
  apply Hom.ext
  intro y
  let := A.G.rat.pointModule (L.obj a)
  have e (i) : (L.obj a).matrix (A.G.rat.map _) (Win.mat two g) y i =
      Win.act _ (Win.mat two g) y i := matrix_apply ..
  exact Prod.ext ((e _).trans (h.act y).1) ((e _).trans (h.act y).2)

theorem quad_mix [Windows S.X] (h : Up g) (a x) :
    L.quad a (objMix two g x) = (up ((L.obj a) ×ₒ (L.obj a))).map (L.quad a x) := by
  have e : objAct (Win.fuse two two a) (objMix two g x) = objMix (two.prod two)
      (Win.outer two two g) (objAct (Win.fuse two two a) x) :=
    ind_inj.mp (by simp only [ind_objAct, ind_objMix, Windows.mix_fuse])
  rw [quad_def, e, L.arr_mix, quad_def, ← Hom.comp_map, ← Hom.comp_map]
  congr 1
  apply Hom.ext; intro y
  let := A.G.rat.pointModule (L.obj a)
  let f := (L.obj a).matrix (A.G.rat.map _) (Win.mat _ (Win.outer two two g))
  have hf (i j) : f y (i,j) =
      Win.act _ (Win.mat two g) (fun k => y (k,j)) i := by
    rw [← Win.act_mat_outer]
    exact matrix_apply ..
  have hf₁ j : f y (false,j) = y (false,j) - y (true,j) :=
    (hf ..).trans (h.act _).1
  have hf₂ j : f y (true,j) = y (true,j) := (hf ..).trans (h.act _).2
  exact Prod.ext (Prod.ext (hf₁ _) (hf₁ _)) (Prod.ext (hf₂ _) (hf₂ _))

end Shear

variable (r : Regs S.F) {i j k : ℕ}

def regUnit : L.B (r.reg 0) ≅ᵦ A.unit :=
  (L.gateIso r.unit).symm.trans L.unitIso

def regSplit (e : i + j = k) :
    L.B (r.reg k) ≅ᵦ L.B (r.reg i) ⊗ᵦ L.B (r.reg j) :=
  (L.gateIso (r.merge e)).symm.trans (L.tensIso _ _)

lemma regUnit_gate :
    (L.regUnit r).fiber.hom ∘ₒ (L.gate r.unit).hom = L.unit.hom := by
  change (L.unit.hom ∘ₒ (L.gate r.unit).symm.hom) ∘ₒ _ = _
  simp [Hom.assoc]

lemma regSplit_merge (e : i + j = k) :
    (L.regSplit r e).fiber.hom ∘ₒ (L.gate (r.merge e)).hom =
      (L.tens (r.reg i) (r.reg j)).hom := by
  change ((L.tens (r.reg i) (r.reg j)).hom ∘ₒ (L.gate (r.merge e)).symm.hom) ∘ₒ _ = _
  simp [Hom.assoc]

lemma regSplit_push (e : i + j = k) (f : a ⟶ᵍ r.reg i) (g : b ⟶ᵍ r.reg j) :
    (L.regSplit r e).fiber.hom ∘ₒ (L.gate (f ⊠ᵍ g ≫ᵍ r.merge e)).hom =
      (L.gate f).hom ⊗ₕ (L.gate g).hom ∘ₒ (L.tens a b).hom := by
  rw [L.gate_seq, ← Hom.assoc, regSplit_merge, L.naturality]

theorem regSplit_right (i) :
    (L.obj (r.reg i)).id =
      (unitRight _).hom ∘ₒ (L.obj (r.reg i)).id ⊗ₕ (L.regUnit r).fiber.hom ∘ₒ
        (L.regSplit r (Nat.add_zero i)).fiber.hom := by
  apply (Hom.cancel_right (L.gate (S.F.unitor (r.reg i))).surjective).mp
  rw [Hom.id_comp, ← r.merge_unit,
    Hom.assoc, Hom.assoc, regSplit_push, Hom.tens_comp_tens_assoc,
    regUnit_gate, L.gate_id, Hom.id_comp, r.merge_unit]
  exact L.unitor _

theorem regSplit_assoc {ij jk ijk}
    (e₁ : i + j = ij) (e₂ : ij + k = ijk)
    (e₃ : j + k = jk) (e₄ : i + jk = ijk) :
    (L.obj (r.reg i)).id ⊗ₕ (L.regSplit r e₃).fiber.hom ∘ₒ (L.regSplit r e₄).fiber.hom =
      (assoc _ _ _).hom ∘ₒ (L.regSplit r e₁).fiber.hom ⊗ₕ (L.obj (r.reg k)).id ∘ₒ
        (L.regSplit r e₂).fiber.hom := by
  apply (Hom.cancel_right
    (L.gate (r.merge e₁ ⊠ᵍ S.F.id _ ≫ᵍ r.merge e₂)).surjective).mp
  conv_lhs =>
    rw [r.merge_assoc e₁ e₂ e₃ e₄, L.gate_seq, ← Hom.assoc]
    arg 1
    rw [Hom.assoc, regSplit_push]
  rw [Hom.assoc (assoc ..).hom, Hom.assoc (_ ⊗ₕ (L.obj (r.reg k)).id), regSplit_push]
  simp only [Hom.assoc, Hom.tens_comp_tens_assoc, regSplit_merge,
    L.gate_id, Hom.id_comp]
  exact L.assoc ..

theorem regSplit_swap (e : i + j = k) (e' : j + i = k) :
    (L.regSplit r e').fiber.hom ∘ₒ (L.gate (r.swapGate e e')).hom =
      (braid _ _).hom ∘ₒ (L.regSplit r e).fiber.hom := by
  apply (Hom.cancel_right (L.gate (r.merge e)).surjective).mp
  rw [Hom.assoc, ← L.gate_seq, Regs.swapGate,
    ← Frame.seq_seq, Frame.seq_inv, Frame.id_seq, L.gate_seq,
    ← Hom.assoc, regSplit_merge,
    Hom.assoc (braid ..).hom, regSplit_merge]
  exact L.swap ..

theorem swapGate_cancel (e : i + j = k) (e' : j + i = k) :
    (L.gate (r.swapGate e' e)).hom ∘ₒ (L.gate (r.swapGate e e')).hom =
      (L.obj (r.reg k)).id := by
  have h : r.swapGate e' e = (r.swapGate e e')⁻¹ᵍ := by
    simp [Regs.swapGate, Frame.seq_seq]
  rw [← L.gate_seq, h, Frame.seq_inv, L.gate_id]

lemma regSplit_symm (e : i + j = k) :
    (L.regSplit r e).fiber.symm.hom =
      (L.gate (r.merge e)).hom ∘ₒ (L.tens _ _).symm.hom := by
  apply (Hom.cancel_right (L.tens (r.reg i) (r.reg j)).surjective).mp
  conv_lhs => rw [← regSplit_merge (L := L) r e, ← Hom.assoc]
  conv_rhs => rw [Hom.assoc]
  simp

theorem duo_cylinder (e : i + j = k) (x) :
    L.duo (r.reg k) (objAct (r.cylGate e) (cylR x (r.reg j))) =
      (Mirror.distR (L.regSplit r e).fiber).map (L.duo (r.reg i) x ⊗ₛ ⊤) := by
  have f : objAct (r.cylGate e) (cylR x (r.reg j)) =
      objAct (S.F.ctrl two (fun _ => r.merge e))
        (objAct (S.F.assoc _ _ _) (cylR x (r.reg j))) :=
    ind_inj.mp (by simp [Regs.cylGate, ctrl_const])
  have t : L.duo (r.reg i) x ⊗ₛ (⊤ : (L.obj (r.reg j)).Cut) =
      ((L.duoIso (r.reg i)).fiber.hom ⊗ₕ (L.obj (r.reg j)).id).map
        (L.arr _ two x ⊗ₛ ⊤) := by rw [Hom.map_tens, Hom.id_map, duo_def]
  rw [f, duo_ctrl, duo_def, L.arr_cylR, t]
  simp only [← Hom.comp_map]
  congr 1
  rw [Mirror.distR, Hom.prod_comp]
  simp only [Hom.assoc, Hom.tens_comp_tens, Hom.id_comp, regSplit_symm]
  rfl

end OAI.NumberTheory.BSD.C02.Launch

/-! ## Reversal -/

namespace OAI.NumberTheory.BSD.C02
open HeckeWeil AR G Slots
open ShaFiniteness.Stage.Obj
open Filter
open scoped Topology
open AC Graphs

variable {A : AC} [A.Tensor]

section General
variable {P : Type} {ν : P → ℝ} {S : Stage ν} {Λ : ℝ} {a : S.F}

namespace Launch.Badge

lemma spec_eq {place : P → A.Place} {B : A.Bundle} {p : Pixel S a B.fiber}
    (b : Badge Λ place B p) {v : P} {t : ℝ} (ht : 0 ≤ t)
    {x y : Obj (S.X a)} (h : S.R v (dil t (ind x)) = S.R v (dil t (ind y))) :
    (place v).spec (Λ * t) B (p x) = (place v).spec (Λ * t) B (p y) := by
  have key z := b.dlen_inf_spec v ht z z
  simp only [inf_idem] at key
  apply le_antisymm
  · rw [← inf_eq_left]
    apply (place v).red_eq_of_dlen inf_le_left
    rw [b.dlen_inf_spec v ht, key, h, inf_idem]
  · rw [← inf_eq_left]
    apply (place v).red_eq_of_dlen inf_le_left
    rw [b.dlen_inf_spec v ht, key, h, inf_idem]

end Launch.Badge

variable [Windowed S.toBare]

namespace Pixel
variable {G : ShaFiniteness.Stage} {X : G.Obj} (p : Pixel S.rev a X)

/-- Read a point as a cut in reverse. -/
def read (x : S.X a) : X.Cut :=
  p (S.revObj a (OrderDual.toDual (AR.cut x 1)))

lemma read_anti : Antitone p.read :=
  fun _ _ h => p.mono ((S.revObj a).monotone (cut_mono h 1))

lemma read_zero : p.read 0 = ⊤ := by simp [read, cut_zero, not_le.mpr zero_lt_one]

lemma read_anchor : p.read (anchor 1) = ⊥ := by simp [read, cut_anchor]

lemma read_inf (x y) : p.read (x ⊓ y) = p.read x ⊔ p.read y := by
  simp [read, cut_inf, map_sup]
lemma read_sup (x y) : p.read (x ⊔ y) = p.read x ⊓ p.read y := by
  simp [read, cut_sup, map_inf]

lemma len_read {x} (hx : IsInd x) : len (p.read x) = X.vol * (1 - len x) := by
  rw [read, len_cut, S.len_revObj, ← len_ind, ind_cut_one hx]

end Pixel

namespace Launch

variable {place : P → A.Place} {B : A.Bundle} {p : Pixel S.rev a B.fiber}

lemma Badge.read_deg (b : Badge Λ place B p) (hΛ : 0 < Λ)
    {x} (hx : IsInd x) {c : ℝ} (h : S.h x ≤ ↑(Λ⁻¹ * c / B.rank)) :
    ↑(-c) ≤ B.deg (p.read x) := by
  rw [show c = Λ * B.rank * (Λ⁻¹ * c / B.rank) by
        have hr : 0 < B.rank := p.pos; field_simp]
  apply b.le_deg hΛ
  rwa [S.h_revObj, ind_cut_one hx]

lemma Badge.read_spec (b : Badge Λ place B p) (hΛ : 0 < Λ)
    {x y} (hx : IsInd x) (hy : IsInd y) {v : P} {t : ℝ} (ht : 0 < t)
    (h : S.R v (dil (Λ⁻¹ * t) x) = S.R v (dil (Λ⁻¹ * t) y)) :
    (place v).spec t B (p.read x) = (place v).spec t B (p.read y) := by
  rw [show t = Λ * (Λ⁻¹ * t) by field_simp]
  have ht' : 0 ≤ Λ⁻¹ * t := by positivity
  apply b.spec_eq ht'
  rw [S.spec_revObj _ ht', S.spec_revObj _ ht', ind_cut_one hx, ind_cut_one hy, h]

variable (L : Launch S.rev Λ A)

lemma quad_read_stack (x y) :
    (L.quad a).read (x ⊕ᵍ y) =
      ((L.duo a).read x).prod ((L.duo a).read y) := by
  erw [Pixel.read, pairStack, cut_stack, S.revObj_stack, L.quad_stack]
  rfl

lemma duo_read_stack (x y) :
    (L.duo a).read (x ⊕ᵍ y) =
      ((L.gen a).read x).prod ((L.gen a).read y) := by
  erw [Pixel.read, pairStack, cut_stack, S.revObj_stack, L.duo_stack]
  rfl

lemma duo_fst (a) :
    (L.duo a).read (anchor 1 ⊕ᵍ 0) = (fst ..).ker := by
  rw [duo_read_stack, Pixel.read_anchor, Pixel.read_zero]
  exact (Cut.fst_comap ..).symm

lemma duo_snd (a) :
    (L.duo a).read (0 ⊕ᵍ anchor 1) = (snd ..).ker := by
  rw [duo_read_stack, Pixel.read_anchor, Pixel.read_zero]
  exact (Cut.snd_comap ..).symm

omit [Windowed S.toBare] in
lemma ind_fst (a : S.F) : IsInd (anchor 1 ⊕ᵍ 0 : S.X (pairReg a)) := by
  let x := objStack two (A := a) (W := S.X) (fun | false => ⊤ | true => ⊥)
  have e : ind x = (anchor 1 ⊕ᵍ 0) := by
    rw [ind_objStack, pairStack]
    congr 1
    funext i; cases i
    · exact ind_top
    · exact ind_bot
  rw [← e]
  exact isInd_ind x

lemma of_map {G : ShaFiniteness.Stage} {X Y : G.Obj} {f : X ⟶ₒ Y} (hf : Function.Injective f)
    {U : X.Cut} {x} (h : f x ∈ f.map U) : x ∈ U := by
  obtain ⟨y,hy,e⟩ := Hom.mem_map.mp h
  exact hf e ▸ hy

lemma of_transpose {x y z} (h : transposeGate a ▷ᵍ x ≤ y ⊕ᵍ z)
    {i j k l} (hy : (i,k) ∈ (L.duo a).read y)
    (hz : (j,l) ∈ (L.duo a).read z) :
    ((i,j),(k,l)) ∈ (L.quad a).read x := by
  have hf : Function.Injective (flipMid (L.obj a)) :=
    fun _ _ e => congrArg (flipMid (L.obj a)) e
  apply of_map hf
  have w := (L.quad a).read_anti h
  rw [quad_read_stack, show (L.quad a).read (transposeGate a ▷ᵍ x) =
    (flipMid _).map ((L.quad a).read x) by
      erw [Pixel.read, cut_act, S.revObj_act, quad_transpose]; rfl] at w
  exact w ⟨hy,hz⟩

variable [A.G.Rational]

open Win in
lemma up_back : Up (contra two boolShear) := by
  intro x
  rw [← act_rat_mat two, mat_contra, act_apply, act_apply]
  rw [Fintype.sum_bool, Fintype.sum_bool]
  simp [mat_apply, boolShear, Slots.only, sub_eq_add_neg, add_comm]

lemma duo_diag (x : L.obj a) :
    (-x, x) ∈ (L.duo a).read (shear (anchor 1) 0) := by
  erw [Pixel.read, shear, cut_mix, S.revObj_mix, duo_mix L up_back]
  change (-x, x) ∈ (up (L.obj a)).map ((L.duo a).read (anchor 1 ⊕ᵍ 0))
  rw [duo_fst]
  apply Hom.mem_map.mpr
  exact ⟨(0,x), Hom.mem_ker.mpr rfl, by rw [up_apply, zero_sub]⟩

lemma of_mix {x z} (h : mix two boolShear x ≤ anchor 1 ⊕ᵍ z)
    {p} (hz : p ∈ (L.duo a).read z) :
    (p,p) ∈ (L.quad a).read x := by
  apply of_map (up_injective _)
  rw [up_apply, sub_self]
  have w := (L.quad a).read_anti h
  rw [quad_read_stack, show (L.quad a).read (mix two boolShear x) =
    (up _).map ((L.quad a).read x) by
      erw [Pixel.read, cut_mix, S.revObj_mix, L.quad_mix up_back]
      rfl] at w
  exact w ⟨(show 0 ∈ (L.duo a).read (anchor 1) from zero_mem _), hz⟩

end Launch
end General

namespace Launch
variable {F : NF} {i j k : ℕ}

open scoped Kronecker

lemma isCyl_transpose (e : i + j = k) (M : Sq F i) :
    IsCyl e M.transpose (M.tens e 1).transpose := by
  intro d
  rw [Sq.transpose_apply, Sq.tens_apply, Sq.transpose_apply, Sq.one_apply]
  conv_rhs => rw [← Matrix.transpose_one]
  rfl

lemma deeper_transpose {M : Sq F 0} {p t} (h : M.Deeper p t) :
    M.transpose.Deeper p t := by
  obtain ⟨s,hs,h⟩ := h
  exact ⟨s,hs,h.mono (fun _ hd a c => hd c a)⟩

variable {S : Stage F.wt} [Windowed S.toBare] {Λ : ℝ}
variable (L : Launch S.rev Λ A) (D : GraphData F Set.univ S Λ⁻¹)

lemma rank_duo (a) : (L.duoB a).rank = 2 := by simp [duoB, L.rank]; norm_num
lemma rank_quad (a) : (L.quadB a).rank = 4 := by simp [quadB, L.rank_duo]; norm_num

def cog (M : Sq F j) :=
  (L.duo (D.r.reg j)).read (D.graph M.transpose)

def cof (M N : Sq F j) :=
  (L.quad (D.r.reg j)).read (D.fork M.transpose N.transpose)

lemma cog_sup (M : Sq F j) : L.cog D M ⊔ (snd ..).ker = ⊤ := by
  rw [cog, ← L.duo_snd (D.r.reg j), ← Pixel.read_inf, D.graph_inf, Pixel.read_zero]

lemma vol_duo (a) : (L.duoB a).fiber.vol = 2 := L.rank_duo a
lemma vol_quad (a) : (L.quadB a).fiber.vol = 4 := L.rank_quad a

lemma cog_len (M : Sq F j) : len (L.cog D M) = 1 := by
  rw [cog, Pixel.len_read _ (D.graph_ind _), D.graph_len, L.vol_duo]
  norm_num

lemma cog_deg {M : Sq F j} {b} (h : Growth M b) :
    ↑(-b) ≤ (L.duoB (D.r.reg j)).deg (L.cog D M) := by
  apply (L.duo_badge _).read_deg L.pos (D.graph_ind _)
  rw [L.rank_duo]
  exact D.graph_h h.transpose

lemma cog_rank (M : Sq F j) :
    Tendsto M.rank D.U (𝓝 (1 - len (L.cog D M ⊓ (fst ..).ker))) := by
  have e : M.rank = M.transpose.rank := by
    funext d
    simp [Sq.rank]
  rw [e, cog, ← L.duo_fst (D.r.reg j), ← Pixel.read_sup,
    Pixel.len_read _ ((D.graph_ind _).sup (ind_fst _)), L.vol_duo]
  rw [show ∀ x : ℝ, 1 - 2 * (1-x) = 2*x - 1 by intro x; ring]
  exact D.rank M.transpose

lemma cog_depth {M : Sq F 0} {p t} (ht : 0 < t) (h : M.Deeper p t) :
    (L.place p).spec t (L.duoB (D.r.reg 0)) (L.cog D M) =
      (L.place p).spec t (L.duoB (D.r.reg 0)) (fst ..).ker := by
  rw [← L.duo_fst (D.r.reg 0)]
  exact (L.duo_badge _).read_spec L.pos (D.graph_ind _) (ind_fst _) ht
    (D.depth (Set.mem_univ p) ht (deeper_transpose h))

lemma cog_cylinder (e : i + j = k) (M : Sq F i) :
    L.cog D (M.tens e 1) =
      (Mirror.distR (L.regSplit D.r e).fiber).map (L.cog D M ⊗ₛ ⊤) := by
  rw [cog, D.cylinder (isCyl_transpose e M), Pixel.read, cut_act, cut_ten_zero,
    S.revObj_act, S.revObj_cylR]
  exact L.duo_cylinder D.r e _

lemma cof_len (M N : Sq F j) : len (L.cof D M N) = 3 := by
  rw [cof, Pixel.len_read _ (D.fork_ind ..), D.fork_len, L.vol_quad]
  norm_num

lemma cof_deg {M N : Sq F j} {b} (h : Growth M b) (g : Growth N b) :
    ↑(-b) ≤ (L.quadB (D.r.reg j)).deg (L.cof D M N) := by
  apply (L.quad_badge _).read_deg L.pos (D.fork_ind ..)
  rw [L.rank_quad]
  exact D.fork_h h.transpose g.transpose

lemma cof_graph (M N : Sq F j) : (L.cog D M).prod (L.cog D N) ≤ L.cof D M N := by
  rw [cog, cog, ← quad_read_stack]
  exact Pixel.read_anti _ (D.fork_graph ..)

lemma cof_mul (M P : Sq F j) {x y} (h : (x,y) ∈ L.cog D P) :
    ((0,x),(0,y)) ∈ L.cof D M (M*P) := by
  have e (d) : (M*P).transpose d = P.transpose d * M.transpose d := by simp
  exact L.of_transpose (D.fork_mul e) (zero_mem _) h

variable [A.G.Rational]

lemma cof_diag (M N : Sq F j) (x : L.obj (D.r.reg j)) :
    ((x,0),(-x,0)) ∈ L.cof D M N := by
  have q := L.duo_diag (-x)
  rw [neg_neg] at q
  exact L.of_transpose (D.fork_diag ..) q (zero_mem _)

lemma cof_add (M N P : Sq F j) (he : M + N = P + P)
    {x y} (h : (x,y) ∈ L.cog D P) :
    ((x,y),(x,y)) ∈ L.cof D M N := by
  have e (d) : M.transpose d + N.transpose d = P.transpose d + P.transpose d :=
    congrArg (fun Z : Sq F j => Z.transpose d) he
  exact L.of_mix (D.fork_add e) h

lemma cog_braid (e : i + j = k) (e' : j + i = k) (x : L.obj (D.r.reg k)) :
    (-(L.gate (D.r.swapGate e e')).hom x, x) ∈ L.cog D (Sq.braid F e e') := by
  rw [cog, Sq.transpose_braid, D.swap (Sq.braid_def F e' e), Pixel.read,
    cut_act, S.revObj_act, duo_sndGate]
  apply Hom.mem_map.mpr
  exact ⟨_, L.duo_diag ((L.gate (D.r.swapGate e e')).hom x),
    Prod.ext rfl (DFunLike.congr_fun (L.swapGate_cancel D.r e e') x)⟩

def mirror : Mirror F L.place where
  weight := L.weight
  coprime := L.coprime
  U := D.U
  large := D.large
  B j := L.B (D.r.reg j)
  neutral j := (L.badge (D.r.reg j)).neutral
  rank j := L.rank (D.r.reg j)
  unitIso := L.regUnit D.r
  tensIso := L.regSplit D.r
  assoc := L.regSplit_assoc D.r
  unitRight := L.regSplit_right D.r
  graph := L.cog D
  graph_len := L.cog_len D
  graph_sup := L.cog_sup D
  graph_deg := L.cog_deg D
  graph_rank := L.cog_rank D
  depth := L.cog_depth D
  cylinder := L.cog_cylinder D
  braid e e' := ⟨_, L.regSplit_swap D.r e e', L.cog_braid D e e'⟩
  fork := L.cof D
  fork_len := L.cof_len D
  fork_deg := L.cof_deg D
  fork_graph := L.cof_graph D
  fork_diag := L.cof_diag D
  fork_mul := L.cof_mul D
  fork_add := L.cof_add D

end Launch

public theorem coGraphsAPI : CoGraphsAPI where
  make F _ _ _ _ _ _ L h := by
    obtain ⟨D⟩ := h _ (inv_pos_of_pos L.pos)
    exact ⟨(L.mirror D).coGraphs⟩

end OAI.NumberTheory.BSD.C02
