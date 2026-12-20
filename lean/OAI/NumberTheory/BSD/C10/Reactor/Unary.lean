module
public import OAI.NumberTheory.BSD.C10.Reactor.Reactor
public import OAI.NumberTheory.BSD.C10.Reactor.CubeAPI
public import OAI.NumberTheory.BSD.Cat.Neutral.Closure
import OAI.NumberTheory.BSD.C10.Reactor.Coat
import OAI.NumberTheory.BSD.C10.Reactor.FormTransport
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.C03.Form.Sub
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.C08.Slot.Action
import OAI.NumberTheory.BSD.Cat.Direct.Basic
import OAI.NumberTheory.BSD.Cat.Direct.Blocks
import OAI.NumberTheory.BSD.Cat.Mat.ReindexCut
import OAI.NumberTheory.BSD.C09.Chart.ProdXfer
import OAI.NumberTheory.BSD.C10.Scan.Blocks
import OAI.NumberTheory.BSD.Prob.Crop.Subquot
import OAI.NumberTheory.BSD.Prob.Degree.Law

/-!
# Reactor to profile laws: coefficient arrows, braids and direct sums

Balanced families both in the horizontal realization and vertically,
for a fixed site type and probe.
-/

/-! ## Balanced families of degrees

Auxiliary to chart, degree and spectrum compatibility for cubes.
A direct splitting along coefficient arrows gives regular, degree-zero blocks.
This implies additivity of degrees and slope laws on split intervals via
block grading.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj
namespace OAI.NumberTheory.BSD.C10

variable {C M : Stage} [M.Full] (F : AddFun C M)

/-- Degrees respecting arrows of C and zero on whole objects. -/
structure Balanced (D : (X : C.Obj) → Degree (F.obj X).Cut) : Prop where
  top (X) : (D X).d ⊤ = 0
  reg_map {X Y} (u : X ⟶ₒ Y) {a} : (D X).reg a → (D Y).reg ((F.map u).map a)
  d_map {X Y} (u : X ⟶ₒ Y) (hu : Function.Injective (F.map u)) {a} (ha : (D X).reg a) :
    (D Y).d ((F.map u).map a) = (D X).d a

namespace Balanced
variable {F} {D : (X : C.Obj) → Degree (F.obj X).Cut} (h : Balanced F D)
include h

section
variable {X Y : C.Obj} {u : X ⟶ₒ Y} {v : Y ⟶ₒ X}

private theorem crops_of_split (e : v ∘ₒ u = X.id) :
    (D Y).Crops (F.map u).map (D X) 0 := by
  have eq : F.map v ∘ₒ F.map u = (F.obj X).id := by rw [← F.map_comp, e, F.map_id]
  have hi : Function.Injective (F.map u) := by
    intro x y eq'
    simpa only [← Hom.comp_apply, eq] using! congrArg (F.map v) eq'
  refine ⟨Folio.map hi, ?_, ?_⟩
  · intro a
    refine ⟨fun ha => ?_, h.reg_map u⟩
    have hava := h.reg_map v ha
    rwa [← Hom.comp_map, eq, Hom.id_map] at hava
  · intro a ha
    simp [h.d_map u hi ha]

private theorem extd_of_split (e : v ∘ₒ u = X.id) (a) :
    (D Y).extd ((F.map u).map a) = (D X).extd a := by
  have hc := h.crops_of_split e
  by_cases ha : (D X).reg a
  · rw [Degree.extd_eq _ (hc.reg ha), Degree.extd_eq _ ha, hc.d_eq ha]
    simp
  · rw [Degree.extd_not _ (hc.reg_iff.not.mpr ha), Degree.extd_not _ ha]
end

section
variable {X : C.Obj} {ι : Type} {Y : ι → C.Obj}

theorem reg_direct [Finite ι] (s : Direct X Y) (a) :
    (D X).reg ((s.map F).cut a) ↔ ∀ i, (D (Y i)).reg (a i) := by
  constructor
  · intro ha i
    rw [← (s.map F).map_proj_cut a i]
    exact h.reg_map (s.proj i) ha
  · intro ha
    cases nonempty_fintype ι
    rw [← (s.map F).split_cut a]
    refine Degree.SplitsBlocks.reg_iSup (fun i => ?_)
    rw [Direct.block_inf_cut]
    exact h.reg_map (s.inj i) (ha i)

variable [Fintype ι] (s : Direct X Y)

private theorem splits : (D X).SplitsBlocks (s.map F).blocks := by
  have hb (i) : (s.map F).blocks.block i = (F.map (s.inj i)).map ⊤ := by
    rw [Direct.blocks_block, Direct.inj_map, Hom.map_top]
  constructor
  · intro i
    rw [hb]
    exact h.reg_map _ (D _).reg_top
  · rw [h.top]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [hb, h.d_map _ ((s.map F).injective_inj i) (D _).reg_top, h.top]

variable {a b : ∀ i, (F.obj (Y i)).Cut}
  (ha : ∀ i, (D (Y i)).reg (a i))

include ha

theorem d_direct :
    (D X).d ((s.map F).cut a) = ∑ i, (D (Y i)).d (a i) := by
  rw [(h.splits s).d_split ((h.reg_direct s a).mpr ha) (Direct.split_cut ..)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Direct.block_inf_cut]
  exact h.d_map _ ((s.map F).injective_inj i) (ha i)

theorem lawBetween_direct (hle : a ≤ b) (hb : ∀ i, (D (Y i)).reg (b i))
    (hc : ∀ i, (D (Y i)).Closed) :
    (D X).lawBetween ((s.map F).cut a) ((s.map F).cut b) =
      ∑ i, (D (Y i)).lawBetween (a i) (b i) := by
  apply Degree.lawBetween_eq_of_call
  funext t
  rw [Law.call_sum, (h.splits s).callBetween_eq_sum
    ((h.reg_direct s a).mpr ha) ((s.map F).cut_mono hle)
    (Direct.split_cut ..) (Direct.split_cut ..)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Direct.block_inf_cut, Direct.block_inf_cut,
    (hc i).call_lawBetween (ha i) (hle i) (hb i)]
  simpa using! (h.crops_of_split (s.same i)).callBetween (ha i) (b i) t

end

end Balanced

abbrev additivePalette : BSD.Palette M where
  Expr := C.Obj
  obj := F.obj
  pair X Y := X ×ₒ Y
  pairIso := F.prodIso

namespace Balanced
variable {F} {D : (X : C.Obj) → Degree (F.obj X).Cut} (h : Balanced F D)

omit [M.Full] in
private theorem pairCut_eq_direct (Y : Bool → C.Obj) (a : ∀ i, (F.obj (Y i)).Cut) :
    (additivePalette F).pairCut (Y false) (Y true) (a false) (a true) =
      ((Direct.ofIso (piBool Y).symm).map F).cut a := by
  let s := Direct.ofIso (piBool Y).symm
  have e₁ : s.proj false = fst .. := by
    exact Hom.ext fun x =>
      congrArg Prod.fst ((piBool Y).apply_symm_apply x)
  have e₂ : s.proj true = snd .. := by
    exact Hom.ext fun x =>
      congrArg Prod.snd ((piBool Y).apply_symm_apply x)
  change (F.prodIso _ _).symm.cut _ = (s.map F).cut a
  ext x
  rw [Iso.mem_cut, Iso.symm_symm, Cut.mem_prod, Direct.mem_cut, Bool.forall_bool]
  rw [Direct.proj_map, Direct.proj_map, e₁, e₂]
  rfl

include h in
private theorem pair_add (Y : Bool → C.Obj) (a : ∀ i, (F.obj (Y i)).Cut) :
    (D (Y false ×ₒ Y true)).extd
        ((additivePalette F).pairCut (Y false) (Y true) (a false) (a true)) =
      (D _).extd (a false) + (D _).extd (a true) := by
  rw [pairCut_eq_direct]
  by_cases ha : ∀ i, (D (Y i)).reg (a i)
  · rw [Degree.extd_eq _ ((h.reg_direct _ _).mpr ha),
      Degree.extd_eq _ (ha false), Degree.extd_eq _ (ha true), h.d_direct _ ha,
      Fintype.sum_bool, WithBot.coe_add, add_comm]
  · rw [Degree.extd_not _ ((h.reg_direct _ _).not.mpr ha)]
    rw [Bool.forall_bool] at ha
    exact (not_ne_iff.mp (by rwa [WithBot.add_ne_bot, Degree.extd_ne_bot,
      Degree.extd_ne_bot])).symm

omit [M.Full] in
private theorem swap (X Y : C.Obj) :
    (additivePalette F).swapIso X Y = F.mapIso (X.prodComm Y) := by
  apply Iso.ext
  intro p
  have e := ((F.root X).rel_prodComm (F.root Y)).hom.apply p
  change (F.prodIso Y X).symm (prodComm _ _ (F.prodIso X Y p)) = _
  apply (F.prodIso Y X).injective
  rw [Iso.apply_symm_apply]
  exact e.symm

omit [M.Full] in
private theorem assoc (X Y Z : C.Obj) :
    (additivePalette F).assocIso X Y Z = F.mapIso (X.prodAssoc Y Z) := by
  apply Iso.ext
  intro p
  let w := F.prodIso X (Y ×ₒ Z)
  let r := F.prodIso Y Z
  let a := prodAssoc (F.obj X) (F.obj Y) (F.obj Z)
    ((((F.root X).prod (F.root Y)).prod (F.root Z)).iso p)
  let b := w (F.mapIso (X.prodAssoc Y Z) p)
  have e : a = (b.1, r b.2) :=
    (((F.root X).rel_prodAssoc (F.root Y) (F.root Z)).hom.apply p).symm
  apply w.injective
  change w (w.symm (a.1, r.symm a.2)) = b
  rw [Iso.apply_symm_apply, e, Iso.symm_apply_apply]
  rfl

omit [M.Full] in
private theorem graph {X Y : C.Obj} (f : X ⟶ₒ Y) :
    (additivePalette F).graph X Y (F.map f) = (F.map (X.id.prod f)).map ⊤ := by
  let g := F.map (X.id.prod f)
  let p := F.prodIso X Y
  have e (x) : p (g.toAdd x) = (x, F.map f x) :=
    ((F.root X).rel_id.prod (F.root_rel_map f)).apply x
  change p.symm.cut _ = g.map ⊤
  ext y
  rw [Iso.mem_cut, Iso.symm_symm, Hom.mem_graph]
  constructor
  · intro h
    refine ⟨(p y).1, by simp, p.injective ?_⟩
    rw [e, h]
    rfl
  · rintro ⟨x, _, rfl⟩
    rw [e]

include h

theorem exists_chart :
    ∃ c : Chart (additivePalette F), (∀ X, c.d X = D X) ∧
      ∀ X Y : C.Obj, ∀ f : X ⟶ₒ Y, c.Integral X Y (F.map f) := by
  have hi (X Y : C.Obj) (f : X ⟶ₒ Y) :
      (D (X ×ₒ Y)).extd ((additivePalette F).graph X Y (F.map f)) = (D X).extd ⊤ := by
    rw [graph]
    exact h.extd_of_split (v := X.fst Y) rfl ⊤
  refine ⟨⟨D, ?_, ?_, ?_, ?_⟩, fun _ => rfl, hi⟩
  · intro (X : C.Obj) (Y : C.Obj) U V
    let Z := Bool.rec (motive := fun _ => C.Obj) X Y
    exact h.pair_add Z (Bool.rec (motive := fun i => (F.obj (Z i)).Cut) U V)
  · intro (X : C.Obj)
    simpa only [F.map_id] using hi X X X.id
  · intro X Y U
    rw [swap]
    exact h.extd_of_split (Iso.symm_hom_comp _) U
  · intro X Y Z U
    rw [assoc]
    exact h.extd_of_split (Iso.symm_hom_comp _) U

end Balanced
end OAI.NumberTheory.BSD.C10

public section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj
namespace OAI.NumberTheory.BSD.C10.Carrier.Reactor.Works
open AC.Form

variable {L M : Stage} [L.Tensor] [M.Tensor] [M.Full]
  {P : Carrier L M} {π : P.Profile} {A : AC} [A.Tensor]
  {f : AddFun M A.G} [f.Monoidal] {R : P.Reactor f}
  (h : R.Works π) (O : P.Ops)
  {I J : Idx} [Nonempty I] [Nonempty J] {E T : L.Obj}
include h

theorem coat_reg (x : QCol I) {U} (hu : (π.D I E).reg U) :
    (R.coat I E x).D.reg (f.cut U) :=
  ((h.horizontal I E x).agree U hu).1

theorem coat_d (x : QCol I) {U} (hu : (π.D I E).reg U) :
    (R.coat I E x).D.d (f.cut U) = ((π.D I E).d U).eval x :=
  ((h.horizontal I E x).agree U hu).2.trans (QDegree.d_probe ..)

theorem spectrum_eq (x : QCol I) {a b} (ha : (π.D I E).reg a)
    (hab : a ≤ b) (hb : (π.D I E).reg b) :
    π.spectrum I E x a b = (R.coat I E x).D.lawBetween (f.cut a) (f.cut b) :=
  ((h.horizontal I E x).lawBetween ha hab hb).symm

theorem WOn_eq (x : QCol I) {a b} (ha : (π.D I E).reg a)
    (hab : a ≤ b) (hb : (π.D I E).reg b)
    (t : ℝ) (p : Penalty (P.cube I E).Cut) (hp : ∀ u ∈ p, (π.D I E).reg u) :
    π.WOn I E x a b t p =
      (R.coat I E x).D.pressureBetween (f.cut a) (f.cut b) t (p.push f.cut) :=
  ((h.horizontal I E x).pressureBetween ha hab hb t p hp).symm

variable (I)

private theorem coatBalanced [A.Ntensor] (x : QCol I) :
    Balanced (f.comp (P.functor I)) (fun E => (R.coat I E x).D) where
  top E := by
    rw [d_top]
    exact AC.Bundle.Neutral.mass_zero (h.coat_neutral I E x)
  reg_map u := (h.coat_integral I u x).good_map
  d_map {E T} u hu a _ := by
    let g := (h.coat_integral I u x).lift
    have st := g.isStrict_semistable (h.coat_neutral I E x) (h.coat_neutral I T x)
    exact g.price_map st (g.injective_iff.mp hu) a

variable [f.Exact]

theorem reg_map (u : E ⟶ₒ T) {U} (hu : (π.D I E).reg U) :
    (π.D I T).reg ((P.map I u).map U) := by
  refine h.regular _ _ (h.visible_map _ u (π.visible hu)) fun x => ?_
  rw [f.cut_map]
  exact (h.coat_integral I u x).good_map (h.coat_reg x hu)

theorem reg_comap (u : E ⟶ₒ T) {U} (hu : (π.D I T).reg U) :
    (π.D I E).reg ((P.map I u).comap U) := by
  refine h.regular _ _ (h.visible_comap _ u (π.visible hu)) fun x => ?_
  rw [f.cut_comap]
  exact (h.coat_integral I u x).good_comap (h.coat_reg x hu)

section
variable [A.Ntensor]

private theorem probeBalanced (x : QCol I) :
    Balanced (P.functor I) (fun E => (π.D I E).probe x) where
  top E := by rw [QDegree.d_probe, (h.box _ _).top, QHerm.eval_zero]
  reg_map u := h.reg_map I u
  d_map {E T} u hu a ha := by
    have ra : (π.D I E).reg a := ha
    have rm : (π.D I T).reg (((P.functor I).map u).map a) := h.reg_map I u ra
    rw [← ((h.horizontal I T x).agree _ rm).2, ← ((h.horizontal I E x).agree _ ra).2,
      f.cut_map]
    exact (h.coatBalanced I x).d_map u (f.map_injective hu) (h.coat_reg x ra)

theorem chart_exists (x : QCol I) :
    ∃ c : Chart (P.palette I),
      (∀ E, c.d E = (π.D I E).probe x) ∧
      ∀ E T : L.Obj, ∀ u : E ⟶ₒ T, c.Integral E T (P.map I u) :=
  (h.probeBalanced I x).exists_chart

variable {ι : Type}

omit h [M.Full] [Nonempty I] in
private theorem cup_aux [Finite ι] (E : ι → L.Obj) (U) :
    P.cup I E U = ((Direct.pi E).map (P.functor I)).cut U := by
  ext x
  rw [cup, Iso.mem_cut, Iso.symm_symm, Cut.mem_pi, Direct.mem_cut]
  rfl

theorem reg_pi [Finite ι] (E : ι → L.Obj) (U) :
    (π.D I (L.pi E)).reg (P.cup I E U) ↔ ∀ i, (π.D I (E i)).reg (U i) := by
  rw [cup_aux]
  exact (h.probeBalanced I 0).reg_direct _ _

theorem d_pi [Fintype ι] (E : ι → L.Obj) (U)
    (hu : ∀ i, (π.D I (E i)).reg (U i)) :
    (π.D I (L.pi E)).d (P.cup I E U) = ∑ i, (π.D I (E i)).d (U i) := by
  rw [cup_aux]
  refine QHerm.ext_eval fun x => ?_
  simpa only [QDegree.d_probe, ← QHerm.inner_rankOne, sum_inner] using!
    (h.probeBalanced I x).d_direct (Direct.pi E) hu

omit h [A.Ntensor] [M.Full] [Nonempty I] [f.Exact] [A.Tensor] [f.Monoidal] in
private theorem cut_cup [Finite ι] (E : ι → L.Obj) (U) :
    f.cut (P.cup I E U) =
      ((Direct.pi E).map (f.comp (P.functor I))).cut (fun i => f.cut (U i)) := by
  rw [cup_aux, ← Direct.cut_map]
  rfl

theorem spectrum_pi [Fintype ι]
    (E : ι → L.Obj) (x : QCol I)
    {a b : ∀ i, (P.cube I (E i)).Cut} (hle : a ≤ b)
    (ha : ∀ i, (π.D I (E i)).reg (a i)) (hb : ∀ i, (π.D I (E i)).reg (b i)) :
    π.spectrum I (L.pi E) x (P.cup I E a) (P.cup I E b) =
      ∑ i, π.spectrum I (E i) x (a i) (b i) := by
  have hle' : P.cup I E a ≤ P.cup I E b := by
    rw [cup_aux, cup_aux]
    exact Direct.cut_mono _ hle
  rw [h.spectrum_eq x ((h.reg_pi ..).mpr ha) hle' ((h.reg_pi ..).mpr hb), cut_cup, cut_cup]
  refine ((h.coatBalanced I x).lawBetween_direct _
    (fun i => h.coat_reg x (ha i))
    (fun i => f.cut_mono (hle i))
    (fun i => h.coat_reg x (hb i))
    (fun _ => closed_D _)).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact (h.spectrum_eq x (ha i) (hle i) (hb i)).symm
end

variable [M.TensorVol] (J)
include O

section
variable (e : I ≃ J) (u : E ≅ₒ T)

omit h O [M.TensorVol] [A.Tensor] [f.Monoidal] [M.Full]
  [Nonempty I] [Nonempty J] in
private theorem cut_braid (U) :
    f.cut ((P.braid I J e u).cut U) =
      (f.mapIso (P.braid I J e u)).cut (f.cut U) :=
  f.cut_map (P.braid I J e u).hom U

private theorem reg_braid_aux {U} (hu : (π.D I E).reg U) :
    (π.D J T).reg ((P.braid I J e u).cut U) := by
  apply h.regular
  · have hv := h.visible_slot I J e.toEmbedding (Slot.iso u) (π.visible hu)
    rw [O.slot_braid, Slot.iso_cut] at hv
    exact hv
  · intro y
    rw [← h.coat_braid I J e u y, cut_braid, reg_transport_cut]
    exact h.coat_reg _ hu

theorem reg_braid (U) :
    (π.D J T).reg ((P.braid I J e u).cut U) ↔ (π.D I E).reg U := by
  refine ⟨fun hu => ?_, h.reg_braid_aux O I J e u⟩
  have hv := h.reg_braid_aux O J I e.symm u.symm hu
  rwa [← O.braid_symm, Iso.symm_cut_cut] at hv

theorem d_braid (y : QCol J) (U) :
    ((π.D J T).d ((P.braid I J e u).cut U)).eval y =
      ((π.D I E).d U).eval (y.submatrix e id) := by
  by_cases hu : (π.D I E).reg U
  · rw [← h.coat_d y (h.reg_braid_aux O I J e u hu), ← h.coat_d _ hu,
      ← h.coat_braid I J e u y, cut_braid, d_transport_cut]
  · rw [QDegree.d_eq_zero _ ((h.reg_braid O I J e u _).not.mpr hu),
      QDegree.d_eq_zero _ hu, QHerm.eval_zero, QHerm.eval_zero]

theorem spectrum_braid (y : QCol J)
    {a b} (hle : a ≤ b) (ha : (π.D I E).reg a) (hb : (π.D I E).reg b) :
    π.spectrum J T y ((P.braid I J e u).cut a) ((P.braid I J e u).cut b) =
      π.spectrum I E (y.submatrix e id) a b := by
  rw [h.spectrum_eq _ ha hle hb,
    h.spectrum_eq _ (h.reg_braid_aux O I J e u ha) ((Iso.cut _).monotone hle)
      (h.reg_braid_aux O I J e u hb),
    ← h.coat_braid I J e u y, cut_braid, cut_braid, lawBetween_transport_cut]

private theorem reg_push {p : Penalty (P.cube I E).Cut} (hp : ∀ v ∈ p, (π.D I E).reg v) :
    ∀ v ∈ p.push (P.braid I J e u).cut, (π.D J T).reg v := by
  intro v hv
  obtain ⟨t, ht, rfl⟩ := (p.mem_push ..).mp hv
  exact h.reg_braid_aux O I J e u (hp t ht)

omit h O [M.TensorVol] [A.Tensor] [f.Monoidal] [M.Full]
  [Nonempty I] [Nonempty J] in
private theorem push_braid (p : Penalty (P.cube I E).Cut) :
    (p.push (P.braid I J e u).cut).push f.cut =
      (p.push f.cut).push (f.mapIso (P.braid I J e u)).cut := by
  simp only [Penalty.push_push, cut_braid]

theorem W_braid (y : QCol J)
    (t : ℝ) (p : Penalty (P.cube I E).Cut) (hp : ∀ v ∈ p, (π.D I E).reg v) :
    π.W J T y t (p.push (P.braid I J e u).cut) =
      π.W I E (y.submatrix e id) t p := by
  rw [← (h.horizontal J T _).pressure _ _ (h.reg_push O I J e u hp),
    ← (h.horizontal I E _).pressure _ _ hp, ← h.coat_braid I J e u y, push_braid,
    pressure_transport_cut]

theorem WOn_braid (y : QCol J)
    {a b} (hle : a ≤ b) (ha : (π.D I E).reg a) (hb : (π.D I E).reg b)
    (t : ℝ) (p : Penalty (P.cube I E).Cut) (hp : ∀ v ∈ p, (π.D I E).reg v) :
    π.WOn J T y ((P.braid I J e u).cut a) ((P.braid I J e u).cut b)
        t (p.push (P.braid I J e u).cut) =
      π.WOn I E (y.submatrix e id) a b t p := by
  rw [h.WOn_eq _ ha hle hb _ _ hp,
    h.WOn_eq _ (h.reg_braid_aux O I J e u ha) ((Iso.cut _).monotone hle)
      (h.reg_braid_aux O I J e u hb) _ _ (h.reg_push O I J e u hp),
    ← h.coat_braid I J e u y, cut_braid, cut_braid, push_braid,
    pressureBetween_transport_cut]

end
end OAI.NumberTheory.BSD.C10.Carrier.Reactor.Works
