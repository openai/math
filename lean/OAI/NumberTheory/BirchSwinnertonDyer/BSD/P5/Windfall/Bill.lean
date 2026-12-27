module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.WindfallLimit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.Loose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.X
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.IArch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.OpsPorts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Works
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Booth

/-!
# Ground parameters of the insertion

* One low primary letter `P` at axis `x` and log-cutoff `c`.
* `Draft`: parameters for the ordinary computation.
* `Bill`: allow four spare axes; this enables the construction of the second,
  sharply priced model.
* A larger inertia margin: rent `fee C P * exp c`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
namespace BSD.P5.Windfall
open P2 P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

variable {α β I : Type} {C : Context} {P : Primary} {b : Budget α}
variable {B : α → AxBlock ℝ I} {x : I} {c : α → ℝ}

/-- `n` distinct spare axes with their support. -/
structure Roomy (C : Context) (A : AxBlock ℝ I) (n : ℕ) : Prop where
  allows : C.model.Allows A
  spare : ∃ k : Fin n ↪ C.model.axes,
    ∀ j, (k j).val ∉ Set.range A.k ∧ C.model.pool (k j) ⊆ A.s

theorem Roomy.of_le {A : AxBlock ℝ I} {n m : ℕ} (h : Roomy C A n) (le : m ≤ n) :
    Roomy C A m :=
  let ⟨k,hk⟩ := h.spare
  ⟨h.allows, (Fin.castLEEmb le).trans k, fun _ => hk _⟩

/-- Basic parameters; cutoff always linear in size on log scale. -/
structure Draft (C : Context) (P : Primary) (b : Budget α) (B : α → AxBlock ℝ I)
    (_x : I) (c : α → ℝ) : Prop where
  low : P.Low
  allows : ∀ i, C.model.Allows (B i)
  hc : Lin b.loose.u c

structure Bill (C : Context) (P : Primary) (b : Budget α) (B : α → AxBlock ℝ I)
    (x : I) (c : α → ℝ) : Prop extends Draft C P b B x c where
  room : ∀ i, Roomy C (B i) 4

theorem Draft.base (u : Draft C P b B x c) : Lin b.u c :=
  u.hc.mono b.loose_lin

theorem Draft.edit (u : Draft C P b B x c) {c' : α → ℝ} (hc : Lin b.loose.u c') :
    Draft C P b B x c' :=
  ⟨u.low,u.allows,hc⟩

theorem Bill.edit (u : Bill C P b B x c) {c' : α → ℝ} (hc : Lin b.loose.u c') :
    Bill C P b B x c' :=
  ⟨u.toDraft.edit hc,u.room⟩

theorem Draft.pull (u : Draft C P b B x c) (q : β → α) :
    Draft C P (b.comp q) (fun i => B (q i)) x (fun i => c (q i)) :=
  ⟨u.low,fun _ => u.allows _,u.hc.comp q⟩

theorem Bill.pull (u : Bill C P b B x c) (q : β → α) :
    Bill C P (b.comp q) (fun i => B (q i)) x (fun i => c (q i)) :=
  ⟨u.toDraft.pull q, fun _ => u.room _⟩

abbrev imprint (P : Primary) (x : I) (c : α → ℝ) (i : α) :=
  Wrd.ins (.plus P) x (c i)

section
variable (C P)

/-- Calibration point covering ordinary and continuation bounds. -/
def gauge : ℝ := max 2 (max (C.model.cost (.plus P)) (limit C P))

theorem limit_le_gauge : limit C P ≤ gauge C P :=
  le_max_of_le_right (le_max_right ..)

theorem cost_le_gauge : C.model.cost (.plus P) ≤ gauge C P :=
  le_max_of_le_right (le_max_left ..)

theorem two_le_gauge : 2 ≤ gauge C P := le_max_left ..

theorem gauge_pos : 0 < gauge C P := lt_of_lt_of_le (by norm_num) (two_le_gauge ..)

def fee : ℝ := 2 * (gauge C P + 1)

theorem gauge_lt_fee : gauge C P < fee C P := by
  dsimp [fee]
  linarith [gauge_pos C P]

theorem fee_pos : 0 < fee C P := lt_trans (gauge_pos ..) (gauge_lt_fee ..)

theorem cost_le_fee : C.model.cost (.plus P) ≤ fee C P :=
  (cost_le_gauge ..).trans (gauge_lt_fee ..).le

end

namespace Draft
variable (u : Draft C P b B x c)

abbrev word (_u : Draft C P b B x c) := imprint P x c

abbrev blankWord (_u : Draft C P b B x c) : α → Wrd I := fun _ => WW.base P.obj.ι

theorem valid : C.model.Valid b.loose B u.word :=
  .ins b.loose_light u.allows (C.model.mem_alphabet _) (fun _ => x) u.hc

theorem blankValid : C.model.Valid b.loose B u.blankWord :=
  .base _ u.allows _

theorem paperValid : C.model.Valid b B u.blankWord :=
  .base _ u.allows _

theorem blankMargin : u.blankValid.margin = 0 :=
  u.blankValid.ctrl.tab_short _ (fun _ => rfl)

abbrev charge := u.hc.mult (gauge C P)
abbrev rent := u.hc.mult (fee C P)

theorem charge_nonneg : 0 ≤ u.charge := map_nonneg _ (gauge_pos ..).le

theorem charge_le_rent : u.charge ≤ u.rent :=
  u.hc.mult.monotone' (gauge_lt_fee ..).le

theorem rent_nonneg : 0 ≤ u.rent := u.charge_nonneg.trans u.charge_le_rent

abbrev margin : I → Ctrl b.loose.u ℝ := u.valid.ctrl.tab (fun _ => fee C P)

theorem margin_apply [DecidableEq I] (y : I) :
    u.margin y = if x = y then u.rent else 0 :=
  WrdCtrl.tab_ins _ u.hc (.plus P) x y

theorem margin_x : u.margin x = u.rent := by
  classical
  rw [margin_apply, ite_eq_left rfl]

theorem ordinary_le : u.valid.margin ≤ u.margin := by
  classical
  intro y
  rw [margin_apply]
  have t : u.valid.margin y = _ := WrdCtrl.tab_ins C.model.cost u.hc (.plus P) x y
  rw [t]
  split
  · exact u.hc.mult.monotone' (cost_le_fee ..)
  · exact le_rfl

theorem margin_nonneg : 0 ≤ u.margin := u.valid.margin_nonneg.trans u.ordinary_le

abbrev Wide (d : OTb b.loose I) := d.WideWith u.margin

theorem ordinary {d} (h : u.Wide d) : d.WideWith u.valid.margin :=
  h.mono u.ordinary_le

theorem Wide.pull [Finite I] {u : Draft C P b B x c} {d}
    (h : u.Wide d) (q : β → α) : (u.pull q).Wide (d.reindex q (.refl _)) :=
  h.reindex q (.refl _)

variable [Finite I] [LinearOrder I]

abbrev table (_u : Draft C P b B x c) := C.model.station b.loose B

abbrev X := C.model.X b.loose B u.word

abbrev blank := C.model.X b.loose B u.blankWord

abbrev paper := C.model.X b B u.blankWord

abbrev pullTxn (q : β → α) :=
  C.model.reindex u.valid q .rfl

abbrev blankPullTxn (q : β → α) :=
  C.model.reindex u.blankValid q .rfl

abbrev paperTxn :=
  C.model.reindex u.paperValid id b.linLe_loose

theorem frameX : IsFrame u.margin u.margin FrameRule (RΓ u.X) :=
  (C.model.frame u.valid).weaken u.ordinary_le u.ordinary_le

theorem frameBlank : IsFrame 0 0 FrameRule (RΓ u.blank) :=
  u.blankMargin ▸ (C.model.frame u.blankValid)

end Draft

end BSD.P5.Windfall
end

/-!
# Ordinary arrows on the models

Single-letter Betti arrows and cutoff changes, from P4. Here we
organize the API to serve also the future sharper-price arguments.
-/

@[expose] public noncomputable section
namespace BSD.P5.Windfall
open P2 P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

variable {α β I : Type} [Finite I] [LinearOrder I]
variable {C : Context} {P : Primary} {b : Budget α}
variable {B : α → AxBlock ℝ I} {x : I} {c : α → ℝ}

omit [Finite I] [LinearOrder I] in
theorem archCuts (x : I) (s : Cut (Ctrl b.u ℝ)) :
    (Gate.arch x s).cuts (.ord b I) = [iarch x s] := by
  rw [iarch_eq]
  rfl

namespace Draft
variable (u : Draft C P b B x c) (s : Cut (Ctrl b.loose.u ℝ))

abbrev exitOp (i : α) : WOp (u.word i) (u.blankWord i) :=
  (WAtom.bettiOut (u.word i) x (s.atIndex i)).op

abbrev enterOp (i : α) : WOp (u.blankWord i) (u.word i) :=
  (WAtom.bettiIn (u.word i) x (s.atIndex i)).op

theorem exit_works : u.table.Works (.arch x s) 0 (u.exitOp s) :=
  Station.Ports.bettiOut (.plus P) x c s u.valid (fun h => by cases h)

theorem enter_works (h : Poly b.loose.u (fun i => s.val i / Real.exp (c i))) :
    u.table.Works (.arch x s) 0 (u.enterOp s) :=
  Station.Ports.bettiIn (.plus P) x c s u.valid (fun _ => h)

theorem exit_has : u.table.Has [iarch x s] 0 (u.exitOp s) := by
  rw [← archCuts (b := b.loose)]
  exact (u.exit_works s).has

theorem enter_has (h : Poly b.loose.u (fun i => s.val i / Real.exp (c i))) :
    u.table.Has [iarch x s] 0 (u.enterOp s) := by
  rw [← archCuts (b := b.loose)]
  exact (u.enter_works s h).has

abbrev exit : QSlot u.X [iarch x s] ⟶ QSlot u.blank [iarch x s] :=
  u.table.eval0 _ (u.exitOp s)

abbrev enter : QSlot u.blank [iarch x s] ⟶ QSlot u.X [iarch x s] :=
  u.table.eval0 _ (u.enterOp s)

def exitIso (h : Poly b.loose.u (fun i => s.val i / Real.exp (c i))) :
    QSlot u.X [iarch x s] ≅ QSlot u.blank [iarch x s] where
  hom := u.exit s
  inv := u.enter s
  hom_inv_id := by
    unfold exit enter
    rw [← archCuts (b := b.loose)]
    exact (u.exit_works s).eval0_inv (u.enter_works s h) fun i p l _ =>
      WAtom.bettiIn_out ..
  inv_hom_id := by
    unfold exit enter
    rw [← archCuts (b := b.loose)]
    exact (u.enter_works s h).eval0_inv (u.exit_works s) fun i p l _ =>
      WAtom.bettiOut_in ..

variable {s} {t : Cut (Ctrl b.loose.u ℝ)}

theorem exit_shows (t : Cut (Ctrl b.loose.u ℝ)) (j : Sonde C.R b.loose B)
    (s : Cut (Ctrl b.loose.u ℝ)) :
    u.table.Shows j ((Gate.arch (b := b.loose) x s).key j.i).zone.Fits
      (u.table.eval [iarch x t] 0 (u.exitOp t)) ((u.exitOp t j.i).testMat j.p j.n) := by
  apply (u.exit_has t).shows
  exact ((u.exit_works t).single j.i).fits ⟨s.atIndex j.i, le_rfl⟩

theorem accurate (s : Cut (Ctrl b.loose.u ℝ)) (j : Sonde C.R b.loose B) :
    let k := (Gate.arch (b := b.loose) x s).key j.i
    j.sense.Accurate k.zone.Fits (j.cuts (.ord ..) [iarch x s]) k.Labels := by
  rw [← archCuts (b := b.loose)]
  exact j.accurate_gate _ (Gate.wf_arch ..)

theorem cutDown (h : s ≤ t) : u.table.Restr [iarch x t] [iarch x s] :=
  u.table.restr_of_le (by simpa using iarch_mono x h)

theorem cutX (h : s ≤ t) : QSlot.Restr u.X [iarch x t] [iarch x s] :=
  (u.exit_has s).src.restr (u.cutDown h)

theorem cutBlank (h : s ≤ t) : QSlot.Restr u.blank [iarch x t] [iarch x s] :=
  (u.exit_has s).tgt.restr (u.cutDown h)

theorem exit_res (h : s ≤ t) :
    u.exit t ≫ QSlot.res _ _ _ (u.cutBlank h) = QSlot.res _ _ _ (u.cutX h) ≫ u.exit s := by
  let ht := u.table.eval [iarch x t] 0 (u.exitOp t)
  let hs := u.table.eval [iarch x s] 0 (u.exitOp s)
  have src := (u.exit_has s).src
  have tgt := (u.exit_has s).tgt
  have k : ht.descend (u.cutX h) (u.cutBlank h) = hs := by
    apply Station.ext_shows src tgt
    intro j
    exact ((u.exit_shows t j s).descend src tgt (u.cutDown h)).compared
      (u.exit_shows s j s) (accurate s j) (fun _ _ => rfl)
  change ht.nat ≫ _ = _ ≫ hs.nat
  rw [← k]
  exact (Sat.res_descend_nat ..).symm

variable (d : OTb b.loose I)

abbrev Wire := (Γ u.X).obj d

abbrev Roll (s : Cut (Ctrl b.loose.u ℝ)) := QSlot u.blank [iarch x s]

abbrev Sheet (s : Cut (Ctrl b.loose.u ℝ)) := (Γ (u.Roll s)).obj d

/-- Betti reading, length `s`. -/
@[instance_reducible] def post (s : Cut (Ctrl b.loose.u ℝ)) : u.Wire d ⟶ u.Sheet d s :=
  (Γmap (QSlot.π u.X [iarch x s])).app d ≫ (Γmap (u.exit s)).app d

/-- Truncate the Betti reading. -/
@[instance_reducible] def tear (h : s ≤ t) : u.Sheet d t ⟶ u.Sheet d s :=
  (Γmap (QSlot.res _ _ _ (u.cutBlank h))).app d

@[reassoc]
theorem tear_tear {w} (h : s ≤ t) (g : t ≤ w) :
    u.tear d g ≫ u.tear d h = u.tear d (h.trans g) := by
  unfold tear
  rw [← NatTrans.comp_app, ← Γmap_comp, QSlot.res_comp]

@[simp] theorem tear_refl : u.tear d (le_refl s) = 𝟙 _ := by simp [tear]

@[reassoc]
theorem post_tear (h : s ≤ t) : u.post d t ≫ u.tear d h = u.post d s := by
  unfold post tear
  rw [Category.assoc]
  simp only [← NatTrans.comp_app, ← Γmap_comp, u.exit_res h, QSlot.π_res_assoc]

end Draft

namespace Bill
variable {c' c'' : α → ℝ} (u : Bill C P b B x c) (v : Bill C P b B x c')

abbrev jumpOp (i : α) : WOp (u.word i) (v.word i) :=
  .cutoff (.plus P) x (c i) (c' i)

theorem jump_works (h : c ≤ c') :
    u.table.Works .glob 0 (u.jumpOp v) :=
  Station.Ports.cutoff (.plus P) x c c' h u.valid v.valid

abbrev jump : u.X ⟶ v.X := u.table.evalX0 (u.jumpOp v)

theorem jump_refl : u.jump u = 𝟙 _ := by
  have id := u.table.id Gate.wf_glob u.valid
  exact ((u.jump_works u le_rfl).eval0_eq id (by simp [jumpOp])).trans id.has.src.eval0_id

@[reassoc]
theorem jump_comp (w : Bill C P b B x c'') (h : c ≤ c') (k : c' ≤ c'') :
    u.jump v ≫ v.jump w = u.jump w :=
  have f := u.jump_works v h
  have g := v.jump_works w k
  (f.has.eval0_comp g.has).symm.trans
    ((f.comp0 g).eval0_eq (u.jump_works w (h.trans k)) (by simp [jumpOp]))

theorem jump_qslot (h : c ≤ c') {ps}
    (hu : u.table.Slot ps u.word) (hv : v.table.Slot ps v.word) :
    QSlot.map ps (u.jump v) = u.table.eval0 ps (u.jumpOp v) :=
  (Sat.nat_qslot ..).symm.trans
    (congrArg Sat.nat ((u.jump_works v h).has.evalX_qslot hu hv))

theorem jump_exit (h : c ≤ c') (s) :
    QSlot.map [iarch x s] (u.jump v) ≫ v.exit s = u.exit s := by
  unfold Draft.exit
  rw [← archCuts (b := b.loose)]
  have f := (u.jump_works v h).of_glob (Gate.wf_arch x s)
  have g := v.exit_works s
  rw [u.jump_qslot v h f.has.src f.has.tgt]
  exact (f.has.eval0_comp g.has).symm.trans
    ((f.comp0 g).eval0_eq (u.exit_works s) (by simp [jumpOp, Draft.exitOp]))

theorem jump_post (h : c ≤ c') (d s) :
    (Γmap (u.jump v)).app d ≫ v.post d s = u.post d s := by
  unfold Draft.post
  simp only [← NatTrans.comp_app, ← Γmap_comp]
  rw [← Category.assoc, ← QSlot.π_map, Category.assoc, u.jump_exit v h]

end Bill

end BSD.P5.Windfall
end

/-!
# Prices when an original model is available

Used especially on scalar (length zero) words.
-/

@[expose] public noncomputable section
namespace BSD.P5.Windfall
open P2 P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

variable {α β I : Type} [Finite I] [LinearOrder I]
variable {C : Context} {P : Primary} {b : Budget α}
variable {B : α → AxBlock ℝ I} {x : I} {c : α → ℝ}

variable {v : α → Wrd I} (C) (hv : C.model.Valid b B v)

/-- Ray data at the loose budget. -/
abbrev blankRays (b : Budget α) (I : Type) :=
  (atlas (Ctrl b.loose.u Pole)).rays I (Ctrl b.loose.u Seam)

structure Inks (z : Dress (booth C.R b B) (C.model.X b.loose B v)) : Prop where
  pmat : IsPMat (blankRays b I) z.Y
  frame : IsFrame (hv.reindex id b.linLe_loose).margin (hv.reindex id b.linLe_loose).margin
    FrameRule (RΓ z.Y)
  priced (d : OTb b I) :
    (premium C.R b B ((Γ (C.model.X b B v)).obj d)).PIso
      (z.ward (d.reindex id b.linLe_loose.lin)) ((C.model.reindex hv id b.linLe_loose).app d)

end BSD.P5.Windfall

end
end OAI.NumberTheory.BirchSwinnertonDyer
