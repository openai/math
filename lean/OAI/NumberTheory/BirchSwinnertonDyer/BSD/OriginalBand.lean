module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PondWheel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Endpoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Port.Haven
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ratio
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Whole
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinRig
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.BridgeAccessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.AddLat

/-!
# Exact arithmetic: the smooth residual on the giant band
-/

@[expose] public section
noncomputable section

/-!
## Cube: The endpoint cube with the very removals of the rope
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Rope.Sys

open _root_.CategoryTheory CategoryTheory Depth

variable {C : Type*} [Category* C] {P : Config}

@[instance_reducible]
def rigWheel (X : Sys P C) : Wheel C where
  obj a := X.obj (a.dot P)
  ins h := X.arr (h.graft P).le
  del h := X.rm (h.rem P)

variable [Preadditive C] {X : Sys P C}

lemma Laws.rigWheel_laws (l : X.Laws) : X.rigWheel.Laws where
  section_del h := l.arr_rm (h.rem P)
  ins_comm a b c d := (l.toLaws.arr_trans (a.graft P).le (b.graft P).le).symm.trans
    (l.toLaws.arr_trans (c.graft P).le (d.graft P).le)
  del_comm a b c d := l.rm_comm (a.rem P) (b.rem P) (c.rem P) (d.rem P)
  mix_comm a b c d := l.rm_restrict (a.rem P) (d.rem P) (c.graft P).restrict (b.graft P).restrict

lemma Laws.residual_eq_weight (l : X.Laws) (n) (k : Center n) :
    X.residual 0 n k = X.rigWheel.weight (.cell n k) := by
  refine Eq.trans (b := X.residual 0 n k ≫ X.rigWheel.weight (.cell n k)) ?_ ?_
  · symm
    apply Ballast.Diagonal.comp_take _ (Category.comp_id _)
    intro i hi
    have h := Petal.add (Finset.mem_toList.mp hi)
    rw [X.rigWheel.tap_eq h]
    exact (l.residual_rm_assoc (h.rem P) _).trans Limits.zero_comp
  · exact Laws.residual_post _ fun _ h =>
      l.rigWheel_laws.ins_weight (Petal.add (a := .cell n k) (Petal.mem_leaves.mpr ⟨h.2,h.1⟩))

end BSD.P4.Rope.Sys

/-!
## Receipt: A receipt at two
-/

namespace BSD.P5.Original

open _root_.CategoryTheory CategoryTheory
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P4 OpenPort Rope Wide Long

/-- The prime used for the pad removals. -/
abbrev two : Place ℚ := .finite Horizon.prime
def giant (d : Port) : Place ℚ := .finite d.giant

lemma two_mem (d : Port) : Horizon.prime ∈ d.S :=
  d.spaced.mem (Horizon.log_prime.trans (by linarith [d.one_le]))

lemma giant_ne (d : Port) : giant d ≠ two := by
  intro e
  have h : d.giant = Horizon.prime := Place.finite.inj e
  have l := d.giant_large
  rw [h] at l
  linarith [d.one_le,Horizon.log_prime]

variable {R : P2.Realization} {X Y Z : Calm R}

structure Receipt (d : Port) (x : ℝ) (f : X ⟶ Y) (a : X.toShore ⟶ Y.toShore)
    (b : flash d.S X ⟶ flash d.S Y) : Prop where
  fits : Calm.Fits f (Finsupp.single two x)
  pay : f.carry = a
  realize : flashMap d.S f = b

namespace Receipt
variable {d : Port} {x y : ℝ}

lemma id (X : Calm R) (hx : 0 ≤ x) : Receipt d x (𝟙 X) (𝟙 _) (𝟙 _) :=
  ⟨(Calm.Fits.id _).mono (Finsupp.single_nonneg.mpr hx), Calm.id_carry X, flashMap_id d.S X⟩

variable {f : X ⟶ Y} {a : X.toShore ⟶ Y.toShore} {b : flash d.S X ⟶ flash d.S Y}

lemma comp {g : Y ⟶ Z} {c e} (h : Receipt d x f a b) (k : Receipt d y g c e) :
    Receipt d (x+y) (f ≫ g) (a ≫ c) (b ≫ e) where
  fits := by rw [Finsupp.single_add]; exact h.fits.comp k.fits
  pay := by rw [Calm.comp_carry,h.pay,k.pay]
  realize := by
    have kg : g.carry.In d.S := by
      apply k.fits.carry_in
      intro p hp
      refine (Finsupp.single_eq_of_ne ?_).le
      intro e
      have p2 : p = Horizon.prime := Place.finite.inj e
      exact hp (p2.symm ▸ two_mem d)
    rw [flashMap_comp kg,h.realize,k.realize]

lemma sub {g : X ⟶ Y} {c e} (h : Receipt d x f a b) (k : Receipt d x g c e) :
    Receipt d x (f-g) (a-c) (b-e) where
  fits := by rw [sub_eq_add_neg]; exact h.fits.add k.fits.neg
  pay := by rw [Calm.sub_carry,h.pay,k.pay]
  realize := by rw [← h.realize, ← k.realize]; exact map_sub (flashAdd d.S) _ _

end Receipt

/-! ### Charges in a two-stage stem -/

/-- Single-pad charge on its hook. -/
def due (d : Port) (m : Job) : ℝ :=
  Spoke.lock (fun _ => d.W m) ((d.W m).mass - b₀) two b₀

lemma due_nonneg (d : Port) (m : Job) : 0 ≤ due d m :=
  Spoke.lock_nonneg _ _ _ b₀_pos.le

/-- Charge for removing one whole leaf.
Tail-pad charge transferred via the auxiliary spoke; head-pad directly. -/
def toll (d : Port) : ℝ :=
  Spoke.price (fun _ => d.W .head) two (due d .tail) + due d .head

lemma toll_nonneg (d : Port) : 0 ≤ toll d :=
  add_nonneg (Spoke.price_nonneg _ _ (due_nonneg _ _)) (due_nonneg _ _)

lemma toll_control {I : Type} {v : I → ℝ} {d : I → Port}
    (h : Lin v (fun i => (d i).T)) : ExpLin v (fun i => toll (d i)) := by
  have p (m : Job) := Horizon.paddle_control rfl h (fun _ => m)
  have f m : ExpLin v (fun i => due (d i) m) :=
    (p m).window.ctrl_spoke.lock ((p m).window.mass.sub (.const ..)) (p m).gap
      (.const ..) (.const ..)
  exact ((p .head).window.ctrl_spoke.price (.const ..) (f .tail)).add (f .head)

variable (B : Basin) (d : Port) (U : Entries d.S)

/-- Calm object over a star. -/
abbrev portage (a : (d.setting B).Test) :=
  B.buoy U.obj ((d.cove B).bay a)

lemma raise_arr {a b : (d.setting B).Test} (h : a ≤ b) (e : a.center = b.center) :
    ∃ f : portage B d U a ⟶ portage B d U b,
      Receipt d 0 f (((d.cove B).bare U.obj).arr h) (((d.cove B).pmY U).arr h) := by
  let k : (d.cove B).bay a ≤ (d.cove B).bay b := h
  exact ⟨B.cArr U.obj k e, by rw [Finsupp.single_zero]; exact B.fits_cArr U.obj k e,
    (B.pond_arr_fixed U.obj k e).symm, ((d.cove B).pmY_arr_flash U h e).symm⟩

lemma raise_remove {a b : (d.setting B).Test} (m : Job) {j r}
    (h : a.Cover b j r (d.W m)) :
    ∃ f : portage B d U b ⟶ portage B d U a,
      Receipt d (if r = a.center then due d m
        else Spoke.price (fun _ => a.wind r) two (due d m))
        f (((d.cove B).bare U.obj).remove m h) (((d.cove B).pmY U).remove m h) := by
  let c := d.cove B
  let k : (c.bay a).Cover (c.bay b) j r (c.paddle m).w := h.incl c.domain_le
  refine ⟨B.cRemove U.obj (c.paddle m) k, ?_, rfl,
    (archY_flash d.S (c.good U.obj a) _).symm⟩
  convert B.fits_cRemove (c.paddle m) U.obj k using 1
  unfold Context.fare Branch.float Branch.cost Branch.lock Branch.gap Branch.pin
  rw [Context.rock, Context.rock, Context.width_nominal, Context.width_nominal,
    abs_of_pos B.R.b_pos, due, ← B.width, P3.Stars.Window.mass, ← Spoke.mass_const (d.W m)]
  rfl

end BSD.P5.Original

/-!
## Rig: Carry the rig wheel in Calm by fixed-center arithmetic
-/

namespace BSD.P5.Original

open _root_.CategoryTheory CategoryTheory
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P4 OpenPort Rope Wide Long

variable (B : Basin) (d : Port) (U : Entries d.S)

abbrev plain : (d.setting B).Brine (Shore B.R) :=
  (d.cove B).bare U.obj
abbrev turned : (d.setting B).Brine (WetCat B.R) :=
  (d.cove B).pmY U
abbrev sys := (d.setting B).bridge.sys (plain B d U)
abbrev sysPM := (d.setting B).bridge.sys (turned B d U)

lemma plain_laws : (plain B d U).Laws :=
  B.beach_laws (d.cove B).paddle
lemma turned_laws : (turned B d U).Laws :=
  (d.cove B).pmY_laws U

lemma sys_laws : (sys B d U).Laws :=
  (d.setting B).bridge_valid (plain_laws B d U)

lemma sysPM_laws : (sysPM B d U).Laws :=
  (d.setting B).bridge_valid (turned_laws B d U)

open Long.Setting

lemma raise_rm {a b : Rope.Test (d.setting B).P} {j} (e : a.Rem b j) :
    ∃ f : portage B d U (b.rename (d.setting B).route) ⟶
           portage B d U (a.rename (d.setting B).route),
      Receipt d (toll d) f ((sys B d U).rm e) ((sysPM B d U).rm e) := by
  let g := d.setting B
  have h := g.rem_ok e rfl
  have i := g.lift_graft e.toGraft rfl
  unfold sys sysPM
  rw [bridge_eq, g.rm_eq (plain_laws ..) e rfl,
    g.rm_eq (turned_laws ..) e rfl, pull_all (plain_laws ..), pull_all (turned_laws ..)]
  obtain ⟨_,x⟩ := raise_arr B d U (g.global_graft h.sprig).le
    (g.global_graft h.sprig).center.symm
  obtain ⟨_,y⟩ := raise_remove B d U .tail (g.global_cover (h.outer i))
  obtain ⟨_,z⟩ := raise_remove B d U .head (g.global_cover (h.inner i))
  let v := g.sprig (g.lift a rfl) j g.head
  have ne : g.aux j ≠ (g.global v).center :=
    (g.center v).symm ▸ g.aux_ordinary j a.center
  have wind : (g.global v).wind (g.aux j) = d.W .head :=
    sprig_wind
  rw [ite_eq_right ne,wind] at y
  have mid : g.ordinary a.center = (g.global (g.lift a rfl)).center := rfl
  rw [ite_eq_left mid] at z
  have r := x.comp (y.comp z)
  rw [zero_add] at r
  exact ⟨_,r⟩

@[instance_reducible]
def rig : Wheel (Calm B.R) where
  obj := B.skiff d.design U.obj
  ins h := (raise_arr B d U ((h.graft _).rename (d.setting B).route).le
    ((h.graft _).rename (d.setting B).route).center.symm).choose
  del h := (raise_rm B d U (h.rem _)).choose

variable {a b : Petal} {j : ℕ}

lemma receipt_ins (h : a.Add b j) :
    Receipt d 0 ((rig B d U).ins h)
      ((sys B d U).rigWheel.ins h) ((sysPM B d U).rigWheel.ins h) :=
  (raise_arr B d U ((h.graft _).rename (d.setting B).route).le
    ((h.graft _).rename (d.setting B).route).center.symm).choose_spec

lemma receipt_del (h : a.Add b j) :
    Receipt d (toll d) ((rig B d U).del h)
      ((sys B d U).rigWheel.del h) ((sysPM B d U).rigWheel.del h) :=
  (raise_rm B d U (h.rem _)).choose_spec

lemma rig_laws : (rig B d U).Laws := by
  have k := (sys_laws B d U).rigWheel_laws
  have a1 {a b : Petal} {j} (h : a.Add b j) := (receipt_ins B d U h).pay
  have a2 {a b : Petal} {j} (h : a.Add b j) := (receipt_del B d U h).pay
  constructor
  · intro _ _ _ h
    apply Calm.carry_injective
    rw [Calm.comp_carry, Calm.id_carry, a1, a2]
    exact k.section_del h
  · intro _ _ _ _ _ _ x y z t
    apply Calm.carry_injective
    simp only [Calm.comp_carry, a1]
    exact k.ins_comm x y z t
  · intro _ _ _ _ _ _ x y z t
    apply Calm.carry_injective
    simp only [Calm.comp_carry, a2]
    exact k.del_comm x y z t
  · intro _ _ _ _ _ _ x y z t
    apply Calm.carry_injective
    simp only [Calm.comp_carry, a1, a2]
    exact k.mix_comm x y z t

lemma receipt_tap (a : Petal) (i : ℕ) :
    Receipt d (toll d) ((rig B d U).tap a i)
      ((sys B d U).rigWheel.tap a i) ((sysPM B d U).rigWheel.tap a i) := by
  unfold Wheel.tap
  split
  next h =>
    have k := (receipt_del B d U (Petal.add h)).comp (receipt_ins B d U (Petal.add h))
    rwa [add_zero] at k
  · exact .id _ (toll_nonneg d)

lemma receipt_spool (a : Petal) (l : List ℕ) :
    Receipt d (l.length * toll d) ((rig B d U).spool a l)
      ((sys B d U).rigWheel.spool a l) ((sysPM B d U).rigWheel.spool a l) := by
  induction l with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,zero_mul,Wheel.spool_nil]
    exact .id _ le_rfl
  | cons i l ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      Wheel.spool_cons,Wheel.spool_cons,Wheel.spool_cons]
    exact ih.comp ((Receipt.id _ (toll_nonneg d)).sub (receipt_tap B d U a i))

/-- The smooth residual. -/
def smooth {n} (i : Center n) :=
  (rig B d U).weight (.cell n i)

/-- Cost used for smooth residual, a loss at two. -/
def loss (d : Port) (n : ℤ) : ℝ := ((n.toNat - 1 : ℕ) : ℝ) * toll d

lemma loss_nonneg (d : Port) (n : ℤ) : 0 ≤ loss d n :=
  mul_nonneg (Nat.cast_nonneg _) (toll_nonneg d)

lemma receipt {n} (i : Center n) :
    Receipt d (loss d n) (smooth B d U i)
      ((sys B d U).residual 0 n i) ((sysPM B d U).residual 0 n i) := by
  rw [(sys_laws ..).residual_eq_weight,(sysPM_laws ..).residual_eq_weight]
  have h := receipt_spool B d U (.cell n i) (Petal.cell n i).leaves.toList
  rw [Finset.length_toList,Petal.leaves_cell_card] at h
  exact h

end BSD.P5.Original

/-!
## Band: Giant band inclusion–exclusion
-/

namespace BSD.P5.Original

open _root_.CategoryTheory CategoryTheory
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P4 OpenPort Rope Wide Long

variable (B : Basin) (d : Port) (U : Entries d.S)

open RankCat Basin

private lemma rig_rank {v : Place ℚ} (e : v ≠ two) (a : Petal) (q k l : ℝ) :
    ∃ f, Calm.Read v q k l ((rig B d U).weight a) f ∧
      rk f = seedMass U.obj * max (l-k) 0 * d.design.ratio ^ a.leaves.card := by
  let X := rig B d U
  have hx := rig_laws B d U
  have Ion {a b : Petal} {i} (h : a.Add b i) : Calm.Shade v (X.ins h) :=
    (receipt_ins B d U h).fits.shade (Finsupp.single_eq_of_ne e)
  have D {a b : Petal} {i} (h : a.Add b i) : Calm.Shade v (X.del h) :=
    (receipt_del B d U h).fits.shade (Finsupp.single_eq_of_ne e)
  let W : Wheel (Log.Raw B.R.A) := {
    obj b := (X.obj b).atBand v q k l
    ins h := (Ion h).map q k l
    del h := (D h).map q k l
  }
  have I {a b : Petal} {i} (h : a.Add b i) :
      Calm.Read v q k l (X.ins h) (W.ins h) :=
    ⟨Ion h,rfl⟩
  have V {a b : Petal} {i} (h : a.Add b i) :
      Calm.Read v q k l (X.del h) (W.del h) :=
    ⟨D h,rfl⟩
  have hW : W.Laws := {
    section_del h := ((I h).comp (V h)).det (.id _) (hx.section_del h)
    ins_comm x y z t := ((I x).comp (I y)).det ((I z).comp (I t)) (hx.ins_comm x y z t)
    del_comm x y z t := ((V y).comp (V x)).det ((V t).comp (V z)) (hx.del_comm x y z t)
    mix_comm x y z t := ((V x).comp (I z)).det ((I y).comp (V t)) (hx.mix_comm x y z t)
  }

  refine ⟨W.weight a, ?_, hW.rank_weight (B.skiff_rank d.design U.obj v q k l) a⟩
  have tap (i) : Calm.Read v q k l (X.tap a i) (W.tap a i) := by
    unfold Wheel.tap
    split
    · exact (V _).comp (I _)
    · exact .id _
  suffices ∀ z, Calm.Read v q k l (X.spool a z) (W.spool a z) from this _
  intro z
  induction z with
  | nil => simp only [Wheel.spool_nil]; exact .id _
  | cons i z ih => rw [Wheel.spool_cons,Wheel.spool_cons]; exact ih.comp (.sub (.id _) (tap i))

theorem giant_band_rank {n} (i : Center n) (q k l : ℝ)
    (h : Calm.Shade (giant d) (smooth B d U i)) :
    rk (h.map q k l) = seedMass U.obj * max (l-k) 0 * d.design.ratio ^ (n.toNat-1) := by
  obtain ⟨_,⟨_,rfl⟩,e⟩ := rig_rank B d U (giant_ne d) (.cell n i) q k l
  rw [Petal.leaves_cell_card] at e
  exact e

end BSD.P5.Original

end OAI.NumberTheory.BirchSwinnertonDyer
