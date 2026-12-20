module
public import OAI.NumberTheory.BSD.C02.Entropy.Pages
public import OAI.NumberTheory.BSD.Cat.Henkin.Defs
public import OAI.NumberTheory.HeckeWeil.EN.MapAPI
import OAI.NumberTheory.BSD.C02.Entropy.ClosedCuts
import OAI.NumberTheory.HeckeWeil.AR.WBT

/-!
# Printing books

Construct a `Book` (length category) from any closed, pull/push-stable
part of an emitter cap. Uses strict doctrine realization.

* The additive seed has registers for labels. Its wires are quasi maps
  in the opposite direction, modulo tiny.
* The doctrine is given by the chosen emitters. The rank-nullity law is
  the emitter gap formula.
* Strictness and completeness of the cut lattices hold on the generators
  via the emitter representation, hence on all stage objects.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C02

open HeckeWeil.AR HeckeWeil.Ent

variable {s : HeckeWeil.Ent.Scale}

/-! ## Wires -/

namespace PrintAux

variable {A B C : Reg s}

private def quasiGroup (A B : Reg s) : AddSubgroup (Value A B) where
  carrier := {f | Quasi f}
  zero_mem' := Quasi.zero
  add_mem' := fun x y => Quasi.add x y
  neg_mem' := Quasi.neg

private def tinyGroup (A B : Reg s) : AddSubgroup (quasiGroup A B) where
  carrier := {f | Tiny f.val}
  zero_mem' := Tiny.zero
  add_mem' := fun x y => Tiny.add x y
  neg_mem' := Tiny.neg

private abbrev Wire (A B : Reg s) := quasiGroup A B ⧸ tinyGroup A B

private def wire (f : Value A B) : Wire A B :=
  open Classical in
  if hf : Quasi f then QuotientAddGroup.mk (⟨f,hf⟩ : quasiGroup A B) else 0

private theorem wire_of {f : Value A B} (hf : Quasi f) :
    wire f = QuotientAddGroup.mk (⟨f,hf⟩ : quasiGroup A B) :=
  dite_eq_left hf

private theorem wire_junk {f : Value A B} (hf : ¬ Quasi f) : wire f = 0 :=
  dite_eq_right hf

private theorem wire_zero (A B : Reg s) : wire (0 : Value A B) = 0 := by
  rw [wire_of .zero]
  rfl

private theorem wire_add {f g : Value A B} (hf : Quasi f) (hg : Quasi g) :
    wire (f+g) = wire f + wire g := by
  rw [wire_of (hf.add hg), wire_of hf, wire_of hg]
  rfl

private theorem wire_sub {f g : Value A B} (hf : Quasi f) (hg : Quasi g) :
    wire (f-g) = wire f - wire g := by
  rw [wire_of (hf.sub hg), wire_of hf, wire_of hg]
  rfl

private theorem wire_eq_iff {f g : Value A B} (hf : Quasi f) (hg : Quasi g) :
    wire f = wire g ↔ Tiny (f - g) := by
  rw [wire_of hf, wire_of hg, QuotientAddGroup.eq_iff_sub_mem]
  rfl

private theorem wire_tiny {f g : Value A B} (h : Tiny (f - g)) : wire f = wire g := by
  by_cases hf : Quasi f
  · exact (wire_eq_iff hf (hf.of_tiny h)).mpr h
  · rw [wire_junk hf, wire_junk (fun hg => hf (hg.of_tiny h.symm))]

private theorem Wire.exists_wire (u : Wire A B) : ∃ f, Quasi f ∧ wire f = u := by
  induction u using QuotientAddGroup.induction_on with
  | _ f => exact ⟨f.val, f.property, wire_of f.property⟩

private def reprWire (u : Wire A B) : Value A B := u.exists_wire.choose

private theorem quasi (u : Wire A B) : Quasi (reprWire u) := u.exists_wire.choose_spec.1

private theorem tiny_repr {f : Value A B} (hf : Quasi f) :
    Tiny (reprWire (wire f) - f) :=
  (wire_eq_iff (quasi _) hf).mp (wire f).exists_wire.choose_spec.2

private def comp (u : Wire A B) (v : Wire B C) : Wire A C :=
  wire (reprWire v ∘ₑ reprWire u)

private theorem wire_comp {f : Value A B} {g : Value B C} (hf : Quasi f) (hg : Quasi g) :
    comp (wire f) (wire g) = wire (g ∘ₑ f) :=
  wire_tiny (((tiny_repr hg).pre_sub _).trans (hg.post_tiny (tiny_repr hf)))

private abbrev seed (s : HeckeWeil.Ent.Scale) : ShaFiniteness.AddSeed where
  Obj := Reg s
  nonempty := ⟨.unit s⟩
  Hom A B := Wire B A
  id A := wire (Value.id A)
  comp := comp
  prod A B := A ×ₑ B
  fst A B := wire (Value.inl A B)
  snd A B := wire (Value.inr A B)
  inl A B := wire (Value.fst A B)
  inr A B := wire (Value.snd A B)
  id_comp u := by
    obtain ⟨f,hf,rfl⟩ := u.exists_wire
    exact wire_comp .id hf
  comp_id u := by
    obtain ⟨f,hf,rfl⟩ := u.exists_wire
    exact wire_comp hf .id
  assoc u v w := by
    obtain ⟨f,hf,rfl⟩ := u.exists_wire
    obtain ⟨g,hg,rfl⟩ := v.exists_wire
    obtain ⟨h,hh,rfl⟩ := w.exists_wire
    rw [wire_comp hf hg, wire_comp (hg.comp hf) hh, wire_comp hg hh,
      wire_comp hf (hh.comp hg), Value.comp_assoc]
  add_comp u v w := by
    obtain ⟨f,hf,rfl⟩ := u.exists_wire
    obtain ⟨g,hg,rfl⟩ := v.exists_wire
    obtain ⟨h,hh,rfl⟩ := w.exists_wire
    rw [← wire_add hf hg, wire_comp (hf.add hg) hh,
      wire_comp hf hh, wire_comp hg hh, ← wire_add (hh.comp hf) (hh.comp hg)]
    exact wire_tiny (hh.add_mod ..)
  comp_add u v w := by
    obtain ⟨f,hf,rfl⟩ := u.exists_wire
    obtain ⟨g,hg,rfl⟩ := v.exists_wire
    obtain ⟨h,hh,rfl⟩ := w.exists_wire
    rw [← wire_add hg hh, wire_comp hf (hg.add hh), wire_comp hf hg, wire_comp hf hh]
    exact wire_add (hg.comp hf) (hh.comp hf)
  fst_inl _ _ := wire_comp .inl .fst
  snd_inr _ _ := wire_comp .inr .snd
  fst_inr _ _ := (wire_comp .inl .snd).trans (wire_zero ..)
  snd_inl _ _ := (wire_comp .inr .fst).trans (wire_zero ..)
  total A B := by
    rw [wire_comp .fst .inl, wire_comp .snd .inr,
      ← wire_add (Quasi.inl.comp .fst) (Quasi.inr.comp .snd)]
    exact congrArg wire (by ext <;> simp)

end PrintAux

/-! ## Emitter domains and their books -/

variable {G : Geo s} [ProjLaw G]

@[expose] public section

variable [EmAPI]

/-- A closed subdomain of the cap used for the book. -/
structure PrintDomain (G : Geo s) [ProjLaw G] where
  good {A} : Em G A → Prop
  d : ℝ
  nonneg : 0 ≤ d
  closed (A) : IsClosed {x : Em G A | good x}
  cap {A} {x : Em G A} (hx : good x) : InCap 0 d x
  floor (A) : good (anchor 0 : Em G A)
  ceiling (A) : good (anchor d : Em G A)
  inf {A} {x y : Em G A} (hx : good x) (hy : good y) : good (x ⊓ y)
  sup {A} {x y : Em G A} (hx : good x) (hy : good y) : good (x ⊔ y)
  image {A B} {f : Value A B} (hf : Quasi f) {y} (hy : good y) : good (pull 0 f y)
  preimage {A B} {f : Value A B} (hf : Quasi f) {x} (hx : good x) : good (push d f x)

/-- Printing the domain as cuts in a length category. -/
structure PrintDomain.Print (D : PrintDomain G) extends Book s where
  read {A} : toBook.Cut A → Em G A
  good {A} (X : toBook.Cut A) : D.good (read X)
  exists_read {A} (x : Em G A) (hx : D.good x) : ∃ X, read X = x
  len_read {A} (X : toBook.Cut A) : len (read X) = len X
  read_le {A} {X Y : toBook.Cut A} : read X ≤ read Y ↔ X ≤ Y
  read_inf {A} (X Y : toBook.Cut A) : read (X ⊓ Y) = read X ⊓ read Y
  read_sup {A} (X Y : toBook.Cut A) : read (X ⊔ Y) = read X ⊔ read Y
  read_bot (A) : read (⊥ : toBook.Cut A) = anchor 0
  read_top (A) : read (⊤ : toBook.Cut A) = anchor D.d
  read_map {A B} {f : Value A B} (hf : Quasi f) (Y : toBook.Cut B) :
    read ((map f).map Y) = pull 0 f (read Y)
  read_comap {A B} {f : Value A B} (hf : Quasi f) (X : toBook.Cut A) :
    read ((map f).comap X) = push D.d f (read X)

/-- The realization theorem used here (at fixed universes). -/
def StrictRealizer : Prop :=
  ∀ {S : ShaFiniteness.AddSeed.{1,0}} (D : ShaFiniteness.Doctrine.{1} S), D.Strict → D.Realizable

end

namespace PrintDomain

open PrintAux

variable {A B : Reg s}
variable [MapAPI] (D : PrintDomain G)

/-! ## The doctrine -/

private abbrev Ply (D : PrintDomain G) (A : Reg s) := {x : Em G A // D.good x}

private def backward (u : Wire A B) (x : D.Ply A) : D.Ply B :=
  ⟨push D.d (reprWire u) x.val, D.preimage (quasi u) x.property⟩

private def forward (u : Wire A B) (y : D.Ply B) : D.Ply A :=
  ⟨pull 0 (reprWire u) y.val, D.image (quasi u) y.property⟩

variable [EA G]

private theorem backward_wire {f : Value A B} (hf : Quasi f) (x : D.Ply A) :
    (D.backward (wire f) x).val = push D.d f x.val :=
  (quasi _).push_tiny (tiny_repr hf) _ _

private theorem forward_wire {f : Value A B} (hf : Quasi f) (y : D.Ply B) :
    (D.forward (wire f) y).val = pull 0 f y.val :=
  (quasi _).pull_tiny (tiny_repr hf) _ _

private theorem gc (u : Wire A B) : GaloisConnection (D.forward u) (D.backward u) := by
  intro y x
  change pull 0 _ y.val ≤ x.val ↔ y.val ≤ push D.d _ x.val
  rw [(quasi u).pull_le_iff (D.cap x.property).1,
      (quasi u).le_push_iff (D.cap y.property).2]

private def meet (x y : D.Ply A) : D.Ply A :=
  ⟨_, D.inf x.property y.property⟩

private theorem backward_sub (u v : Wire A B) (x : D.Ply A) :
    D.meet (D.backward u x) (D.backward v x) ≤ D.backward (u - v) x := by
  generalize hm : D.meet (D.backward u x) (D.backward v x) = y
  have hy : (D.forward u y).val ⊔ (D.forward v y).val ≤ x.val := sup_le
    ((D.gc ..).mpr (by rw [← hm]; exact inf_le_left (α := Em G B)))
    ((D.gc ..).mpr (by rw [← hm]; exact inf_le_right (α := Em G B)))
  obtain ⟨f,hf,rfl⟩ := u.exists_wire
  obtain ⟨g,hg,rfl⟩ := v.exists_wire
  rw [D.forward_wire hf, D.forward_wire hg] at hy
  rw [← wire_sub hf hg, ← D.gc]
  change (D.forward _ y).val ≤ x.val
  rw [D.forward_wire (hf.sub hg)]
  exact (hf.pull_sub hg ..).trans hy

private theorem backward_id (x y : D.Ply A) :
    x ≤ D.backward (wire (Value.id A)) y ↔ x ≤ y := by
  change x.val ≤ (D.backward _ y).val ↔ x.val ≤ y.val
  rw [D.backward_wire .id, push_id, inf_eq_left.mpr (D.cap y.property).2]

private theorem backward_zero (x : D.Ply A) (y : D.Ply B) :
    x ≤ D.backward 0 y := by
  change x.val ≤ (D.backward _ y).val
  rw [← wire_zero, D.backward_wire .zero, push_zero]
  exact (D.cap x.property).2

private theorem backward_comp {C : Reg s} (u : Wire A B) (v : Wire B C)
    (z : D.Ply C) (x : D.Ply A) :
    z ≤ D.backward (comp u v) x ↔ z ≤ D.backward v (D.backward u x) := by
  obtain ⟨f,hf,rfl⟩ := u.exists_wire
  obtain ⟨g,hg,rfl⟩ := v.exists_wire
  rw [wire_comp hf hg, Subtype.mk_le_mk, Subtype.mk_le_mk,
    D.backward_wire (hg.comp hf), D.backward_wire hg, D.backward_wire hf, hg.push_comp hf]

private abbrev doctrine : ShaFiniteness.Doctrine (seed s) where
  Cut A := D.Ply A
  bounds A := {
    bot := ⟨_, D.floor A⟩
    top := ⟨_, D.ceiling A⟩
    bot_le x := (D.cap x.property).1
    le_top x := (D.cap x.property).2 }
  min _ := ⟨D.meet⟩
  le_inf {A} := le_inf_iff (α := Em G A)
  pull := D.backward
  push := D.forward
  gc := D.gc
  pull_id := D.backward_id
  pull_comp := D.backward_comp
  pull_zero := D.backward_zero
  pull_sub := D.backward_sub
  wt x := len x.val
  wt_mono {_} _ _ h := len_mono h
  wt_bot A := by change len (anchor 0 : Em G A) = 0; simp
  wt_push u y := by
    have h := (quasi u).len_pull 0 (D.cap y.property).2
    rw [gap, len_anchor, mul_zero, sub_zero] at h
    exact sub_eq_iff_eq_add.mp h.symm |>.symm

private theorem strict : D.doctrine.Strict :=
  fun {_ U V} h k => show V.val ≤ U.val from (eq_of_len_eq h k).ge

/-! ## Consequences of realization -/

variable {D} {C : ShaFiniteness.Stage}
variable (R : D.doctrine.Realization C)

private def get (X : (R.obj A).Cut) : Em G A :=
  ((R.surj A X).choose).val

private theorem good_get (X : (R.obj A).Cut) : D.good (get R X) := ((R.surj A X).choose).property

private theorem get_cut (x : D.Ply A) : get R (R.cut x) = x.val :=
  let h := R.cut_eq.mp (R.surj A (R.cut x)).choose_spec
  le_antisymm h.1 h.2

private theorem exists_get (x : Em G A) (hx : D.good x) : ∃ X, get R X = x :=
  ⟨_, get_cut R ⟨x,hx⟩⟩

private theorem get_le {X Y : (R.obj A).Cut} : get R X ≤ get R Y ↔ X ≤ Y := by
  obtain ⟨x,rfl⟩ := R.surj A X
  obtain ⟨y,rfl⟩ := R.surj A Y
  rw [get_cut, get_cut, R.cut_le]
  rfl

private theorem inj_get {X Y : (R.obj A).Cut} (h : get R X = get R Y) : X = Y :=
  le_antisymm ((get_le R).mp h.le) ((get_le R).mp h.ge)

private theorem get_len (X : (R.obj A).Cut) : len (get R X) = len X := by
  obtain ⟨x,rfl⟩ := R.surj A X
  rw [get_cut, R.len_cut]

private theorem get_inf (X Y : (R.obj A).Cut) : get R (X ⊓ Y) = get R X ⊓ get R Y := by
  obtain ⟨x,rfl⟩ := R.surj A X
  obtain ⟨y,rfl⟩ := R.surj A Y
  rw [← R.cut_inf, get_cut, get_cut, get_cut]
  rfl

private theorem get_sup (X Y : (R.obj A).Cut) : get R (X ⊔ Y) = get R X ⊔ get R Y := by
  obtain ⟨Z,h⟩ := exists_get R _ (D.sup (good_get R X) (good_get R Y))
  apply le_antisymm
  · rw [← h, get_le, sup_le_iff, ← get_le R, ← get_le R, h]
    exact ⟨le_sup_left, le_sup_right⟩
  · exact sup_le ((get_le R).mpr le_sup_left) ((get_le R).mpr le_sup_right)

private theorem get_bot (A : Reg s) : get R (⊥ : (R.obj A).Cut) = anchor 0 := by
  rw [← R.cut_bot, get_cut]; rfl

private theorem get_top (A : Reg s) : get R (⊤ : (R.obj A).Cut) = anchor D.d := by
  rw [← R.cut_top, get_cut]; rfl

private theorem get_map {f : Value A B} (hf : Quasi f) (Y : (R.obj B).Cut) :
    get R ((R.map (wire f)).map Y) = pull 0 f (get R Y) := by
  obtain ⟨y,rfl⟩ := R.surj B Y
  rw [← R.cut_push, get_cut, get_cut]
  exact D.forward_wire hf y

private theorem get_comap {f : Value A B} (hf : Quasi f) (X : (R.obj A).Cut) :
    get R ((R.map (wire f)).comap X) = push D.d f (get R X) := by
  obtain ⟨x,rfl⟩ := R.surj A X
  rw [← R.cut_pull, get_cut, get_cut]
  exact D.backward_wire hf x

private theorem get_d1 (X Y : (R.obj A).Cut) : d1 (get R X) (get R Y) = d1 X Y := by
  simp only [d1, gap, ← get_inf, get_len]

private theorem closedRank (A : Reg s) : ClosedRank (R.obj A).Cut where
  strict := ⟨fun {X Y} h => by
    rw [← get_len R X, ← get_len R Y]
    exact strictMono_len (lt_of_le_not_ge ((get_le R).mpr h.le) (mt (get_le R).mp h.not_ge))⟩
  seq U h := by
    have c : CauchySeq (fun n => get R (U n)) := by
      refine Metric.cauchySeq_iff.mpr (fun ε hε => ?_)
      have hd : 0 < D.d + 1 := add_pos_of_nonneg_of_pos D.nonneg zero_lt_one
      obtain ⟨N,hN⟩ := h (ε^2 / (D.d+1)) (by positivity)
      refine ⟨N, fun m hm n hn => (sq_lt_sq₀ dist_nonneg hε.le).mp ?_⟩
      apply lt_of_le_of_lt (dist_sq_cap (D.cap (good_get R _)) (D.cap (good_get R _)))
      rw [get_d1, sub_zero]
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (d1_nonneg ..))
        ((lt_div_iff₀' hd).mp (hN m hm n hn))
    obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete c
    have hx' : D.good x :=
      (D.closed A).mem_of_tendsto hx (Filter.Eventually.of_forall (fun n => good_get R (U n)))
    obtain ⟨X,rfl⟩ := exists_get R x hx'
    refine ⟨X, fun ε hε => ?_⟩
    have g := (hx.dist tendsto_const_nhds (b := get R X)).const_mul (Real.sqrt (rate (Em G A)))
    rw [dist_self, mul_zero] at g
    refine Filter.eventually_atTop.mp ?_
    filter_upwards [g.eventually (gt_mem_nhds hε)] with n hn
    rw [← get_d1 R]
    exact (d1_le ..).trans_lt hn

include R in
private theorem full : C.Full := by
  apply ShaFiniteness.Stage.full_of_closedRank
  intro Y
  obtain ⟨A,d,n,_,⟨e⟩⟩ := R.gen Y
  exact e.hom.closedRank_of_surjective e.surjective (d.closedRank_interval n (closedRank R A))

open ShaFiniteness.Stage.Obj

private theorem injective {f : Value A B} (hf : Onto f) :
    Function.Injective (R.map (wire f)) := by
  apply Hom.ker_eq_bot.mp
  apply inj_get R
  rw [Hom.ker, get_comap R hf.quasi, get_bot, get_bot,
    hf.push_eq_project (anchor_mono D.nonneg), hf.project_anchor]

private theorem surjective {f : Value A B} (hf : MonoMap f) :
    Function.Surjective (R.map (wire f)) := by
  apply Hom.range_eq_top.mp
  apply inj_get R
  rw [Hom.range, get_map R hf.quasi, get_top, get_top,
    hf.pull_eq_restrict (anchor_mono D.nonneg), hf.restrict_anchor]

private def realizePrint : D.Print where
  C := C
  full := full R
  ob := R.obj
  map f := R.map (wire f)
  map_id := R.map_id
  map_comp hg hf := by
    rw [← wire_comp hf hg]
    exact R.map_comp ..
  map_add hf hg := by
    rw [wire_add hf hg]
    exact R.map_add ..
  map_congr h := by rw [wire_tiny h]
  map_junk hf := by
    rw [wire_junk hf]
    exact R.toModel.map_zero
  map_injective hf := injective R hf
  map_surjective hf := surjective R hf
  read := get R
  good := good_get R
  exists_read := exists_get R
  len_read := get_len R
  read_le := get_le R
  read_inf := get_inf R
  read_sup := get_sup R
  read_bot := get_bot R
  read_top := get_top R
  read_map hf := get_map R hf
  read_comap hf := get_comap R hf

/-- Print any domain. -/
public theorem exists_print (hr : StrictRealizer) (D : PrintDomain G) : Nonempty D.Print := by
  obtain ⟨_,_,_,⟨R⟩⟩ := hr D.doctrine D.strict
  exact ⟨realizePrint R⟩

end PrintDomain
end OAI.NumberTheory.BSD.C02
