module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.AtBay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Fit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Padding
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Estimate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Cove.Control.Turn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Grate.Moire
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tide

/-!
# Turn through the colours

At the new centre, intertwine clocks by card Row-Col: fixed
diagonality for the stripe cuts. Combined with static turns,
this gives Turning. Sharp clock and colour price, EW from
the ordinary turn bound.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Atoll

open P4 OpenPort _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol Log
variable {I J : Type} {B : Basin}

section
variable (D : Atoll B) (a : D.Test)

private lemma clock_exp {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C]
    [CostLinear ℝ C] {X Y : PropCat C} (x : Clock X) (y : Clock Y) (e : x.face = y.face)
    {g : (PMCat.static C).obj X ⟶ (PMCat.static C).obj Y}
    (h : ∃ f, g = (PMCat.static C).map f)
    (k : ∀ n, (PMCat.static C).map (x.bits.bit n) ≫ g =
      g ≫ (PMCat.static C).map (y.bits.bit n)) :
    x.exp ≫ g = g ≫ y.exp := by
  obtain ⟨f, rfl⟩ := h
  exact x.exp_square y e fun n => (PMCat.static C).map_injective (by
    rw [Functor.map_comp, Functor.map_comp, k])

abbrev headCell := D.moor a rfl

abbrev stripeCmd (s) (hs : IsSector a.face s) :
    Expr (D.CellStep a.center) (D.headCell a) (D.headCell a) :=
  .single (.cut s hs)

variable (v : places D.d)

abbrev sweep (A : Coeff) (s : Set (ℝ → ℝ)) :
    wetL ((D.stone a).betti A).pool v.val ⟶ wetL ((D.stone a).betti A).pool v.val :=
  (D.c.pmL (.template A) v).cut a s

lemma stripe_tread (A : Coeff) (s) (hs : IsSector a.face s) :
    (D.mark (D.stripeCmd a s hs)).tread v A = D.sweep a v A s :=
  Expr.eval_single (D.c.pmL (.template A) v).val (.cut s hs)

abbrev hand (A : Coeff) (s : a.Socket) :
    wetL ((D.stone a).betti A).pool v.val ⟶ wetL ((D.stone a).betti A).pool v.val :=
  (D.c.clockL (.template A) v s).exp

local notation "inlet" => Braid.col (stone D a) v regular (eye 1)
local notation "outlet" => Braid.row (stone D a) v regular (eye 1)

private lemma swap_bits (A : Coeff) (j : A.ι) (s) (hs : IsSector a.face s) :
    D.sweep a v A s ≫ (D.stone a).row v A j ≫ inlet =
      ((D.stone a).row v A j ≫ inlet) ≫ D.sweep a v regular s := by
  have w := D.diagonal (D.stripeCmd a _ hs)
  rw [← D.stripe_tread a v A _ hs, ← D.stripe_tread a v regular _ hs,
    ← Category.assoc, w.row, Category.assoc, ← w.col, ← Category.assoc]

lemma clock_swap (s : a.Socket) (A : Coeff) (j : A.ι) :
    D.hand a v A s ≫ (D.stone a).row v A j ≫ inlet =
      ((D.stone a).row v A j ≫ inlet) ≫ D.hand a v regular s := by
  refine clock_exp (D.c.clockL (.template A) v s) (D.c.clockL (.template regular) v s) (Eq.refl s.frame)
    (g:=(D.stone a).row v A j ≫ inlet) ?_ ?_
  · exact ⟨_, ((PMCat.static _).map_comp _ _).symm⟩
  · exact fun n => D.swap_bits a v A j _ (s.stripe_sector n)

abbrev windup (s : a.Socket) := inlet ≫ D.hand a v regular s ≫ outlet

lemma clock_row (s : a.Socket) (A : Coeff) (j : A.ι) :
    D.hand a v A s ≫ (D.stone a).row v A j = (D.stone a).row v A j ≫ D.windup a v s := by
  have h := congrArg (fun f => f ≫ outlet) (D.clock_swap a v s A j)
  simpa only [Category.assoc, Braid.col_row, ite_eq_left, Category.comp_id] using h

open Grate (shot Latch)

lemma scan (k l : ℤ) (s) (hs : IsSector a.face s) :
    Reads ((D.stone a).col (base D.d) regular (eye 1) ≫
      D.sweep a (base D.d) regular s ≫ (D.stone a).row (base D.d) regular (eye 1))
      ((frost _).map ((shot D a k l).cut s)) := by
  rw [← D.stripe_tread a (base D.d) regular _ hs]
  have h := D.reads (D.stripeCmd a _ hs) k l
  rw [stripeCmd, Expr.eval_single] at h
  exact h

abbrev latch : Latch D a (.template regular) where
  p := (D.stone a).col (base D.d) regular (eye 1)
  q := (D.stone a).row (base D.d) regular (eye 1)
  p_reads k l := ⟨_, (D.stamp_col regular (base D.d) (D.headCell a) (eye 1)).reads k l⟩
  q_reads k l := ⟨_, (D.stamp_row regular (base D.d) (D.headCell a) (eye 1)).reads k l⟩
  window := D.scan a

end

section
variable (D : Atoll B) {a b : D.Test} (h : a ≤ b)

abbrev shift : D.Step a b := .arr h
abbrev twist := D.button (.single (D.shift h))

abbrev fleck (v : places D.d) (A : Coeff) :=
  (mist B.R).map ((D.c.pondL (.template A) v).step (D.shift h))

lemma fused (v : places D.d) (A : Coeff) :
    Fused (D.fleck h v A) (((D.stone a).betti A).strand ((D.stone b).betti A) v) := by
  have r := (D.stone a).valid.rep_ferry (D.stone b).valid (D.via h)
    (A:=.template A) (q:=0) (r:=0) (.inr A.kTrivial_template)
  have e := archL_eq (f:=(D.c.bare (.template A)).step (D.shift h)) v (D.c.good _ _) r
  rw [fleck, D.c.pondL_step, e]
  exact ⟨_, rfl, rfl⟩

abbrev turn : Turn D.d (D.stone a) (D.stone b) :=
  ⟨(D.via h).star, rfl, D.fleck h, D.fused h⟩

lemma tread (v : places D.d) (A : Coeff) :
    (D.twist h).tread v A = (D.turn h).fleck v A ≫ D.hand b v A (D.shift h).socket :=
  (Expr.eval_single _ _).trans (D.c.pmL_step (.template A) v (D.shift h))

abbrev spin : (D.turn h).Spin (D.twist h) where
  zing v := D.windup b v (D.shift h).socket
  row v A j := by rw [D.tread, Category.assoc, D.clock_row]

lemma turning : (D.twist h).Turning := (D.spin h).turning

private lemma shift_spot {Y : Primary} (r : D.Lit Y) (v : places D.d) :
    (D.c.pmL Y v).step (D.shift h) = ((D.twist h).coeff r).spot v :=
  (Expr.eval_single (D.c.pmL Y v).val (D.shift h)).symm

private lemma shift_port {Y : Primary} (r : D.Lit Y) :
    (D.c.pmY ⟨Y, r⟩).step (D.shift h) = ((D.twist h).coeff r).port :=
  (Expr.eval_single (D.c.pmY ⟨Y, r⟩).val (D.shift h)).symm

lemma speed :
    (D.shift h).lo = ((D.stone a).arc (D.stone b)).lo ∧
    (D.shift h).hi = ((D.stone a).arc (D.stone b)).hi :=
  Context.link_span (a:=D.c.bay a) (b:=D.c.bay b) (.arr h)

lemma leaf (diff : a.center ≠ b.center) : b.Leaf (D.shift h).socket.j :=
  ⟨(D.shift h).retained, diff⟩

lemma covers (diff : a.center ≠ b.center) (τ) (ht : τ ∈ b.times) :
    τ (D.shift h).socket.j - τ b.center ∈
      Set.Icc ((D.stone a).arc (D.stone b)).lo ((D.stone a).arc (D.stone b)).hi := by
  rw [← (D.speed h).1, ← (D.speed h).2]
  apply (D.shift h).mem_Icc
  rw [(D.shift h).advances_move diff]
  exact (ht _ (D.leaf h diff)).ne'

end

variable (D : I → Atoll B)

abbrev ports (i) := (D i).d
abbrev scale := reach (ports D)
abbrev Trials := ∀ i, (D i).Test

lemma control : Cove.Control (scale D) (fun i => (D i).c) :=
  (Port.haven_control B (.refl (scale D))).narrow (fun i => (D i).le)

variable {D} {a b : Trials D}

abbrev rocks (a : Trials D) (i) := (D i).stone (a i)
abbrev Climbs (a : Trials D) := Slice.Test.Control (scale D) (scale D) a
abbrev Floats (a : Trials D) := Slice.Test.Fit (scale D) a

lemma firm (ha : Climbs a) : Firm (ports D) (rocks a) :=
  ha.nominal_ctrl B.toContext fun i => ((D i).c.bay (a i)).property

lemma slender (ha : Floats a) : Turn.Slender (ports D) (rocks a) :=
  ha.nominal_skinny B.toContext fun i => ((D i).c.bay (a i)).property

/-- Coarse and sharp input format (sharp on restricting to linear degree). -/
structure Swims (n : I → ℝ) (a : Trials D) : Prop where
  climbs : Climbs a
  floats {J : Type} (e : J → I) : Lin (scale (D ∘ e)) (n ∘ e) →
    Floats (D:=D ∘ e) (fun j => a (e j))

lemma Swims.firm {n} (ha : Swims n a) : Firm (ports D) (rocks a) := Atoll.firm ha.climbs

variable (h : ∀ i, a i ≤ b i)

abbrev shifts (i) := (D i).shift (h i)
abbrev lower (i) := (shifts h i).lo
abbrev upper (i) := (shifts h i).upper
abbrev turns (i) := (D i).turn (h i)

open Turn

variable (diff : ∀ i, (a i).center ≠ (b i).center)

lemma enamel {η : ℝ} (ha : Climbs a) (hb : Climbs b) (e : 0 < η) :
    Button.Glows (lower h) (upper h) η (fun i => (D i).twist (h i)) := by
  intro Y r
  have s (i) : (shifts h i).Simple := Pond.Step.simple_arr _
  constructor
  · refine ((control D).turnY (.refl _) (.refl _) r ha hb _ s e).congr ?_
    exact fun i => congrArg MatSystem.Hom.mat (congrArg (beam B.R.sat).map
      ((D i).shift_port (h i) (r i)))
  · let f : stations (ports D) → I := Sigma.fst
    refine (((control D).comp f).turnL (.refl _) (.refl _) Y (p:=fun x => x.2.val)
      (stations_height (ports D)) (ha.comp f) (hb.comp f) (fun x => shifts h (f x))
      (fun x => s x.1) e).congr ?_
    exact fun x => congrArg MatSystem.Hom.mat (congrArg (beam B.R.sat).map
      ((D x.1).shift_spot (h x.1) (r x.1) x.2))

include diff

lemma funded (hb : Floats b) {z : I → ℂ} (hz : Sky (ports D) z) (s : Strip (ports D)) :
    Money z (fun i =>
      boost (early (rocks a) (rocks b) i) (late (rocks a) (rocks b) i) (z i)) s s
      (fun i => ((D i).spin (h i)).zing (base _)) :=
  have c := Turn.ctrl (turns h) (firm hb.control)
  Grate.spin hb (fun i => (D i).latch (b i)) (fun i => (shifts h i).socket)
    (fun i => (D i).leaf (h i) (diff i)) (fun i => (turns h i).speed)
    (fun i => (D i).covers (h i) (diff i)) (c.hi.sub c.lo).expLin hz s

variable {n : I → ℝ}

lemma star_price (ha : Swims n a) (hb : Swims n b) (χ : ℤˣ) :
    Silver n (early (rocks a) (rocks b)) (late (rocks a) (rocks b))
      (fun i => (((D i).twist (h i)).scalar χ).spot (base _)) := by
  refine Turn.Spin.silver (fun i => (D i).spin (h i)) n hb.firm
    (fun i => Grate.short (D i) (b i)) ?_ χ
  intro J e hn
  exact ⟨slender (ha.floats e hn), slender (hb.floats e hn),
    fun _ => funded (fun j => h (e j)) (fun j => diff (e j)) (hb.floats e hn)⟩

lemma tape {η : ℝ} (ha : Swims n a) (hb : Swims n b) (e : 0 < η)
    {Y : Primary} (r : ∀ i, (D i).Lit Y) :
    Tone n (lower h) (upper h) η (fun i => ((D i).turning (h i)).prism (r i)) := by
  refine Button.tune ha.firm hb.firm (fun i => (D i).turning (h i))
    (enamel h ha.climbs hb.climbs e) (fun χ => ?_) r
  have lo : lower h = early (rocks a) (rocks b) := funext fun i => ((D i).speed (h i)).1
  rw [lo]
  exact (star_price h diff ha hb χ).widen (Pond.Step.lin_upper (shifts h) hb.climbs)
    (fun i => ((D i).speed (h i)).2.symm.trans_le (shifts h i).hi_le_upper)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Atoll
