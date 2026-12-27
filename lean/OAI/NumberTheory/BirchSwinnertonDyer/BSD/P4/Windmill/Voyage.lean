module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Windmill.Vary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Crown
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings.Raft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Setting
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Chase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Woven
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.OnCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Windmill.Dory
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Windmill.Yard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Windmill.Equator
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull


noncomputable section
set_option maxHeartbeats 50000

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Windmill

open _root_.CategoryTheory CategoryTheory Category Limits Preadditive
open Weft P3 Paired Probe SharedCat Adic

/-! ## Echo yearns for blockwise tests; slice costs -/

section echo

variable {P : Probe.{0}} {R S : ℤ → P.RAb} (s : Sums R) (t : Sums S)

private lemma basic_d (i : ℤ) : (Blocks.basic R).d s i = basic s i := by
  obtain ⟨i,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by simp⟩
  apply echo_ext s <;> apply echo_ext' s
  · rw [Blocks.echo_d_πecho]; simp [basic]
  · rw [Blocks.inr_d_πecho]; simp [basic]
  · rw [Blocks.echo_d_snd]; simp [basic]
  · rw [Blocks.inr_d_snd]; simp [basic]

private lemma echo_of_blocks (ρ : ∀ i, Retract (S i) (R i)) (x : Blocks R)
    (h : ∀ k i, (𝟙 _ - (ρ i).r ≫ (ρ i).i) ≫ (x - Blocks.basic _).get k i = 0) :
    Echo s t ρ (x.d s) := by
  intro i
  have a : Inter 0 (x - Blocks.basic _) (fun i => 𝟙 _ - (ρ i).r ≫ (ρ i).i) :=
    Inter.of_get (fun k i => by rw [h, Blocks.zero_get, zero_comp])
  simpa only [whole, BinSum.map_map, BinSum.map_id, zero_comp,
    BinSum.map_sub, Blocks.zero_d, Blocks.sub_d, basic_d] using a.d s s i

end echo

open P5.Delta Log Soundings Subobject

private lemma scale_maps {P : Probe.{0}} {p : ℕ} {X Y : P.RAb} (f : X ⟶ Y)
    (U : Subobject X) (V : Subobject Y) (n : ℕ) :
    scale p n (U.push f) ≤ V ↔ MapsTo (p^n • f) U V := by
  rw [scale_nat, ← push_comp, comp_nsmul, comp_id, MapsTo]

variable {s : Setting} {b : Soundings} {h : brisk s b}

local notation "F" => toAdic s.R s.p
local notation "U" => vat s.R s.p

variable {J : Raw s.W.AQ} {φ : J ⟶ J}
  (w : Winder s b h φ)

private lemma keeps (i) (x) :
    MapsTo ((F).map (w.swatch i x)) (U _) (U _) := by
  obtain ⟨u, eq⟩ := w.integral_swatch i x
  rw [← eq]
  exact maps_vat_rat ..

private lemma maps_sum {C : Type*} [Category* C] [Abelian C] {X Y : C}
    {A : Subobject X} {B : Subobject Y} {ι : Type*} [Fintype ι]
    {f : ι → (X ⟶ Y)} (hf : ∀ i, MapsTo (f i) A B) :
    MapsTo (∑ i, f i) A B :=
  Finset.sum_induction _ (MapsTo · A B) (fun _ _ => MapsTo.add) (.zero ..) fun _ _ => hf _

private lemma slice_cost {e : b.Runs (s.B.pair s.Y) s.p}
    (cost : BoundD s.p _ (shelf s.p (terms s b)) e.d) :
    BoundD s.p _ (shelf s.p (terms s b)) (still s.p (terms s b) w.toGlide) := by
  apply Bounded.lighter cost |>.big |>.mono
  intro i n
  rw [scale_maps,scale_maps]
  intro a
  change MapsTo (_ • (F).map (w.d₀ i)) (U _) (U _)
  rw [w.slice]
  simp only [Functor.map_sum, Finset.smul_sum]
  refine maps_sum fun x => maps_sum fun y => ?_
  split_ifs
  · rw [Functor.map_comp, Functor.map_comp, ← Preadditive.comp_nsmul, ← Preadditive.nsmul_comp]
    exact (keeps w i x).comp (a.comp (keeps w _ y))
  · rw [Functor.map_zero, smul_zero]
    exact .zero ..

end BSD.P4.Windmill

namespace BSD.P4.Windmill
open _root_.CategoryTheory CategoryTheory Category Limits Preadditive Subobject
open P3 Paired SharedCat Adic _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open Weft Landing P5.Delta Log Canister Filling Soundings

/-! ## Working depths -/

variable (s : Setting)

private lemma odd : s.p.val ≠ 2 := by
  have h := s.large
  intro e
  rw [e] at h
  have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<((2:ℕ):ℝ))
  norm_num at *
  nlinarith [T₀_large]

private def bigger (a : Soundings) : Soundings where
  β p i := 4 * a.β p i
  one_le p i := by linarith [a.one_le p i]
  ceil_eq p i := by
    rw [← a.ceil_eq p i,
      show (4:ℝ) = (↑(4:ℤ):ℝ) from by simp, ← Int.cast_mul, Int.ceil_intCast]
  poly p := (Poly.const ..).mul (a.poly p)
  slow p i j h := by linarith [a.slow p i j h]

private lemma le_bigger (a : Soundings) : a ≤ bigger a := by
  intro p i
  change _ ≤ 4 * a.β p i
  linarith [a.one_le p i]

private lemma burst {a : Soundings} (h : brisk s a) (k : Tag) (i : ℤ) :
    ((riff (s.B.pair s.Y)).get k i).Allows s.p (a.β s.p i) ((bigger a).β s.p (k.dst i)) :=
  (h k i s.p _ le_rfl).mono le_rfl (by
    change 4 * a.β _ _ ≤ _
    linarith [a.slow s.p i _ (tag_near k i), a.one_le s.p i])

private def mid (a : Soundings) (i : ℤ) : ℝ := 2 * a.β s.p i / Real.log s.p

private lemma find (u : ℤ → ℝ) (hu : Poly degree u) :
    ∃ a, brisk s a ∧ u ≤ mid s a := by
  let f i := u i * Real.log s.p
  obtain ⟨a,h,high⟩ := ((s.B.eventually_brisk s.Y).and
    (Soundings.eventually_ge (fun _ => f) (fun _ => hu.mul (.const ..)))).exists
  refine ⟨a,h,fun i => (le_div_iff₀ (Local.log_pos s.p)).mpr ?_⟩
  exact (high s.p i).trans (by linarith [a.one_le s.p i])

/-! ## Projection on slots -/

variable {s} {a : Soundings}

variable {m : ∀ i, ((s.B.pair s.Y).R i).Mobile s.p} {r : Radius s.p} {j : ℕ}
variable (c : Crown r j (Raft.slot (X := s.B.pair s.Y) ⟨m,0⟩) (mid s a))

local notation "H" => s.B.pair s.Y
local notation "b" => bigger a
local notation "F" => toAdic s.R s.p
local notation "t" => r.high (0+j)

private abbrev Mast (i : ℤ) :=
  Yard (m i) (a.nonneg s.p i) (le_bigger a s.p i) (c.ref i)
    (r := r.cut) («t» := t) (c.route 0 i) (c.route (0+j) i)

private lemma mast (i : ℤ) : Nonempty (Mast c i) := by
  have l : 0 ≤ 0+j := Nat.zero_le _
  apply yard _ _ _ ⟨c.rapid.rational i, c.rapid.span i⟩ (c.origin i).le (c.start_section i)
    _ (r.high_mono l) (c.inc_route l i)
  · apply c.cut_off
    erw [ofLE_arrow, imageSubobject_mono, mk_arrow]
    change _ ≤ ((m i).slot 0).U t _
    rw [(m i).slot_base, (m i).slot_U]
    apply Shore.beach_anti
    change 0 + _ ≤ 4 * a.β _ _
    rw [zero_add, mid, mul_assoc, div_mul_cancel₀ _ (Local.log_pos s.p).ne']
    linarith
  intro u k
  apply image_le_iff.mp
  apply (c.start_support k).trans
  change ((m i).slot 0).U _ _ ≤ _
  rw [coastU, (m i).slot_base, (m i).slot_U]
  apply Shore.beach_anti
  rw [Splice.depth, zero_add, mid, mul_assoc, div_mul_cancel₀ _ (Local.log_pos s.p).ne']
  linarith [a.one_le s.p i]

/-! ## Echo test -/

variable (ha : brisk s a)

include ha in
private lemma hb : brisk s b := ha.mono (le_bigger a)

variable {c} (y : ∀ i, Mast c i)

local notation "Z" => distaff b H s.p
local notation "ρ" => fun i => Yard.ρ (y i)
local notation "X" => std c.V.R

include ha in
private lemma pure_echo {D : Blocks (thread s b)} (h : Elastic s b D) :
    Echo Z X ρ ((D.map F).d Z) := by
  apply echo_of_blocks
  intro k i
  obtain ⟨g,w⟩ := h a k i (le_bigger a s.p i) (burst s ha k i)
  rw [← Blocks.map_basic, ← Blocks.map_sub, Blocks.map_get, ← w, Functor.map_comp]
  have v := Yard.cut (y i)
  rw [sub_comp, id_comp, assoc, ← assoc (Yard.ρ _).i, ← assoc]
  exact sub_eq_zero.mpr (congrArg (· ≫ _) v.symm)

/-! ## Chain map test -/

private abbrev fleets := (hb ha).runs (Weft.seas s) s.hp
local notation "D" => Blocks.map F (Runs.wind (fleets ha))

variable (g : Shift (s.B.pair s.Y) r.cut (r.high (0+j)))

private lemma cast_restrict {C : Type*} [Category* C] [Abelian C] {A B : C}
    {U : Subobject A} {V : Subobject B} {f f' : A ⟶ B}
    (h : MapsTo f U V) (k : MapsTo f' U V) (e : f = f') :
    h.restrict = k.restrict := by cases e; rfl

local notation "nn" => Soundings.nonneg b s.p

variable (c) in
include g in
private lemma cross (k : Tag) (i : ℤ) :
    Landing.wing (m i) r.cut (nn i) ≫ (D).get k i =
      (c.pass 0 k i).restrict ≫ Landing.wing (m _) t (nn _) := by
  rw [Blocks.map_get, Runs.wind_get]
  have z (i) : ((b).pin s.S i) (.finite s.p) = -0 := by rw [neg_zero, pin_off _ s.hp]
  erw [wing_map (m i) (m _) ((hb ha).pays (Weft.seas s) g k i)
    _ _ ((b).pin_nonpos _ _) ((b).pin_nonpos _ _) (z i) (z _).le _ (nn _)]
  congr 1
  exact cast_restrict _ _ (Blocks.map_get ..).symm

private lemma box {C : Type*} [Category* C] {A B I J K L : C}
    {w : A ⟶ B} {v : B ⟶ I} {q : A ⟶ I}
    {w' : J ⟶ K} {v' : K ⟶ L} {q' : J ⟶ L}
    {f : A ⟶ J} {h : B ⟶ K} {i : I ⟶ L}
    (p : w ≫ v = q) (p' : w' ≫ v' = q')
    (l : w ≫ h = f ≫ w') (u : q ≫ i = f ≫ q') :
    w ≫ v ≫ i = w ≫ h ≫ v' := by
  rw [← assoc, ← assoc, p, l, u, assoc, p']

include g in
private lemma connect : Paired.Inter D c.V.blocks (fun i => (ρ i).r) := by
  apply Inter.of_get
  intro k i
  apply wing_ext (r := r.cut) (m i) (c.rapid.rational _) (nn i)
  exact box (y i).start (y _).later (cross c ha g k i) (c.square _ _ _)

/-! ## Cost tests -/

local notation "gains" u:arg => fun i => gained (m i) (nn i) u

include c g in
private lemma gained_pass : Pass D (gains r.cut) (gains t) := by
  intro k i
  unfold gained
  erw [MapsTo, ← image_comp, cross c ha g, image_comp]
  exact push_le_image ..

private lemma jump (k : ℤ) : Poly degree (fun i => degree (i+k)) := by
  simp only [degree, Int.cast_add]
  exact (Poly.refl _).add (.const ..)

private lemma close_total {P : Probe} {R : ℤ → P.RAb} (l : Sums R)
    {p : ℕ} {U V : ∀ i, Subobject (R i)}
    (h : Close p degree U V) :
    Close p degree (l.total U) (l.total V) :=
  ((h.reindex (· - 1) (jump (-1))).push (fun i => (l i).inl)).sup
    (h.push (fun i => (l i).inr))

variable {h : ℕ} (height : ∀ i, ((m i).slot 0).height = h)

local notation "A" => shelf s.p (terms s b)
local notation "B" => Sums.total X c.ref

include height in
private lemma cost (n : ℕ) :
    Close s.p degree ((Z).total (gains (r.high n))) A := by
  refine Close.trans (close_total _ (V := (b).staple H s.p) ?_) (Close.of_eq (pair_staple b H s.p))
  refine ⟨gained_lighter _ _ ((b).poly _) height _, .of_le (fun i => ?_)⟩
  exact (wing_vat (m i) (nn i)).ge.trans (gained_mono _ _ (r.high_nonneg n))

/-! ## Winding on the quotient -/

include y g height in
private def project (w : Elastic s b (fleets ha).wind) :
    Project s.p Z X A B ((D).d Z) (c.V.blocks.d X) where
  «ρ» := ρ
  comm i := ((connect ha y g).d Z X i).symm
  echo := pure_echo ha y w
  down := by
    refine Bounded.mono (.of_push_le fun i => ?_) (cost (r := r) height 0).2 (.refl ..)
    exact (BinSum.mapsTo_map ..).mpr ⟨(y _).down, (y _).down⟩
  up := by
    refine Bounded.mono (.of_push_le fun i => ?_) (.refl ..) (cost (r := r) height 0).1
    exact (BinSum.mapsTo_map ..).mpr ⟨(y _).up, (y _).up⟩
  bound := by
    refine Bounded.mono (.of_push_le fun i => ?_) (cost (r := r) height 0).2
      ((cost (r := r) height (0+j)).1.reindex (·+1) (jump 1))
    exact (gained_pass (c := c) ha g).d Z i

private lemma mapped : (fleets ha).d = (D).d Z :=
  funext fun _ => Blocks.map_d F _ (terms s b) _

include y g height in
private lemma voyage (flow : s.Y.obj.Flow) (W : Bundle s b (hb ha))
    (glide : Glide.Flows.{1,1} W.w.toGlide) :
    Nonempty (Vary s.p X (c.V.blocks.d X) B
      (-((s.Y.obj.crys s.p).valuation * Real.log s.p))) := by
  let u := project ha y g height W.w.elastic
  obtain ⟨iso,val⟩ := price flow W
  rw [← val]
  refine varies W.w.toGlide u ?_ ?_ (odd s) glide W.w.mild iso ?_
  · intro i
    rw [W.w.total]
    exact congrFun (mapped ha) i
  · have e : still s.p (terms s b) W.w.toGlide =
        ((Blocks.ofD (terms s b) W.w.d₀).map F).d Z := by
      funext i
      exact (congrArg (F).map (Blocks.d_ofD (terms s b) W.w.d₀ i).symm).trans
        (Blocks.map_d F _ (terms s b) i)
    rw [e]
    exact pure_echo ha y W.w.elastic₀
  refine slice_cost W.w (e := fleets ha) ?_
  rw [mapped ha]
  exact u.bound

end BSD.P4.Windmill

namespace BSD.P4.Windmill

open _root_.CategoryTheory CategoryTheory
open P5.Delta P3.Paired Canister Filling Soundings _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-- Variation with crystalline price on actual shallow slots. -/
public theorem destination (s : Setting) (flow : s.Y.obj.Flow)
    (m : ∀ i, ((s.B.pair s.Y).R i).Mobile s.p)
    {h : ℕ} (height : ∀ i, ((m i).slot 0).height = h)
    (r : Radius s.p) (j : ℕ)
    (shift : Shift (s.B.pair s.Y) (r.high 0) (r.high (0+j)))
    (u : ℤ → ℝ) (hu : Poly degree u) :
    ∃ S : ℤ → ℝ, u ≤ S ∧ Poly degree S ∧
      (∀ i k, |k-i| ≤ 2 → S k ≤ 2 * S i) ∧
      ∀ c : Crown r j (Raft.slot (X := s.B.pair s.Y) ⟨m,0⟩) S,
        Nonempty (Vary s.p (std c.V.R)
          (c.V.blocks.d _) ((std c.V.R).total c.ref)
          (-((s.Y.obj.crys s.p).valuation * Real.log s.p))) := by
  obtain ⟨a,ha,high⟩ := find s u hu
  refine ⟨mid s a,high,?_,?_,fun c => ?_⟩
  · unfold mid
    simp only [div_eq_mul_inv]
    exact ((Poly.const ..).mul (a.poly s.p)).mul (.const ..)
  · intro i k e
    rw [mid,mid,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [a.slow s.p i k e]) (Local.log_pos s.p).le
  · exact voyage ha (fun i => (mast c i).some) shift height flow
      (Weft.woven s (bigger a) (hb ha)) (Weft.woven_flows s _ (hb ha))

end BSD.P4.Windmill

end OAI.NumberTheory.BirchSwinnertonDyer
