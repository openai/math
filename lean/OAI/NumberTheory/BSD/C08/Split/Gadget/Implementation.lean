module

public import OAI.NumberTheory.BSD.C08.Split.GadgetGap

import OAI.NumberTheory.BSD.C08.Slot.CoreProof
import OAI.NumberTheory.BSD.C08.Split.Gadget.Operator
import OAI.NumberTheory.BSD.C08.Slot.Square

/-!
# Gadget implementation

Realize link events and the prediction operator. Transfer consistency of
the fourfold test and the predictor estimate from the scene to gadget
layouts. Apply the selection and row lemmas.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.C08.Split.GadgetProof

open Finset
open scoped BigOperators
open HeckeWeil.AR ShaFiniteness Stage Stage.Obj

section

-- Use the standing category assumptions throughout.
set_option linter.unusedSectionVars false

variable {C : Stage} [C.Full] [C.Tensor] [C.TensorFlat] [C.TensorVol] [Slot.Core C]

variable {X Y T Z Ω : C.Obj} {n L N : ℕ}
  {K : Type} [Group K] [MetricSpace K]

namespace Layout
open Scene Rows

/-! ### Quad layout -/

-- ((X U) (X V)) H → ((X X) (U V)) H → (X X) ((U V) H) →
-- (X X) (H (U V)) → (X X) ((H U) V)
def quad (X T : C.Obj) : Slot (Quad.space X T) (space X T) :=
  let f := (Slot.iso (X.interchange T X T)).tens (Slot.id T)
  let g := Slot.iso ((X ⊗ₒ X).assoc (T ⊗ₒ T) T)
  let h := (Slot.iso (T.assoc T T).symm).comp (Slot.iso ((T ⊗ₒ T).braid T))
  ((Slot.id _).tens h).comp (g.comp f)

lemma quad_one (X T : C.Obj) :
    (quad X T).comp (Quad.one X T) = path X T false U := by
  apply Slot.ext_lr <;> simp [quad, Quad.one, path, side, port]

lemma quad_two (X T : C.Obj) :
    (quad X T).comp (Quad.two X T) = path X T false H := by
  apply Slot.ext_lr <;> simp [quad, Quad.two, path, side, port]

lemma quad_three (X T : C.Obj) :
    (quad X T).comp (Quad.three X T) = path X T true H := by
  apply Slot.ext_lr <;> simp [quad, Quad.three, path, side, port]

lemma quad_four (X T : C.Obj) :
    (quad X T).comp (Quad.four X T) = path X T true V := by
  apply Slot.ext_lr <;> simp [quad, Quad.four, path, side, port]

lemma quad_pair (X T : C.Obj) :
    (quad X T).comp (Quad.pair X T) = outer X T := by
  apply Slot.ext_lr <;> simp [quad, Quad.pair, outer, outPort]

lemma gap_quad (R S : (Quad.space X T).Cut) :
    gap ((quad X T).cut R) ((quad X T).cut S) = gap R S := by
  have vol : (space X T).vol = (Quad.space X T).vol * 1 := by
    simp [space, ports, Quad.space]; ac_rfl
  rw [gap_slot _ vol, mul_one]

/-! ### Passing from X to the state object -/

private lemma ne_of_retract {j : X ⟶ₒ Y} {r : Y ⟶ₒ X}
    (hx : X.vol = 1) (h : r ∘ₒ j = X.id) :
    j ≠ 0 ∧ r ≠ 0 := by
  have e : X.id ≠ 0 := by
    intro he
    rw [← Hom.rk_id, he, Hom.rk_zero] at hx
    exact zero_ne_one hx
  constructor <;> intro hz <;> apply e <;> rw [← h, hz] <;> simp

abbrev entry (A : X.Cut) (T : C.Obj) := A.incl ⊗ₕ T.id

lemma range_entry (A : X.Cut) (T : C.Obj) :
    (entry A T).range = (Slot.left X T).cut A := by
  rw [entry, Hom.range_tens, Slot.left_cut, Cut.range_incl]
  simp

lemma ret_entry {A : X.Cut} {r : X ⟶ₒ A.sub}
    (hr : r ∘ₒ A.incl = A.sub.id) (T : C.Obj) :
    r ⊗ₕ T.id ∘ₒ entry A T = (A.sub ⊗ₒ T).id := by
  rw [entry, Hom.tens_comp_tens, hr, Hom.id_comp, id_tens_id]

def compress (f : X ⟶ₒ Y) (T : C.Obj) : space X T ⟶ₒ space Y T :=
  (f ⊗ₕ f) ⊗ₕ (ports T).id

private lemma path_square (f : X ⟶ₒ Y) (T : C.Obj) (a t) :
    (path X T a t).Square (path Y T a t) (f ⊗ₕ T.id) (compress f T) := by
  have sq : (side X a).Square (side Y a) f (f ⊗ₕ f) := by
    cases a
    · exact Slot.square_left ..
    · exact Slot.square_right ..
  exact sq.tens (Slot.square_refl _)

private lemma compress_outer {A : X.Cut} {r : X ⟶ₒ A.sub}
    (hr : r ∘ₒ A.incl = A.sub.id) (T : C.Obj) (P : (T ⊗ₒ T).Cut) :
    (compress r T).map ((outer X T).cut P ⊓ gate (ports T) A) =
      (outer A.sub T).cut P := by
  have mapA : r.map A = ⊤ := by
    calc
      _ = r.map A.incl.range := by rw [Cut.range_incl]
      _ = _ := by rw [← Hom.map_top, ← Hom.comp_map, hr, Hom.id_map]
  rw [compress, outer, outer, gate, Slot.comp_cut, Slot.comp_cut,
    inf_comm, Slot.left_cut, Slot.right_cut, ← Cut.tens_eq_inf,
    Hom.map_tens, Hom.map_tens, mapA, Hom.id_map, Slot.right_cut]
  simp

variable (b : Bank T n X) (d : Device T L) (val : Fin L → K)
    (bucket : K → Fin N) (j : Fin n)
    (A : X.Cut) (hA : len A = 1)
    {r : X ⟶ₒ A.sub}

def target : Split.Target T L K where
  val := val
  event := d.test.blocks.mask

def event (h : Fin N) : (X ⊗ₒ T).Cut :=
  (b.link d j).blocks.mask {l | bucket (val l) = h}

/-- Link events for the gadget. -/
def smallEvent (h : Fin N) : (A.sub ⊗ₒ T).Cut :=
  (entry A T).comap (event b d val bucket j h)

local notation "sc" => scene b d A hA
local notation "evt" => event b d val bucket j
local notation "se" => smallEvent b d val bucket j A

lemma scene_event (a t h) :
    (sc).eventCut val bucket a j t h =
      (path X T a t).cut (evt h) :=
  Test.place_mask (b.link d j) _ _

private lemma compress_event (hr : r ∘ₒ A.incl = A.sub.id)
    (a t h) (R : (space X T).Cut) (hR : R ≤ (sc).Y)
    (he : R ≤ (sc).eventCut val bucket a j t h) :
    (compress r T).map R ≤ (path A.sub T a t).cut (se h) := by
  have hmap : (r ⊗ₕ T.id).map ((entry A T).range ⊓ evt h) ≤ se h := by
    rw [← Hom.map_comap, ← Hom.comp_map, ret_entry hr, Hom.id_map]
    exact le_rfl
  have vn : (A.sub ⊗ₒ T).vol = 1 := by simp [Cut.vol_sub,hA,d.vol]
  refine le_trans ((compress r T).map_mono ?_) ((path_square r T a t).map_cut
    (ne_of_retract vn (ret_entry hr T)).2 hmap)
  rw [Slot.cut_inf, range_entry]
  rw [sceneY_link b d A hA a t] at hR
  rw [scene_event] at he
  exact le_inf (hR.trans inf_le_left) he

private lemma compress_read (hr : r ∘ₒ A.incl = A.sub.id)
    (i₁ i₂ i₃ i₄ : Fin N) :
    let E (a t k) := (sc).eventCut val bucket a j t k
    (compress r T).map ((sc).Y ⊓ E false U i₁ ⊓ E false H i₂ ⊓
        E true H i₃ ⊓ E true V i₄) ≤
      (quad A.sub T).cut (Quad.read se (i₁,i₂,i₃,i₄)) := by
  dsimp only
  simp only [Quad.read, Slot.cut_inf, ← Slot.comp_cut, quad_one, quad_two,
    quad_three, quad_four]
  refine le_inf (le_inf (le_inf ?_ ?_) ?_) ?_ <;>
    apply compress_event b d val bucket j A hA hr
  all_goals
    repeat' first | exact inf_le_left | exact inf_le_right | apply le_trans inf_le_left

lemma recovers {dst : Fin N → K} {ε : ℝ} (hr : r ∘ₒ A.incl = A.sub.id)
    (h : (sc).Consistent val bucket j dst ε) :
    Recovers (target d val) dst se ε := by
  intro J
  have eq :
      (quad A.sub T).cut ((Quad.pair A.sub T).cut ((target d val).event J)) =
        (compress r T).map ((sc).outer.blocks.mask J ⊓ (sc).Y) := by
    rw [← Slot.comp_cut, quad_pair, ← compress_outer hr]
    rw [show (outer X T).cut ((target d val).event J) =
      (sc).outer.blocks.mask J from (d.test.place_mask (outer X T) J).symm]
    rfl
  rw [← gap_quad, eq, Hom.gap_map]
  apply h
  intro i k c e l hl hd
  rw [← (compress r T).gc]
  refine (compress_read b d val bucket j A hA hr i k c e).trans
    ((quad A.sub T).cut_mono (le_iSup₂_of_le (i,k,c,e) ⟨l,hl,?_⟩ le_rfl))
  rw [dist_comm]
  exact hd

/-! ### Predictor layout

The raw predictor acts on

    (H tag) (U (X V))

with the second X still uncompressed. Add first X to evaluate after sending
through the row operator.
-/

section geometry

variable (X T Z)

/-- Suffix of the scene, omitting first X. -/
def rest : Slot (X ⊗ₒ ports T) (space X T) :=
  (Slot.iso (X.assoc X (ports T)).symm).comp (Slot.right ..)

/-- Picks X (second) and one port. -/
def window (t : Port) : Slot (X ⊗ₒ T) (X ⊗ₒ ports T) :=
  (Slot.id X).tens (port T t)

lemma rest_window (t) :
    (rest X T).comp (window X T t) = path X T true t := by
  apply Slot.ext_lr <;> simp [rest,window,path,side]

abbrev aux := T ⊗ₒ X ⊗ₒ T
abbrev tail := (T ⊗ₒ Z) ⊗ₒ aux X T
abbrev lab := X ⊗ₒ tail X T Z

-- X ((H U) V) → (X (H U)) V → ((H U) X) V → (H U) (X V) → H (U (X V))
def arrange : Slot (X ⊗ₒ ports T) (T ⊗ₒ aux X T) :=
  let f := Slot.iso (X.assoc (T ⊗ₒ T) T).symm
  let g := (Slot.iso (X.braid (T ⊗ₒ T))).tens (Slot.id T)
  let h := Slot.iso ((T ⊗ₒ T).assoc X T)
  let k := Slot.iso (T.assoc T (X ⊗ₒ T))
  k.comp (h.comp (g.comp f))

def insertTag : Slot (X ⊗ₒ ports T) (tail X T Z) :=
  ((Slot.left T Z).tens (Slot.id _)).comp (arrange X T)

def tag : Slot Z (tail X T Z) :=
  (Slot.left _ _).comp (Slot.right T Z)

def liftScene : Slot (space X T) (lab X T Z) :=
  ((Slot.id X).tens (insertTag X T Z)).comp (Slot.iso (X.assoc X (ports T)))

def labTag : Slot Z (lab X T Z) :=
  (Slot.right _ _).comp (tag X T Z)

lemma lab_apart : (liftScene X T Z).Apart (labTag X T Z) := by
  have a : (insertTag X T Z).Apart (tag X T Z) :=
    (apart_extend_right (Slot.apart_left_right T Z) _).pre_left _
  exact (apart_extend_left a X).pre_left _

lemma lift_rest :
    (liftScene X T Z).comp (rest X T) =
      (Slot.right _ _).comp (insertTag X T Z) := by
  rw [liftScene, rest, Slot.comp_assoc]
  simp

lemma lift_H :
    (liftScene X T Z).comp (path X T false H) =
      (front X (T ⊗ₒ Z) (aux X T)).comp (front X T Z) := by
  apply Slot.ext_lr <;>
    simp [liftScene, insertTag, arrange, path, side, port, front]

lemma lift_U :
    (liftScene X T Z).comp (path X T false U) = predSlot X (T ⊗ₒ Z) T (X ⊗ₒ T) := by
  apply Slot.ext_lr <;>
    simp [liftScene, insertTag, arrange, path, side, port, predSlot]

def rear : Slot X (lab X T Z) :=
  (Slot.right _ _).comp ((Slot.right _ _).comp ((Slot.right _ _).comp (Slot.left X T)))

lemma lift_wire :
    (liftScene X T Z).comp (wire X T false) = Slot.left X _ ∧
    (liftScene X T Z).comp (wire X T true) = rear X T Z := by
  constructor
  · simp [liftScene, wire, side]
  · simp [liftScene, insertTag, arrange, wire, side, rear]

lemma front_back :
    (front X (T ⊗ₒ Z) (aux X T)).comp (back X T Z) = labTag X T Z := by
  simp [front,back,labTag,tag]

end geometry

/-- Entry on the two X wires of lab. -/
def inject (A : X.Cut) (T Z : C.Obj) :
    lab A.sub T Z ⟶ₒ lab X T Z :=
  A.incl ⊗ₕ (T ⊗ₒ Z).id ⊗ₕ T.id ⊗ₕ entry A T

private lemma range_inject (Z : C.Obj) :
    (inject A T Z).range = (liftScene X T Z).cut (sc).Y := by
  rw [sceneY b d A hA false, Slot.cut_inf, ← Slot.comp_cut, ← Slot.comp_cut,
    Bool.not_false, (lift_wire X T Z).1, (lift_wire X T Z).2,
    rear, Slot.comp_cut, Slot.comp_cut, Slot.comp_cut]
  rw [inject, Hom.range_tens, Hom.range_tens, Hom.range_tens,
    Cut.range_incl, range_entry]
  rw [Slot.left_cut, Slot.left_cut, Slot.right_cut, ← Cut.tens_eq_inf, Slot.right_cut, Slot.right_cut]
  simp

include hA in
private lemma inject_square (Z : C.Obj) (hr : r ∘ₒ A.incl = A.sub.id) (ht : T.vol = 1) :
    (predSlot A.sub (T ⊗ₒ Z) T (A.sub ⊗ₒ T)).Square
      (predSlot X (T ⊗ₒ Z) T (X ⊗ₒ T))
      (entry A T) (inject A T Z) := by
  have ret : T.id ⊗ₕ (r ⊗ₕ T.id) ∘ₒ (T.id ⊗ₕ entry A T) =
      (T ⊗ₒ A.sub ⊗ₒ T).id := by
    rw [Hom.tens_comp_tens, ret_entry hr, Hom.id_comp, id_tens_id]
  exact (Slot.square_id A.incl).tens
    ((Slot.square_left T.id (entry A T)).hcomp (Slot.square_right (T ⊗ₒ Z).id _)
      (ne_of_retract (by simp [Cut.vol_sub,hA,ht]) ret).1)

lemma domain_le (Z : C.Obj) (hr : r ∘ₒ A.incl = A.sub.id) (k : Fin N) :
    domain A (T ⊗ₒ Z) (entry A T) (se k) ≤
      (liftScene X T Z).cut ((sc).eventCut val bucket false j U k ⊓ (sc).Y) := by
  rw [Slot.cut_inf, scene_event, ← Slot.comp_cut, lift_U, ← range_inject]
  have vn : (A.sub ⊗ₒ T).vol = 1 := by simp [Cut.vol_sub,hA,d.vol]
  refine le_inf ((inject_square A hA Z hr d.vol).map_cut
    (ne_of_retract vn (ret_entry hr T)).1 ?_) ((inject A T Z).map_le_range _)
  rw [smallEvent, Hom.map_comap]
  exact inf_le_right

/-! ### Evaluating the predictor -/

variable (conj : Fin n → K)
  (s : Sampler C (Sample n L))

def hint (z : Sample n L) : (X ⊗ₒ ports T).End :=
  guess val bucket ((b.link d z.1).place (window X T H))
    ((b.link d j).place (window X T U)) (conj z.1) z.2

local notation "Z'" => s.Tag
local notation "S" => token T s
local notation "p" => liftScene X T s.Tag
local notation "q" => labTag X T s.Tag

/-- Predictor, before compression. -/
def predictor : (tail X T s.Tag).End :=
  s.batch (insertTag X T s.Tag) (tag X T s.Tag) (hint b d val bucket j conj)

lemma err_eq (k : Fin N) (z : Sample n L) :
    (sc).err val bucket z.1 j 1 (conj z.1) z.2 k =
      (path X T false H).end (pulse b d z) *
        ((rest X T).end (hint b d val bucket j conj z) - ↑k.val) := by
  have eq (i t) :
      (((b.link d i).place (window X T t)).via (rest X T).end) =
        (sc).link true i t := by
    rw [← Test.place, Test.place_place, rest_window]
    rfl
  rw [Scene.err, one_mul, hint, map_guess, eq, eq]
  rfl

lemma error_batch (k : Fin N) :
    Rows.error (op b d s) (predictor b d val bucket j conj s) k.val =
      s.batch p q (fun z => (sc).err val bucket z.1 j 1 (conj z.1) z.2 k) := by
  have qeq : (Slot.right X _).comp (tag X T Z') = q := rfl
  rw [Rows.error, map_sub, map_natCast, predictor, op, s.map_batch, s.map_batch,
    ← lift_H, front_back, ← lift_rest, qeq, s.batch_comp, s.batch_comp,
    ← s.batch_natCast p q, s.batch_sub, s.batch_mul (lab_apart ..)]
  simp_rw [err_eq]

lemma pred_bound {ξ : ℝ} (hr : r ∘ₒ A.incl = A.sub.id)
    (h : (sc).Predicts val bucket j conj ξ) (k : Fin N) :
    len ((Rows.error (op b d s) (predictor b d val bucket j conj s) k.val).map
      (domain A S (entry A T) (se k))) ≤ ξ / L := by
  have vol : (lab X T Z').vol = (space X T).vol := by
    simp [lab, tail, aux, space, ports, s.vol, d.vol]
  refine (len_mono (Hom.map_mono _ (domain_le b d val bucket j A hA Z' hr k))).trans ?_
  rw [error_batch b d val bucket j A hA, s.eval (lab_apart ..) vol]
  exact h 1 (fun _ _ => rfl) k

/-! ### Implementation -/

variable {m D : ℕ} {dst : Fin N → K} {ε ζ ξ : ℝ} [NeZero L] [NeZero n]

include s in
private lemma implement (hξ : 0 < ξ) (hn : (1:ℝ) / n ≤ ζ)
    {g : Graph n D m} {w : Script D m L}
    (split : SplitCut A) (term : b.Terminal d g w A ζ)
    (cons : (sc).Consistent val bucket j dst ε)
    (pred : (sc).Predicts val bucket j conj ξ) :
    Nonempty (Gadget (target d val) dst ε ξ ζ) := by
  obtain ⟨f,hf⟩ := split
  have lower : 1 / (L:ℝ) ≤ b.score d A := by
    simpa only [hA] using b.score_lower d A
  refine Rows.gadget (op b d s) A hA (token_vol s d.vol) (len_image ..)
    lower (slope b d s A hA term) (slope_next b d s A hA term)
    ((clash_bound b d s A hA).trans hn)
    (entry A T) (hf.toSub ⊗ₕ T.id) (ret_entry hf.toSub_incl T)
    (by simp [Cut.vol_sub,hA,d.vol])
    se (predictor b d val bucket j conj s)
    (fun k => ?_)
    (recovers b d val bucket j A hA hf.toSub_incl cons)
  refine (pred_bound b d val bucket j A hA conj s hf.toSub_incl pred k).trans ?_
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left lower hξ.le

end Layout
end

public theorem gadgetExists : GadgetGap := by
  constructor
  intro K _ _ _ _ _ ε hε
  obtain ⟨N,hN,dst,dec⟩ := decoder K ε hε
  refine ⟨N,hN,fun ξ hξ => ?_⟩
  obtain ⟨δ,pos,hδ,dec⟩ := dec ξ hξ
  refine ⟨δ,pos,fun L hL => ?_⟩
  have : NeZero L := ⟨hL.ne'⟩
  obtain ⟨P,D,hp,_,κ,hκ,dec⟩ := dec L hL
  obtain ⟨η,hη,cost⟩ := Scene.choose_eta L P hκ
  obtain ⟨α,small⟩ := choose_small L D hη
  refine ⟨α,small.pos,?_⟩
  intro C _ _ _ _ _ _ hc T ht M hg
  refine ⟨dst,fun ζ hζ => ?_⟩
  obtain ⟨n,m,hm,hn,sz⟩ := choose_size D hp hζ hη
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨(show 0 < n by rw [hn]; exact Nat.mul_pos hp hm).ne'⟩
  obtain ⟨layers,decode⟩ := dec n m hm hn M.val
  let g : Graph n D m := ⟨layers⟩
  let d := Layout.device M ht
  obtain ⟨X,b,A,hA,w,bucket,j,conj,split,term,cons,pred⟩ :=
    Layout.select d hc g hp hn hζ sz hη.le cost
      (Layout.excellent δ M ht hg) small hε hδ decode
  obtain ⟨s⟩ := sampler (C := C) hc (Sample n L)
  exact Layout.implement b d M.val bucket j A hA conj s hξ sz.swap split term cons pred

end OAI.NumberTheory.BSD.C08.Split.GadgetProof
