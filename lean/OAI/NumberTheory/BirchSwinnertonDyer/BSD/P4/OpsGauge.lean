module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins

/-!
# Subdivision for unary pins

We use the same slicing for arch and finite-place pins. A piece has
duration at most 1/16 of each of the two cutoffs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory SharedCat P2 BSD.Bound Log Rail Route Real

variable {I α β : Type} {b : Budget α} {u : α → ℝ}

/-- Family of places of controlled size. -/
@[ext]
structure PinSite (u : α → ℝ) where
  v : α → Place ℚ
  size : ExpLin u (fun i => (v i).size)

namespace PinSite

def arch (u : α → ℝ) : PinSite u :=
  ⟨fun _ => .infinite ratInf, .const ..⟩

def ofPrime (P : PinPrime u) : PinSite u :=
  ⟨P.place,P.place_bound⟩

variable (s : PinSite u) (x : I) (a : Cut (Ctrl u ℝ)) (r : β → α)

def comp : PinSite (u ∘ r) := ⟨_, s.size.comp r⟩

def pole : Cut (Ctrl u Pole) := RefinesPole.pinCutCtrl Pole s.v s.size a

def cut : Cut (Twist I (Ctrl u Pole) (Ctrl u Seam)) := unaryCut x (s.pole a)

@[simp] lemma pole_val (i) :
    (s.pole a).val i = a.val i • Pole.atBase (s.v i) := rfl

@[simp] lemma comp_v (i) : (s.comp r).v i = s.v (r i) := rfl
@[simp] lemma val_cut : (s.cut x a).val = Twist.unary x (s.pole a).val := rfl

lemma cut_arch :
    (arch u).cut x a = unaryCut x ((atlas (Ctrl u Pole)).cut false a) := rfl

lemma cut_ofPrime (P : PinPrime u) :
    (ofPrime P).cut x a = P.cut x a := rfl

end PinSite


/-- A short step at two cutoffs. -/
def Tiny (c d : α → ℝ) (s : Cut (Ctrl u ℝ)) :=
  ∀ i, s.val i ≤ exp (min (c i) (d i)) / 16

namespace Tiny

variable {c d : α → ℝ} {s : Cut (Ctrl u ℝ)} (h : Tiny c d s)
include h

lemma symm : Tiny d c s :=
  fun i => by rw [min_comm]; exact h i

lemma small (i : α) : s.val i ≤ exp (c i) / 16 :=
  (h i).trans (by gcongr; exact min_le_left ..)

lemma slate : Slate c s.val :=
  ⟨1/16, fun i => by linarith [h.small i]⟩

end Tiny

namespace Affordable

variable {c d : α → ℝ} {s : Cut (Ctrl b.u ℝ)}
variable (h : Affordable b c d s)
include h

/-- Number of slices. -/
def length (_h : Affordable b c d s) (i : α) := slices (c i) (d i) (s.val i)

lemma poly_length : Poly b.v (fun i => h.length i) :=
  h.light.poly_iff.mpr (poly_slices h.poly)

def unit : Cut (Ctrl b.u ℝ) :=
  have hn (i) : 0 ≤ s.val i / h.length i :=
    div_nonneg (s.property i) (Nat.cast_nonneg _)
  ⟨⟨_, s.val.expLin.of_le' fun i => by
    rw [abs_of_nonneg (hn i)]
    rcases (h.length i).eq_zero_or_pos with e | e
    · rw [e, Nat.cast_zero, div_zero]; exact s.property i
    · exact div_le_self (s.property i) (by exact_mod_cast e)⟩, hn⟩

lemma length_unit (i : α) :
    (h.length i : ℝ) * h.unit.val i = s.val i := by
  change _ * (_ / _) = _
  rcases (s.property i : 0 ≤ s.val i).eq_or_lt with e | e
  · simp [← e]
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr ((slices_pos ..).mpr e).ne')

def piece : Cut (Ctrl (eb b h.length).u ℝ) :=
  h.unit.onIndex Sigma.fst (.refl _)

lemma tiny : Tiny (c ∘ Sigma.fst) (d ∘ Sigma.fst) h.piece :=
  fun _ => slice_small ..


def rest : Cut (Ctrl (nb b h.length).u ℝ) :=
  let f (j : Node h.length) := (h.length j.1 - (j.2.val : ℝ)) * h.unit.val j.1
  have hn (j) : 0 ≤ f j :=
    mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ j.2.isLt)))
      (h.unit.property j.1)
  ⟨⟨f, (s.val.expLin.comp Sigma.fst).of_le' fun j => by
    rw [abs_of_nonneg (hn j)]
    exact (mul_le_mul_of_nonneg_right
      (sub_le_self _ (Nat.cast_nonneg _)) (h.unit.property j.1)).trans_eq (h.length_unit _)⟩, hn⟩

lemma rest_val (j : Node h.length) :
    h.rest.val j = (h.length j.1 - (j.2.val : ℝ)) * h.unit.val j.1 := rfl

lemma rest_head (i) : h.rest.val (head _ i) = s.val i := by
  simp [rest_val, h.length_unit]

lemma rest_tail (i) : h.rest.val (tail _ i) = 0 := by simp [rest_val]

lemma rest_step (e) :
    h.rest.val (prev e) = h.rest.val (post e) + h.piece.val e := by
  rw [rest_val, rest_val]
  change (_ - (e.2.val : ℝ)) * h.unit.val e.1 =
    (_ - ((e.2.val + 1 : ℕ) : ℝ)) * h.unit.val e.1 + h.unit.val e.1
  rw [Nat.cast_add, Nat.cast_one]
  ring


variable (P : PinSite b.u) (j : I)

abbrev offset : Cut (OTb (nb b h.length) I) :=
  (P.comp Sigma.fst).cut j h.rest

abbrev edgeCut : Cut (OTb (eb b h.length) I) :=
  (P.comp Sigma.fst).cut j h.piece

private lemma tw_offset (r : β → Node h.length) :
    tw r (h.offset P j).val =
      Twist.unary j (Ctrl.reindex r (.refl _) ((P.comp Sigma.fst).pole h.rest).val) :=
  Twist.reindex_unary ..

lemma first :
    tw (head h.length) (h.offset P j).val = (P.cut j s).val := by
  rw [tw_offset, PinSite.val_cut]
  refine congrArg (Twist.unary j) (Ctrl.ext (funext fun i => ?_))
  simp [rest_head]

lemma last :
    tw (tail h.length) (h.offset P j).val = 0 := by
  rw [tw_offset, ← Twist.unary_zero j]
  refine congrArg (Twist.unary j) (Ctrl.ext (funext fun i => ?_))
  simp [rest_tail]

lemma next :
    tw prev (h.offset P j).val = tw post (h.offset P j).val + (h.edgeCut P j).val := by
  rw [tw_offset, tw_offset]
  unfold edgeCut
  erw [PinSite.val_cut, ← Twist.unary_add]
  refine congrArg (Twist.unary j) (Ctrl.ext (funext fun i => ?_))
  simp [rest_step, add_smul]


variable [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {M : Model R} {B : α → AxBlock ℝ I}
variable {x y : α → Wrd I} {f : ∀ i, WOp (x i) (y i)}

lemma repays
    (hf : (M.station b B).Has [] 0 f)
    (hx : (M.station b B).Slot [P.cut j s] x)
    (hy : (M.station b B).Slot [P.cut j s] y)
    (q : Toll b) (nz : ∀ i, q.val i ≠ 0)
    {test : Sonde R b B → Prop} (hit : Sonde.Hits test)
    (mono : ∀ t u, test u → Mono (hf.actSlot hx hy t u))
    (edge : (M.station (eb b h.length) (fun i => B i.1)).Repays [h.edgeCut P j]
      (q.edges h.length) (fun i => f i.1))
    (hx' : (M.station (eb b h.length) (fun i => B i.1)).Slot [h.edgeCut P j] (fun i => x i.1))
    (hy' : (M.station (eb b h.length) (fun i => B i.1)).Slot [h.edgeCut P j] (fun i => y i.1)) :
    (M.station b B).Repays [P.cut j s] (q.powBy h.poly_length) f :=
  Model.repays_path hf hx hy edge _ nz hit mono _ (h.first ..) (h.last ..) (h.next ..) hx' hy'

end Affordable

/-! ## Arch pins -/
namespace Model

variable [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] (M : Model R) {B : α → AxBlock ℝ I}
variable {a : Letter} (j : I) {c d : α → ℝ} {s : Cut (Ctrl b.u ℝ)}
variable (before : ∀ i, a.Before (c i) (d i))
variable (hc : M.Valid b B (fun i => .ins a j (c i)))
    (hd : M.Valid b B (fun i => .ins a j (d i)))

include before hc hd

private lemma cw_iff {w} (hw : M.Valid b B w) :
    (M.station b B).Repays [(PinSite.arch _).cut j s] 1
        (fun i => (WOp.cutoff a j (c i) (d i)).right (w i)) ↔
      IsIso ((M.station b B).eval0 ((Gate.arch j s).cuts (.ord b I))
        (fun i => (WOp.cutoff a j (c i) (d i)).right (w i))) := by
  have cw := (M.cw j s before hc hd).has_right hw
  exact (((M.distance j before hc hd).has_right hw).repays_iff cw.src cw.tgt).trans
    (by rw [map_one]; exact CatCenter.invertible_one)


lemma cw_full (h : Affordable b c d s) : M.CWFull B a j s c d := by
  intro w hw
  let E : Edge h.length → α := Sigma.fst
  have he (i) := before (E i)
  have e := (M.cw j h.piece he (hc.comp E) (hd.comp E)).has_right (hw.comp E)
  have u := (M.cw j s before hc hd).has_right hw
  apply (M.cw_iff j before hc hd hw).mp
  rw [← Toll.one_powBy h.poly_length]
  refine h.repays (PinSite.arch _) j ((M.distance j before hc hd).has_right hw) u.src u.tgt 1
    (fun _ => one_ne_zero) .all (fun t p _ => M.cw_mono j s before hc hd w hw t p) ?_
    e.src e.tgt
  exact (M.cw_iff j he (hc.comp E) (hd.comp E) (hw.comp E)).mpr
    (M.cw_short j _ he (hc.comp E) (hd.comp E) h.tiny.slate h.tiny.symm.slate _ (hw.comp E))

lemma cw_full' (pc : Poly b.u (fun i => s.val i / exp (c i)))
    (pd : Poly b.u (fun i => s.val i / exp (d i))) : M.CWFull B a j s c d := by
  refine M.cw_full j before hc hd ⟨hc.light_ins,hc.lin_ins,hd.lin_ins,?_⟩
  refine (pc.abs.max pd.abs).of_le' fun i => ?_
  rcases le_total (c i) (d i) with e | e
  · rw [min_eq_left e]; exact le_max_left ..
  · rw [min_eq_right e]; exact le_max_right ..

end Model
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
