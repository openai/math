module
public import OAI.NumberTheory.EllipticRank.FW.Ink

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FW
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj Geo Hue
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

/-- Standard finite peel by leak against test subspaces. -/
theorem finite_peel {ι : Type*} [Fintype ι] (D : V.Sub)
    (X Y : ι → V.Sub) (r e : G.R) (he : 0 ≤ e)
    (inD : ∀ i, X i ≤ D)
    (diag : ∀ i, r ≤ (X i).leak (Y i))
    (off : ∀ i j, i ≠ j → (X j).leak (Y i) ≤ e) :
    Fintype.card ι * (r - Fintype.card ι * e) ≤ D.dim := by
  classical
  have tiny (i) (s : Finset ι) (hi : i ∉ s) :
      (s.sup X).leak (Y i) ≤ s.card * e := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sup_insert,Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,
        add_mul, one_mul, Sub.sup_leak, add_comm]
      exact add_le_add (ih (by grind))
        ((Sub.leak_anti_right _ le_sup_right).trans (off i j (by grind)))
  have big (s : Finset ι) : s.card * (r - Fintype.card ι * e) ≤ (s.sup X).dim := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sup_insert,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
        add_mul, one_mul]
      have k : (s.card:G.R) ≤ Fintype.card ι := by exact_mod_cast Finset.card_le_univ s
      have t := Sub.leak_triangle (X i) (s.sup X) (Y i)
      rw [Sub.leak_eq (X i) (s.sup X)] at t

      linarith only [t,diag i,ih,tiny i s hi,mul_le_mul_of_nonneg_right k he]
  exact (big Finset.univ).trans (Sub.dim_mono (Finset.sup_le (by exact fun i _ => inD i)))

namespace Pattern

/-- 49 slots through which to factor the (`cross` − 1) kernel.
Decode-after-encode on diagonal is 2; off-diagonal it vanishes
except for orthogonal pairs. -/
inductive Slot where
  | row (i : Fin 16)
  | col (i : Fin 16)
  | size (i : Fin 16)
  | base
deriving Fintype, DecidableEq

abbrev Book (V : C.Obj) := Πₕ _ : fixed Slot, V

open Slot

def slot (V : C.Obj) (i : Slot) : V ⟶ₕ Book V := Hom.single (fun _ => V) (std i)
def look (V : C.Obj) (i : Slot) : Book V ⟶ₕ V := Hom.eval (fun _ => V) (std i)

def encode (V : C.Obj) (x : Glyph) : V ⟶ₕ Book V :=
  slot V (row x.1) + slot V (col x.2.1) + slot V (size x.2.2) + slot V base

def decode (V : C.Obj) (x : Glyph) : Book V ⟶ₕ V :=
  look V (row x.1) + look V (col x.2.1) + look V (size x.2.2) - look V base

def pages (X : V.Sub) : (Book V).Sub := Sub.pi (fun _ => X)

theorem pages_dim (X : V.Sub) : (pages X).dim = 49 * X.dim := by
  have h : (hcard (fixed Slot):ℝˢ) = 49 := by
    standardize
    have : Fintype.card Slot = 49 := by decide
    simp [this]
  rw [pages,Sub.dim_pi (fun _ => X),Scale.sum_const,h]
  simp

theorem fits (X : V.Sub) (x : Glyph) : (encode V x).image X ≤ pages X := by
  rw [Hom.image_le_iff]
  intro z hz
  rw [encode,Hom.add_apply,Hom.add_apply,Hom.add_apply]
  have h (i) : slot V i z ∈ₕ pages X := by
    rw [pages,slot,Hom.single_mem_pi]
    exact hz
  exact Sub.add_mem _ (Sub.add_mem _ (Sub.add_mem _ (h _) (h _)) (h _)) (h _)

theorem select (i j) (z : V.El ⊤) : look V i (slot V j z) = if i = j then z else 0 := by
  rw [look,slot,Hom.eval_apply]
  split
  · next e => rw [e,Hom.eval_single_self]
  · next e => rw [Hom.eval_single_of_ne (mt std_inj.mp e)]

theorem read (x y) (z : V.El ⊤) :
    decode V x (encode V y z) = x.cross y • z - z := by
  simp [decode,encode,select,Glyph.cross,add_nsmul]
  split_ifs <;> simp

theorem closed (X : V.Sub) (x y) :
    (decode V x).image ((encode V y).image X) ≤ X := by
  rw [← Hom.image_comp, Hom.image_le_iff]
  intro z hz
  rw [Hom.comp_apply,read]
  refine X.sub_mem ?_ hz
  generalize x.cross y = n
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul]; exact X.add_mem ih hz

theorem diagonal (inj : (Hom.id V + Hom.id V).ker = ⊥) (X : V.Sub) (x) :
    (decode V x).image ((encode V x).image X) = X := by
  refine Sub.eq_of_le_of_dim_ge (closed ..) ?_
  have e : (decode V x).comp (encode V x) = Hom.id V + Hom.id V := by
    ext z
    rw [Hom.comp_apply,read,Glyph.cross_self,Hom.add_apply,Hom.id_apply]
    abel
  rw [← Hom.image_comp,e,(Hom.ker_eq_bot_iff.mp inj).dim_image]

theorem away (X : V.Sub) {x y} (ne : x ≠ y) (no : ¬Glyph.Orthogonal x y) :
    (decode V x).image ((encode V y).image X) ≤ ⊥ := by
  have t : x.cross y = 1 := by
    unfold Glyph.Orthogonal at no; have := Glyph.cross_away ne; omega
  rw [← Hom.image_comp,Hom.image_le_iff]
  intro z _
  simp [read,t]

end Pattern

open Pattern

/-- Cube data cannot exist: code all points in 49 copies of the sheet,
then decode each modulo its red. By the leak properties we pack
4096 × (~1) into 49 × (~48). -/
theorem Cube.absurd {p : ★(Stage)} (a : Cube p V) : False := by
  have ee : 0 ≤ 11 * a.δ := by linarith only [a.δ_pos]
  have peel := finite_peel (pages a.sheet)
    (fun x => (encode V x).image (a.point x))
    (fun x => (decode V x).preimage (a.ink R x))
    (a.signal - 20 * a.δ) _ ee
    (fun x => (Hom.image_mono _ (a.point_in x)).trans (fits _ _))
    (fun x => by
      rw [← Hom.leak_image,Pattern.diagonal a.sep]
      exact a.diagonal x)
    (fun x y ne => by
      rw [← Hom.leak_image]
      by_cases h : x.Orthogonal y
      · exact (Sub.leak_mono_left (Pattern.closed ..) _).trans (a.off h)
      · rw [Sub.leak_eq_zero.mpr ((Pattern.away _ ne h).trans bot_le)]
        exact ee)
  rw [pages_dim,show (Fintype.card Glyph : G.R) = 4096 by norm_num [Glyph]] at peel
  have tiny : a.δ < a.signal / 1000000 := by
    unfold Cube.δ; trop only [a.size,a.signal_pos]
  linarith only [peel,tiny,a.sheet_bound,a.signal_pos]

end OAI.NumberTheory.EllipticRank.FW
