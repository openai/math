module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Shelter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Tame
import OAI.NumberTheory.Langlands.Wires.Lattice

/-!
Shelter by tame slots.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

open Filter bip
open scoped Topology
variable [Serre.Available.{0}] [Brew]

variable {B : Cloud} {D : DiskChart}

variable [B.Central] {P : Pod B D} {a : Band D}
variable {I : Type} {U : UFrame I}
local notation "bb" => fun _ : I => B
local notation "E" => U.brew bb
local notation "see" => U.pass bb

namespace Orchard
variable {S : Slots B D U}
variable {X Y : B.N} {c d t ε δ : ℝ}
local notation "G" => U.bconst B
local notation "L" => Wires.eval (Cloud.W E) d
local notation "A" => Running.activeAt (Cloud.R E) d


local notation "K" => Wires.coeff (Cloud.W E)
local notation "WR" => Active.wr (Running.active (Cloud.R E))

variable (S a d c t) in
def tree (m : Ink P X Y) (z : a.Ends I) :
    Mor ((L) (S.T t ⊗ₒ G X)) ((L) (S.T t ⊗ₒ G Y)) :=
  K (S.eval c (waves z) t m.atPt) d

lemma tameWr {V H : (E).N} {f : Wave D I → (E).W.Mat V H}
    (hc : 0 < c) (hlt : c < a.c) (h : Slots.Tame P c f) (d : ℝ) (Z : (E).N) :
    Line P (fun z : a.Ends I => K (WR (f (waves z)) Z) d) :=
  ((bound_of_tame hc hlt h).wr Z).line d

lemma shelter (v : S.Valid P) (m : Ink P X Y)
    (hc : 0 < c) (hlt : c < a.c) (hd : 0 < d) (ht : 0 < t) :
    Nonempty (Shelter P (tree a S c d t m)
      (t * (d * B.W.rank X - P.gauss c d m.atPt)) (t * P.gauss c d m.atPt)) := by
  obtain ⟨s, hs, cap⟩ : ∃ s, t < s ∧ d ≤ (a.c - c)*(s-t) := by
    have h := sub_pos.mpr hlt
    refine ⟨d / (a.c - c) + t, lt_add_of_pos_left _ (div_pos hd h), ?_⟩
    rw [add_sub_cancel_right, mul_div_cancel₀ _ h.ne']
  let o := K (S.eval c .origin s m.atPt) d
  have hw (z : a.Ends I) := waves_fit z hc hlt
  have high (z : a.Ends I) : (waves z).Deep a.c := fun i => (z i).2.1.le
  obtain ⟨_, _, V, H, R, tameV, tameH, tameR, back⟩ :=
    v.backward hc hlt hd ht hs cap
  have k (z) := back _ (hw z) (high z) m.poly
  choose Z eq rz using fun z => (k z).2
  have hz : Line P Z :=
    (tameWr hc hlt tameH d _).solve (tameWr hc hlt tameV d _) (fun z => (k z).1) eq
  obtain ⟨f,hf⟩ := (E).W.column o.ker
  have cut := tameWr hc hlt (v.tame_cut hc ht hs.le) d (G X)
  refine ⟨⟨_, _, _, ?_, ?_, ?_, ?_, (Line.const (K f d)).seq cut,
    (hz.seq (tameWr hc hlt tameR d (G Y))).pull (Paint.const o.range)⟩⟩
  · intro z
    rw [Mor.range_seq, hf, Mor.push_le_iff, ← Mor.ker_seq]
    have h := v.cross_eval (Wave.fits_origin hc) (hw z) (high z) ht hs.le cap m.poly
    rw [coeff_seq, coeff_seq] at h
    rw [tree, h, Mor.ker_seq, ← Mor.pull_bot]
    exact Mor.pull_mono _ bot_le
  · exact fun z => (rz z).1
  · intro z
    rw [Mor.range_seq, hf]
    exact v.cross_ker (Wave.fits_origin hc) (hw z) (high z) ht hs.le cap m.poly
  · exact fun z => (rz z).2

variable (a) in
def patch (l : P.Law) (m : Ink P X Y) (d : ℝ) (n : ℕ) :
    Board a ↥(D.patch n) X Y d where
  mat j z := B.W.coeff (m.atPt (D.rot j z)) d
  size := P.gauss a.c d m.atPt
  limit j := by
    rw [← l.rot m.poly a.pos d j]
    exact l.lim (m.poly.rot j) a.pos d

omit [B.Central] in
lemma patch_test (l : P.Law) (m : Ink P X Y) {n} (j : D.patch n) (z : a.Ends I) :
    (patch a l m d n).test U j z =
      K (Slots.pointwise U (fun i => D.rot j (z i)) m.atPt) d :=
  U.bedge_coeff bb d (G X) (G Y) _

end Orchard
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
