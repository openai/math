module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.House.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Cert
public import OAI.NumberTheory.BirchSwinnertonDyer.DirectSum

/-!
# Assigning seams to profiles on a grid
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits
open MeasureTheory Filter

namespace BSD.P3.Timepiece.Escapement

namespace House
open SharedCat P2 Ramp
open scoped Cut
variable {p : Nat.Primes} {I : Type}

structure Paint (p : Nat.Primes) where
  grid : Grid p
  stain : grid.Cell → Prof p →+o Seam
  compact (k f) : (stain k f).Compact

namespace Paint

variable (P : Paint p) (G : Gate p I)

def cut (k : P.grid.Cell) {f : Prof p} (hf : 0 ≤ f) : Cut Seam :=
  ⟨P.stain k f,map_nonneg _ hf⟩

/-- Multiplicative approximation on every cell, from above. -/
def Covers (X Y : Fob p) (f : Prof p) (r : ℝ) : Prop :=
  ∀ k : P.grid.Cell, ∀ φ ∈ P.grid.west.bin k.1, ∀ ψ ∈ P.grid.east.bin k.2, ∀ w,
    strength X Y (P.stain k f) φ ψ w ∈ Icc (outProf f w) (r * outProf f w)

abbrev paint (f) (k : P.grid.Cell) := P.stain k f
@[simp] lemma paint_zero : P.paint 0 = fun _ => 0 := funext fun _ => map_zero _

variable {R : Realization} [R.World] {z : ℝ} {c : Nat.Primes} {n : ℕ}
variable [Fintype I] [LinearOrder I]
variable (A : Drama R z c p n) (B : Block z I)

abbrev window (f : Prof p) := G.pack P.grid A B (P.paint f)

def rise {f g : Prof p} (h : f ≤ g) (Q) :
    (P.window G A B f).obj Q ⟶ (P.window G A B g).obj Q :=
  biproduct.map fun k => A.arr B (G.cabin_mono P.grid k (map_rel (P.stain k) h) Q)

@[reassoc]
lemma inj_rise {f g : Prof p} (h : f ≤ g) (Q k) :
    G.inj P.grid A B (P.paint f) Q k ≫ P.rise G A B h Q =
      A.arr B (G.cabin_mono P.grid k (map_rel (P.stain k) h) Q) ≫
        G.inj P.grid A B (P.paint g) Q k :=
  biproduct.ι_map (fun k => A.arr B (G.cabin_mono P.grid k (map_rel (P.stain k) h) Q)) _

def room : Room (Prof p) (Cinema R) where
  atTwist := P.window G A B
  grow := P.rise G A B
  grow_id _ _ := G.inj_ext P.grid A B fun k => by
    rw [inj_rise,A.arr_refl,Category.id_comp,Category.comp_id]
  grow_comp _ _ _ := G.inj_ext P.grid A B fun k => by
    rw [inj_rise_assoc,inj_rise,inj_rise,A.arr_comp_assoc]
  natural {_ _} _ {_ _} _ := G.inj_ext P.grid A B fun k => by
    rw [G.inj_pack_assoc,inj_rise_assoc,inj_rise,G.inj_pack,A.arr_comp_assoc,A.arr_comp_assoc]

lemma exact_room (f) :
    ((P.room G A B).atTwist f).Exact (G.density R c n) :=
  G.pack_exact P.grid A B _

omit [Fintype I] in
lemma cabin_zero (Q k) :
    G.cabin P.grid k (P.paint 0 k) Q =
      (G.s Q).pane G.i G.j (P.grid.west.bin k.1) (P.grid.east.bin k.2) := by
  simp [Gate.cabin]

omit [Fintype I] in
lemma home (Q k) : G.cabin P.grid k (P.paint 0 k) Q ≤ G.s Q :=
  (P.cabin_zero G Q k).trans_le (State.pane_le ..)

def mount (Q) :
    ((P.room G A B).atTwist 0).obj Q ⟶ A.obj B (G.s Q) :=
  G.assemble P.grid A B _ Q (P.home G Q)

instance (Q) : IsIso (P.mount G A B Q) :=
  G.assemble_iso P.grid A B 0 P.paint_zero (by simp [Gate.shifted]) _

lemma mount_natural {Q T} (h : Q ≤ T) :
    ((P.room G A B).atTwist 0).arr h ≫ P.mount G A B Q =
      P.mount G A B T ≫ A.arr B (G.board.antitone h) :=
  G.pack_assemble _ A B h _ _ _

abbrev unit (t : Prof p) {f : Prof p} (hf : 0 ≤ f) (Q : Quad) (k : P.grid.Cell) :=
  A.spec B G.i G.j (P.cut k hf) (G.cabin P.grid k (P.paint t k) Q)

private lemma unit_eq (t) {f : Prof p} (hf : 0 ≤ f) (Q : Quad) (k : P.grid.Cell) :
    P.unit G A B t hf Q k =
      imageSubobject (A.arr B
        (G.cabin_mono P.grid k (map_rel (P.stain k) (sub_le_self t hf)) Q)) := by
  have h : G.cabin P.grid k (P.stain k (t - f)) Q =
      (G.cabin P.grid k (P.paint t k) Q).bend G.i G.j (-(P.cut k hf).val) := by
    rw [Gate.cabin,Gate.cabin,map_sub,sub_eq_add_neg,State.bend_add]; rfl
  exact le_antisymm (A.ran_mono B _ _ h.ge) (A.ran_mono B _ _ h.le)

attribute [local instance_reducible] Gate.pack room

lemma ink_eq (t) {f : Prof p} (hf : 0 ≤ f) (Q : Quad) :
    (P.room G A B).ink t f Q = Subobject.directSum (P.unit G A B t hf Q) := by
  rw [Room.ink_eq _ _ hf]
  change imageSubobject (biproduct.map fun k => A.arr B
    (G.cabin_mono P.grid k (map_rel (P.stain k) (sub_le_self t hf)) Q)) = _
  rw [← Subobject.push_top,← Subobject.directSum_top,Subobject.push_map_directSum]
  exact congrArg _ (funext fun k => by rw [unit_eq,Subobject.push_top])

lemma double_cost (t) {f g} (hf : 0 ≤ f) (hg : 0 ≤ g) (Q : Quad) :
    Ramp.cost ((P.room G A B).ink t f Q ⊔ (P.room G A B).ink t g Q) =
      ∑ k, Ramp.cost (P.unit G A B t hf Q k ⊔ P.unit G A B t hg Q k) := by
  rw [ink_eq _ _ _ _ _ hf, ink_eq _ _ _ _ _ hg,← Subobject.directSum_sup]
  simp only [Ramp.cost, dirDist_top_left]
  rw [← Subobject.directSum_top, size_directSum, size_directSum, Finset.sum_sub_distrib]

lemma mounted_le_iff {f : Prof p} (hf : 0 ≤ f) (Q : Quad) (M) :
    ((P.room G A B).ink 0 f Q).push (P.mount G A B Q) ≤ M ↔
      ∀ k, (P.unit G A B 0 hf Q k).push (A.arr B (P.home G Q k)) ≤ M := by
  rw [ink_eq _ _ _ _ _ hf,Subobject.push_le_iff_le_pull,Subobject.gc_directSum_pull_ι _ _, Pi.le_def]
  refine forall_congr' fun k => ?_
  beta_reduce
  rw [← Subobject.pull_comp,Subobject.push_le_iff_le_pull]
  rw [← G.inj_assemble P.grid A B (D := P.paint 0) (P.home G Q) k]; rfl

/-! ## Finite prints (no window scale condition) -/

variable (X Y : Fob p)

def prints {f} (hf : 0 ≤ f) {r : ℝ} (h : P.Covers X Y f r) (k : P.grid.Cell) :
    Print X Y f where
  lx := P.grid.west.bin k.1
  ly := P.grid.east.bin k.2
  ink := P.cut k hf
  mx := P.grid.west.curtain.measurable _
  my := P.grid.east.curtain.measurable _
  compact := P.compact k f
  high _ a _ b w := (h k _ a _ b w).1

lemma sync_le_prints {s : State p I} {i j} (hij : i ≠ j) (hl : s.AllLive)
    {f} (hf : 0 ≤ f) {r : ℝ} (h : P.Covers X Y f r) :
    A.sync B i j X Y (r • f) s ≤
      ⨆ k, imageSubobject (A.arr B ((P.prints X Y hf h k).beam i j s)) := by
  apply A.pane_sync B (hl i) (hl j) P.grid.west.curtain P.grid.east.curtain
  intro a b
  let k : P.grid.Cell := (a,b)
  refine le_iSup_of_le k ?_
  have hs := s.scene hij hl (P.grid.west.curtain.measurable a) (P.grid.east.curtain.measurable b)
  have hh := A.sync_of_low (X := X) (Y := Y) (f := r • f) B hs
    (E := P.cut k hf) (P.compact k f)
    (fun _ x _ y w => by rw [outProf_smul]; exact (h k _ x _ y w).2)
  refine (Subobject.push_mono _ hh).trans ?_
  rw [Drama.spec,Drama.ran_push]

end Paint

end House
end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
