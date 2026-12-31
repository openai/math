module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Radix.Bin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tiling.Saturate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PowerAPI
import OAI.NumberTheory.Langlands.ShortPull

import OAI.CategoryTheory.Langlands.TensorBiadditivity

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

open Tiling Shelf Filter

namespace Radix

variable [PowerAPI] [LimitsAPI] [DiagonalAPI]
variable {R : Arith} [Rich R]

private theorem served {V X : R.N} {S : Mor V V} {p : Mor X V} {x : Mor X X}
    (h : Tiles S) (ep : p.Epic) (g : x ≫ₐ p = p ≫ₐ S) :
    ∀ᶠ B in batteryFilter (len R.N), Opens (p ▷ₐ B) (S ▷ₐ B) (x ▷ₐ B) := by
  have c := Rich.compresses R (j := TFun.id _) (fun _ => rfl)
  filter_upwards [c.epi ((TFun.id _).covered _) ep] with B ⟨i,e⟩
  refine (h.map (tRight B)).splits _ _ ?_ i e
  change _ = _ ≫ₐ S ▷ₐ B
  rw [← wr_seq,← wr_seq,g]

private theorem lift {V : R.N} {S : Mor V V}
    {H T K : R.C} {j : Mor K H} {q : Mor H T} {y : Mor (R.nObj V) T}
    {a : Mor H H} {b : Mor T T} (h : Tiles S) (k : NeutralObj K)
    (e : ShortExactA j q)
    (hq : a ≫ₐ q = q ≫ₐ b) (hy : R.nObj.map S ≫ₐ y = y ≫ₐ b) :
    ∀ᶠ B in batteryFilter (len R.N),
      ∃ g : Mor (R.nObj V ⊗ₒ R.nObj B) (H ⊗ₒ R.nObj B),
        g ≫ₐ q ▷ₐ R.nObj B = y ▷ₐ R.nObj B ∧
        R.nObj.map S ▷ₐ R.nObj B ≫ₐ g = g ≫ₐ a ▷ₐ R.nObj B := by
  obtain ⟨X,i,p,m,d⟩ := e.exists_pull y
  obtain ⟨x,hx,hm⟩ := d.lift (p ≫ₐ R.nObj.map S) (m ≫ₐ a) (by
    rw [Mor.seq_assoc,Mor.seq_assoc,hy,hq,← Mor.seq_assoc,d.right,Mor.seq_assoc])
  let Z := (k.extn (R.neutralObj_nObj V) d.top).inN
  filter_upwards [served (X := Z) (p := p) (x := x) h d.top.epic hx] with B o
  change Opens (p ▷ₐ R.nObj B) (R.nObj.map S ▷ₐ R.nObj B) (x ▷ₐ R.nObj B) at o
  obtain ⟨f,u,v⟩ := o
  refine ⟨f ≫ₐ m ▷ₐ R.nObj B, ?_, ?_⟩
  · rw [Mor.seq_assoc,← wr_seq,← d.right,wr_seq,← Mor.seq_assoc,u,Mor.aid_seq]
  · rw [← Mor.seq_assoc,v,Mor.seq_assoc,Mor.seq_assoc,← wr_seq,← wr_seq,hm]

variable {r : R.Radix} {W : R.N} {T : R.C} {t : Mor W W}

omit [PowerAPI] [LimitsAPI] [DiagonalAPI] in
private def sheetOf {s : ℝ} (h : Tiles t) {q : Mor (r.l s ⊗ₒ R.nObj W) T}
    (e : ShortExactA (r.bin s (R.nObj.map t)) q) : r.Sheet s T where
  V := W
  S := R.nObj.map t
  q := q
  seq := e
  iso := R.nObj.map_isIso h.isIso
  diffuse := R.nObj.map_isIso
    (h.diff (tLeft W) (fun X => t ▷ₐ X) (by
      intro X Y f; change W ◁ₐ f ≫ₐ _ = _ ≫ₐ W ◁ₐ f; rw [wl_seq_wr,wr_seq_wl]))

/-- Input to amplifying letters. -/
structure Book (r : R.Radix) (k : ℕ) (T : R.C) where
  W : R.N
  t : Mor W W
  tile : Tiles t
  q : Mor (r.l k ⊗ₒ R.nObj W) T
  seq : ShortExactA (r.bin k (R.nObj.map t)) q
  fresh : (Map.id R).IsFresh T
  columns :
    ∃ K : R.N, ∃ j : Mor (R.nObj K) (stack k (r.l 1 ⊗ₒ R.nObj W)),
      ShortExactA j (bipro.desc fun i : Fin k => r.digit 1 k i.val ▷ₐ R.nObj W ≫ₐ q)

omit [PowerAPI] [LimitsAPI] [DiagonalAPI] [Rich R] in
private theorem prepare (h : r.Tiled T) (k : ℕ) (hk : 0 < k) :
    Nonempty (r.Book k T) := by
  have f := h.isFresh
  obtain _|k := k
  · omega
  obtain ⟨V,S,b,q,e⟩ := h
  obtain ⟨W,t,⟨a⟩,tile⟩ := b k
  let a' := a.map R.nObj
  have hd : (k+1 : ℝ) * 1 = ↑(k+1 : ℕ) := by simp
  obtain ⟨z⟩ := r.exists_strip a' zero_le_one hd
  obtain ⟨p,g,s⟩ := z.cut zero_le_one hd e (tile.map R.nObj)
  let c : IsoA (stack (k+1) (r.l 1 ⊗ₒ R.nObj W)) (r.l 1 ⊗ₒ R.nObj V) := (a'.map (tLeft (r.l 1))).frame
  have eq : (bipro.desc fun i : Fin (k+1) =>
      r.digit 1 ↑(k+1 : ℕ) i.val ▷ₐ R.nObj W ≫ₐ p) = c.hom ≫ₐ q := by
    refine bipro.ext_out fun i => ?_
    rw [bipro.incl_desc,← Mor.seq_assoc]
    have incl : inl _ i ≫ₐ c.hom = r.l 1 ◁ₐ a'.col i := bipro.incl_desc _ _
    rw [incl,← g,← Mor.seq_assoc,z.cell,mul_one]
  refine ⟨⟨W,t,tile,p,s,f,V,r.bin 1 (R.nObj.map S) ≫ₐ c.inv, e.of_iso (.refl _) c.symm (.refl _) ?_ ?_⟩⟩
  · simp
  · simp [eq]

namespace Book

open CategoryTheory.Langlands

variable {k : ℕ} (b : r.Book k T)
abbrev obj := R.nObj b.W
abbrev s := R.nObj.map b.t
def col (i : Fin k) := r.digit 1 k i.val ▷ₐ b.obj ≫ₐ b.q
def panel : Mor (stack k (r.l 1 ⊗ₒ b.obj)) T := bipro.desc b.col
def action : Mor (stack k (r.l 1 ⊗ₒ b.obj)) (stack k (r.l 1 ⊗ₒ b.obj)) :=
  bipro.map fun _ => r.l 1 ◁ₐ b.s
def label (x : Mor T T) := r.rise k b.obj ≫ₐ b.q ≫ₐ x

private lemma pull (x : Mor T T) :
    ∀ᶠ B in batteryFilter (len R.N),
      ∃ g, g ≫ₐ b.panel ▷ₐ R.nObj B = b.label x ▷ₐ R.nObj B ∧
        b.s ▷ₐ R.nObj B ≫ₐ g = g ≫ₐ b.action ▷ₐ R.nObj B := by
  obtain ⟨c,p,z,-⟩ := bin_phase (Nat.cast_nonneg k) b.fresh b.seq
  obtain ⟨K,j,e⟩ := b.columns
  have hq : b.action ≫ₐ b.panel = b.panel ≫ₐ c := by
    refine bipro.ext_out fun i => ?_
    simp only [action,panel,bipro.incl_map_seq,bipro.incl_desc,bipro.incl_desc_seq,col]
    rw [Mor.seq_assoc,p,← Mor.seq_assoc,wl_seq_wr,← Mor.seq_assoc,wr_seq_wl]
  have hy : b.s ≫ₐ b.label x = b.label x ≫ₐ c := by
    rw [label,← Mor.seq_assoc,rise_nat]
    simp only [Mor.seq_assoc,← z x]
    rw [← Mor.seq_assoc b.q,p,Mor.seq_assoc]
  exact lift b.tile (R.neutralObj_nObj K) e hq hy

def tail (B : R.C) : Mor (r.l k ⊗ₒ (b.obj ⊗ₒ B)) (T ⊗ₒ B) :=
  (tAssoc _ _ _).inv ≫ₐ b.q ▷ₐ B

private def layer (B : R.N) : r.Sheet k (T ⊗ₒ R.nObj B) := by
  refine sheetOf (W := b.W ⊗ₒ B) (t := b.t ▷ₐ B)
    (q := b.tail (R.nObj B)) (b.tile.map (tRight B)) ?_
  let Y := R.nObj B
  change ShortExactA (r.bin k (b.s ▷ₐ Y)) (b.tail Y)
  refine ((R.exact_right Y) b.seq).of_iso (.refl _) (tAssoc _ _ _) (.refl _) ?_ ?_
  · change r.bin k b.s ▷ₐ Y ≫ₐ _ = aid _ ≫ₐ _
    rw [Mor.aid_seq,bin,bin,sub_tMap,Mor.sub_seq,turn_slide,wr_seq,Mor.seq_assoc,rise_slide]
  · simp [tail];rfl

private theorem getLetters (x : Mor T T) :
    ∀ᶠ B in batteryFilter (len R.N),
      Nonempty (Letter (k := k) (b.layer B) (x ▷ₐ R.nObj B)) := by
  filter_upwards [b.pull x] with B ⟨g,gp,gs⟩
  let Y := R.nObj B
  let rj (i : Fin k) := get (r.l 1 ⊗ₒ b.obj) i
  let tap i := rj i ▷ₐ Y ≫ₐ (tAssoc _ _ _).hom
  refine ⟨⟨fun i => g ≫ₐ tap i,?_,?_⟩⟩
  · intro i
    have h : b.action ▷ₐ Y ≫ₐ tap i = tap i ≫ₐ r.l 1 ◁ₐ (b.s ▷ₐ Y) := by
      have u : b.action ≫ₐ rj i = rj i ≫ₐ r.l 1 ◁ₐ b.s := bipro.map_proj _ _
      unfold tap
      rw [← Mor.seq_assoc,← wr_seq,u,wr_seq,Mor.seq_assoc,tAssoc_nat,Mor.seq_assoc]
    change b.s ▷ₐ Y ≫ₐ g ≫ₐ tap i = (g ≫ₐ tap i) ≫ₐ r.l 1 ◁ₐ (b.s ▷ₐ Y)
    rw [← Mor.seq_assoc,gs,Mor.seq_assoc,h,← Mor.seq_assoc]
  · let d (j : Fin k) := r.digit 1 k j.val
    change r.rise k (b.obj ⊗ₒ Y) ≫ₐ b.tail Y ≫ₐ x ▷ₐ Y =
      (∑ j, (g ≫ₐ tap j) ≫ₐ d j ▷ₐ (b.obj ⊗ₒ Y)) ≫ₐ b.tail Y
    have lhs : r.rise k (b.obj ⊗ₒ Y) ≫ₐ b.tail Y ≫ₐ x ▷ₐ Y = b.label x ▷ₐ Y := by
      rw [tail,← rise_slide]
      simp [label,wr_seq]
    rw [lhs,← gp,Mor.sum_seq,panel,bipro.desc_eq_sum,sum_tMap,Mor.seq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have slide := tAssoc_nat (d i) (aid b.obj) (aid Y)
    rw [tMap_aid] at slide
    rw [Mor.seq_assoc]
    unfold tap
    rw [Mor.seq_assoc,Mor.seq_assoc,← Mor.seq_assoc (tAssoc _ _ _).hom,← slide]
    simp [tail,col,d,rj,wr_seq,Shelf.get,Y]

end Book

private theorem letters (h : r.Tiled T) {ι : Type} [Finite ι] (x : ι → Mor T T)
    (k : ℕ) (hk : 0 < k) :
    ∃ B : R.N, len R.N B = 1 ∧ ∃ s : r.Sheet k (T ⊗ₒ R.nObj B),
      ∀ i, Nonempty (Letter (k := k) s (x i ▷ₐ R.nObj B)) := by
  obtain ⟨b⟩ := prepare h k hk
  have := (Rich.compresses R (j := TFun.id _) (fun _ => rfl)).neBot
  obtain ⟨B,a,e⟩ := ((batteryFilter.mass _).and (eventually_all.mpr fun i => b.getLetters (x i))).exists
  exact ⟨B,a,b.layer B,e⟩

end Radix
open Radix

theorem TileAPI.raw [PowerAPI] [LimitsAPI] [DiagonalAPI] : TileAPI where
  fresh := Tiled.isFresh
  letters := @Radix.letters _ _ _
  exists_tiled {R} _ r d hd := by
    obtain ⟨V,v,t,T⟩ := exists_tiling (R := R) d hd
    obtain ⟨_,_,e⟩ := r.present zero_le_one (T.tiles.map R.nObj)
    refine ⟨_,⟨V,t,T,_,e⟩,?_⟩
    rw [deg_bin e,one_mul]
    exact ((len _).iso (R.nGenericIso.app V)).trans v
  exists_sheet {R} _ r s a hs ha := by
    obtain ⟨V,v,t,T⟩ := exists_tiling (R := R) a ha
    obtain ⟨_,_,e⟩ := r.present hs (T.tiles.map R.nObj)
    exact ⟨_,fresh_bin hs (T.map R.nObj) e, sheetOf T.tiles e, v⟩
