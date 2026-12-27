module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Slant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Half


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Marker

variable {p : Nat.Primes}

open FM
attribute [-simp] End.one_def End.mul_def

namespace Plane

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {W : Window p C} (P : Plane W) (k : ℕ) (r a : ℝ)

def width (p : Nat.Primes) (k : ℕ) (r : ℝ) := Fintype.card (Net p k) * r

structure Batch : Prop extends P.Cool where
  tiny : 0 < a
  depth : 4*a ≤ r
  xA : width p k r + 2*a ≤ P.x.A
  yA : width p k r + 2*a ≤ P.y.A

def input := Rows.code (fun _ : Fin k => P.box a a)

def bank (i : Fp p) :=
  P.comb (node (k := k)) r (bud (digit i)) (2*a)

-- Given data
def datum (W : Window p C) {k} (u : Net p k) : Rows (Fin k) W.room ⟶ W.room :=
  Rows.row fun j => ink (u j)

def accepted (i : Fp p) := ((P.bank k r a i).limitTo
    (P.total 1 (width p k r))).admits (datum W)


structure Match (i : Fp p) (x : El (Rows (Fin k) W.room)) (g : El W.room) : Prop where
  strip : g ∈ P.strip (bud (digit i)) (width p k r) (2*a)
  total : g ∈ P.total 1 (width p k r)
  agrees (u) :
    g - ap (datum W u) x ∈ P.order (line (bud (digit i)) (node u)) r

lemma input_swap : P.swap.input k a = P.input k a := by
  have e : P.swap.box a a = P.box a a := inf_comm _ _
  simp [input,e]

variable {P k r a}

lemma datum_eq (u : Net p k) (x : El (Rows (Fin k) W.room)) :
    ap (datum W u) x = ∑ j, ink (u j) • Rows.entry x j := by
  simp [datum,Rows.ap_row,intCast_act]

lemma datum_zero (x : El (Rows (Fin k) W.room)) : ap (datum W 0) x = 0 := by
  simp [datum_eq]

lemma datum_single (x : El (Rows (Fin k) W.room)) (j) :
    ap (datum W (Pi.single j 1)) x = Rows.entry x j := by
  rw [datum_eq,Fintype.sum_eq_single j]
  · simp
  · intro j' h; rw [Pi.single_eq_of_ne h]; simp

lemma datum_line (hp : (p : End W.room) = 0) (x : El (Rows (Fin k) W.room))
    (u v : Net p k) (i : Fp p) :
    ap (datum W (u - i • v)) x = ap (datum W u) x - ink i • ap (datum W v) x := by
  simp only [datum_eq, ← ink_smul hp,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    map_sub,map_mul,sub_act,mul_act,map_sum,Finset.sum_sub_distrib]


omit [Length C] [Length.Complete C] in
lemma zsmul_mem {X : C} {T : Subobject X} (i : ℤ) {x} (hx : x ∈ T) : i • x ∈ T := by
  simpa only [Int.cast_smul_eq_zsmul] using T.smul_mem (i : FM.R C) hx

lemma datum_box (u : Net p k) {x} (hx : x ∈ P.input k a) :
    ap (datum W u) x ∈ P.box a a := by
  rw [datum_eq]; exact Subobject.sum_mem _ (fun j _ => zsmul_mem _ (Rows.mem.mp hx j))

lemma datum_total (u : Net p k) {x} (hx : x ∈ P.input k a) :
    ap (datum W u) x ∈ P.total 1 (2*a) := by
  obtain ⟨hx,hy⟩ := FM.mem_inf.mp (datum_box u hx)
  exact P.mem_total zero_le_one hx hy (by linarith)

namespace Batch

variable (h : P.Batch k r a) {i : Fp p} {x : El (Rows (Fin k) W.room)} {g : El W.room}
include h

lemma swap : P.swap.Batch k r a :=
  ⟨h.toCool.swap,h.tiny,h.depth,h.yA,h.xA⟩

lemma pos : 0 < r := by linarith [h.tiny,h.depth]
lemma two : 2*a ≤ r := by linarith [h.tiny,h.depth]
lemma fit : r ≤ width p k r :=
  le_mul_of_one_le_left h.pos.le (by exact_mod_cast Fintype.card_pos (α := Net p k))

lemma xfit : width p k r ≤ P.x.A := by linarith [h.xA,h.tiny]
lemma yfit : width p k r ≤ P.y.A := by linarith [h.yA,h.tiny]

lemma fan : P.Fan (node (k := k)) r :=
  ⟨h.toCool,fun _ _ => node_apart,h.pos,h.xfit⟩

lemma full (i) : (P.bank k r a i).Fits (fun _ => P.strip (bud (digit i)) r (2*a)) :=
  h.fan.crt _ (by linarith [h.tiny]) h.yA

/-- Before restricting, each tiny-square input has an interpolant. -/
lemma admits (i) : P.input k a ≤ (P.bank k r a i).admits (datum W) :=
  FM.le_iff.mpr fun {_} hx => (Readout.mem_admits ..).mpr
    ((h.full i).solve _ (fun u => h.toCool.strip_of_total _ (datum_total u hx)
      h.two (h.two.trans (h.fit.trans h.yfit))))

lemma accepted_match (hx : x ∈ P.accepted k r a i) : ∃ g, P.Match k r a i x g := by
  obtain ⟨g,hg,he⟩ := (Readout.mem_admits ..).mp hx
  obtain ⟨hg,ht⟩ := FM.mem_inf.mp hg
  refine ⟨g,hg,ht,fun u => ?_⟩
  rw [← he]
  exact (h.toCool.valid _ _).remainder_order (FM.mem_inf.mp hg).2 _

lemma defect (i) :
    dirDist (P.input k a) (P.accepted k r a i) ≤ 2 * a^2 * P.density :=
  ((h.full i).detect.restrict (h.admits i) _).trans
    ((h.toCool.corner _ (by linarith [h.tiny]) (h.two.trans h.fit) h.xfit h.yA).trans_eq
      (by ring))

lemma grid_zero (hg : g ∈ P.total 1 (width p k r))
    (hp : ∀ u v : Net p k, g ∈ P.point (node u) (node v) r) : g = 0 :=
  P.grid _ (fun _ _ => node_apart) h.pos.le h.xfit h.yfit hg hp

lemma narrow (hx : x ∈ P.input k a) (hg : P.Match k r a 0 x g) :
    g ∈ P.strip (bud (digit 0)) (width p k r) a := by
  have ht := hg.strip
  simp only [strip,FM.mem_inf] at ht ⊢
  refine ⟨⟨ht.1.1,h.fan.preserve_skinny ht.2 ht.1.1 _
    (fun u => mem_of_le (P.total_mono _ ((h.two.trans h.fit).trans h.yfit)) (datum_total u hx))
    hg.agrees (fun u => ?_)⟩,ht.2⟩
  rw [map_zero,map_zero,P.skinny_zero]
  exact (FM.mem_inf.mp (datum_box u hx)).2

lemma point_match (hg : P.Match k r a i x g) (u v : Net p k) :
    g - ap (datum W (u - i • v)) x ∈ P.point (node u) (node v) r :=
  h.toCool.point_of_order (Eventually.of_forall (node_line u v i)) (hg.agrees _)

lemma point_zero (hg : P.Match k r a 0 x g) (u v : Net p k) :
    g - ap (datum W u) x ∈ P.point (node u) (node v) r := by
  simpa using h.point_match hg u v

lemma linear (hp : (p : End W.room) = 0) {gx gy}
    (hx : P.Match k r a 0 x gx) (hy : P.swap.Match k r a 0 x gy)
    (hg : P.Match k r a i x g) :
    g = gx - ink i • gy := by
  have ty := hy.total
  rw [P.total_swap] at ty
  refine sub_eq_zero.mp (h.grid_zero
    (Subobject.sub_mem _ hg.total
      (Subobject.sub_mem _ hx.total (zsmul_mem _ ty))) ?_)
  intro u v
  have hh := h.point_match hg u v
  rw [datum_line hp] at hh
  have yy := h.swap.point_zero hy v u
  rw [P.point_swap] at yy
  have hs := Subobject.sub_mem _ hh
    (Subobject.sub_mem _ (h.point_zero hx u v) (zsmul_mem (ink i) yy))
  rw [smul_sub] at hs
  convert hs using 1
  abel

end Batch


variable (P k r a)

/-- Restricted inputs with interpolant witnesses in every direction. -/
structure Solution where
  x : El (Rows (Fin k) W.room)
  hx : x ∈ P.input k a
  g : Fp p → El W.room
  gy : El W.room
  lines (i) : P.Match k r a i x (g i)
  vertical : P.swap.Match k r a 0 x gy

namespace Batch

variable {P k r a}

lemma loss (h : P.Batch k r a)
    (T : Subobject W.room) (hT : ∀ z : P.Solution k r a, ∀ j, Rows.entry z.x j ∈ T) :
    k * dirDist (P.box a a) T ≤ (p + 1 : ℝ) * (2 * a^2 * P.density) := by
  let A : Option (Fp p) → Subobject (Rows (Fin k) W.room) :=
    fun i => Option.elim i (P.swap.accepted k r a 0) (P.accepted k r a)
  have d (i) : dirDist (P.input k a) (A i) ≤ 2 * a^2 * P.density := by
    cases i with
    | none =>
      have := h.swap.defect 0
      rw [P.input_swap,P.swap_density] at this
      exact this
    | some i => exact h.defect i
  have sub : ∀ x ∈ P.input k a, (∀ i, x ∈ A i) → x ∈ Rows.code (fun _ => T) := by
    intro x hx ha
    choose g hg using fun i => h.accepted_match (ha (some i))
    obtain ⟨gy,hy⟩ := h.swap.accepted_match (ha none)
    exact Rows.mem.mpr (hT ⟨x,hx,g,gy,hg,hy⟩)
  have hh := (defect_all A sub).trans (Finset.sum_le_sum (fun i _ => d i))
  simpa [input, Rows.defect_code,Fp,ZMod.card] using hh

lemma recover (h : P.Batch k r a) (z : P.Solution k r a) (u) :
    P.padY.tay (node u).val a ❯ z.gy = ap (datum W u) z.x := by
  have e := z.vertical.agrees u
  rw [map_zero,map_zero,P.swap.line_zero] at e
  have e' : z.gy - ap (datum W u) z.x ∈ P.padY.van (node u).val a :=
    mem_of_le (P.padY.van_anti _ (by linarith [h.two,h.tiny])) e
  have hx := (FM.mem_inf.mp (datum_box u z.hx)).2
  rwa [Console.mem_van,map_sub,P.padY.tay_fix _ hx, sub_eq_zero] at e'

lemma chop_window (h : P.Batch k r a) (z : P.Solution k r a) :
    P.chop 1 r ❯ z.gy = 0 ∧ P.chop 1 (width p k r) ❯ z.gy = z.gy := by
  have e := z.vertical.agrees 0
  rw [datum_zero,sub_zero,node_zero] at e
  have hi := h.swap.toCool.initial_of_order (FM.mem_inf.mp z.vertical.strip).2 e
  have ht := z.vertical.total
  rw [P.initial_swap] at hi
  rw [P.total_swap] at ht
  exact ⟨P.chop_zero zero_le_one hi, P.chop_fix zero_le_one ht⟩

end Batch

/-- Projection to a total-degree bin. -/
def bin (l d : ℝ) := P.chop 1 d - P.chop 1 l

lemma bin_total {l d} (h : l ≤ d) (f) : P.bin l d ❯ f ∈ P.total 1 d := by
  rw [bin,sub_act]
  exact Subobject.sub_mem _ (P.chop_spec zero_le_one d f).1
    (mem_of_le (P.total_mono _ h) (P.chop_spec zero_le_one l f).1)

lemma bin_initial {l d} (h : l ≤ d) (f) : P.bin l d ❯ f ∈ P.initial 1 l := by
  rw [bin,sub_act]
  simpa using Subobject.sub_mem _ (P.chop_spec zero_le_one l f).2
    (mem_of_le (P.initial_anti _ h) (P.chop_spec zero_le_one d f).2)

namespace Batch
variable {P k r a} {l d : ℝ}
variable (h : P.Batch k r a) (z : P.Solution k r a)
include h

lemma bin_line (i) (hl : l ≤ d) :
    P.bin l d ❯ z.g i ∈ P.order (line (bud (digit i)) 0) (l - 2*a) :=
  h.toCool.strip_order
    (((h.toCool.strip_chop _ _ _ _).sub (h.toCool.strip_chop _ _ _ _))
      (z.lines i).strip) (P.bin_initial hl _)



lemma bin_small (l d) : P.bin l d ❯ z.gy ∈ P.padX.deg a := by
  have hn := h.swap.narrow (by rw [P.input_swap]; exact z.hx) z.vertical
  have hs := (((h.swap.toCool.strip_chop _ _ _ d).sub (h.swap.toCool.strip_chop _ _ _ l))
    hn)
  simp only [P.chop_swap,strip,FM.mem_inf,map_zero,P.swap.skinny_zero] at hs
  exact hs.1.2

end Batch

end Plane
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
