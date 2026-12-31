module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Runtime
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.BakerSpec
import OAI.MathematicalPhysics.NewtonianGravity.Three.CJ.Routes
import OAI.MathematicalPhysics.NewtonianGravity.Three.GridNC
import OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.Trace
import OAI.MathematicalPhysics.NewtonianGravity.PowerBound
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.NC.BarringtonIndex
import OAI.MathematicalPhysics.NewtonianGravity.NC.Int

/-!
# Compiler for measured permutations (§CJ)

Here we budget all scales and conclude `RuntimeTheorem`, given the
Baker macro theorem.

* Dial and its matrix/word bounds independent of scales. (Also the
  shadowing exponent depends only on spaces.)
* With grid and margin exponents fixed, assign allowances to Baker
  and receive its macros, lengths, bounds and tube sizes.
* Then choose virtual gate accuracy to cover all losses.
* No dependence in these exponent requirements on how many
  sensors will be installed.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-!
## Toggle tables via Barrington (§CJ)

The dial input for a sensor consists of four fields: first-pair grid digits
before and after the shift. We can subtract ratios with exact division
*in* the voting circuit. Its NC depth gives a quasipolynomial cost when
compiled to a Barrington word (length, and matrix norm at all prefixes).
The resulting leaves are probes of the first pair controlling shear letters
on the second pair; probes can exploit the known pattern in the bright region.

We make one dial generator work with any widths and bin depths up to
`n^2`; the quasipolynomial exponent thus need not depend on any scales.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CJ
open Filter NC

variable {d : ℕ}

/-- Dial generator (`n`, grid width, bus depth). -/
structure Generator (d : ℕ) [NeZero d] where
  degree : ℕ
  dial : ℕ → ℕ → ℕ → Dial d
  valid (n : ℕ) (B : Board d) (h : B.Ready) (hw : B.width ≤ n ^ 2) (hb : B.binDepth ≤ n ^ 2) :
    Dial.Valid B (dial n B.width B.binDepth) (Baker.qp degree n)
  index {α : Type} {C : Ctx α} {n w b j} (hn : Runs .nc C n) (pn : C.Poly n)
      (hw : Runs .nc C w) (hb : Runs .nc C b) (hj : Runs .nc C j) :
    Index .nc C (fun x => dial (n x) (w x) (b x) (j x))

namespace Dial

/-! ### Vote in NC -/

private abbrev Input := ℕ × Sample

private def promise (n : ℕ) (i : Input) : Prop :=
  i.1 ≤ n ^ 2 ∧ (code i.2).size ≤ 4 * n ^ 2

private def ctx : Ctx (ℕ × Input) where
  n x := x.1
  inp x := code x.2
  l := principal {x | promise x.1 x.2}
  small := by
    refine ((IsPoly.const 2).mul ((IsPoly.const 4).mul (IsPoly.self.pow 2))).mono ?_
    refine eventually_principal.mpr fun x hx => (size_weave x.2.1 (code x.2.2)).trans ?_
    refine Nat.mul_le_mul_left _ (max_le ?_ hx.2)
    exact ((Nat.size_le.mpr (Nat.lt_two_pow_self)).trans hx.1).trans (Nat.le_mul_of_pos_left _ (by decide))

private theorem runs_vote : Runs .nc ctx (fun x => (vote x.2.1 x.2.2).toNat) := by
  have hi : Runs .nc ctx (fun x => x.2) := @Runs.inp _ .nc ctx
  have hp : ctx.Poly (fun x => x.2.1) :=
    (IsPoly.self.pow 2).mono (eventually_principal.mpr fun _ hx => hx.1)
  simp only [vote, ratio, Bus.bin, BitVec.toNat_ofInt]
  nc

private def Correct (F : ℕ → Circuit) : Prop :=
  ∀ n i, promise n i →
    (F n).run (code i).testBit = (vote i.1 i.2).toNat.testBit

private theorem exists_vote : ∃ F, Uniform F ∧ Correct F := by
  have h := runs_vote
  rw [Runs, Computes] at h
  obtain ⟨F, u, h⟩ := h
  exact ⟨F, u, fun n i hp => eventually_principal.mp h (n, i) hp⟩

/-! ### Probe relabeling -/

variable [NeZero d]

private def constProbe (w : ℕ) (b : Bool) : Probe d :=
  (false, .inl 0, if b then w - 3 else w - 1)

private def digitProbe (w : ℕ) (post : Bool) (a : Axis d) (i : ℕ) : Probe d :=
  if i < w then (post, a, i) else constProbe w false

private def pairProbe (w : ℕ) (post : Bool) (i : ℕ) : Probe d :=
  digitProbe w post (if i % 2 = 0 then .inl 0 else .inr 0) (i / 2)

private def sampleProbe (w i : ℕ) : Probe d :=
  pairProbe w (if i % 2 = 0 then false else true) (i / 2)

private def inputProbe (w b i : ℕ) : Probe d :=
  if i % 2 = 0 then constProbe w (b.testBit (i / 2)) else sampleProbe w (i / 2)

open ShearAlphabet

private def relabel (w b : ℕ) (a : Option ℕ × ShearAlphabet.Letter) : Leaf d :=
  (if a.1.isSome then inputProbe w b (a.1.getD 0) else constProbe w true, a.2)

private theorem runs_relabel {α : Type} {C : Ctx α} {w b a}
    (hw : Runs .nc C w) (hb : Runs .nc C b) (ha : Runs .nc C a) :
    Runs .nc C (fun x => (relabel (w x) (b x) (a x) : Leaf d)) := by
  unfold relabel inputProbe sampleProbe pairProbe digitProbe constProbe
  nc

private theorem valid_relabel (w b) (hw : 0 < w) (a) :
    (relabel w b a : Leaf d).1.Valid w := by
  have hc c : (constProbe w c : Probe d).Valid w := by
    refine ⟨rfl, ?_⟩
    dsimp only [constProbe]
    split <;> exact Nat.sub_lt hw (by decide)
  rcases a with ⟨_ | i, a⟩
  · exact hc true
  · change (inputProbe w b i : Probe d).Valid w
    rw [inputProbe]
    split
    · exact hc _
    rw [sampleProbe, pairProbe, digitProbe]
    split
    · refine ⟨?_, ‹_›⟩
      dsimp only
      split <;> rfl
    · exact hc _

variable {B : Board d} (x z : B.Cell) (hx : B.Bright x)

private def input : Input := (B.binDepth, readFirst x, readFirst z)

section
include hx

private theorem const_eval (b) : (constProbe B.width b).eval x z = b := by
  cases b
  · exact (hx _).1
  · exact (hx _).2.2

private theorem digit_eval (p a i) :
    (digitProbe B.width p a i).eval x z =
      ((if p then z else x) a).toNat.testBit i := by
  rw [digitProbe, BitVec.testBit_toNat]
  split
  · rfl
  · rw [const_eval x z hx, BitVec.getLsbD_of_ge _ _ (Nat.not_lt.mp ‹_›)]

private theorem pair_eval (p i) :
    (pairProbe B.width p i).eval x z =
      (code (readFirst (if p then z else x))).testBit i := by
  let y := if p then z else x
  change _ = (weave (y (.inl 0)).toNat (y (.inr 0)).toNat).testBit i
  rw [pairProbe, digit_eval x z hx, testBit_weave]
  by_cases h : i % 2 = 0
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

private theorem sample_eval (i) :
    (sampleProbe B.width i).eval x z = (code (readFirst x, readFirst z)).testBit i := by
  change _ = (weave (code (readFirst x)) (code (readFirst z))).testBit i
  rw [sampleProbe, pair_eval x z hx, testBit_weave]
  split <;> rfl

private theorem input_eval (i) :
    (inputProbe B.width B.binDepth i).eval x z = (code (input x z)).testBit i := by
  change _ = (weave B.binDepth (code (readFirst x, readFirst z))).testBit i
  rw [inputProbe, testBit_weave]
  split
  · exact const_eval x z hx _
  · exact sample_eval x z hx _

private theorem act_relabel :
    (fun a => Leaf.act x z (relabel B.width B.binDepth a)) =
      Barrington.select (val 1) (code (input x z)).testBit := by
  funext a
  rw [Leaf.act]
  rcases a with ⟨_ | i, a⟩
  · exact ite_eq_left (const_eval x z hx true)
  · change (if (inputProbe B.width B.binDepth i).eval x z then _ else _) = _
    rw [input_eval x z hx]
    rfl

end

private theorem input_promise {n} (hw : B.width ≤ n ^ 2) (hb : B.binDepth ≤ n ^ 2) :
    promise n (input x z) := by
  have hr (y : B.Cell) : (code (readFirst y)).size ≤ 2 * n ^ 2 := by
    refine (size_weave ..).trans (Nat.mul_le_mul_left _ (max_le ?_ ?_))
    all_goals exact (Nat.size_le.mpr (y _).isLt).trans hw
  refine ⟨hb, (size_weave (code (readFirst x)) (code (readFirst z))).trans ?_⟩
  rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (max_le (hr x) (hr z))

/-! ### Compiled tables -/

private def table (c : Circuit) (w b : ℕ) : Dial d :=
  fun j => ((ready (1 : Fin d)).compileMany c j (target (1 : Fin d))).map (relabel w b)

private theorem norm_letters (u : List ShearAlphabet.Letter) :
    ‖(Barrington.rprod (val (1 : Fin d)) u).clm‖ ≤ 2 ^ u.length := by
  induction u with
  | nil =>
    rw [Barrington.rprod_nil, List.length_nil, pow_zero]
    exact Sp.norm_clm_one_le
  | cons a u ih =>
    rw [Barrington.rprod_cons, List.length_cons, pow_succ]
    refine (Sp.norm_clm_mul_le ..).trans
      (mul_le_mul ih ?_ (norm_nonneg _) (pow_nonneg (by norm_num) _))
    exact (Root.norm_clm_sp_le ..).trans ((add_le_add le_rfl (abs_time _)).trans (by norm_num))

private def cost (d : ℕ) [NeZero d] (c : Circuit) : ℕ :=
  1 + (ready (1 : Fin d)).factor * c.depth + (target (1 : Fin d)).length

private theorem length_bound (l f t : ℕ) :
    l * f ^ t ≤ 2 ^ (1 + f * t + l) := by
  rw [Nat.add_comm _ l, Nat.pow_add]
  refine Nat.mul_le_mul Nat.lt_two_pow_self.le ?_
  refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans ?_
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)

variable {F : ℕ → Circuit}

private theorem table_valid (hc : Correct F) (n N) (hN : 2 ^ cost d (F n) ≤ N)
    (h : B.Ready) (hw : B.width ≤ n ^ 2) (hb : B.binDepth ≤ n ^ 2) :
    Dial.Valid B (table (F n) B.width B.binDepth) N where
  length j _ := by
    rw [table, List.length_map, Barrington.Ready.length_compileMany]
    exact (length_bound ..).trans hN
  leaves j _ a ha := by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    exact valid_relabel _ _ ((by decide : 0 < 10).trans_le (B.wide h)) _
  total j _ x z hx := by
    rw [table, Barrington.rprod_map, act_relabel x z hx, Barrington.Ready.select_compileMany,
      hc n _ (input_promise x z hw hb), rprod_target, BitVec.testBit_toNat]
    rfl
  bound j _ x z hx k := by
    rw [table, ← List.map_take, Barrington.rprod_map, act_relabel x z hx]
    obtain ⟨u, hu, e⟩ := (ready (1 : Fin d)).compress_compileMany (F n)
      (code (input x z)).testBit j (target (1 : Fin d)) k
    rw [e]
    refine (norm_letters _).trans ?_
    exact_mod_cast (Nat.pow_le_pow_right (by decide) hu).trans hN

theorem exists_generator (d : ℕ) [NeZero d] : Nonempty (Generator d) := by
  obtain ⟨F, hF, hc⟩ := exists_vote
  have hp : NC.IsPoly ⊤ Nat.size (fun n => cost d (F n)) :=
    ((IsPoly.const 1).add ((IsPoly.const _).mul hF.shallow)).add (IsPoly.const _)
  obtain ⟨k, hk⟩ := hp
  refine ⟨⟨k, fun n => table (F n), ?_, ?_⟩⟩
  · intro n B h hw hb
    exact table_valid hc n _ (Nat.pow_le_pow_right (by decide) (eventually_top.mp hk n)) h hw hb
  · intro α C n w b j hn pn hw hb hj
    refine ((ready (1 : Fin d)).index_compileMany hF hn pn hj (.const _)).map ?_
    intro δ D p e a ha _
    exact runs_relabel (hw.lift e) (hb.lift e) ha

end Dial
end OAI.MathematicalPhysics.NewtonianGravity.Three.CJ

/-!
## Packet layout for measured permutations (§CJ)

The complexity side: NC indexed access to individual packets from NC operands.
No semantics or inequalities on the polynomial degrees are needed here.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CJ
open Filter NC

structure Recipe (d : ℕ) [NeZero d] where
  k : Knobs
  s : Axis d → ℤ
  count : ℕ
  generator : Generator d
  allowanceIndex : ℕ
  baker : Baker.Compiler d (padSide s) allowanceIndex
  degree : ℕ

namespace Recipe
variable {d : ℕ} [NeZero d] (r : Recipe d)

def B (n : ℕ) := board r.s r.k n r.count

def D (n : ℕ) := r.generator.dial n (r.B n).width (r.B n).binDepth

def N (n : ℕ) := Baker.qp r.generator.degree n

def M (n : ℕ) := macros r.baker n (r.B n).grid.depth

def K (n : ℕ) := (r.M n).kit

def packet (n : ℕ) := pack (r.B n) (r.K n) (r.D n) (r.N n) (Baker.qp r.degree n)

def layout : CL.PacketLayout d where
  degree := r.degree
  packet n g := r.packet n ((r.B n).wrapped g)

theorem plan (n c extra) :
    r.layout.plan n c extra =
      program (r.B n) (r.K n) (r.D n) (r.N n) (Baker.qp r.degree n) c extra :=
  rfl

/-! ### Instruction packets -/

variable {α : Type} {C : Ctx α} {n : α → ℕ} (hn : Runs .nc C n)
include hn

@[local nc] private theorem depth :
    Runs .nc C (fun x => (r.B (n x)).grid.depth) :=
  r.k.runs_gridDepth hn

@[local nc] private theorem width {a} (ha : Runs .nc C a) :
    Runs .nc C (fun x => (r.B (n x)).grid.width (a x)) :=
  r.k.runs_board_width _ hn ha

@[local nc] private theorem padded_width :
    Runs .nc C (fun x => (r.B (n x)).width) := by
  change Runs _ _ (fun x => (r.B (n x)).grid.depth + padSide r.s)
  nc

@[local nc] private theorem binDepth :
    Runs .nc C (fun x => (r.B (n x)).binDepth) :=
  r.k.runs_binDepth hn

@[local nc] private theorem high :
    Index .nc C (fun x => (r.B (n x)).high) := by
  unfold Board.high
  induction (Finset.univ : Finset (Axis d)).toList with
  | nil => exact Index.const []
  | cons a l ih =>
    simp only [List.flatMap_cons]
    refine Index.append ?_ ih
    nc

private theorem prepare :
    Index .nc C (fun x => (r.B (n x)).prepare) := by
  unfold Board.prepare Board.layer Board.signCtrl Board.marks
  nc

omit hn in
private theorem fst_wire (b : Board d) (j a) :
    ((b.wire j).1 = a) =
    (if j < b.grid.bits then
      b.grid.start a ≤ j ∧ j - b.grid.start a < b.grid.width a
    else (.inl 0 : Axis d) = a) := by
  split
  next hj =>
    obtain ⟨h, he⟩ := b.wire_spec hj
    refine propext ⟨?_, ?_⟩
    · rintro rfl
      refine ⟨(Nat.le_add_right _ _).trans_eq he, ?_⟩
      have : j - b.grid.start (b.wire j).1 = (b.wire j).2 :=
        Nat.sub_eq_of_eq_add' he.symm
      rwa [this]
    · rintro ⟨h₁, h₂⟩
      exact (b.grid.addr_inj h h₂ (he.trans (Nat.add_sub_of_le h₁).symm)).1
  next hj => rw [Board.wire, dite_eq_right hj]

omit hn in
private theorem snd_wire (b : Board d) (j) :
    (b.wire j).2 = if j < b.grid.bits then j - b.grid.start (b.wire j).1 else 0 := by
  split
  next hj => exact (Nat.sub_eq_of_eq_add' (b.wire_spec hj).2.symm).symm
  next hj => rw [Board.wire, dite_eq_right hj]

@[local nc] private theorem wire {j} (hj : Runs .nc C j) :
    Runs .nc C (fun x => (r.B (n x)).wire (j x)) := by
  have ha : Runs .nc C (fun x => ((r.B (n x)).wire (j x)).1) := by
    apply Runs.finite_of_eq
    intro a
    simp only [fst_wire]
    nc
  have hi : Runs .nc C (fun x => ((r.B (n x)).wire (j x)).2) := by
    simp only [snd_wire]
    nc
  exact ha.pair hi

@[local nc] private theorem slot {s} (hs : Runs .nc C s) :
    Runs .nc C (fun x => (r.B (n x)).slot (s x)) := by
  unfold Board.slot
  nc

omit hn in
private theorem load_eq (b : Board d) (s) (u : Rev.Wire) :
    b.load s u =
      if u = .const false then []
      else if u = .const true then [.inl (b.slot s, none, none)]
      else
        let j := u.number - 2
        if j < b.grid.bits then [.inl (b.slot s, some (b.wire j), none)]
        else [.inr (s, j - b.grid.bits)] := by
  rcases u with (_ | _) | j <;> rfl

@[local nc] private theorem load {s} {u : α → Rev.Wire}
    (hs : Runs .nc C s) (hu : Runs .nc C u) :
    Index .nc C (fun x => (r.B (n x)).load (s x) (u x)) := by
  have : Runs .nc C (fun x => (u x).number) := hu
  simp only [load_eq]
  nc

private theorem instruction_packet {g : α → Rev.Gate} (hg : Runs .nc C g) :
    Index .nc C (fun x => (r.B (n x)).packet (g x)) := by
  have h : Runs .nc C (fun x => ((g x).target, (g x).x, (g x).y)) := hg
  have ht : Runs .nc C (fun x => (g x).target) := h.fst
  have hx : Runs .nc C (fun x => (g x).x) := h.snd.fst
  have hy : Runs .nc C (fun x => (g x).y) := h.snd.snd
  have hb : Runs .nc C (fun x => Rev.Wire.bit (g x).target) :=
    show Runs .nc C (fun x => (g x).target + 2) by nc
  unfold Board.packet
  nc

/-! ### Expansion -/

omit hn [NeZero d] in
@[local nc] private theorem call_index {w : α → Baker.Word d} (h : Index .nc C w) :
    Index .nc C (fun x => call (w x)) := by
  unfold call
  nc

variable (pn : C.Poly n)
include pn

@[local nc] private theorem tof {f} (hf : Runs .nc C f) :
    Index .nc C (fun x => (r.K (n x)).tof (f x)) :=
  call_index (r.baker.index_tob hn pn (depth r hn) hf.fst hf.snd.fst hf.snd.snd)

private theorem read {a : α → Leaf d} (ha : Runs .nc C a) :
    Index .nc C (fun x => (r.M (n x)).read (a x)) :=
  r.baker.index_read hn pn (depth r hn) ha.fst.snd
    (ha.snd.fst.finite _) (ha.snd.snd.finite _)

private theorem leaf {i a} (hi : Runs .nc C i) (ha : Runs .nc C a) :
    Index .nc C (fun x => (r.K (n x)).leaf (i x) (a x)) := by
  change Index _ _ (fun x => (r.M (n x)).leaf (i x) (a x))
  unfold Macros.leaf
  nc [read r hn pn ha]

omit pn in
@[local nc] private theorem tau : Runs .nc C (fun x => (r.K (n x)).τ) :=
  Baker.qp_nc _ hn

@[local nc] private theorem dial_leaf {i j} (hi : Runs .nc C i) (hj : Runs .nc C j) :
    Index .nc C (fun x => (r.D (n x) (j x)).flatMap ((r.K (n x)).leaf (i x))) := by
  have h : Index .nc C (fun x => r.D (n x) (j x)) :=
    r.generator.index hn pn (padded_width r hn) (binDepth r hn) hj
  refine h.flatMap (k := fun x => (r.K (n x)).τ + 2) (by nc)
    (Eventually.of_forall fun _ _ _ => Kit.length_leaf ..) ?_
  intro _ _ _ e _ ha _
  exact leaf r (hn.lift e) (e.poly pn) (hi.lift e) ha

omit hn pn in
private theorem expand_eq (m : ℕ) (i : Instr d) :
    expand (r.B m) (r.K m) (r.D m) i =
      if h : i.isLeft then (r.K m).tof (i.getLeft h)
      else
        let p := i.getRight (by simpa using h)
        let w := (r.D m ((r.B m).place p.2)).flatMap ((r.K m).leaf ((r.B m).sensor p.2))
        if (r.B m).sensor p.2 < r.count then
          w ++ (r.K m).tof ((r.B m).middle p.1) ++ w
        else [] := by
  cases i <;> rfl

@[local nc] private theorem expand_index {i} (hi : Runs .nc C i) :
    Index .nc C (fun x => expand (r.B (n x)) (r.K (n x)) (r.D (n x)) (i x)) := by
  simp only [expand_eq, Board.place, Board.sensor, Board.middle]
  nc

private theorem packet_index {w} (hw : Index .nc C w) :
    Index .nc C (fun x => r.packet (n x) (w x)) := by
  unfold packet pack blocks span N
  nc

omit hn pn in
theorem good : r.layout.Good where
  length_packet _ _ := length_pack ..
  small_packet _ _ := small_pack _ _ _ _ _ _
  index_packet _ hg := packet_index r (by nc) IsPoly.self
    (((prepare r (by nc)).append (instruction_packet r (by nc) hg)).append
      (prepare r (by nc)).reverse)

end Recipe
end OAI.MathematicalPhysics.NewtonianGravity.Three.CJ

/-! ## Scale budgeting and conclusion -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CJ
namespace Recipe
open Filter Baker

/-! ### Comparing growth -/

private theorem qp_base (j n : ℕ) : PowBase (qp j n) 1 :=
  .one (by exact_mod_cast qp_mono (Nat.zero_le j) n)

private theorem qp_cast {i j} (h : i ≤ j) (n : ℕ) : (qp i n : ℝ) ≤ qp j n :=
  Nat.cast_le.mpr (qp_mono h _)

private theorem qp_step {i j} (h : i + 1 ≤ j) (t : ℕ) :
    ∀ᶠ n in atTop, (qp i n : ℝ) ^ t ≤ qp j n := by
  filter_upwards [qp_pow_eventually i t] with n hn
  exact_mod_cast hn.trans (qp_mono h _)

private theorem qp_small (j : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n in atTop, (qp j n : ℝ) ≤ (2 ^ n : ℝ) ^ a / 16 := by
  obtain ⟨t, ht⟩ := exists_nat_gt (5 / a)
  filter_upwards [qp_pow_eventually j t, qp_le_pow_eventually (j + 1)] with n h g
  have h₀ : (qp j n : ℝ) ^ t ≤ 2 ^ n := by exact_mod_cast h.trans g
  have h₁ := Real.rpow_le_rpow (by positivity) h₀ ha.le
  rw [← Real.rpow_natCast_mul (by positivity)] at h₁
  power_bound (qp_base j n) [] [h₁]
  all_goals est [ht, ha]

private theorem L_base : ∀ᶠ n : ℕ in atTop, PowBase (2 ^ n) 1 := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact .one (by simpa using pow_le_pow_right₀ (by est : (1 : ℝ) ≤ 2) hn)

private theorem H_top {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (2 ^ n : ℝ) ^ a) atTop atTop := by
  simp only [← Real.rpow_natCast_mul (show (0 : ℝ) ≤ 2 by est),
    mul_comm _ a, Real.rpow_mul_natCast (show (0 : ℝ) ≤ 2 by est)]
  exact tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow one_lt_two ha)

private theorem gap_eq (i n : ℕ) : gap i n = (2 ^ n : ℝ) ^ (-(i : ℝ)) := by
  rw [gap, one_div, Real.rpow_neg (by positivity), Real.rpow_natCast, ← pow_mul, Nat.mul_comm]

private theorem eps_eq (n : ℕ) : eps n = (2 ^ n : ℝ) ^ (-(n : ℝ)) := by
  rw [← gap_eq, eps, sq]
  rfl

private theorem width_small (a : ℝ) (s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ⌈a * n⌉₊ + s ≤ n ^ 2 := by
  simpa only [one_mul] using ceil_mul_small 1 a s

/-! ### How to budget the recipe -/

variable {d : ℕ} [NeZero d] (r : Recipe d)

/-- Exponent for the frame scale M. -/
private def μ : ℝ := r.baker.K + 1

private structure Budget (C : ℕ) : Prop where
  mesh : r.k.hi 6500 + 10 ≤ r.k.grid
  digit : r.k.hi 7500 ≤ r.allowanceIndex
  depth : r.k.grid ≤ r.allowanceIndex
  scope : max 2 r.generator.degree + 1 ≤ r.allowanceIndex
  packet : max 2 (max r.generator.degree r.baker.J) + 1 ≤ r.degree
  radius : r.μ * C ≤ r.k.hi 9000
  small : 3 ≤ r.k.hi 9500
  gate : r.μ * C + r.k.hi 9500 + 20 ≤ r.k.gate

private theorem ready : ∀ᶠ n in atTop, (r.B n).Ready := by
  filter_upwards [r.k.eventually_valid_board r.s] with n hg
  refine ⟨hg, Nat.le_add_left .., fun a => ?_⟩
  refine (Nat.add_le_add (r.k.board_width_le _ _ _) (by decide : 5 ≤ 10)).trans ?_
  rw [Nat.add_assoc]
  exact le_rfl

private theorem valid_dial : ∀ᶠ n in atTop, Dial.Valid (r.B n) (r.D n) (r.N n) := by
  filter_upwards [r.ready, width_small r.k.grid (padSide r.s),
    width_small r.k.bin 0] with n hr hw hb
  rw [Nat.add_zero] at hb
  exact r.generator.valid _ _ hr hw hb

variable {r} {C : ℕ} (h : Budget r C)
include h

private theorem valid_macros (hd : 2 ≤ d) :
    ∀ᶠ n in atTop, (r.M n).Valid (r.B n) (allowance r.baker n) := by
  filter_upwards [eventually_valid_macros r.baker hd] with n hn
  apply hn _ rfl
  exact ceil_mul_le h.depth n

private theorem room :
    ∀ᶠ n in atTop, slots (r.B n) * span (r.K n) (r.N n) ≤ qp r.degree n := by
  let j := max 2 (max r.generator.degree r.baker.J)
  have hu : NC.IsPoly atTop (fun x => x) (fun n => slots (r.B n)) :=
    .add (.const _) (.mul (.const _) (.add
      (.add (r.k.poly_gridDepth .self) (.const (padSide r.s))) (.const _)))
  filter_upwards [qp_step h.packet 10, qp_dominates hu] with n hn hs
  have h₁ : ((r.K n).τ : ℝ) ≤ qp j n :=
    qp_cast ((le_max_right ..).trans (le_max_right ..)) _
  have h₂ : (r.N n : ℝ) ≤ qp j n :=
    qp_cast ((le_max_left ..).trans (le_max_right ..)) _
  have h₃ : (slots (r.B n) : ℝ) ≤ qp j n :=
    Nat.cast_le.mpr (hs.trans (qp_mono (le_max_left ..) _))
  apply (Nat.cast_le (α := ℝ)).mp
  unfold span
  push_cast
  power_bound (qp_base j n) [h₁, h₂, h₃] [hn] <;> est

private theorem scope :
    ∀ᶠ n in atTop, r.N n * (r.B n).size + 1 ≤ qp r.allowanceIndex n := by
  let j := max 2 r.generator.degree
  filter_upwards [qp_step h.scope 4, qp_dominates (.const (2 ^ padSide r.s))] with n hn hs
  have h₁ : (r.N n : ℝ) ≤ qp j n := qp_cast (le_max_right ..) _
  have h₂ : (2 : ℝ) ^ padSide r.s ≤ qp j n := by
    exact_mod_cast hs.trans (qp_mono (le_max_left ..) _)
  change _ * (2 : ℝ) ^ padSide r.s + _ ≤ _
  power_bound (qp_base j n) [h₁, h₂] [hn] <;> first | positivity | est

private theorem sized (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (hd : 2 ≤ d) :
    ∀ᶠ n in atTop, Sized E (r.B n) (bounds r.k n)
      (allowance r.baker n) (r.N n) ((2 ^ n : ℝ) ^ r.μ) := by
  have hp : 0 < r.k.sch := r.k.lo_pos _
  have hs : r.k.sch ≤ 1 := r.k.lo_le_one _
  have ht := H_top hp
  filter_upwards [L_base, tendsto_atTop.mp tendsto_natCast_atTop_atTop (3 : ℝ),
    r.ready, scope h, qp_small r.allowanceIndex hp, qp_small r.baker.K hp,
    ht.eventually (eventually_detSafe E), ht.eventually (eventually_detSafe (State d E)),
    tendsto_atTop.mp ht 1024, tendsto_atTop.mp ht (‖area d‖ * (2 : ℝ) ^ (padSide r.s) * 16)]
    with n hb hn hr hc hrch hbnd hs₁ hs₂ htall ha
  refine {
    dim := hd
    ready := hr
    safe_base := hs₁
    safe := hs₂
    tall := htall
    large := ?_
    one_le := Nat.one_le_cast.mpr (qp_pos ..)
    scope := hc
    reach := hrch
    area := (le_div_iff₀ (by est : (0 : ℝ) < 16)).mpr ha
    bound := hbnd
    tube := ?_
    error := ?_
    tiny := ?_
    eps := ?_
    gap := ?_
    digit := ?_
    mesh := ?_
    bin := ?_ }
  all_goals simp only [bounds, allowance, gap_eq, eps_eq, μ]
  · power_bound hb; est [hs]
  · power_bound hb; est
  · positivity
  · power_bound hb <;> first | positivity | est [hn, hs]
  · positivity
  · power_bound hb; est [h.digit]
  · positivity
  · have hm : (r.B n).grid.mesh ≤ (2 ^ n : ℝ) ^ (-r.k.grid) := Knobs.mesh_le ..
    power_bound hb [hm]
    · exact (r.B n).grid.mesh_pos.le
    · est [hs, h.mesh]
  · power_bound hb; est [r.k.hi_pos 6500]

private theorem precise :
    ∀ᶠ n in atTop, ∀ l ≤ 2 ^ n, ∀ e ≤ 2 ^ n,
      Precise (bounds r.k n) (allowance r.baker n) C
        (l * qp r.degree n + e) ((2 ^ n : ℝ) ^ r.μ) := by
  filter_upwards [L_base, tendsto_atTop.mp tendsto_natCast_atTop_atTop r.k.gate,
    qp_le_pow_eventually r.degree] with n hb hn hw
  intro l hl e he
  constructor <;> simp only [bounds, allowance, eps_eq]
  · positivity
  · power_bound hb <;> first | positivity | est [h.radius]
  · push_cast
    have cast (m : ℕ) (hm : m ≤ 2 ^ n) : (m : ℝ) ≤ 2 ^ n := by exact_mod_cast hm
    power_bound hb [cast _ hl, cast _ hw, cast _ he] <;>
      first | positivity | est [h.gate, hn]
  · have hs : r.k.sch ≤ 1 := r.k.lo_le_one _
    power_bound hb <;> first | positivity | est [h.small, hs]

omit h in
private theorem sound (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : 2 ≤ d) :
    ∃ C, ∀ r : Recipe d, r.Budget C → Sound E r.s r.k r.count r.layout.plan := by
  obtain ⟨C, hC⟩ := fixed_scales E d
  refine ⟨C, fun r h => ?_⟩
  filter_upwards [sized h E hd, r.valid_dial, valid_macros h hd, room h, precise h]
    with n hs hd' hm hw hp
  intro c hc e he
  rw [r.plan]
  exact hC _ _ _ _ _ _ (r.M n) _ _ _ hs hd' hm hw (hp _ hc _ he)

end Recipe

/-! ### In order of choices -/

open Filter

private theorem early : ∀ᶠ k in hierarchy, k.hi 6500 + 10 ≤ k.grid := by
  rw [hierarchy_split 7000]
  exact Eventually.of_forall (fun k => tendsto_atTop.mp (tendsto_knob_hi 7000) (k.hi 6500 + 10))

private theorem late (loss : ℝ) :
    ∀ᶠ k in hierarchy, loss + k.hi 9500 + 20 ≤ k.gate := by
  rw [hierarchy_split 10000]
  exact Eventually.of_forall (fun k => tendsto_atTop.mp (tendsto_knob_hi 10000)
    (loss + k.hi 9500 + 20))

/-- Measured permutation compiler. -/
public theorem runtimeTheorem (macros : Baker.CompilerTheorem) : RuntimeTheorem := by
  intro E _ _ _ d _ hd
  obtain ⟨C, hC⟩ := Recipe.sound E hd
  obtain ⟨G⟩ := Dial.exists_generator d
  rw [hierarchy_split 8001]
  filter_upwards [early] with k hk
  -- Macro allowances after the required margin exponents are fixed.
  obtain ⟨j, hj⟩ := exists_nat_gt (max k.grid (k.hi 7500))
  let a := max j (max 2 G.degree + 1)
  obtain ⟨K, mk⟩ := macros d a hd
  -- Cost of macro lengths, bounds and tube sizes.
  let loss : ℝ := ((K : ℝ) + 1) * C
  -- Gate precision to pay for this.
  filter_upwards [late loss, tendsto_atTop.mp (tendsto_knob_hi 9000) loss,
    tendsto_atTop.mp (tendsto_knob_hi 9500) 3] with l hg hr hs
  intro s count
  obtain ⟨A, rfl⟩ := mk (padSide s) (padSide_pos _)
  let degree := max 2 (max G.degree A.J) + 1
  let r : Recipe d := ⟨hybrid 8001 k l, s, count, G, a, A, degree⟩
  have ha : max k.grid (k.hi 7500) ≤ a :=
    hj.le.trans (Nat.cast_le.mpr (le_max_left ..))
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp ha
  exact ⟨r.layout, r.good, hC r ⟨hk, h₂, h₁, le_max_right .., le_rfl, hr, hs, hg⟩⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.CJ
