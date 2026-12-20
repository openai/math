module

public import OAI.NumberTheory.BSD.C05.Initial.Casting
public import OAI.NumberTheory.BSD.C05.Initial.Shard
public import OAI.NumberTheory.BSD.C05.Initial.CutRel
public import OAI.NumberTheory.BSD.C05.Initial.Pick
import OAI.NumberTheory.BSD.C05.Initial.Install
import OAI.NumberTheory.BSD.C05.Initial.SpanChange

/-!
# Transport to the canvas

Constructing the initial flag and recording its loss of trace degree.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.CutRel

variable {L M : Type*} [RankLat L] [RankLat M] {c : ℝ} {r : CutRel L M c}
  {x : F L} {y : F M}

theorem anchor (r : CutRel L M c) (a) : r.FlagsRel (anchor a) (anchor a) :=
  r.zero.shift_both a

theorem FlagsRel.inCap {a b} (h : r.FlagsRel x y) (hx : InCap a b x) :
    InCap a b y :=
  ⟨((r.anchor a).le_iff h).mpr hx.1, (h.le_iff (r.anchor b)).mpr hx.2⟩

end OAI.NumberTheory.BSD.CutRel

namespace OAI.NumberTheory.BSD.C05.Initial

open Variation Paints
open Stage.Obj (Bits)

variable {P : Type} [Fintype P] {A : Canvas.{1} (tone P)} (g : FrameSpec P A)

variable {L : Type*} [RankLat L]

theorem Live.transfer {n : ℕ} {δ C ε : ℝ}
    {ι : Type} [Fintype ι] {a : Blocks L ι} {π : ι → Equiv.Perm P} {x : F L} {loss}
    (h : Live n δ C ε a π x loss) {M : Type*} [RankLat M] {c} {r : CutRel L M c}
    {b : Blocks M ι} {y}
    (blk : r.BlocksRel a b) (hy : r.FlagsRel x y) :
    Live n δ C ε b π y (c * loss) where
  cap := hy.inCap h.cap
  width := by
    rw [blk.pooled_scale hy, r.total_eq, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.width r.pos.le
  query z q := by
    rw [hy.dist_sq_scale ((blk.coarsen _).grF hy), r.total_eq, mul_left_comm (C ^ 2)]
    exact mul_le_mul_of_nonneg_left (h.query z q) r.pos.le
  trace := by
    rw [r.total_eq, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.trace r.pos.le

namespace FrameSpec

/-- Witness in the canvas. -/
def Lit (n : ℕ) (δ C ε : ℝ) : Prop :=
  ∃ x, g.close.D.Simple x ∧ Live n δ C ε A.blocks g.perm x (-(1 ⬝ₘ g.close.D.spread x))

private theorem trace_layer (x : F A.L) (s : ℝ) :
    1 ⬝ₘ g.close.D.layer x s = 1 ⬝ₘ g.close.D.d (cut x s) := by
  by_cases hs : s ≤ 0 <;> simp [MatrixDegree.layer, hs, g.trace_top]

/-- Install a flag and record its trace loss. Each cut needs a presentation
with controlled first variation at that cut only; no uniform approximation
or simultaneous stabilization in varying centers. -/
theorem replicate {a : Blocks L A.Lane}
    {c} (r : CutRel L A.L c) (blk : r.BlocksRel a A.blocks)
    (x : F L) (hx : Simple x) (d0 : ℝ) (f : ℝ → ℝ → ℝ)
    (present : ∀ s, ∃ U : A.Cut, r.Rel (cut x s) (A.cut U) ∧
      HasDerivWithinAt (fun t => c * f t s) (1 ⬝ₘ A.d U - d0 * (c * f 0 s)) (Set.Ici 0) 0) :
    ∃ b : Bill d0 f, ∀ n δ C ε, Live n δ C ε a g.perm x b.loss → g.Lit n δ C ε := by
  choose U hU hd using present
  obtain ⟨y,hy⟩ := r.exists_flag fun s => ⟨_, hU s⟩
  have hc (s) : cut y s = A.cut (U s) := ((hy s).eq_iff (hU s)).mpr rfl
  have sy : g.close.D.Simple y :=
    ⟨hy.simple hx, fun s => (hc s).symm ▸ g.close.close.reg (U s)⟩
  let P0 := tone P
  let b : Bill d0 f := {
    cost s := -(1 ⬝ₘ g.close.D.layer y s) / c
    integrable := (P0.integrable_dot 1 sy.regular.int).neg.div_const _
    nonneg s := by
      rw [trace_layer]
      exact div_nonneg (neg_nonneg.mpr (g.trace_d _)) r.pos.le
    variation s := by
      refine ⟨(1 ⬝ₘ A.d (U s) - d0 * (c * f 0 s)) / c, ?_, ?_⟩
      · simpa only [mul_div_cancel_left₀ _ r.pos.ne'] using (hd s).div_const c
      · rw [trace_layer, hc s]
        have h := P0.dot_mono_right P0.one_nonneg (g.close.close.le (U s))
        rw [sub_div, mul_left_comm d0 c, mul_div_cancel_left₀ _ r.pos.ne',
          sub_add_cancel, neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_right h r.pos.le)
  }
  have loss : -(1 ⬝ₘ g.close.D.spread y) = c * b.loss := by
    simp only [MatrixDegree.spread, Bill.loss, b, integral_div, integral_neg]
    rw [P0.dot_integral 1 sy.regular.int, mul_div_cancel₀ _ r.pos.ne']
  exact ⟨b, fun n δ C ε h => ⟨y, sy, loss.symm ▸ h.transfer blk hy⟩⟩


theorem Lit.opening {g : FrameSpec P A} {n : ℕ} {δ C ε : ℝ} (z : g.Lit n δ C ε)
    (hn : 0 < n) [Nonempty P] (hC : 0 ≤ C) :
    ∃ x, g.close.D.Regular x ∧ size x ≤ C * √n ∧
      -ε * √n ≤ 1 ⬝ₘ g.close.D.spread x ∧
      GFrame.Opening g.close.D.Regular A.blocks.flag g.score x (√n) δ C := by
  obtain ⟨x, hx, h⟩ := z
  refine ⟨x, hx.regular, ?_, ?_, ?_⟩
  · simpa [g.mass] using h.cap.size_le_sqrt_total_mul (mul_nonneg hC (Real.sqrt_nonneg _))
  · simpa [g.mass, neg_le] using h.trace
  · apply GFrame.Opening.of_pooled (π := g.perm) g.mass hn
    · exact fun _ => ⟨0, fun _ => (add_zero _).symm⟩
    · simpa [g.mass] using h.width
    · intro κ _ _ y q
      exact ⟨(hx.grF _ (g.close.D.reg_coarsen _ _ g.close.block_reg)).regular,
        le_of_sq_le_sq (by simpa [g.mass] using h.query y q) hC⟩

end FrameSpec
end OAI.NumberTheory.BSD.C05.Initial

namespace OAI.NumberTheory.BSD.C05.Initial

open Term Variation Paints
open Stage Stage.Obj

theorem Framed.hasOpening (G : Framed) {n : ℕ} (hn : 0 < n) {δ C ε : ℝ} (hC : 0 ≤ C)
    (h : G.spec.Lit n δ C ε) :
    G.bench.HasOpening δ C ε := by
  obtain ⟨x,hx,sz,ht,op⟩ := h.opening hn hC
  refine ⟨√n, by positivity, x, hx, sz, ?_, op⟩
  rw [G.K]
  exact ht

variable {M : MarkAlg} {C : Stage} [C.Tensor]

def Flash (W : Ground M C) (δ C' ε : ℝ) : Prop :=
  ∃ t : Starter W, t.framed.bench.HasOpening δ C' ε

section

open Filter

/-- If one can flash with arbitrarily little slack, get the inputs sequence. -/
theorem roll {W : Ground M C} {δ C' : ℝ} (hd : 0 < δ) (hc : 0 < C')
    (h : ∀ ε > 0, Flash W δ C' ε) :
    ∃ t : ℕ → Starter W, GFrame.Inputs (fun n => (t n).framed.bench) := by
  obtain ⟨f,-,hf,hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  unfold Flash at h
  choose t ht using fun n => h (f n) (hf n)
  refine ⟨t, Framed.inputs (fun n => (t n).framed) ⟨δ,hd,C',hc,fun ε he => ?_⟩⟩
  refine (hlim.eventually (ge_mem_nhds he)).mono fun n hn => ?_
  obtain ⟨R,hR,x,hx,sz,e,g⟩ := ht n
  exact ⟨R,hR,x,hx,sz,(mul_le_mul_of_nonneg_right (neg_le_neg hn) hR.le).trans e,g⟩

end


variable {P : Type} [Fintype P]
variable {W : Ground M C} {S : Setting W (probe P)} (a : S.Art)

private theorem center (u : S.Cut) (hu : u.Here ⊥) :
    a.r 0 u = S.μ₀ * len (u.val (groundWorld S.B₀.A)) := by
  rw [← a.center_eq _ _ hu, Plot.Lot.center, Plot.Lot.mass, Plot.Lot.bot_μ,
    Plot.Lot.bot_B]
  rfl

variable [C.Full] {w : World}

private def bridge (hw : w = groundWorld S.B₀.A) :
    CutRel (S.carrier.obj w).Cut a.canvas.L S.μ₀ where
  Rel x y := ∃ u : S.Cut, u.Here ⊥ ∧ x = u.val w ∧ y = a.canvas.cut u
  pos := S.μ₀_pos
  bot := ⟨⊥, Setting.Cut.bot_here _, rfl, (map_bot a.canvas.cut).symm⟩
  top := ⟨⊤, Setting.Cut.top_here _, rfl, (map_top a.canvas.cut).symm⟩
  inf := by
    rintro _ _ _ _ ⟨u,h,rfl,rfl⟩ ⟨v,k,rfl,rfl⟩
    exact ⟨u⊓v,h.inf k,rfl,(map_inf a.canvas.cut u v).symm⟩
  sup := by
    rintro _ _ _ _ ⟨u,h,rfl,rfl⟩ ⟨v,k,rfl,rfl⟩
    exact ⟨u⊔v,h.sup k,rfl,(map_sup a.canvas.cut u v).symm⟩
  len_eq := by
    rintro _ _ ⟨u,h,rfl,rfl⟩
    subst w
    exact (a.canvas.len_cut u).trans (center a u h)

abbrev worldBlocks (S : Setting W (probe P)) (w : World) :
    Blocks (S.carrier.obj w).Cut S.Lane :=
  sectors (fun i => (S.bead i).obj w)

private theorem aligned (hw : w = groundWorld S.B₀.A) :
    (bridge a hw).BlocksRel (worldBlocks S w) a.canvas.blocks := by
  intro i
  refine ⟨S.piece {i}, S.piece_here _ _, ?_, rfl⟩
  refine Cut.ext fun x => ?_
  exact (mem_sectors_block _).trans S.mem_stripe.symm

def sweep (S : Setting W (probe P)) (t : ℝ) : DWidth (idx S.base) :=
  S.B₀.A - t • S.B₀.C.push (1 : (tone P).Swatch)

private theorem packet (hw : w = groundWorld S.B₀.A)
    (u : S.carrier.Cut) (hu : PP S.base u)
    (f : ℝ → ℝ)
    (hf : ∀ t, len (u (groundWorld (sweep S t))) = f t) :
    ∃ U, (bridge a hw).Rel (u w) (a.canvas.cut U) ∧
      HasDerivWithinAt (fun t => S.μ₀ * f t)
        (1 ⬝ₘ a.canvas.d U - ((1 : (tone P).Swatch) ⬝ₘ S.B₀.D) * (S.μ₀ * f 0))
        (Set.Ici 0) 0 := by
  let U : S.Cut := ⟨u, _, hu⟩
  have h : U.Here ⊥ := hu
  refine ⟨U, ⟨U,h,rfl,rfl⟩, ?_⟩
  have hu0 : a.r 0 U = S.μ₀ * f 0 := by
    rw [center a U h, ← hf, sweep, zero_smul, sub_zero]
  have g := a.deriv_mass _ U h _ ((tone P).one_nonneg)
  rw [Plot.Lot.bot_B, hu0] at g
  simp only [Plot.Lot.mass, Plot.Lot.bot_μ] at g
  simp only [← hf]
  rw [hf 0]
  exact g

include a in
/-- One layer's bill and conditional supply of an opening. -/
theorem invoice [CanvasTheory] [Nonempty P]
    (hw : w = groundWorld S.B₀.A)
    (mass : S.μ₀ * (S.carrier.obj w).vol = 1)
    {π : S.Lane → Equiv.Perm P} (sl : ∀ i b, S.g i b = Sep.permForm (π i))
    {d0 : ℝ} (tr : (1 : (tone P).Swatch) ⬝ₘ S.B₀.D = d0)
    {x : (S.carrier.obj w).Flt} (hx : Simple x)
    (f : ℝ → ℝ → ℝ)
    (present : ∀ s, ∃ u : S.carrier.Cut, PP S.base u ∧ cut x s = u w ∧
      ∀ t, len (u (groundWorld (sweep S t))) = f t s) :
    ∃ b : Bill d0 f, ∀ n δ C' ε, 0 < n → 0 ≤ C' →
      Live n δ C' ε (worldBlocks S w) π x b.loss → Flash W δ C' ε := by
  subst d0
  obtain ⟨c⟩ := CanvasTheory.exists_closure a.canvas a.drop a.tilt (fun _ => rfl)
  let g : FrameSpec P a.canvas :=
    ⟨c, (bridge a hw).total_eq.trans mass, π, sl⟩
  let t : Starter W := ⟨P, S, a, g⟩
  refine (g.replicate _ (aligned a hw) x hx _ f ?_).imp fun _ k n δ C' ε hn hc h =>
    ⟨t, t.framed.hasOpening hn hc (k _ _ _ _ h)⟩
  intro s
  obtain ⟨u,hu,e,hf⟩ := present s
  rw [e]
  exact packet a hw u hu _ hf

end OAI.NumberTheory.BSD.C05.Initial
