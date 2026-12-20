module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Rules
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Basic

/-!
# Chain calculus, meets and slicing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Sheet OAI.NumberTheory.HeckeWeil.AR

open Finset (subset_union_left subset_union_right)

variable {m u s : Finset ℕ} {t b x y : HMat ℕ} {c : Color} {v : QRow ℕ}
variable {T : Tower} {W : Coh} {F : Pen T W.C} {L H X : HMat ℕ → W.G.Cut}

variable {p : ℕ → HMat ℕ → W.G.Cut} {n : ℕ}

theorem Lex.inf (h : Lex F L) (k : Lex F H) : Lex F (L ⊓ H) :=
  ⟨fun _ hb => (h.reg hb).inf (k.reg hb),h.lex.inf k.lex⟩

theorem Flat.of_inf (h : Flat F L) (k : Flat F H) (hk : F.gen.FlatCut (L ⊓ H)) :
    Flat F (L ⊓ H) :=
  ⟨(h.lex.inf k.lex).reg,hk⟩

theorem Lex.cap {k : ℕ} (h : Lex F (p k)) (h' : Lex F X) : Lex F (cap p X k) :=
  h.inf h'

theorem Lex.slice (h : Lex F X) (s b) : Lex (F.slice s b) (fun a => X (a+b)) :=
  ⟨fun _ ha => h.reg ha.2,h.lex.slice ..⟩

theorem Flat.slice (h : Flat F X) (s b) : Flat (F.slice s b) (fun a => X (a+b)) :=
  ⟨fun _ ha => h.reg ha.2,h.flat.slice ..⟩

/-- Translate a chain for use on a slice module. -/
def atSlice {C : Sheet} (p : ℕ → HMat ℕ → C.Cut) (b : HMat ℕ) (k : ℕ) (a : HMat ℕ) :
    C.Cut :=
  p k (a+b)

namespace Chain
variable (h : Chain F p n)
include h


theorem slice (s b) : Chain (F.slice s b) (atSlice p b) n :=
  ⟨fun ha => h.initial ha.2,fun ha => h.final ha.2,fun k _ ha => h.step k ha.2⟩

theorem pair (hp : ∀ k, Lex F (p k)) (k : ℕ) : Pair F (p (k+1)) (p k) :=
  ⟨hp _,hp _,h.step k⟩

theorem cap_pair (hp : ∀ k, Lex F (p k)) (hX : Lex F X) (k : ℕ) :
    Pair F (cap p X (k+1)) (cap p X k) :=
  ⟨(hp _).cap hX,(hp _).cap hX,fun hb => inf_le_inf_right _ (h.step k hb)⟩

theorem cap_initial (hX : Lex F X) (hb : b ∈ F.dom) : cap p X 0 b = X b :=
  inf_eq_right.mpr (by rw [h.initial hb]; exact hX.le hb)

theorem cap_final (X : HMat ℕ → W.G.Cut) (hb : b ∈ F.dom) : cap p X n b = ⊥ := by
  rw [cap,h.final hb,bot_inf_eq]

theorem nonneg (hb : b ∈ F.dom) (k : ℕ) : 0 ≤ cellLen p k b :=
  sub_nonneg.mpr (len_mono (h.step k hb))

theorem sum_len (hb : b ∈ F.dom) :
    ∑ k ∈ Finset.range n, cellLen p k b = len (F.gen.full b) := by
  unfold cellLen
  rw [Finset.sum_range_sub' (fun k => len (p k b)), h.initial hb, h.final hb,
    Cut.len_bot,sub_zero]



theorem cap_len (hX : Lex F X) (hb : b ∈ F.dom) :
    ∑ k ∈ Finset.range n, cellLen (cap p X) k b = len (X b) := by
  unfold cellLen
  rw [Finset.sum_range_sub' (fun k => len (cap p X k b)), h.cap_initial hX hb,
    h.cap_final X hb,Cut.len_bot,sub_zero]

theorem sum_deg (bun : F.Bun) (hb : b ∈ F.dom) :
    ∑ k ∈ Finset.range n, cellDeg F p k b = F.cutDeg F.gen.full b := by
  unfold cellDeg
  rw [Finset.sum_range_sub' (fun k => F.cutDeg (p k) b)]
  unfold Pen.cutDeg
  rw [h.initial hb,h.final hb,(bun hb).deg_bot,sub_zero]

theorem cap_deg (bun : F.Bun) (hX : Lex F X) (hb : b ∈ F.dom) :
    ∑ k ∈ Finset.range n, cellDeg F (cap p X) k b = F.cutDeg X b := by
  unfold cellDeg
  rw [Finset.sum_range_sub' (fun k => F.cutDeg (cap p X k) b)]
  unfold Pen.cutDeg
  rw [h.cap_initial hX hb,h.cap_final X hb,(bun hb).deg_bot,sub_zero]

theorem cap_len_eq (hb : b ∈ F.dom) (X : HMat ℕ → W.G.Cut) (k : ℕ) :
    cellLen (cap p X) k b = gap (cap p X k b) (p (k+1) b) := by
  simp only [cellLen,cap,gap_eq]
  rw [inf_right_comm,inf_eq_right.mpr (h.step k hb)]


theorem cap_len_mono (hb : b ∈ F.dom) (hi : L b ≤ H b) (k : ℕ) :
    cellLen (cap p L) k b ≤ cellLen (cap p H) k b := by
  rw [h.cap_len_eq hb,h.cap_len_eq hb]
  exact gap_mono_left (inf_le_inf_left _ hi) _

theorem grade (i : IntervalRule W) (hp : ∀ k, Lex F (p k)) (hX : Lex F X)
    (hb : b ∈ F.dom) (k : ℕ) (s : ℝ) :
    cellDeg F (cap p X) k b + s * cellLen (cap p X) k b ≤
      call F (p (k+1)) (p k) s b :=
  i.grade ((hp _).reg hb) ((hp _).reg hb) (hX.reg hb) (h.step k hb) s

end Chain

theorem cellLen_slice (p : ℕ → HMat ℕ → W.G.Cut) (b a : HMat ℕ) (k : ℕ) :
    cellLen (atSlice p b) k a = cellLen p k (a+b) := rfl

theorem cutDeg_slice (X : HMat ℕ → W.G.Cut) (b a : HMat ℕ) (s) :
    (F.slice s b).cutDeg (fun u => X (u+b)) a = F.cutDeg X (a+b) := rfl

theorem diff_slice (X : HMat ℕ → W.G.Cut) (b a x : HMat ℕ) (s) :
    diff ((F.slice s b).cutDeg (fun u => X (u+b))) a x = diff (F.cutDeg X) (a+b) x := by
  rw [diff,diff,cutDeg_slice,cutDeg_slice,add_right_comm a x b]


namespace Engine
variable [W.Linear KB] (e : Engine F m u t)
include e

theorem len_eq (hp : ∀ k, Lex F (p k)) (hb : b ∈ F.dom)
    (hx : x ∈ shifts m u) (k : ℕ) :
    cellLen p k (b+x) = cellLen p k b :=
  congrArg₂ (· - ·) (e.fibre_rank (hp _) hb hx) (e.fibre_rank (hp _) hb hx)

theorem cap_len_eq (hp : ∀ k, Lex F (p k)) (hX : Lex F X) (hb : b ∈ F.dom)
    (hx : x ∈ shifts m u) (k : ℕ) :
    cellLen (cap p X) k (b+x) = cellLen (cap p X) k b :=
  e.len_eq (fun k => (hp k).cap hX) hb hx k

theorem call_ambient (hb : b ∈ F.dom) (s : ℝ) :
    call F ⊥ F.gen.full s b = (W.slope (F.obj b)).call (-s) :=
  e.interval.ambient (e.bun hb) s

theorem grade_ambient (hX : Lex F X) (hb : b ∈ F.dom) (s : ℝ) :
    F.cutDeg X b + s * len (X b) ≤ call F ⊥ F.gen.full s b := by
  have i := e.interval.grade (e.rule.bot.reg hb) (e.rule.full.reg hb)
    (hX.reg hb) bot_le s
  rw [inf_eq_right.mpr (hX.le hb), Pi.bot_apply,bot_inf_eq,(e.bun hb).deg_bot,
    Cut.len_bot, sub_zero,sub_zero] at i
  exact i


theorem cell_slow (h : Chain F p n) (hp : ∀ k, Lex F (p k)) (hb : b ∈ F.dom)
    (hx : x.Width u) (hn : 0 ≤ x) (k : ℕ) (s : ℝ) :
    call F (p (k+1)) (p k) s (b+x) ≤
      call F (p (k+1)) (p k) s b + (cellDeg F p k (b+x) - cellDeg F p k b) := by
  rw [cellDeg,cellDeg, sub_sub_sub_comm]
  exact sub_le_iff_le_add'.mp (e.rule.slow (h.pair hp k) hb hx hn s)

end Engine

theorem Mixed.empty_mem [W.Linear KB] (e : Mixed F ∅ u t) (hx : x.Width u) :
    x ∈ F.dom :=
  e.mem (mixedDom.mem_empty_left.mpr hx)

theorem zero_slice (s) (hb : b ∈ F.dom) : 0 ∈ (F.slice s b).dom :=
  ⟨.zero,by rwa [zero_add]⟩

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
