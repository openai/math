module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Model.Coin

public import OAI.NumberTheory.Langlands.FundamentalCurve.Frame
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic

/-! # Completeness at bounded height on each word; coins and slice bound -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Shadow Filter Topology

variable {G : Ground} {A : Arena G} {k : Type} [Field k]

abbrev Scores.CompleteWord {L : Type} {P : Pool L} (d : Model k P) (s : Scores A d.R) : Prop :=
  d.CompleteWord s

variable {W : Wires A k} [W.Laws] {P : Pool W.Live} {d : Model k P}
variable {F : W.Frame d} {s : Scores A d.R}

theorem Wires.Frame.Good.completeWord (h : F.Good s) : d.CompleteWord s := by
  intro S b f hf hb
  obtain ⟨w,rfl⟩ := P.exists_word S
  have p := h.pres w
  choose x eq using fun n => h.exists_put w (hf n).1
  replace eq : (fun n => F.put w (x n)) = f := funext eq
  subst f
  have xs n := p.strict_iff.mp (hf n).2.1
  have xh n : W.score.height (x n) ≤ b / (W.size w.obj)⁻¹ := by
    rw [le_div_iff₀ p.pos, ← p.height (xs n).rat]
    exact (hf n).2.2
  simp_rw [← h.toSound.sub, p.rank] at hb
  obtain ⟨y, yr, yh, hy⟩ := W.complete_height _ x (fun n => ⟨(xs n).rat, xh n⟩)
    (fun ε hε => by
      obtain ⟨N,hN⟩ := hb _ (mul_pos hε p.pos)
      exact ⟨N,fun m hm n hn => (mul_le_mul_iff_left₀ p.pos).mp (hN m hm n hn)⟩)
  refine ⟨F.put w y, h.mem w y, p.strict_iff.mpr ⟨yr, ?_⟩, ?_, ?_⟩
  · exact fun z => (W.closed_strictAt z x y (fun n => (xs n).strictAt z) yr hy).2
  · rw [p.height yr, ← le_div_iff₀ p.pos]
    exact yh
  · simp_rw [← h.toSound.sub, p.rank]
    simpa using hy.mul_const (W.size w.obj)⁻¹

namespace Shadow.Pool

open Cardinal

private theorem wire_surj {V : Type} (P : Pool V) : Function.Surjective P.wire := by
  intro X
  obtain ⟨⟨i, hi⟩⟩ : Nonempty {i // P.wire i = X} :=
    mk_ne_zero_iff.mp (zero_le.trans_lt (P.large.trans_eq (P.fiber X).symm)).ne'
  exact ⟨i, hi⟩

end Shadow.Pool

namespace Wires

open scoped Ac

variable {X Y : W.C}

theorem rank_retract {i : Mor X Y} {p : Mor Y X} (h : i ≫ₐ p = aid X) :
    W.score.rank (p ≫ₐ i) = W.size X := by
  apply le_antisymm ((W.seq.rank_left p i).trans (W.rank_le_tgt p))
  have r := (W.seq.rank_right i ((p ≫ₐ i) ≫ₐ p)).trans (W.seq.rank_left (p ≫ₐ i) p)
  simpa [h] using r

theorem Frame.Good.hasCoin (h : F.Good s) : d.HasCoin s := by
  let X := tUnit W.C
  have one : W.size X = 1 := W.size_unit
  have two : W.size (bip X X) = 2 := by rw [W.size_bip, one]; norm_num
  obtain ⟨i, hi⟩ := P.wire_surj ⟨bip X X, two.symm ▸ by norm_num⟩
  let w := P.single _ i hi
  let f : Mor (bip X X) (bip X X) := bip.fst ≫ₐ bip.inl
  let g : Mor (bip X X) (bip X X) := bip.snd ≫ₐ bip.inr
  refine ⟨i, F.put w f, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [w] using h.mem w f
  · rw [IsIdempotentElem, ← h.seq]
    apply congrArg (F.put w)
    change f ≫ₐ f = f
    simp [f]
  · exact (h.pres w).clear ((W.clear_fst X X).seq (W.clear_inl X X))
  · refine ((h.pres w).rank f).trans ?_
    change W.score.rank f * (W.size (bip X X))⁻¹ = _
    rw [rank_retract (bip.inl_fst ..), one, two, one_div, one_mul]
  · have : 1 - F.put w f = F.put w g := by
      rw [sub_eq_iff_eq_add', ← h.add, show f + g = aid w.obj from bip.total .., h.aid]
    rw [this]
    refine ((h.pres w).rank g).trans ?_
    change W.score.rank g * (W.size (bip X X))⁻¹ = _
    rw [rank_retract (bip.inr_snd ..), one, two, one_div, one_mul]

/-- Factorization of a clear arrow through a wire of size its rank. -/
def ClearFactors (V : Wires A k) : Prop :=
  ∀ ⦃X Y : V.C⦄ (f : Mor X Y), V.score.Clear f →
    ∃ (Z : V.C) (i : Mor X Z) (p : Mor Z Y),
      V.score.Clear i ∧ V.score.Clear p ∧ V.size Z = V.score.rank f ∧ i ≫ₐ p = f

theorem ClearFactors.height_tensor (H : W.ClearFactors) {X' Y' : W.C}
    {f : Mor X X'} {g : Mor Y Y'} (hf : W.score.Clear f) (hg : W.score.rat g) :
    W.score.height (f ⊗ₐ g) ≤ W.score.height g * W.score.rank f := by
  obtain ⟨Z,i,p,hi,hp,hz,rfl⟩ := H f hf
  have t := W.tensorFacts hi.rat hg
  have v := hp.tensor (W.clear_aid Y')
  have a := W.seq.height t.rat v.rat
  rw [v.ht, add_zero, ← tMap_seq, Mor.seq_aid] at a
  simpa [hi.ht,hz] using a.trans t.height

theorem Frame.Good.sliceBound (h : F.Good s) (H : W.ClearFactors) : d.SliceBound s := by
  intro I J x y dis hx hy _ cx ry
  obtain ⟨w,rfl⟩ := P.exists_word I
  obtain ⟨v,rfl⟩ := P.exists_word J
  obtain ⟨f,rfl⟩ := h.exists_put w hx
  obtain ⟨g,rfl⟩ := h.exists_put v hy
  have hf := (h.pres w).clear_iff.mp cx
  have hg := (h.pres v).rat_iff.mp ry
  rw [← h.pair w v dis, (h.pres w).rank, (h.pres v).height hg,
    (h.pres _).height (W.tensorFacts hf.rat hg).rat]
  refine (mul_le_mul_of_nonneg_right (H.height_tensor hf hg) (h.pres (w.pair v dis)).pos.le).trans ?_
  rw [show (w.pair v dis).obj = w.obj ⊗ₒ v.obj from rfl, W.size_tensor, mul_inv]
  exact le_of_eq (by ring)
