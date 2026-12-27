module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.WiresDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheet.SheetBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FlagsCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic

/-! Depressing a pole in a positive direction reads out an ordinary-depth score.

Use `W.depth p d` for this score on top `p`; the readout atoms on a wire
include all such depths for cell-indicator directions. Only the local length
law below that top is needed. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory SharedCat

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]

open Filter Topology

namespace Wire

variable [Length C] [Length.Complete C]
variable (W : Wire C)

open Classical in
/-- Ordinary depth in a positive direction. Use with lengths below p. -/
def depth (p d : Pole) : Score (Subobject (W.obj p)) :=
  if 0 < d then
    if h : ∃ f : Score (Subobject (W.obj p)), f.Bounded ∧
        ∀ t, f.level t = W.clipCut p (p - t⁺ • d) then
      h.choose
    else 0
  else 0

lemma depth_bounded (p d : Pole) : (W.depth p d).Bounded := by
  unfold depth
  split_ifs with hd h
  · exact h.choose_spec.1
  all_goals exact .zero

lemma depth_of_not_pos (p : Pole) {d : Pole} (hd : ¬0 < d) : W.depth p d = 0 := by
  simp [depth, hd]

lemma depth_index_le (p : Pole) {d : Pole} (hd : 0 ≤ d) (t : ℝ) :
    p - t⁺ • d ≤ p :=
  sub_le_self _ (smul_nonneg (posPart_nonneg t) hd)

variable {W} {r : ℝ} {p d : Pole}



private lemma depth_exists (hw : W.HasLengthsBelow r p) (hd : 0 < d) :
    ∃ f : Score (Subobject (W.obj p)), f.Bounded ∧
      ∀ t, f.level t = W.clipCut p (p - t⁺ • d) := by
  let g (t : ℝ) := W.clipCut p (p - t⁺ • d)
  have size_g (t) : size (g t) = r * (p.width - t⁺ * d.width)⁺ := by
    have h := depth_index_le p hd.le t
    rw [show g t = W.cut h from W.clipCut_of_le h, W.size_cut, hw _ h,
      Pole.width_sub, Pole.width_smul]
  have hc : Continuous (fun t => size (g t)) := by
    simp_rw [size_g, posPart_def]
    fun_prop
  have ha : Antitone g := fun _ _ h =>
    W.monotone_clipCut p (sub_le_sub_left (smul_le_smul_of_nonneg_right (posPart_mono h) hd.le) _)
  have hl (a) : g a = ⨅ t < a, g t := by
    apply eq_of_le_of_size_le (le_iInf₂ fun t ht => ha ht.le)
    apply ge_of_tendsto ((hc.tendsto a).mono_left (nhdsWithin_le_nhds (s := Set.Iio a)))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact size_mono (iInf₂_le t ht)
  have hz : g 0 = ⊤ := by simp [g]
  let b := p.width / d.width
  have hb : g b = ⊥ := by
    have hp : p.width ≤ b⁺ * d.width := (div_le_iff₀ (Pole.width_pos hd)).mp (le_posPart b)
    rw [← size_eq_zero, size_g, posPart_eq_zero.mpr (sub_nonpos.mpr hp), mul_zero]
  let f : Score (Subobject (W.obj p)) := ⟨g, hl,
    top_unique (hz ▸ le_iSup g 0), bot_unique ((iInf_le g b).trans hb.le)⟩
  refine ⟨f, ⟨0,b, (Score.const_le_iff _).mpr hz, (Score.le_const_iff _).mpr ?_⟩, fun _ => rfl⟩
  exact bot_unique ((f.strict_le_level b).trans hb.le)


lemma depth_level_clip (hw : W.HasLengthsBelow r p) (hd : 0 < d) (t : ℝ) :
    (W.depth p d).level t = W.clipCut p (p - t⁺ • d) := by
  rw [depth, _root_.ite_eq_left hd, _root_.dite_eq_left (depth_exists hw hd)]
  exact (depth_exists hw hd).choose_spec.2 t

lemma depth_level (hw : W.HasLengthsBelow r p) (hd : 0 < d) (t : ℝ) :
    (W.depth p d).level t = W.cut (depth_index_le p hd.le t) :=
  (depth_level_clip hw hd t).trans (W.clipCut_of_le _)

lemma depth_level_smul (hw : W.HasLengthsBelow r p) (hd : 0 < d) (t : ℝ) :
    (W.depth p d).level t = W.clipCut p (p - t • d) := by
  rw [depth_level_clip hw hd]
  rcases le_total 0 t with h|h
  · rw [posPart_eq_self.mpr h]
  rw [posPart_eq_zero.mpr h, zero_smul, sub_zero, W.clipCut_self]
  refine top_unique ?_ |>.symm
  rw [← W.clipCut_self p]
  apply W.monotone_clipCut
  simpa using (sub_le_sub_left (smul_nonpos_of_nonpos_of_nonneg h hd.le) p)


lemma size_depth_level (hw : W.HasLengthsBelow r p) (hd : 0 < d) (t : ℝ) :
    size ((W.depth p d).level t) = r * (p.width - t⁺ * d.width)⁺ := by
  rw [depth_level hw hd, W.size_cut, hw _ (depth_index_le p hd.le t),
    Pole.width_sub, Pole.width_smul]

lemma depth_nonneg (hw : W.HasLengthsBelow r p) (d : Pole) : 0 ≤ W.depth p d := by
  by_cases hd : 0 < d
  · rw [Score.zero_eq, Score.const_le_iff, depth_level_clip hw hd]; simp
  rw [W.depth_of_not_pos p hd]

lemma depth_upper (hw : W.HasLengthsBelow r p) (hd : 0 < d) :
    W.depth p d ≤ Score.const (p.width / d.width) := by
  rw [Score.le_const_iff]
  have hp : p.width ≤ (p.width / d.width)⁺ * d.width :=
    (div_le_iff₀ (Pole.width_pos hd)).mp (le_posPart _)
  refine bot_unique (((W.depth p d).strict_le_level _).trans (le_of_eq ?_))
  rw [← size_eq_zero, size_depth_level hw hd, posPart_eq_zero.mpr (sub_nonpos.mpr hp), mul_zero]

/-- Any sub-top is read by a depth. The exact-top case uses a zero threshold. -/
lemma cut_level {q : Pole} (hw : W.HasLengthsBelow r p) (h : q < p) :
    W.cut h.le = (W.depth p (p - q)).level 1 := by
  rw [depth_level_clip hw (sub_pos.mpr h)]
  simpa using (W.clipCut_of_le h.le).symm

alias HasLengthsBelow.depth_level := depth_level
alias HasLengthsBelow.depth_level_smul := depth_level_smul
alias HasLengthsBelow.size_depth_level := size_depth_level


variable (W) {J : Type*}

/-- Readout: cell depths and jet flags. -/
def readout (p : Pole) (jets : J → Score (Subobject (W.obj p))) :
    Cell ⊕ J → Score (Subobject (W.obj p)) :=
  Sum.elim (fun c => W.depth p c.pole) jets

@[simp] lemma readout_inl (p : Pole) (jets : J → Score (Subobject (W.obj p))) (c : Cell) :
    W.readout p jets (.inl c) = W.depth p c.pole := rfl

@[simp] lemma readout_inr (p : Pole) (jets : J → Score (Subobject (W.obj p))) (a : J) :
    W.readout p jets (.inr a) = jets a := rfl

variable (j : ∀ p, J → Score (Subobject (W.obj p)))

/-- Restricted flags on the wire, indexed by J. -/
structure Restricts : Prop where
  bounded (p : Pole) (a) : (j p a).Bounded
  pull {p q : Pole} (h : p ≤ q) (a t) :
    ((j q a).level t).pull (W.incl h) = (j p a).level t

/-- Restricted only below a given top. -/
structure RestrictsBelow (top : Pole) : Prop where
  bounded {p : Pole} (hp : p ≤ top) (a) : (j p a).Bounded
  pull {p q : Pole} (h : p ≤ q) (hq : q ≤ top) (a t) :
    ((j q a).level t).pull (W.incl h) = (j p a).level t

variable {W j}

lemma Restricts.below (hj : W.Restricts j) (p : Pole) : W.RestrictsBelow j p where
  bounded _ := hj.bounded _
  pull h _ := hj.pull h


lemma RestrictsBelow.mono {q} (hj : W.RestrictsBelow j q) (h : p ≤ q) : W.RestrictsBelow j p where
  bounded hp := hj.bounded (hp.trans h)
  pull hp hq := hj.pull hp (hq.trans h)

lemma readout_bounded {jets : J → Score (Subobject (W.obj p))} (hj : ∀ a, (jets a).Bounded)
    (b : Cell ⊕ J) : (W.readout p jets b).Bounded :=
  Sum.rec (fun _ => W.depth_bounded _ _) hj b

lemma Restricts.readout_bounded (hj : W.Restricts j) (p : Pole) (b : Cell ⊕ J) :
    (W.readout p (j p) b).Bounded := Wire.readout_bounded (hj.bounded p) b

lemma RestrictsBelow.readout_bounded (hj : W.RestrictsBelow j p) (b : Cell ⊕ J) :
    (W.readout p (j p) b).Bounded := Wire.readout_bounded (hj.bounded le_rfl) b

lemma Restricts.reindex {K : Type*} (hj : W.Restricts j) (f : K → J) :
    W.Restricts (fun p x => j p (f x)) where
  bounded _ _ := hj.bounded _ _
  pull h _ := hj.pull h _

lemma RestrictsBelow.reindex {K : Type*} (hj : W.RestrictsBelow j p) (f : K → J) :
    W.RestrictsBelow (fun q x => j q (f x)) p where
  bounded hp _ := hj.bounded hp _
  pull h hq _ := hj.pull h hq _

end Wire
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
