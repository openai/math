module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum
import OAI.Analysis.Langlands.Age.Score.Kernel
import OAI.Analysis.Langlands.Age.Convolve
import OAI.Analysis.Langlands.Age.Support

/-! # Partition calculus on convolution tests -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open Set Age _root_.MeasureTheory
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] (R : Spectrum ι)

/-- Fuel for convolution tests. -/
structure Flame (a : Age R.G) : Prop where
  nn : 0 ≤ a
  compact : a.Compact
  cont : Continuous (⇑a)

namespace Flame

variable {R} {a b c : Age R.G}

lemma zero : Flame R 0 := ⟨le_rfl,.zero,continuous_const⟩

lemma add (x : Flame R a) (y : Flame R b) : Flame R (a+b) :=
  ⟨add_nonneg x.nn y.nn, x.compact.add y.compact,x.cont.add y.cont⟩

lemma inf (x : Flame R a) (y : Flame R b) : Flame R (a ⊓ b) :=
  ⟨le_inf x.nn y.nn, x.compact.inf y.compact, x.cont.min y.cont⟩

lemma sub (x : Flame R a) (y : Flame R b) (le : b ≤ a) : Flame R (a-b) :=
  ⟨sub_nonneg.mpr le, x.compact.sub y.compact,x.cont.sub y.cont⟩

lemma tile (x : Flame R a) (y : Flame R b) : R.Tile (a.convolve b) :=
  ⟨convolve_nonneg x.compact y.compact x.nn y.nn, x.compact.convolve y.compact,
   continuous_convolve x.compact y.compact,R.valid.test_convolve x.compact y.compact⟩

lemma yields (x : Flame R a) (y : Flame R b) {z} (h : a.convolve b z ≠ 0) :
    ∃ u v, a u ≠ 0 ∧ b v ≠ 0 ∧ z = u * v := by
  rw [coe_convolve x.compact y.compact] at h
  exact exists_mul_of_conv_ne h

lemma sprout (x : Flame R a) {z : R.Time} {W} (w : W ∈ 𝓝 z) :
    ∃ b, Flame R b ∧ Function.support (⇑b) ⊆ W ∧ {y | a y ≤ b y} ∈ 𝓝 z := by
  obtain ⟨f,c,t,p,l,h⟩ := R.valid.rich.bump z W w
  let u := (a z + 1)/f z
  have nn : 0 ≤ u := div_nonneg (by linarith [show 0 ≤ a z from x.nn z]) l.le
  have g : Continuous (⇑(u • f)) := continuous_const.mul t
  have e : a z < (u • f) z := by
    change a z < (a z + 1)/f z*f z
    rw [div_mul_cancel₀ _ l.ne']
    linarith
  refine ⟨u • f, ⟨fun i => mul_nonneg nn (p i), c.smul u,g⟩,
    fun i hi => by_contra fun m => hi ?_, ?_⟩
  · change u * f i = 0
    rw [h i m,mul_zero]
  · exact Filter.mem_of_superset ((isOpen_lt x.cont g).mem_nhds e) fun i (e : a i < _) => e.le

theorem patch (x : Flame R a) {K : Set R.Time} (cK : IsCompact K)
    (sup : Function.support (⇑a) ⊆ K) (P : Age R.G → Prop) (zeroP : P 0)
    (plus : ∀ {f g}, Flame R f → Flame R g → P f → P g → P (f+g))
    (loc : ∀ z ∈ K, ∃ W ∈ 𝓝 z, ∀ f, Flame R f → Function.support (⇑f) ⊆ W → P f) :
    P a := by
  let Q (V : Set R.Time) := ∃ b, Flame R b ∧ (∀ y ∈ V, a y ≤ b y) ∧
    ∀ f, Flame R f → f ≤ b → P f
  suffices Q K by
    obtain ⟨b,u,h,p⟩ := this
    apply p a x
    intro z
    change a z ≤ b z
    by_cases hz : a z = 0
    · rw [hz]
      exact u.nn z
    · exact h z (sup hz)
  apply cK.induction_on (p := Q)
  · exact ⟨0,zero,by simp, fun f hf le => le.antisymm hf.nn ▸ zeroP⟩
  · rintro _ _ sub ⟨b,h,e,p⟩
    exact ⟨b,h,fun _ m => e _ (sub m),p⟩
  · rintro U V ⟨b,s,h,p⟩ ⟨d,t,g,q⟩
    refine ⟨b+d,s.add t, ?_, ?_⟩
    · rintro z (m|m)
      · exact (h z m).trans (le_add_of_nonneg_right (t.nn z))
      · exact (g z m).trans (le_add_of_nonneg_left (s.nn z))
    · intro f hf le
      have u := hf.inf s
      have v := hf.sub u inf_le_left
      rw [← add_sub_cancel (f ⊓ b) f]
      apply plus u v (p _ u inf_le_right)
      apply q _ v
      rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
      exact le_inf (sub_le_self _ t.nn) (sub_le_iff_le_add.mpr le)
  · intro z hz
    obtain ⟨W,w,l⟩ := loc z hz
    obtain ⟨b,s,h,g⟩ := x.sprout w
    refine ⟨_,nhdsWithin_le_nhds g, b,s,fun _ m => m, fun f u e => ?_⟩
    apply l _ u
    intro y m
    exact h (ne_of_gt ((lt_of_le_of_ne (u.nn y) (Ne.symm m)).trans_le (e y)))

theorem rectangles (x : Flame R a) (y : Flame R b)
    {K L : Set R.Time} (cK : IsCompact K) (cL : IsCompact L)
    (sa : Function.support (⇑a) ⊆ K) (sb : Function.support (⇑b) ⊆ L)
    (P : Age R.G → Age R.G → Prop)
    (za : ∀ g, Flame R g → P 0 g) (zb : ∀ f, Flame R f → P f 0)
    (pa : ∀ {f h g}, Flame R f → Flame R h → Flame R g → P f g → P h g → P (f+h) g)
    (pb : ∀ {f g h}, Flame R f → Flame R g → Flame R h → P f g → P f h → P f (g+h))
    (loc : ∀ u ∈ K, ∀ v ∈ L, ∃ V ∈ 𝓝 u, ∃ W ∈ 𝓝 v, ∀ f g, Flame R f → Flame R g →
      Function.support (⇑f) ⊆ V → Function.support (⇑g) ⊆ W → P f g) :
    P a b := by
  apply x.patch cK sa (fun f => P f b) (za b y) (fun p q => pa p q y)
  intro u hu
  apply y.patch cL sb (fun g =>
    ∃ V ∈ 𝓝 u, ∀ f, Flame R f → Function.support (⇑f) ⊆ V → P f g)
  · exact ⟨_,Filter.univ_mem,fun _ p _ => zb _ p⟩
  · rintro _ _ q t ⟨_,e,m⟩ ⟨_,k,n⟩
    exact ⟨_,Filter.inter_mem e k,fun _ p s => pb p q t
      (m _ p (s.trans inter_subset_left)) (n _ p (s.trans inter_subset_right))⟩
  · intro v hv
    obtain ⟨_,e,_,k,h⟩ := loc u hu v hv
    exact ⟨_,k,fun _ q t => ⟨_,e,fun _ p s => h _ _ p q s t⟩⟩

end Flame
end OAI.NumberTheory.Langlands.BlochKato.SR
