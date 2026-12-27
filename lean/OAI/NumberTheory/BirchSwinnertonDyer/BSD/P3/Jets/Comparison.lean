module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Run


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets

variable {L M : Type*} [CompleteLattice L] [CompleteLattice M]

/-- A weak-level flag is left-continuous. -/
def Left (f : ℝ → L) : Prop := ∀ t, f t = ⨅ s < t, f s

theorem Left.anti {f : ℝ → L} (h : Left f) : Antitone f := by
  intro s t hst
  rcases hst.eq_or_lt with rfl|hst
  · exact le_rfl
  · rw [h t]
    exact iInf₂_le s hst

/-- Flag convolution in the weak-level convention. -/
def combine (f g : ℝ → L) (s : ℝ) : L := ⨅ t, f t ⊔ g (s-t)

theorem combine_le (f g : ℝ → L) (s t) : combine f g s ≤ f t ⊔ g (s-t) :=
  iInf_le _ _

theorem le_combine_iff {f g : ℝ → L} {x : L} {s} :
    x ≤ combine f g s ↔ ∀ t, x ≤ f t ⊔ g (s-t) :=
  le_iInf_iff

theorem combine_comm (f g : ℝ → L) : combine f g = combine g f := by
  funext s
  apply le_antisymm <;> refine le_combine_iff.mpr fun t => ?_ <;>
    rw [sup_comm] <;>
    exact (combine_le _ _ s (s-t)).trans (by rw [sub_sub_cancel])

theorem le_combine {f g : ℝ → L} (hf : Antitone f) (hg : Antitone g)
    {t s r} (h : r ≤ t+s) : f t ⊓ g s ≤ combine f g r := by
  refine le_combine_iff.mpr fun u => ?_
  rcases le_total u t with hu|hu
  · exact inf_le_left.trans ((hf hu).trans le_sup_left)
  · exact inf_le_right.trans ((hg (by linarith)).trans le_sup_right)

structure Correspondence (L M : Type*) [CompleteLattice L] [CompleteLattice M] where
  pair : L → M → Prop
  flags : (ℝ → L) → (ℝ → M) → Prop
  top : pair ⊤ ⊤
  bot : pair ⊥ ⊥
  inf {x x' y y'} : pair x x' → pair y y' → pair (x ⊓ y) (x' ⊓ y')
  transfer {x x' y y'} : pair x x' → pair y y' → x ≤ y → x' ≤ y'
  level {f f'} : flags f f' → ∀ t, pair (f t) (f' t)
  left {f f'} : flags f f' → Left f ∧ Left f'
  affine {f f'} (h : flags f f') (b a : ℝ) (ha : 0 < a) :
    flags (fun t => f (b + a*t)) (fun t => f' (b + a*t))
  flags_inf {f f' g g'} (hf : flags f f') (hg : flags g g') : flags (f ⊓ g) (f' ⊓ g')
  conv {f f' g g'} (hf : flags f f') (hg : flags g g') :
    flags (combine f g) (combine f' g')

namespace Correspondence

variable (C : Correspondence L M)

theorem eq {x x' y y'} (hx : C.pair x x') (hy : C.pair y y') (e : x = y) : x' = y' :=
  le_antisymm (C.transfer hx hy e.le) (C.transfer hy hx e.ge)

private theorem iInf_pair {ι : Sort*} [Finite ι] [Nonempty ι] (p : L → M → Prop)
    (inf : ∀ {x x' y y'}, p x x' → p y y' → p (x ⊓ y) (x' ⊓ y'))
    {x : ι → L} {y : ι → M} (h : ∀ i, p (x i) (y i)) :
    p (⨅ i, x i) (⨅ i, y i) := by
  let := Fintype.ofFinite (PLift ι)
  have hh := Finset.inf'_induction Finset.univ_nonempty (p := fun z => p z.1 z.2)
    (fun i : PLift ι => (x i.down, y i.down))
    (fun _ h₁ _ h₂ => inf h₁ h₂) (fun _ _ => h _)
  simpa [Finset.inf'_eq_inf, Finset.inf_eq_iInf, Prod.fst_iInf, Prod.snd_iInf,
    iInf_plift_down] using hh

theorem iInf {ι : Sort*} [Finite ι] {x : ι → L} {y : ι → M}
    (h : ∀ i, C.pair (x i) (y i)) :
    C.pair (⨅ i, x i) (⨅ i, y i) := by
  cases isEmpty_or_nonempty ι
  · simpa only [iInf_of_empty] using C.top
  · exact iInf_pair C.pair C.inf h

theorem flags_iInf {ι : Sort*} [Finite ι] [Nonempty ι] {f : ι → ℝ → L} {g : ι → ℝ → M}
    (h : ∀ i, C.flags (f i) (g i)) :
    C.flags (fun t => ⨅ i, f i t) (fun t => ⨅ i, g i t) := by
  simpa only [← iInf_apply] using iInf_pair C.flags C.flags_inf h

theorem scale {f f'} (h : C.flags f f') {a : ℝ} (ha : 0 < a) :
    C.flags (fun t => f (a*t)) (fun t => f' (a*t)) := by
  simpa only [zero_add] using C.affine h 0 a ha

/-- Transfer a continuum of inclusions in binary sums via one level. -/
theorem all_split {f f' g g' x x'} (hf : C.flags f f') (hg : C.flags g g')
    (hx : C.pair x x') (h : ∀ t, x ≤ f t ⊔ g (-t)) :
    ∀ t, x' ≤ f' t ⊔ g' (-t) := by
  have h₁ : x ≤ combine f g 0 := by simpa [le_combine_iff] using h
  simpa [le_combine_iff] using C.transfer hx (C.level (C.conv hf hg) 0) h₁

end Correspondence

open _root_.CategoryTheory CategoryTheory BSD.SharedCat

universe v u v' u'
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C]
variable {C' : Type u'} [Category.{v'} C'] [Abelian C'] [Length C']
variable {P : ProCompletion C} {P' : ProCompletion C'}
variable {R : Run P} {R' : Run P'}

/-- A jet ramp thickened by depth. -/
def Run.Jet.modJet (J : R.Jet) (h s d : ℝ) : Subobject (R.L h) :=
  combine (fun t => J.van h (s*t)) (fun t => R.tail h (d*t)) 1

/-- Comparison over a place between two models, of cuts on the infinite
slots at any pole; computes their sizes on finite slots of all durations.
Transfer is oriented (scale is allowed to be zero). -/
structure Comparison (R : Run P) (R' : Run P') where
  scale : ℝ
  scale_nonneg : 0 ≤ scale
  weight_eq : R'.weight = scale * R.weight
  cuts (h : ℝ) : Correspondence (Subobject (R.L h)) (Subobject (R'.L h))
  depth (h) : (cuts h).flags (R.tail h) (R'.tail h)
  size_image {h x x'} (hx : (cuts h).pair x x') (d) :
    size (R'.image d x') = scale * size (R.image d x)

namespace Comparison

structure MatchJet (W : Comparison R R') (J : R.Jet) (J' : R'.Jet) : Prop where
  width_eq : J.width = J'.width
  flags (h) : (W.cuts h).flags (J.van h) (J'.van h)

variable {W : Comparison R R'} {J : R.Jet} {J' : R'.Jet}

theorem MatchJet.pair (H : W.MatchJet J J') (h s) :
    (W.cuts h).pair (J.van h s) (J'.van h s) :=
  (W.cuts h).level (H.flags h) _

theorem MatchJet.modJet (H : W.MatchJet J J') (h) {s d : ℝ} (hs : 0 < s) (hd : 0 < d) :
    (W.cuts h).pair (J.modJet h s d) (J'.modJet h s d) :=
  (W.cuts h).level ((W.cuts h).conv
    ((W.cuts h).scale (H.flags h) hs) ((W.cuts h).scale (W.depth h) hd)) _

end Comparison
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets
