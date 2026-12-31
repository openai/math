module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Source

/-!
# An activation criterion for sound boards
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


open Set

namespace Stage

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] [Group K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K] {I C : Type}

/-- Units, rails and separate tensor factors on a raw stage. -/
structure Ground (X : Stage K I C) (v : Magazine C) : Prop where
  zero : rk (⊥ : X.L) = 0
  one : rk (⊤ : X.L) = 1
  rk_rail (c p a) (ha : 0 ≤ a) (le : a ≤ v c) : rk (X.rail c p a) = (v c - a) / v c
  compl_rail (c a b) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a + b = v c) :
    IsCompl (X.rail c false a) (X.rail c true b)
  product {s s' t t'} (ds : Disjoint s s') (dt : Disjoint t t')
      {x y} (hx : X.Built s t x) (hy : X.Built s' t' y) :
    rk (x ⊓ y) = rk x * rk y

/-- Visibility of packets at one active axis. -/
structure Focus (X : Stage K I C) (w : Shape I) (v : Magazine C) (i : I)
    extends X.Screen i (w i) where
  rk_packet (c A) (le : A.mass ≤ v c) : rk (X.packet i c A) = A.mass / v c
  pure_packet (c A) (le : A.mass ≤ v c) : S.Pure (map (X.packet i c A))
  compl (c A) (le : A.mass ≤ v c) (p) : IsCompl (X.packet i c A) (X.rail c p A.mass)
  mono (c) {A F : Light K} (le : A ≤ F) (hf : F.mass ≤ v c) :
    X.packet i c A ≤ X.packet i c F

/-- Agreement on passive scripts with another, typically raw, stage. -/
def Passive (X Y : Stage K I C) (i : I) :=
  ∀ x : Script K I C, x.In {i}ᶜ univ → X.score x = Y.score x

/-- Conservation of homogeneous rank identities through activation. -/
def Exposed (X : Stage K I C) (w : Shape I) (v : Magazine C) :=
  ∀ i : I, ∀ x y r, (∀ Y : Stage K I C, Y.Focus w v i → Y.score x = r * Y.score y) →
    X.score x = r * X.score y

variable {X : Stage K I C} {w : Shape I} {v : Magazine C}

namespace Focus

variable {i : I} (p : X.Focus w v i)
include p

lemma one : rk (⊤ : X.L) = 1 := by
  rw [← p.rank,map_top,Segment.density,p.S.rk_full,div_self p.S.pos.ne']

lemma mono_axis : Monotone (X.axis i) := by
  intro a b le
  rw [← gap_eq_zero,← p.gaps,p.bar,p.bar,gap_eq_zero.mpr (p.S.bar_mono le),zero_div]

lemma rk_axis (t) : rk (X.axis i t) = min (max t 0) (w i) / w i := by
  rw [← p.rank,p.bar,Segment.density]
  rcases le_total t 0 with h|h
  · rw [p.S.bar_bot h,p.S.rk_zero,max_eq_right h,min_eq_left p.S.pos.le]
  rw [max_eq_left h]
  rcases le_total t (w i) with a|a
  · rw [min_eq_left a]
    congr 1
    change rk (p.S.bar t).val - rk p.S.o = t
    rw [p.S.bar_val ⟨h,a⟩,rk_shift,p.S.mass]
    ring
  · rw [min_eq_right a]
    rw [top_unique (p.S.bar_top.ge.trans (p.S.bar_mono a)),p.S.rk_full]

lemma shared (c A) (ha : A.mass ≤ v c) (g : Seed K I C)
    (hg : g.In univ {d | d ≠ c}) :
    rk (X.packet i c A ⊓ X.lit g) = rk (X.packet i c A) * rk (X.lit g) := by
  rw [inf_comm,mul_comm]
  exact p.product_pure inter_subset_right
    (t' := {c}) (by simp) (.lit hg)
    (built_packet (mem_singleton _) (mem_singleton _) _) (p.pure_packet c A ha)

end Focus

namespace Exposed

variable (h : X.Exposed w v)
include h

lemma le (i x y) (e : ∀ Y : Stage K I C, Y.Focus w v i → Y.read x ≤ Y.read y) :
    X.read x ≤ X.read y := by
  rw [← gap_eq_zero,gap_read,sub_eq_zero, ← one_mul (X.score (x ⊓ y))]
  apply h i
  intro Y p
  rw [one_mul, ← sub_eq_zero, ← gap_read]
  exact gap_eq_zero.mpr (e Y p)

lemma compl (i x y) (e : ∀ Y : Stage K I C, Y.Focus w v i → IsCompl (Y.read x) (Y.read y)) :
    IsCompl (X.read x) (X.read y) :=
  ⟨disjoint_iff_inf_le.mpr (h.le i (x ⊓ y) .bot fun Y p => (e Y p).inf_eq_bot.le),
    codisjoint_iff_le_sup.mpr (h.le i .top (x ⊔ y) fun Y p => (e Y p).sup_eq_top.ge)⟩

variable (b : X.Ground v)
include b

lemma rank (i x) {r} (e : ∀ Y : Stage K I C, Y.Focus w v i → Y.score x = r) :
    X.score x = r := by
  rw [h i x .top r]
  · rw [show X.score .top = _ from b.one,mul_one]
  · intro Y p
    rw [e Y p,show Y.score .top = _ from p.one,mul_one]

lemma basic : X.Basic w v := {
  b with
  mono_axis i := fun _ _ le =>
    h.le i (.axis i _) (.axis i _) fun _ p => p.mono_axis le
  rk_axis i t := h.rank b i (.axis i t) fun _ p => p.rk_axis t
  rk_packet i c A ha := h.rank b i (.packet i c A) fun _ p => p.rk_packet c A ha
  mono_packet i c A F le hf :=
    h.le i (.packet i c A) (.packet i c F) fun _ p => p.mono _ le hf
  compl i c A ha l := h.compl i (.packet i c A) (.rail c l _) fun _ p => p.compl _ _ ha _
  shared i c A ha g hg := by
    have r : rk (X.packet i c A) = A.mass / v c :=
      h.rank b i (.packet i c A) fun _ p => p.rk_packet _ _ ha
    rw [r]
    exact h i (Script.packet i c A ⊓ Script.lit g) (.lit g) _ fun _ p => by
      rw [← p.rk_packet _ _ ha]; exact p.shared _ _ ha _ hg
}

end Exposed

namespace Passive

variable {Y : Stage K I C} {i : I}
    (e : X.Passive Y i)
include e

omit [Group K] [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] in
lemma le (x y : Script K I C) (a : x.In {i}ᶜ univ) (b : y.In {i}ᶜ univ)
    (h : Y.read x ≤ Y.read y) :
    X.read x ≤ X.read y := by
  rw [← gap_eq_zero,gap_read,e _ a,e _ (a.inf b), ← gap_read]
  exact gap_eq_zero.mpr h

omit [Group K] [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] in
lemma compl (x y : Script K I C) (a : x.In {i}ᶜ univ) (b : y.In {i}ᶜ univ)
    (h : IsCompl (Y.read x) (Y.read y)) :
    IsCompl (X.read x) (X.read y) :=
  ⟨disjoint_iff_inf_le.mpr (e.le _ _ (a.inf b) .bot h.inf_eq_bot.le),
    codisjoint_iff_le_sup.mpr (e.le _ _ .top (a.sup b) h.sup_eq_top.ge)⟩

omit e [Group K] [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] in
private lemma cases_seed (i : I) (t) (g : Seed K I C) (hg : g.In univ t) :
    g.In {i}ᶜ univ ∨ g.In {i} t := by
  cases g with
  | rail => exact Or.inl trivial
  | axis j _ => by_cases a : j = i; exact Or.inr a; exact Or.inl a
  | packet j _ _ =>
    by_cases a : j = i
    · exact Or.inr ⟨a,hg.2⟩
    · exact Or.inl ⟨a,trivial⟩

lemma basic (b : Y.Basic w v) (p : X.Focus w v i) : X.Basic w v where
  zero := (e _ .bot).trans b.zero
  one := p.one
  mono_axis j := by
    intro s t le
    by_cases a : j = i
    · subst j; exact p.mono_axis le
    exact e.le (.axis j s) (.axis j t) (.lit a) (.lit a) (b.mono_axis j le)
  rk_axis j t := by
    by_cases a : j = i
    · subst j; exact p.rk_axis t
    exact (e (.axis j t) (.lit a)).trans (b.rk_axis ..)
  rk_rail c z r h le := (e (.rail c z r) (.lit trivial)).trans (b.rk_rail _ _ _ h le)
  compl_rail c u z hu hz he := e.compl (.rail c false u) (.rail c true z)
    (.lit trivial) (.lit trivial) (b.compl_rail _ _ _ hu hz he)
  rk_packet j c A ha := by
    by_cases a : j = i
    · subst j; exact p.rk_packet _ _ ha
    exact (e (.packet j c A) (.lit ⟨a,trivial⟩)).trans (b.rk_packet _ _ _ ha)
  mono_packet j c A F le hf := by
    by_cases a : j = i
    · subst j; exact p.mono _ le hf
    exact e.le (.packet j c A) (.packet j c F)
      (.lit ⟨a,trivial⟩) (.lit ⟨a,trivial⟩) (b.mono_packet _ _ le hf)
  compl j c A ha z := by
    by_cases a : j = i
    · subst j; exact p.compl _ _ ha z
    exact e.compl (.packet j c A) (.rail c z _) (.lit ⟨a,trivial⟩) (.lit trivial)
      (b.compl _ _ _ ha z)
  product := p.product
  shared j c A ha g hg := by
    by_cases a : j = i
    · subst j; exact p.shared _ _ ha _ hg
    rcases cases_seed i _ _ hg with h|h
    · change X.score (Script.packet j c A ⊓ Script.lit g) =
        X.score (.packet j c A) * X.score (.lit g)
      have px : Script.In {i}ᶜ univ (.packet j c A) := .lit ⟨a,trivial⟩
      rw [e _ (px.inf (.lit h)),e _ px,e _ (.lit h)]
      exact b.shared _ _ _ ha _ hg
    · exact p.product (s := {j}) (t := {c}) (by simp [a]) (by simp)
        (built_packet (mem_singleton _) (mem_singleton _) _) (.lit h)

end Passive

lemma sound {B : Board K I C} (b : B.raw.Ground v) (h : B.raw.Exposed w v)
    (focus : ∀ i, Nonempty ((B.active i).Focus w v i))
    (agree : ∀ i, (B.active i).Passive B.raw i) :
    B.Sound w v where
  basic := h.basic b
  activated i := (agree i).basic (h.basic b) (focus i).some
  screen i := ⟨(focus i).some.toScreen⟩

end Stage

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
