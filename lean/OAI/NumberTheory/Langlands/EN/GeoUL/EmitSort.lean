module

public import OAI.NumberTheory.Langlands.EN.Emit
public import OAI.NumberTheory.Langlands.EN.UltraAPI
public import OAI.NumberTheory.Langlands.EN.SortAt

/-!
# Lattice operations on bounded ultralimits of emitters

Finite sorting formula (`SortTheorem`) and preservation of all its ingredients
give preservation of meet and join.

* `hx.inf hy`, `hx.sup hy`, `hx.shift ht`, `hx.rk` for `hx : L.EmRep c xs x`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN.GeoUL

open Lab Filter
open scoped Topology

variable {I : Type} {F : LabelFamily I} {K : LabelKit} {E : LabLens F K} {s : ULScale I}
  {Gs : (i : I) → Geo (F.K i)} {G : Geo K} {A B : ALab K} {L : GeoUL E s Gs G}

namespace RepAt

variable [GeoULResults L]

lemma gradeAt {C D : Lab K} (c : E.Cursor C) (d : E.Cursor D)
    {xs x} (hx : L.RepAt (c.prod d) xs x)
    {ts : I → ℝ} {t} (ht : Tendsto (fun i => ts i / s.T i) F.U.f (𝓝 t)) :
    L.RepAt c (fun i => (gradeAt (xs i) (ts i)).1) (gradeAt x t).1 ∧
      L.RepAt d (fun i => (gradeAt (xs i) (ts i)).2) (gradeAt x t).2 := by
  obtain ⟨h, h'⟩ := (hx.heat_fstAt c d ht).splitAt c d
  exact ⟨h.warm (by simp only [neg_div]; exact ht.neg), h'⟩

open ALab.Flag

lemma sortAt (c : E.AddCursor A) {xs x ys y}
    (hx : L.RepAt c.cursor xs x) (hy : L.RepAt c.cursor ys y)
    {ts : I → ℝ} {t} (ht : Tendsto (fun i => ts i / s.T i) F.U.f (𝓝 t)) :
    L.RepAt c.cursor (fun i => (sortAt _ (xs i) (ys i) (ts i)).1) (sortAt A x y t).1 ∧
      L.RepAt c.cursor (fun i => (sortAt _ (xs i) (ys i) (ts i)).2) (sortAt A x y t).2 := by
  refine ((hx.tens hy).pushAt (c.cursor.prod c.cursor) (diff A).coord
    (fun i => (diff (c.seq i)).coord) ?_).gradeAt c.cursor c.cursor ht
  intro x
  change (diff A).coord ((c.cursor.prod c.cursor).cls x) =
    (c.cursor.prod c.cursor).cls _
  simp only [LabLens.Cursor.cls_prod, diff_coord_apply]
  exact Prod.ext (c.cls_sub (fun i => (x i).2) (fun i => (x i).1)).symm rfl

end RepAt

namespace EmRep

variable {c : E.AddCursor A} {xs ys : (i : I) → Em (Gs i) (c.seq i)} {x y : Em G A}

lemma pair {d : E.AddCursor B} {zs z}
    (hx : L.EmRep c xs x) (hz : L.EmRep d zs z) :
    L.EmRep (c.prod d) (fun i => (xs i).pair (zs i)) (x.pair z) where
  state := hx.state.tens hz.state
  bounded := by
    obtain ⟨a, b, ha, hb⟩ := hx.joint_bounded hz
    refine ⟨a, b, ?_⟩
    filter_upwards [ha, hb] with i hai hbi
    obtain ⟨hab, hx, hx'⟩ := (Em.caps_iff ..).mp hai
    obtain ⟨-, hz, hz'⟩ := (Em.caps_iff ..).mp hbi
    exact (Em.caps_iff ..).mpr ⟨hab, (Em.pair_c _).ge.trans (Em.pair_mono hx hz),
      (Em.pair_mono hx' hz').trans (Em.pair_c _).le⟩

section
variable [EmCore G] [∀ i, EmCore (Gs i)]

lemma shift (hx : L.EmRep c xs x)
    {ts : I → ℝ} {t} (ht : Tendsto (fun i => ts i / s.T i) F.U.f (𝓝 t)) :
    L.EmRep c (fun i => shift (xs i) (ts i)) (shift x t) :=
  hx.translate ht

lemma rk (hx : L.EmRep c xs x) :
    Tendsto (fun i => rk (xs i) / s.L i) F.U.f (𝓝 (rk x)) :=
  hx.state.lon

end

variable [EmMetricTheorem] [SortTheorem]

private lemma sort_pair [Control G] [Split G]
    {a b} (hx : Caps A x.state a b) (hy : Caps A y.state a b) :
    sortAt A x.state y.state (b - a) = ((x ⊓ y).state, (x ⊔ y).state) ∧
      Caps A (x ⊓ y).state a b ∧ Caps A (x ⊔ y).state a b := by
  obtain ⟨hab, hx, hx'⟩ := (Em.caps_iff ..).mp hx
  obtain ⟨-, hy, hy'⟩ := (Em.caps_iff ..).mp hy
  exact ⟨sortAt_eq hab x y ⟨hx, hx'⟩ ⟨hy, hy'⟩,
    (Em.caps_iff ..).mpr ⟨hab, le_inf hx hy, inf_le_of_left_le hx'⟩,
    (Em.caps_iff ..).mpr ⟨hab, le_sup_of_le_left hx, sup_le hx' hy'⟩⟩

variable [GeoULResults L] [Control G] [Split G] [∀ i, Control (Gs i)] [∀ i, Split (Gs i)]

lemma inf_sup (hx : L.EmRep c xs x) (hy : L.EmRep c ys y) :
    L.EmRep c (fun i => xs i ⊓ ys i) (x ⊓ y) ∧ L.EmRep c (fun i => xs i ⊔ ys i) (x ⊔ y) := by
  obtain ⟨a, b, ha, hb⟩ := hx.joint_bounded hy
  have hs := hx.state.sortAt c hy.state (ts := fun i => b * s.T i - a * s.T i)
    (t := b - a) (by simp only [← sub_mul]; exact s.tendsto_T _)
  have hx' := hx.state.caps c (s.tendsto_T _) (s.tendsto_T _) ha
  have hy' := hy.state.caps c (s.tendsto_T _) (s.tendsto_T _) hb
  rw [(sort_pair hx' hy').1] at hs
  have h := (ha.and hb).mono fun i hi => sort_pair hi.1 hi.2
  exact ⟨⟨hs.1.congr (h.mono fun _ hi => congrArg Prod.fst hi.1),
      a, b, h.mono fun _ hi => hi.2.1⟩,
    ⟨hs.2.congr (h.mono fun _ hi => congrArg Prod.snd hi.1),
      a, b, h.mono fun _ hi => hi.2.2⟩⟩

lemma inf (hx : L.EmRep c xs x) (hy : L.EmRep c ys y) :
    L.EmRep c (fun i => xs i ⊓ ys i) (x ⊓ y) :=
  (hx.inf_sup hy).1

lemma sup (hx : L.EmRep c xs x) (hy : L.EmRep c ys y) :
    L.EmRep c (fun i => xs i ⊔ ys i) (x ⊔ y) :=
  (hx.inf_sup hy).2

end EmRep

end OAI.NumberTheory.Langlands.EN.GeoUL
