module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Precision
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tail

/-!
# Composition of cuts at stable pairs

A pair consists of a source depth and target depth. Stability means
the compression at that pair also computes the compression at any
other source depth, by projecting first to the specified depth (or
including if the new depth is lower).

Stability of the second arrow suffices for composition. Delayed arrows
have stable pairs as soon as the source depth is sufficiently large
relative to target depth and precision.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

universe w w' v u₀

namespace BSD.P6

open Log SharedCat

namespace Precision
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
variable {I : Type*} {W : C} {b : PBase W I}

variable {p : Precision b} {X Y Z : PCat b} {e k : PLevel b.u}

private lemma cut_comp_of_decay {f : X ⟶ Y} {g : Y ⟶ Z} (hf : p.Ok f) (hg : p.Ok g)
    {s : ℝ} (hs : p.bi = false → 0 ≤ s) {v : PCoord Z.l Y.l → ℝ}
    (h : g.mat.Decay b s v) (hv : ∀ t, PMatrix.drop s t ≤ v t)
    {c : ℝ} (hc : 0 < c)
    (hgap : ∀ t : PCoord Z.l Y.l, e t.i < t.dx → t.dy ≤ k t.i →
      c * p.prec t.i * b.rate t.i ≤ v t)
    (d : PLevel b.u) :
    p.cut d k (f ≫ g) (hf.comp hg) = p.cut d e f hf ≫ p.cut e k g hg := by
  exact cut_comp_of_decay_impl hf hg hs h hv hc hgap d


/-- Strong separation of two depths at given delay, relative to
precision and rate budget. -/
def Clear (p : Precision b) (a : ℝ) (e k : PLevel b.u) : Prop :=
  ∃ c, 0 < c ∧ ∀ i,
    Real.exp (-a) * k i + c * p.prec i * b.rate i ≤ e i

section
omit [CostLinear ℝ C]

variable {a : ℝ}

lemma Clear.mono (h : p.Clear a e k) {s : ℝ} (hs : a ≤ s)
    {e' k' : PLevel b.u} (he : e ≤ e') (hk : k' ≤ k) : p.Clear s e' k' := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,fun i => le_trans ?_ ((h i).trans (Nat.cast_le.mpr (he i)))⟩
  gcongr
  exact hk i

lemma exists_clear (p : Precision b) (a : ℝ) (e k : PLevel b.u) :
    ∃ e', e ≤ e' ∧ p.Clear a e' k := by
  obtain ⟨d,h⟩ := PLevel.exists_bound
    (((Moderate.const _ (Real.exp (-a))).mul k.moderate).add
      (p.moderate.mul b.moderate_rate))
  refine ⟨e ⊔ d, le_sup_left, 1, zero_lt_one, fun i => ?_⟩
  rw [one_mul]
  exact (h i).trans (Nat.cast_le.mpr (le_max_right ..))

end


lemma Clear.cut_comp {a : ℝ} (h : p.Clear a e k)
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : p.Ok f) (hg : p.Ok g) (ha : Del a g)
    {d : PLevel b.u} :
    p.cut d k (f ≫ g) (hf.comp hg) = p.cut d e f hf ≫ p.cut e k g hg := by
  obtain ⟨s,hs,hg'⟩ := hg.exists_del
  have hg'' : Del (max a s) g := by cases max_choice a s <;> simp_all only
  obtain ⟨c,hc,h⟩ := h.mono (le_max_left a s) le_rfl le_rfl
  change g.mat.Delay b _ at hg''
  refine cut_comp_of_decay hf hg (fun h => (hs h).trans (le_max_right ..))
    hg''.decay (fun _ => le_rfl) hc (fun t hx hy => le_trans ?_ (le_max_left ..)) d
  rw [le_sub_iff_add_le']
  refine le_trans ?_ ((h _).trans (Nat.cast_le.mpr hx.le))
  gcongr

/-- Stability at a given pair. -/
structure Stable (p : Precision b) (d e : PLevel b.u) (f : X ⟶ Y) : Prop where
  ok : p.Ok f
  stable (d' : PLevel b.u) :
    p.π X d' d ≫ p.cut d e f ok = p.cut d' e f ok


variable {d : PLevel b.u}

lemma cut_congr {f g : X ⟶ Y} {hf : p.Ok f} {hg : p.Ok g} (h : f = g) :
    p.cut d e f hf = p.cut d e g hg := by cases h; rfl

private lemma stable_of_id_comp {f : X ⟶ Y} (hf : p.Ok f)
    (h : ∀ d', p.cut d' e (𝟙 X ≫ f) (p.ok_id.comp hf) =
      p.cut d' d (𝟙 X) p.ok_id ≫ p.cut d e f hf) :
    p.Stable d e f :=
  ⟨hf, fun d' => (h d').symm.trans (cut_congr (Category.id_comp f))⟩

lemma Clear.stable {a : ℝ} (h : p.Clear a d e)
    {f : X ⟶ Y} (hf : p.Ok f) (ha : Del a f) :
    p.Stable d e f :=
  stable_of_id_comp hf (fun _ => h.cut_comp _ hf ha)

lemma stable_of_respects {f : X ⟶ Y} (hf : p.Ok f) (h : f.mat.Respects d e) :
    p.Stable d e f :=
  stable_of_id_comp hf (fun _ => cut_comp_of_respects _ _ hf h)

lemma Ok.exists_stable {f : X ⟶ Y} (hf : p.Ok f) (d e : PLevel b.u) :
    ∃ d', d ≤ d' ∧ p.Stable d' e f := by
  obtain ⟨a,ha⟩ := SharedCat.exists_del f
  obtain ⟨d',h,h'⟩ := p.exists_clear a d e
  exact ⟨d', h, h'.stable hf ha⟩


lemma stable_forward {f : X ⟶ Y} (hf : Forward f) (h : e ≤ d)
    {c : ℝ} (hc : 0 < c) (hd : ∀ i, c * p.prec i * b.rate i ≤ d i) :
    p.Stable d e f := by
  refine stable_of_id_comp (p.ok_of_del hf.del) (fun _ =>
    cut_comp_of_decay _ _ (fun _ => le_rfl) hf PMatrix.drop_zero_le_dropF hc ?_ _)
  intro t hx hy
  rw [PMatrix.dropF, _root_.ite_eq_left (lt_of_le_of_lt (hy.trans (h _)) hx)]
  exact (hd _).trans (Nat.cast_le.mpr hx.le)

lemma stable_id (p : Precision b) (h : e ≤ d) : p.Stable d e (𝟙 X) :=
  ⟨p.ok_id, fun _ => p.π_π X h⟩

lemma stable_zero (p : Precision b) : p.Stable d e (0 : X ⟶ Y) :=
  ⟨p.ok_zero, by simp⟩

namespace Stable

variable {f g : X ⟶ Y}

lemma add (hf : p.Stable d e f) (hg : p.Stable d e g) : p.Stable d e (f+g) :=
  ⟨hf.ok.add hg.ok, fun _ => by
    rw [p.cut_add hf.ok hg.ok, p.cut_add hf.ok hg.ok, Preadditive.comp_add, hf.stable, hg.stable]⟩

lemma neg (hf : p.Stable d e f) : p.Stable d e (-f) :=
  ⟨hf.ok.neg, fun _ => by
    rw [p.cut_neg hf.ok, p.cut_neg hf.ok, Preadditive.comp_neg, hf.stable]⟩

lemma sub (hf : p.Stable d e f) (hg : p.Stable d e g) : p.Stable d e (f-g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

end Stable


lemma Stable.mono {f : X ⟶ Y} (hf : p.Stable d e f) {d' e' : PLevel b.u}
    (hd : d ≤ d') (he : e' ≤ e) : p.Stable d' e' f := by
  refine ⟨hf.ok, fun k => ?_⟩
  rw [← p.cut_π _ he, ← Category.assoc, ← hf.stable d', p.π_π_assoc _ hd,
    hf.stable, p.cut_π _ he]

lemma Stable.cut_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hg : p.Stable e k g) (hf : p.Ok f) :
    p.cut d k (f ≫ g) (hf.comp hg.ok) = p.cut d e f hf ≫ p.cut e k g hg.ok := by
  obtain ⟨a,ha⟩ := SharedCat.exists_del g
  obtain ⟨e',he,h⟩ := p.exists_clear a e k
  rw [h.cut_comp hf hg.ok ha, ← hg.stable e', p.cut_π_assoc _ he]

lemma Stable.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : p.Stable d e f) (hg : p.Stable e k g) :
    p.Stable d k (f ≫ g) := by
  refine ⟨hf.ok.comp hg.ok, fun d' => ?_⟩
  rw [hg.cut_comp hf.ok, hg.cut_comp hf.ok, ← Category.assoc, hf.stable]


/-- Check stability just once, comparing with a stable input level. -/
lemma Stable.descend {f : X ⟶ Y} {d' : PLevel b.u} (hf : p.Stable d' e f)
    (hd : d ≤ d') (h : p.π X d' d ≫ p.cut d e f hf.ok = p.cut d' e f hf.ok) :
    p.Stable d e f := by
  refine ⟨hf.ok, fun t => ?_⟩
  rw [← p.π_π (d := t) _ hd, Category.assoc, h, hf.stable]

lemma stable_of_cofinal {f : X ⟶ Y} (hf : p.Ok f)
    (h : ∀ t : PLevel b.u, d ≤ t → ∃ d', t ≤ d' ∧
      p.π X d' d ≫ p.cut d e f hf = p.cut d' e f hf) : p.Stable d e f := by
  obtain ⟨t,hdt,ht⟩ := hf.exists_stable d e
  obtain ⟨d',htd,h⟩ := h t hdt
  exact (ht.mono htd le_rfl).descend (hdt.trans htd) h

lemma Stable.eq_larger {f g : X ⟶ Y} (hf : p.Stable d e f) (hg : p.Stable d e g)
    (h : p.cut d e f hf.ok = p.cut d e g hg.ok) (d' : PLevel b.u) :
    p.cut d' e f hf.ok = p.cut d' e g hg.ok := by rw [← hf.stable d', ← hg.stable d', h]

end Precision
end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
