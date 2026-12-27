module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Precision.Stable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-!
# Early adjustment of prefix depths

Levels can be compared modulo changes where precision is bounded.
Applied to enlarge depths past fixed thresholds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol Log

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C]
variable {I : Type*} {W : C} {b : PBase W I}

namespace Precision
variable (p : Precision b) {d e k : PLevel b.u}

/-- Depth order modulo a bounded-precision set. -/
def Ahead (d e : PLevel b.u) : Prop :=
  ∃ c : ℝ, ∀ i, c < p.prec i → d i ≤ e i

lemma ahead (h : d ≤ e) : p.Ahead d e := ⟨0,fun i _ => h i⟩

variable {p}

lemma Ahead.trans (h : p.Ahead d e) (g : p.Ahead e k) : p.Ahead d k := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,g⟩ := g
  exact ⟨max a b, fun i hi =>
    (h i ((max_lt_iff.mp hi).1)).trans (g i ((max_lt_iff.mp hi).2))⟩

lemma Ahead.sup_le (h : p.Ahead d k) (g : p.Ahead e k) : p.Ahead (d ⊔ e) k := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,g⟩ := g
  exact ⟨max a b, fun i hi => max_le (h i ((max_lt_iff.mp hi).1)) (g i ((max_lt_iff.mp hi).2))⟩


variable [CostLinear ℝ C]
variable (p)

abbrev hard : b.arch.Cat ⥤ p.base.arch.Cat := p.base.arch.fromExact.functor

omit [CostLinear ℝ C] in
lemma hard_eq {x y : b.arch.Cat} {f g : x ⟶ y} (c : ℝ)
    (h : ∀ i, c < p.prec i → f.mat i = g.mat i) :
    p.hard.map f = p.hard.map g := by
  refine (Proj.Rep.arrow_eq_iff (p.base.arch.fromExact.mapRep f.rep)
    (p.base.arch.fromExact.mapRep g.rep)).mpr ?_
  change p.base.arch.Small (f.mat - g.mat)
  have a := b.arch.good_sub f.rep.good g.rep.good
  refine ⟨a, ?_, by simp⟩
  refine ScaledWeight.cases (fun r => c < p.prec r.1) ?_ ?_
  · refine ScaledWeight.zero.congr fun r => ?_
    change 0 = (f.mat r.val.1 - g.mat r.val.1) _ _
    rw [h _ r.prop, sub_self]
    rfl
  · exact (a.wt.reindex Subtype.val).of_le_add (Poly.const _ c)
      (fun r => by rw [add_comm, ← sub_eq_add_neg]; exact sub_nonneg.mpr (not_lt.mp r.prop))


omit [CostLinear ℝ C] in
lemma hard_eq_point {x y : b.arch.Cat} {f g : x ⟶ y} (c : ℝ)
    (h : ∀ i, c < p.prec i →
      ((b.can_point i).arch.functor.map f) = ((b.can_point i).arch.functor.map g)) :
    p.hard.map f = p.hard.map g := by
  apply p.hard_eq c
  intro i hi
  have a := congrArg Proj.Hom.mat (h i hi)
  erw [(b.can_point i).arch.mat_map f,(b.can_point i).arch.mat_map g] at a
  exact congrArg (fun m => m ()) a


abbrev hardπ (X : PCat b) (d e : PLevel b.u) :=
  p.hard.map (X.cutπ d e)

lemma hardπ_comp (X : PCat b) (h : p.Ahead d e ∨ p.Ahead k e) :
    p.hardπ X d e ≫ p.hardπ X e k = p.hardπ X d k := by
  rw [hardπ,hardπ,hardπ,← p.hard.map_comp]
  rcases h with ⟨c,h⟩|⟨c,h⟩
  · refine p.hard_eq_point c fun i hi => ?_
    rw [Functor.map_comp, PCat.reindex_cutπ (b.can_point i),
      PCat.reindex_cutπ (b.can_point i), PCat.reindex_cutπ (b.can_point i)]
    exact PCat.cutπ_cutπ' _ (fun _ => h i hi)
  · refine p.hard_eq_point c fun i hi => ?_
    rw [Functor.map_comp, PCat.reindex_cutπ (b.can_point i),
      PCat.reindex_cutπ (b.can_point i), PCat.reindex_cutπ (b.can_point i)]
    exact PCat.cutπ_cutπ _ (fun _ => h i hi)


lemma π_comp_ahead (X : PCat b) (h : p.Ahead d e ∨ p.Ahead k e) :
    p.π X d e ≫ p.π X e k = p.π X d k :=
  ((p.base.static.functor).map_comp (p.hardπ X d e) (p.hardπ X e k)).symm.trans
    (congrArg _ (p.hardπ_comp X h))

lemma hardπ_split (X : PCat b) (h : p.Ahead d e) :
    p.hardπ X d e ≫ p.hardπ X e d = 𝟙 _ := by
  rw [p.hardπ_comp X (.inl h), hardπ, PCat.cutπ_self, p.hard.map_id]

lemma π_split_ahead (X : PCat b) (h : p.Ahead d e) :
    p.π X d e ≫ p.π X e d = 𝟙 _ := by rw [p.π_comp_ahead X (.inl h), π_self]


lemma hardπ_iso (X : PCat b) (h : p.Ahead d e) (h' : p.Ahead e d) :
    IsIso (p.hardπ X d e) :=
  ⟨⟨_, p.hardπ_split X h, p.hardπ_split X h'⟩⟩

lemma π_iso (X : PCat b) (h : p.Ahead d e) (h' : p.Ahead e d) :
    IsIso (p.π X d e) :=
  ⟨⟨_, p.π_split_ahead X h, p.π_split_ahead X h'⟩⟩


variable {X Y : PCat b} {f : X ⟶ Y}

lemma stable_id_ahead (h : p.Ahead e d) :
    p.Stable d e (𝟙 X) :=
  ⟨p.ok_id, fun _ => p.π_comp_ahead X (.inr h)⟩

lemma cut_π_ahead (ok : p.Ok f) (h : p.Ahead k e) :
    p.cut d e f ok ≫ p.π Y e k = p.cut d k f ok := by
  rw [← cut_id, ← (p.stable_id_ahead h).cut_comp ok]
  exact cut_congr (Category.comp_id f)

lemma π_cut_ahead (ok : p.Ok f) (h : p.Ahead d e) :
    p.π X d e ≫ p.cut e k f ok = p.cut d k f ok := by
  rw [← p.π_cut ok (le_sup_right (a := d) (b := e)), ← Category.assoc,
    p.π_comp_ahead X (.inl h), p.π_cut ok le_sup_left]

lemma Stable.ahead {p : Precision b} (h : p.Stable d e f) {d' e'}
    (hd : p.Ahead d d') (he : p.Ahead e' e) :
    p.Stable d' e' f := by
  have a := ((p.stable_id_ahead hd).comp h).comp (p.stable_id_ahead he)
  rwa [Category.id_comp, Category.comp_id] at a


end Precision
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
