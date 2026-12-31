module

public import OAI.NumberTheory.Langlands.BlochKato.Surface.Lane
public import OAI.Analysis.Langlands.Age.Support

/-!
# Caps on changes

Positive divisors of compact pitch support split into elementary lanes
or short pitch pieces.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}

structure Cap (d : B.D) : Prop where
  nonneg : 0 ≤ d
  compact : (B.age d).Compact

namespace Cap

open Analysis.Langlands

variable {d e : B.D}

lemma zero : Cap (0 : B.D) := ⟨le_rfl,by rw [map_zero]; exact .zero⟩

lemma add (hd : Cap d) (he : Cap e) : Cap (d+e) :=
  ⟨add_nonneg hd.nonneg he.nonneg,by rw [map_add]; exact hd.compact.add he.compact⟩

lemma smul (hd : Cap d) {a : ℝ} (ha : 0 ≤ a) : Cap (a • d) :=
  ⟨smul_nonneg ha hd.nonneg,by rw [map_smul]; exact hd.compact.smul _⟩

lemma of_le (hd : Cap d) (he : 0 ≤ e) (h : e ≤ d) : Cap e :=
  ⟨he, hd.compact.of_le (B.age.nonneg he) (B.age.monotone h)⟩

lemma lane (i p) {t} (ht : 0 ≤ t) : Cap (B.lane i p t) :=
  ⟨(B.lane i p).nonneg ht,by rw [B.age_lane]; exact .zero⟩

lemma rel {f : Age G} (hf : 0 ≤ f) (hc : f.Compact) : Cap (B.rel f) :=
  ⟨B.rel.nonneg hf,by rwa [B.age_rel]⟩

lemma short {f : Age G} (hf : 0 ≤ f) {a b} (hi : f.InPitch (Set.Ioc a b)) :
    Cap (B.rel f) :=
  rel hf (hi.compact (Metric.isBounded_Ioc _ _))

lemma pieces (hd : Cap d) (P : B.D → Prop) {δ : ℝ} (hδ : 0 < δ)
    (ax : ∀ i p t, 0 ≤ t → P (B.lane i p t))
    (rel : ∀ a (f : Age G), 0 ≤ f → f.InPitch (Set.Ioc a (a+δ)) → P (B.rel f))
    (add : ∀ d e, Cap d → Cap e → P d → P e → P (d+e)) :
    P d := by
  let Q x := Cap x ∧ P x
  have z : Q 0 := ⟨zero,by simpa using rel 0 0 le_rfl .zero⟩
  have sum (x y) (hx : Q x) (hy : Q y) : Q (x+y) :=
    ⟨hx.1.add hy.1,add x y hx.1 hy.1 hx.2 hy.2⟩
  have axis (i) : Q (B.axis i (B.side i d)) := by
    rw [← B.sum_depth (B.side i d), map_sum]
    refine Finset.sum_induction _ _ sum z fun p _ => ?_
    have ht := (B.depth p).nonneg ((B.side i).nonneg hd.nonneg)
    exact ⟨lane i p ht,ax i p _ ht⟩
  have core : Q (B.rel (B.age d)) := by
    obtain ⟨n,a,e⟩ := hd.compact.pieces hδ
    rw [e,map_sum]
    refine Finset.sum_induction _ _ sum z fun k _ => ?_
    exact ⟨short (Age.cut_nonneg _ (B.age.nonneg hd.nonneg)) (Age.cut_inPitch _ _),
      rel _ _ (Age.cut_nonneg _ (B.age.nonneg hd.nonneg)) (Age.cut_inPitch _ _)⟩
  rw [← B.decomp false d]
  exact (sum _ _ (sum _ _ core (axis _)) (axis _)).2

end Cap
end OAI.NumberTheory.Langlands.BlochKato.Transverse
