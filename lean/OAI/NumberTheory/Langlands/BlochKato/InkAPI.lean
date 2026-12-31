module

public import OAI.NumberTheory.Langlands.BlochKato.Ink
public import OAI.NumberTheory.Langlands.BlochKato.Tone.Chime.AddTone

/-!
# Basic lemmas on writing relative prescriptions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {L : Type} [Fintype L]

omit [Fintype L] in
lemma Pulse.tone_chime {Y Z : ALab finiteKit} (p : Pulse G L Y Z) (l : L) :
    Tone.Chime Y (p.tone l) :=
  .single _ zero_le_one

namespace Stencil

open Analysis.Langlands

variable (S : Stencil G L) (B : Surface G)
variable {A : Lab finiteKit}

@[simp] lemma rel_relInk (f) (t : L → Tone A) (z) :
    (S.relInk B f t).rel z = f z • t (S.label z.2) := by
  classical
  funext a b
  simp only [Script.rel, relInk, Script.chart, Script.single, Finset.sum_apply, map_sum,
    map_smul, Surface.age_rel, Age.sum_apply, Age.smul_apply, Age.mask_apply]
  simp [Set.indicator, mul_comm]

@[simp] lemma side_relInk (f) (t : L → Tone A) (i) (a b) :
    B.side i (S.relInk B f t a b) = 0 := by
  simp [relInk, Script.chart, Script.single]

@[simp] lemma relOnly_relInk (f) (t : L → Tone A) :
    (S.relInk B f t).relOnly = S.relInk B f t := by
  funext a b
  exact B.extDiv (by simp [Script.relOnly]) fun i => by simp [Script.relOnly]

omit [Fintype L] in
lemma good_relInk {f} (hf : 0 ≤ f) (hn : Surface.Short f)
    {t : L → Tone A} (ht : ∀ l, (t l).Good) :
    Script.Good (fun l => B.rel (f.mask (S.clopen l))) t where
  slot l := (Surface.Slot.rel hf hn).of_le (B.rel_nonneg.mpr (f.mask_nonneg hf _))
    (B.rel.monotone (f.mask_le hf _))
  sep := by
    intro a b h
    rw [← map_inf, ← map_zero B.rel]
    congr 1
    refine le_antisymm ?_ (le_inf (Age.mask_nonneg hf _) (Age.mask_nonneg hf _))
    intro z
    change min (f.mask (S.clopen a) z) (f.mask (S.clopen b) z) ≤ 0
    by_cases ha : S.label z.2 = a
    · simp [Age.mask_apply,ha,h]
    · simp [Age.mask_apply,ha]
  tone := ht

lemma valid_relInk {f} (hf : 0 ≤ f) (hn : Surface.Short f)
    {t : L → Tone A} (ht : ∀ l, (t l).Good) :
    (S.relInk B f t).Valid :=
  (S.good_relInk B hf hn ht).valid

variable {Y Z : ALab finiteKit}

lemma positive_relInk {f} (hf : 0 ≤ f) {t} (ht : ∀ l, Tone.Chime Y (t l)) :
    (S.relInk B f t).Positive Y where
  nonneg := Finset.sum_nonneg fun l _ a b => smul_nonneg ((ht l).nonneg a b)
    (B.rel_nonneg.mpr (f.mask_nonneg hf _))
  invariant a b u := by
    simp only [relInk, Script.chart, Script.single, Finset.sum_apply]
    exact Finset.sum_congr rfl fun l _ => congrArg (· • _) ((ht l).trans ..)

@[simp] lemma rel_ink (p : Pulse G L Y Z) (z) :
    (S.ink B p).rel z = p.age z • p.tone (S.label z.2) :=
  S.rel_relInk ..

@[simp] lemma side_ink (p : Pulse G L Y Z) (i) (a b) :
    B.side i (S.ink B p a b) = 0 :=
  S.side_relInk ..

@[simp] lemma relOnly_ink (p : Pulse G L Y Z) :
    (S.ink B p).relOnly = S.ink B p :=
  S.relOnly_relInk ..

lemma valid_ink {p : Pulse G L Y Z} (hp : 0 ≤ p.age) (hn : Surface.Short p.age) :
    (S.ink B p).Valid :=
  S.valid_relInk B hp hn (fun l => (p.tone_chime l).good)

lemma positive_ink {p : Pulse G L Y Z} (hp : 0 ≤ p.age) :
    (S.ink B p).Positive Y :=
  S.positive_relInk B hp p.tone_chime

variable {ι : Type} [Fintype ι] {Z : ι → ALab finiteKit}
section
variable {H K : Type*} [SemilatticeSup H] [SemilatticeSup K] [Zero H] [Zero K]

/-- Supremum of the family and zero. -/
def peak (f : ι → H) : H :=
  (Finset.univ : Finset (Option ι)).sup' Finset.univ_nonempty fun
    | none => 0
    | some i => f i

lemma peak_le {f : ι → H} {x} : peak f ≤ x ↔ 0 ≤ x ∧ ∀ i, f i ≤ x := by
  simp [peak,Finset.sup'_le_iff]
  exact ⟨fun h => ⟨h none,fun i => h (some i)⟩,fun h => fun
    | none => h.1
    | some i => h.2 i⟩

lemma peak_nonneg (f : ι → H) : 0 ≤ peak f := (peak_le.mp le_rfl).1

lemma le_peak (f : ι → H) : ∀ i, f i ≤ peak f := (peak_le.mp le_rfl).2

lemma map_peak (g : H → K) (h : ∀ x y, g (x ⊔ y) = g x ⊔ g y) (z : g 0 = 0)
    (f : ι → H) : g (peak f) = peak fun i => g (f i) := by
  rw [peak, Finset.apply_sup'_eq_sup'_comp _ g h, peak]
  congr 1; funext i; cases i; exact z; rfl

end

@[simp] lemma peak_zero {H : Type*} [SemilatticeSup H] [Zero H] : peak (0 : ι → H) = 0 :=
  le_antisymm (peak_le.mpr ⟨le_rfl,fun _ => le_rfl⟩) (peak_nonneg _)

variable (p : (j : ι) → Pulse G L Y (Z j))

lemma chord_apply (a b) : S.chord B p a b = peak fun j => S.ink B (p j) a b := rfl

lemma chord_peak : S.chord B p = peak fun j => S.ink B (p j) := by
  funext a b
  exact (map_peak (fun s : Script B.D Y.lab => s a b) (fun _ _ => rfl) rfl _).symm

lemma rel_chord (z) :
    (S.chord B p).rel z = peak fun j => (p j).age z • (p j).tone (S.label z.2) := by
  rw [chord_peak, map_peak (fun s : Script B.D Y.lab => s.rel z)]
  · simp
  · intro _ _; funext a b; simp [Script.rel]
  · funext a b; simp [Script.rel]

@[simp] lemma side_chord (i) (a b) :
    B.side i (S.chord B p a b) = 0 := by
  rw [chord_apply,map_peak _ (map_sup _) (map_zero _)]
  simp only [side_ink]
  exact peak_zero

@[simp] lemma relOnly_chord : (S.chord B p).relOnly = S.chord B p := by
  funext a b
  exact B.extDiv (by simp [Script.relOnly]) fun i => by simp [Script.relOnly]

lemma positive_chord (hp : ∀ j, 0 ≤ (p j).age) : (S.chord B p).Positive Y where
  nonneg _ _ := peak_nonneg _
  invariant a b u := congrArg peak (funext fun j => (S.positive_ink B (hp j)).invariant a b u)

/-- Aligned families are subordinate to a finite partition into age rays. -/
lemma aligned_partition {f : ι → Age G} (h : ∀ i j, Aligned (f i) (f j)) :
    ∃ (κ : Type) (_ : Fintype κ) (loc : ι → κ) (pick : κ → ι) (c : ι → ℝ),
      (∀ i, 0 < c i) ∧
      (∀ i, f i = c i • f (pick (loc i))) ∧ Pairwise (fun k k' => f (pick k) ⊓ f (pick k') = 0) := by
  let map i := Function.support (f i)
  classical
  choose p hp using (fun k : Set.range map => k.property)
  let loc := Set.rangeFactorization map
  have cp (i : ι) : ∃ t : ℝ, 0 < t ∧ f i = t • f (p (loc i)) := by
    rcases h i (p (loc i)) with e|e
    · have hh : map (p (loc i)) = map i := hp _
      refine ⟨1,zero_lt_one,?_⟩
      rw [one_smul]; ext z
      have hz := congrArg (fun x : Age G => x z) e
      simp at hz
      have he := Set.ext_iff.mp hh z
      simp [map] at he
      rcases (min_choice (f i z) _) with h'|h' <;> rw [h'] at hz
      · exact hz.trans ((not_iff_not.mp he).mpr hz).symm
      · exact ((not_iff_not.mp he).mp hz).trans hz.symm
    · exact e
  choose c hc e using cp
  refine ⟨_, Fintype.ofFinite _, loc,p,c,hc,e, ?_⟩
  intro k k' ne
  rcases h (p k) (p k') with ok|⟨t,ht,he⟩
  · exact ok
  exfalso
  apply ne; apply Subtype.ext; rw [← hp,← hp]
  ext z; simp [map,he,ht.ne']

variable {κ : Type} [Fintype κ]

lemma valid_sum_relInk {f : κ → Age G} (hf : ∀ k, 0 ≤ f k)
    (hn : ∀ k, Surface.Short (f k))
    (hs : Pairwise (fun k k' => f k ⊓ f k' = 0))
    {t : κ → L → Tone A} (ht : ∀ k l, (t k l).Good) :
    (∑ k, S.relInk B (f k) (t k)).Valid := by
  let d (k : κ × L) := B.rel ((f k.1).mask (S.clopen k.2))
  have g k := S.good_relInk B (hf k) (hn k) (ht k)
  have e : Script.chart d (fun k => t k.1 k.2) = ∑ k, S.relInk B (f k) (t k) := by
    simp [Script.chart,Fintype.sum_prod_type,d,relInk]
  rw [← e]
  refine Script.Good.valid ⟨fun _ => (g _).slot _, ?_, fun _ => ht ..⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ ne
  by_cases h : i = j
  · subst j; exact (g i).sep (by contrapose! ne; exact Prod.ext rfl ne)
  · refine le_antisymm ?_ (le_inf ((g _).slot _).nonneg ((g _).slot _).nonneg)
    change B.rel _ ⊓ B.rel _ ≤ _
    rw [← map_inf, ← map_zero B.rel, ← hs h]
    exact B.rel.monotone (inf_le_inf (Age.mask_le (hf i) _) (Age.mask_le (hf j) _))

/-- Combination in one proportionality class (using coefficients zero for other classes). -/
def note (d : ι → ℝ) (l : L) : Tone Y.lab :=
  peak fun i => d i • (p i).tone l

omit [Fintype L] in
lemma chime_note {d : ι → ℝ} (hd : 0 ≤ d) (l : L) : Tone.Chime Y (note p d l) := by
  refine Tone.Chime.sup' Finset.univ_nonempty ?_
  rintro (_|i) _
  · exact .zero
  have : d i • (p i).tone l = Tone.single ((p i).read l) (d i) := by
    funext a b
    simp [Pulse.tone,Tone.single]
  change Tone.Chime Y (d i • (p i).tone l)
  exact this.symm ▸ Tone.Chime.single ((p i).read l) (hd i)

lemma chord_eq_sum {f : κ → Age G} (hf : ∀ k, 0 ≤ f k)
    (hs : Pairwise (fun k k' => f k ⊓ f k' = 0))
    {d : κ → ι → ℝ} (eqn : ∀ i, (p i).age = ∑ k, d k i • f k) :
    S.chord B p = ∑ k, S.relInk B (f k) (note p (d k)) := by
  suffices ∀ z, peak (fun i => (p i).age z • (p i).tone (S.label z.2)) =
      ∑ k, f k z • note p (d k) (S.label z.2) by
    funext a b
    refine B.extDiv ?_ (by simp)
    ext z
    have hz := (S.rel_chord B p z).trans (this z)
    have u (k) := S.rel_relInk B (f k) (note p (d k)) z
    rw [← Finset.sum_congr (s₂ := Finset.univ) rfl (fun k _ => u k)] at hz
    have h := congrFun (congrFun hz a) b
    simpa only [Script.rel, Finset.sum_apply, map_sum, Age.sum_apply] using h
  intro z
  by_cases hz : ∀ k, f k z = 0
  · simp [eqn,hz]; exact peak_zero
  push Not at hz
  obtain ⟨k,hk⟩ := hz
  have vert (j : κ) (h : j ≠ k) : f j z = 0 := by
    have e : min (f j z) (f k z) = 0 := congrArg (fun x : Age G => x z) (hs h)
    rcases min_choice (f j z) (f k z) with u|u <;> rw [u] at e
    · exact e
    · exact (hk e).elim
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)
      (fun j _ h => by rw [vert j h, zero_smul])]
  rw [note, map_peak (f k z • ·) (fun a b => by
    funext x y; exact mul_max_of_nonneg _ _ (hf k z)) (smul_zero _)]
  congr 1; funext i
  rw [smul_smul, mul_comm, eqn, Age.sum_apply, Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · rfl
  · intro j _ h; simp [vert j h]

lemma valid_chord (hf : ∀ i, 0 ≤ (p i).age)
    (hn : ∀ i, Surface.Short (p i).age) (ha : ∀ i j, Aligned (p i).age (p j).age) :
    (S.chord B p).Valid := by
  classical
  obtain ⟨κ,g,loc,pick,c,hc,e,hs⟩ := aligned_partition ha
  let d k i := if loc i = k then c i else 0
  have eqn (i) : (p i).age = ∑ k, d k i • (p (pick k)).age := by
    simpa [d] using e i
  rw [S.chord_eq_sum B p (fun k => hf (pick k)) hs eqn]
  exact S.valid_sum_relInk B (fun k => hf _) (fun k => hn _) hs fun k l =>
    (chime_note p (d := d k) (fun i => by dsimp [d]; split; exact (hc i).le; exact le_rfl) l).good

end Stencil
end OAI.NumberTheory.Langlands.BlochKato
