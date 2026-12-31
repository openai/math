module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Setup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue.Legal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Show.Stable

/-!
Compiling album requests (Page syntax) to a Show.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

open Catalogue

variable {H T : Type} {c : LocalScene p N}

open scoped NNRat

namespace Wish

lemma want_legit {w : Wish c L T} {M} (h : w.d.Legit M) (s) :
    (w.want s).Legit M := by
  obtain ⟨d, _, _⟩ := w
  cases d <;> exact h

def versions (w : Wish c L T) : Set (Version c L T) :=
  match w.d with
  | .whole x v _ => {⟨x, v, w.score, w.scores⟩}
  | .span x Z _ =>
    Set.range fun q : ℚ≥0 =>
      ⟨x, power c.frame q Z, (q : ℝ) • w.score, w.scores.smul _⟩

lemma vs_eq (w : Wish c L T) (s) :
    (Version.offer · s) '' w.versions = (w.want s).stock c.frame := by
  obtain ⟨d, _, _⟩ := w
  cases d
  · exact Set.image_singleton
  · simp only [versions, ← Set.range_comp]; rfl

end Wish

namespace Album

variable (a : Album c L H T)

def base : Page c.s p N L := ⟨a.osc, a.recs.map Memo.info, []⟩

lemma base_good : a.base.Good := ⟨a.valid, by simp [base]⟩

def page (u : H → QpBar p) (s : T → ℝ) : Page c.s p N L :=
  { a.base with wants := a.wants u s }

variable [Finite L]

open Classical in
/-- Fix the record-only base; wishes can use the "versions"
facility (even though potentially infinitely many stock offers).
Initialize cash just for the offset. -/
def compile : Show c L H T where
  base := a.base.kit c.frame
  good := a.base_good.kit _
  versions := ⋃ w ∈ a.wishes, w.versions
  proper := by
    intro v hv
    obtain ⟨w, hw, hv⟩ := Set.mem_iUnion₂.mp hv
    have legal : (a.base.kit c.frame).Legal ((w.want 0).stock c.frame) :=
      (Wish.want_legit (a.legit w hw) 0).legal _
    rw [← Wish.vs_eq] at legal
    exact legal _ ⟨v, hv, rfl⟩
  lines := a.lines.toFinset
  live := fun r hr j =>
    (a.live r (List.mem_toFinset.mp hr) j).mono (fun h => Page.agree c.frame h)
  static := a.static
  legal := a.legal
  score := a.score
  format := a.format
  scores := a.scores
  cash := (1 : Probe _ _).shift a.offset

lemma page_good (u s) : (a.page u s).Good := by
  classical
  refine ⟨a.valid, ?_⟩
  simp only [page, wants, List.forall_mem_append, List.forall_mem_map]
  constructor
  · exact fun w hw => Wish.want_legit (a.legit _ hw) _
  · intro r hr
    exact (a.compile.base_request (List.mem_toFinset.mpr hr)).isOpen

/-- Current kit is precisely what we want for page pricing. -/
lemma meets (u s) : a.compile.kit u s = (a.page u s).kit c.frame := by
  classical
  refine Kit.ext rfl ?_
  simp only [Show.kit, compile, base, page, wants, Page.kit, Kit.add,
    allStock_append, allStock_nil, Set.union_empty,
    Set.image_iUnion, Wish.vs_eq, List.mem_toFinset, Set.union_assoc]
  congr 2 <;> ext <;> constructor
  · intro h
    obtain ⟨i, hi, k⟩ := Set.mem_iUnion₂.mp h
    exact mem_allStock.mpr ⟨_, List.mem_map.mpr ⟨i, hi, rfl⟩, k⟩
  · intro h
    obtain ⟨d, hd, k⟩ := mem_allStock.mp h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
    exact Set.mem_iUnion₂.mpr ⟨i, hi, k⟩
  · rintro ⟨r, hr, k⟩
    exact mem_allStock.mpr ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, k⟩
  · intro h
    obtain ⟨d, hd, k⟩ := mem_allStock.mp h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hd
    exact ⟨r, hr, k⟩

end Album

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
