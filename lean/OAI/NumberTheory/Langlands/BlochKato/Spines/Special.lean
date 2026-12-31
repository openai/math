module

public import OAI.NumberTheory.Langlands.CutMetric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DivisorTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FaceTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartBasic

/-!
# Specialization of divisors from transfer of face tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spines

open Langlands

open Langlands.ArithmeticIntersections.Packet

variable {G ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {S T : Space}

/-- Backward reindexing of chart tests. -/
structure Rechart (G ι κ : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] where
  ch : Chart G κ → Chart G ι
  mp : MP G κ → MP G ι
  width (P) : (ch P).width = P.width
  wire (P) : (ch P).wire = P.wire
  smul (g : Sym) (P) : ch (g • P) = g • ch P
  cut (P F) : ch (P.cut F) = (ch P).cut (mp F)
  mass (F) : (mp F).mass = F.mass

attribute [simp] Rechart.width Rechart.wire Rechart.smul Rechart.mass

def Rechart.id : Rechart G ι ι where
  ch p := p
  mp x := x
  width _ := rfl
  wire _ := rfl
  smul _ _ := rfl
  cut _ _ := rfl
  mass _ := rfl

def Rechart.reindex (σ : κ → ι) : Rechart G ι κ where
  ch p := p.reindex σ
  mp := Finsupp.mapDomain σ
  width _ := by simp [Chart.width]
  wire _ := rfl
  smul _ _ := rfl
  cut _ _ := by simp [Chart.reindex, Chart.cut, Finsupp.mapDomain_add]
  mass _ := by simp

lemma width_chart (p : Pack) : (p.chart : Chart G κ).width = p.size := by
  simp [Chart.width]

lemma wide (c : ℝ) : ∃ p : Pack, c < p.size := by
  obtain ⟨n, hn⟩ := exists_nat_gt c
  exact ⟨⟨n+1, default⟩, lt_trans hn (Nat.cast_lt.mpr (Nat.lt_succ_self n))⟩

lemma wideChart (c : ℝ) : ∃ P : Chart G κ, c < P.width := by
  obtain ⟨p, hp⟩ := wide c
  exact ⟨p.chart, by rwa [width_chart]⟩

lemma apart {A : Slots G κ S} (D : A.Divisor) {P Q : Chart G κ}
    (hpq : P.wire ≠ Q.wire) : Apart (D P) Q :=
  ⟨_, _, .singleton _, .singleton _, D.supports P, Q.supports, by simpa⟩

lemma deg_eq {A : Slots G ι S} [A.DivisorAlgebra] {D E : A.Divisor}
    (h : D ≤ E) (hd : D.deg = E.deg) : D = E :=
  by_contradiction fun hn => (Slots.Divisor.deg_strictMono (lt_of_le_of_ne h hn)).ne hd

variable [Zoom] [ZoomGeometry] [T2Space G] [SecondCountableTopology G]

/-- One-way specialization conditions on cuts. -/
structure Special (A : Slots G ι S) (B : Slots G κ T) (R : Rechart G ι κ)
    (s : Cut S → Cut T) : Prop where
  source : A.Scene
  target : B.Scene
  mono : Monotone s
  smul (g : Sym) (X) : g • s X = s (g • X)
  rank (X) : (s X).rk = X.rk
  lo (P) : s (A.obj (R.ch P)).lo = (B.obj P).lo
  hi (P) : s (A.obj (R.ch P)).hi = (B.obj P).hi
  twin {P Q : Chart G κ} {F : MP G κ} {X Y} :
    P.wire ≠ Q.wire → 0 < P.width → P.width = Q.width → F.mass = Q.width →
    (A.obj (R.ch P)).Has X → Supports {P.wire} X →
    (A.obj (R.ch Q)).Has Y → Supports {Q.wire} Y →
    A.Twin (R.ch P) (R.ch Q) (R.mp F) X Y →
    B.Twin P Q F (s X) (s Y)
  face {P Q : Chart G κ} {F : MP G κ} {X Y Z} :
    P.wire ≠ Q.wire → 0 < P.width → 0 < Q.width → F.mass = Q.width →
    (A.obj (R.ch P)).Has X → Supports {P.wire} X →
    (A.obj (R.ch (P.cut F))).Has Y → Supports {P.wire} Y →
    (A.obj (R.ch Q)).Has Z → Supports {Q.wire} Z →
    A.Face (R.ch P) (R.ch Q) (R.mp F) X Y Z →
    B.Face P Q F (s X) (s Y) (s Z)

namespace Special

variable {A : Slots G ι S} {B : Slots G κ T} {R : Rechart G ι κ}
  {s : Cut S → Cut T} (h : Special A B R s)

include h

lemma slot (P F) : s (A.slot (R.ch P) (R.mp F)) = B.slot P F := by
  rw [← Slots.lo_cut, ← R.cut, h.lo]
  rfl

lemma has {P X} (hx : (A.obj (R.ch P)).Has X) : (B.obj P).Has (s X) :=
  ⟨(h.lo P ▸ h.mono hx.1), (h.hi P ▸ h.mono hx.2)⟩

variable [A.DivisorAlgebra] [A.FaceLaws] [B.FaceLaws]

lemma lift (D : A.Divisor) :
    ∃ E : B.Divisor, E.deg = D.deg ∧ ∀ P, E P = s (D (R.ch P)) := by
  have d : A.FaceTests D.deg D :=
    h.source.faceTests_iff.mpr ⟨D, rfl, fun _ _ => rfl⟩
  have ds (P : Chart G κ) : Supports {P.wire} (D (R.ch P)) := by
    rw [← R.wire P]; exact D.supports _
  have e : B.FaceTests D.deg (fun P => s (D (R.ch P))) := by
    refine ⟨D.nonneg, fun _ => h.has (D.has _), ?_, ?_, ?_, ?_⟩
    · intro _ _ _
      rw [h.smul, D.smul, R.smul]
    · intro P hp
      rw [Ivl.size, ← h.lo, h.rank, h.rank]
      exact d.size (by simpa)
    · intro P Q F hpq hp hq hf
      apply h.twin hpq (lt_of_le_of_lt D.nonneg hp) hq hf
        (D.has _) (ds _) (D.has _) (ds _)
      apply d.twin <;> simpa
    · intro P Q F hpq hp hq hf
      rw [← h.slot]
      have hq' := lt_of_le_of_lt D.nonneg hq
      refine h.face hpq (hq'.trans hp) hq' hf
        (D.has _) (ds _) ?_ ?_ (D.has _) (ds _) ?_
      · rw [R.cut, ← Slots.lo_cut]
        exact ⟨le_rfl, Ivl.le _⟩
      · rw [← A.slotDivisor_apply, ← R.wire P]
        apply Slots.Divisor.supports
      · apply d.face <;> simpa
  obtain ⟨E, he, hw⟩ := h.target.faceTests_iff.mp e
  refine ⟨E, he, fun P => ?_⟩
  rcases lt_or_ge D.deg P.width with hp | hp
  · exact (hw P hp).symm
  · rw [D.full (by simpa), h.hi, E.full (by rwa [he])]

def specialize (D : A.Divisor) : B.Divisor :=
  (h.lift D).choose

@[simp]
lemma deg (D) : (h.specialize D).deg = D.deg :=
  (h.lift D).choose_spec.1

lemma evaluate (D P) : h.specialize D P = s (D (R.ch P)) :=
  (h.lift D).choose_spec.2 P

lemma monotone : Monotone h.specialize := fun _ _ hd =>
  ⟨by simpa using hd.1,
   fun _ => by rw [h.evaluate, h.evaluate]; exact h.mono (hd.2 _)⟩

variable [B.DivisorAlgebra] [B.DivisorLaws] [Nonempty κ]

lemma add (D E : A.Divisor) :
    h.specialize (D + E) = h.specialize D + h.specialize E := by
  let c := D.deg + E.deg
  have hc : 0 ≤ c := add_nonneg D.nonneg E.nonneg
  obtain ⟨q, hq⟩ := wide c
  obtain ⟨p, hp⟩ := wide (c + q.size)
  obtain ⟨f, _, hf⟩ := exists_jordan_mass (G := G) q.size_pos.le
  let Q : Chart G κ := q.chart
  let P : Chart G κ := p.chart
  let F : MP G κ := Finsupp.single (Classical.ofNonempty) f
  have pq : P.wire ≠ Q.wire := fun he => by
    have : p.size = q.size := congrArg Pack.size (Pack.wire_injective he)
    linarith
  have pq' : (R.ch P).wire ≠ (R.ch Q).wire := by simpa
  have fm : F.mass = q.size := by simp [F, hf]
  have hF : F.mass = Q.width := by rwa [width_chart]
  have hp' : D.deg + E.deg < P.width :=
    (show c < c + q.size by simpa using q.size_pos).trans (by rwa [width_chart])
  have hpf : D.deg + E.deg < (P.cut F).width := by
    simpa [Chart.width, P, fm, lt_sub_iff_add_lt] using hp
  have hq' : D.deg + E.deg < Q.width := by rwa [width_chart]
  refine deg_eq ?_ (by simp)
  refine (h.target.divisor_le_iff (P := P) (by simpa)).mpr ?_
  apply (h.target.le_sum_iff_face _ _ pq hF (by simpa) (by simpa)
    ((h.specialize _).has _) (apart _ pq)).mpr
  rw [h.evaluate, h.evaluate, h.evaluate]
  apply h.face pq (lt_of_le_of_lt hc hp') (lt_of_le_of_lt hc hq') hF
    ((D + E : A.Divisor).has _) (by rw [← R.wire P]; apply Slots.Divisor.supports)
    (D.has _) (by simpa using D.supports (R.ch (P.cut F)))
    (E.has _) (by simpa using E.supports (R.ch Q))
  rw [R.cut]
  exact (h.source.le_sum_iff_face _ _ pq' (by simpa) (by rwa [← R.cut, R.width]) (by simpa)
    ((D + E : A.Divisor).has _) (apart _ pq')).mp le_rfl

omit [B.DivisorLaws] [Nonempty κ] in
lemma zero : h.specialize 0 = 0 :=
  (deg_eq (D := 0) bot_le (by simp)).symm

variable [A.DivisorLaws]

omit [Nonempty κ] in
lemma sup_of_exact (ex : ∀ x y, s (x ⊔ y) = s x ⊔ s y) (D E) :
    h.specialize (D ⊔ E) = h.specialize D ⊔ h.specialize E := by
  apply le_antisymm _ (sup_le (h.monotone le_sup_left) (h.monotone le_sup_right))
  obtain ⟨P, hp⟩ := wideChart (G := G) (κ := κ)
    (h.specialize D ⊔ h.specialize E : B.Divisor).deg
  rw [h.target.divisor_le_iff hp, Slots.Divisor.sup_apply _ _ h.target,
    h.evaluate, h.evaluate, h.evaluate, Slots.Divisor.sup_apply _ _ h.source, ex]

lemma inf_of_exact (ex : ∀ x y, s (x ⊔ y) = s x ⊔ s y) (D E) :
    h.specialize (D ⊓ E) = h.specialize D ⊓ h.specialize E := by
  apply add_left_cancel (a := h.specialize D ⊔ h.specialize E)
  rw [Slots.Divisor.sup_add_inf, ← h.sup_of_exact ex, ← h.add, Slots.Divisor.sup_add_inf, h.add]

end Special
end OAI.NumberTheory.Langlands.BlochKato.Spines

namespace OAI.NumberTheory.Langlands.BlochKato.Spines

open ArithmeticIntersections.Packet

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {S T : Space}
variable [Zoom] [ZoomGeometry] [T2Space G] [SecondCountableTopology G]

/-- Exact extension in terms of face transfer. -/
structure Reflects (A : Slots G ι S) (B : Slots G ι T)
    (s : Cut S → Cut T) : Prop extends Special A B Rechart.id s where
  le_iff {X Y} : s X ≤ s Y ↔ X ≤ Y
  sup (X Y) : s (X ⊔ Y) = s X ⊔ s Y
  image (a X) : s (a.image X) = (s a).image (s X)
  iso {P Q a} : A.HIso P Q a → B.HIso P Q (s a)
  twin_back {P Q F X Y} : B.Twin P Q F (s X) (s Y) → A.Twin P Q F X Y
  face_back {P Q F X Y Z} : B.Face P Q F (s X) (s Y) (s Z) → A.Face P Q F X Y Z

namespace Reflects

variable {A : Slots G ι S} {B : Slots G ι T}
  {s : Cut S → Cut T} (h : Reflects A B s)
include h

lemma has_iff (P X) : (B.obj P).Has (s X) ↔ (A.obj P).Has X := by
  rw [Ivl.Has, ← h.lo, ← h.hi, h.le_iff, h.le_iff]
  rfl

lemma inj : Function.Injective s :=
  fun _ _ e => le_antisymm (h.le_iff.mp e.le) (h.le_iff.mp e.ge)

lemma isometry : Isometry s :=
  Isometry.of_dist_eq fun _ _ => by
    simp only [Cut.dist_eq_gap, Cut.gap_eq, ← h.sup, h.rank]

lemma mem_range {bound : Cut S} (Y : Cut T)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ X, X ≤ bound ∧ dist Y (s X) < ε) :
    Y ∈ Set.range s := by
  obtain ⟨a, e, p, rfl⟩ := Cut.exists_place bound
  have hc := (h.isometry.comp (Cut.isometry_place e)).isClosedEmbedding.isClosed_range
  apply Set.range_comp_subset_range (Cut.place e) s
  rw [← hc.closure_eq]
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨X, hx, hd⟩ := ha ε hε
  obtain ⟨q, rfl⟩ := (Cut.In.of_le (Cut.place_in e p) hx).exists_place
  exact ⟨_, ⟨q, rfl⟩, hd⟩

variable [A.DivisorAlgebra] [A.FaceLaws] [B.FaceLaws]

abbrev map (D : A.Divisor) : B.Divisor := h.specialize D

lemma eval (D P) : h.map D P = s (D P) := h.evaluate D P

lemma deg_map (D) : (h.map D).deg = D.deg := h.deg _

lemma map_le_iff {D E} : h.map D ≤ h.map E ↔ D ≤ E := by
  refine ⟨fun he => ⟨?_, fun P => ?_⟩, fun hde => h.monotone hde⟩
  · rw [← h.deg_map D, ← h.deg_map E]
    exact he.1
  · exact h.le_iff.mp (by simpa [h.eval] using he.2 P)

lemma map_injective : Function.Injective h.map :=
  fun _ _ e => le_antisymm (h.map_le_iff.mp e.le) (h.map_le_iff.mp e.ge)

lemma descends (E : B.Divisor) (w : ∀ P : Chart G ι, E.deg < P.width → E P ∈ Set.range s) :
    E ∈ Set.range h.map := by
  have all (P : Chart G ι) : ∃ X, s X = E P := by
    rcases lt_or_ge E.deg P.width with hp | hp
    · exact w P hp
    · rw [E.full hp]
      exact ⟨_, h.hi P⟩
  choose X hx using all
  have t : B.FaceTests E.deg E :=
    h.target.faceTests_iff.mpr ⟨E, rfl, fun _ _ => rfl⟩
  have u : A.FaceTests E.deg X := by
    refine ⟨E.nonneg, ?_, ?_, ?_, ?_, ?_⟩
    · intro P _
      rw [← h.has_iff, hx]
      exact E.has _
    · intro P _ g
      apply h.inj
      rw [← h.smul, hx, hx, E.smul]
    · intro P hp
      have hlo : s (A.obj P).lo = (B.obj P).lo := h.lo P
      rw [Ivl.size, ← h.rank, ← h.rank (A.obj P).lo, hx, hlo]
      exact t.size hp
    · intro _ _ _ a b c d
      apply h.twin_back
      rw [hx, hx]
      exact t.twin a b c d
    · intro P _ F a b c d
      apply h.face_back
      have eq : s (A.slot P F) = B.slot P F := h.slot P F
      rw [hx, hx, eq]
      exact t.face a b c d
  obtain ⟨D, hd, he⟩ := h.source.faceTests_iff.mp u
  have hdeg := (h.deg_map D).trans hd
  refine ⟨D, Slots.Divisor.ext hdeg (funext fun P => ?_)⟩
  rcases lt_or_ge E.deg P.width with hp | hp
  · rw [h.eval, ← he P hp, hx]
  · rw [E.full hp, (h.map D).full (by rwa [hdeg])]


/-- Approximation at unbounded widths suffices: projection never increases the error. -/
lemma descends_of_approx [A.DetectionLaws] (E : B.Divisor)
    (down : ∀ (P : Chart G ι) (w), E.deg < w → w < P.width →
      ∃ F, (P.cut F).width = w ∧ E (P.cut F) = E P ⊔ B.slot P F)
    (ha : ∀ ε w : ℝ, 0 < ε → ∃ (P : Chart G ι), w < P.width ∧
      ∃ X, dist (E P) (s X) < ε) : E ∈ Set.range h.map := by
  refine h.descends E fun Q hq =>
    h.mem_range (bound := (A.obj Q).hi) _ fun ε hε => ?_
  obtain ⟨P, hp, X, hd⟩ := ha ε Q.width hε
  obtain ⟨F, he, hc⟩ := down P _ hq hp
  obtain ⟨a, hi⟩ := h.source.exists_iso he
  have hs : s (A.slot P F) = B.slot P F := h.slot P F
  refine ⟨a.image (X ⊔ A.slot P F),
    (hi.horizontal.hom.rel.has_image _).2, ?_⟩
  rw [← (E.invariant Q.width).image he rfl (h.iso hi), h.image, h.sup, hs, hc]
  apply lt_of_le_of_lt (Cut.dist_image_le ..)
  rw [dist_self, zero_add]
  apply lt_of_le_of_lt (Cut.dist_sup_le ..)
  simpa

end Reflects
end OAI.NumberTheory.Langlands.BlochKato.Spines
