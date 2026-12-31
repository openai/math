module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.River
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Carillon
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Hymn
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.ShoreUnary
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Scene.ShoreRule
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Span
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.DaisClip
import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Tints
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Concert

/-!
# Assembling a hymn at the woven dye
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

section Clip

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {V : Type} {E : Point} {T T' X : Type}
  [AddCommGroup T] [Module E.R T] [AddCommGroup T'] [Module E.R T']
  [AddCommGroup X] [Module E.R X] {s : Board K V E T X}

private theorem Board.Plant.smooth {f : T' →ₗ[E.R] T} {A : Submodule E.R X}
    {Z Z'} (p₀ : s.Plant f A Z Z') {c}
    (h : s.Smooth c Z) : (s.clip f A).Smooth c Z' := by
  refine ⟨p₀.plays h.toPlays, ?_, ?_⟩
  · intro x hx p hp a ha v b hb R hR t ht H hH
    refine (h.radius_no_log hx hp ha v hb hR (t := f t) ht hH).imp fun m hm => ?_
    change s.low _ _ (m • (Z' x p a v b t).val)
    rwa [p₀.val hx hp ha hb]
  · intro x hx p hp a k ha hk v b hb R hR t ht H hH
    refine (h.diff hx hp ha hk v hb hR (t := f t) ht hH).imp fun m hm => ?_
    change s.low _ _ (m • ((Z' x p (k*a) v b t).val - k • (Z' x p a v b t).val))
    rwa [p₀.val hx hp (mul_pos hk ha) hb, p₀.val hx hp ha hb]

end Clip

private def chorusKnobs : Knobs :=
  ⟨unaryCost, bridgeCost, summit, by decide,
    fun _ => lt_of_lt_of_le (by decide) (lyricCost_large _)⟩

open Light Slot Filter Pad ED
open Cap hiding Cost
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} {w : Widths} {z : ℕ}
variable {d : Type} [Fintype d] {χ : Chime K d} {m n : ℕ}
variable [Division] [TorsionData] [Quartic] [Package] [Code.Phases]
variable {W : World (Chart.little K) w χ.weight}

variable [ActorLaws] [RadAPI]
variable (h : Scene R W) (over : Overtone W) (cur : Current W)
variable (C : Carillon W z)
variable [W.B.Scalar] [SMulCommClass K0 W.E.R W.R]

include h over cur in
private theorem Scene.river_laws [NeZero m] (hm : 2 ≤ m) :
    (tinted R z (river W m)).Laws chorusKnobs (C.run m) := by
  refine ⟨(h.run_smooth over cur C m).toPlays, ?_, ?_⟩
  · rw [Carillon.run,dite_eq_left hm]
    intro ι _ p ortho x hx v g hg b gain a ha hak B A hB hBA hA t ht w hw low
    have low' := river_le W _ _ low
    change W.B.Gauge (bench (perch K x v b).1) _ _ at low'
    rw [(Floor.price ..).eq] at low'
    exact (C.car hm).independent ortho hx v hg ha hak hB hBA hA
      (t := t) ht hw low'
  · rw [Carillon.run,dite_eq_left hm]
    exact h.bridge_rule _ (h.shore_rule over cur C hm)

section
variable (R W)

private abbrev basin (z m : ℕ) [NeZero m] :=
  riser (clef W) (ribbonDye W) (W.B.ember W.E w) χ R z m

private abbrev paddle (m : ℕ) [NeZero m] : (clef W).scalar m →ₗ[W.E.R] dial W m :=
  W.B.includeX W.E w (.of (ZMod m)) 0

private abbrev lid (m : ℕ) := W.B.generated W.E (J m)

omit [Code.Phases] [ActorLaws] [RadAPI] [W.B.Scalar] [SMulCommClass K0 W.E.R W.R] in
private theorem basin_eq (z m : ℕ) [NeZero m] :
    basin R W z m =
      (tinted R z (river W m)).clip (paddle W m) (lid W m) := by
  unfold basin riser
  rw [← river_preimage W]
  exact pull_dais (lid W m) (X₀ := fun d => queue W m (bench d))
    (sm := fun A => {x | W.B.Bounded 0 A x.val}) (lo := river W m)
    (fun d => W.B.slot_le_generated W.E d) (paddle W m)

end

private abbrev Bud (R : Rates K) (C : Carillon W z)
    {m : ℕ} [NeZero m] (Z : (basin R W z m).Moves) :=
  (tinted R z (river W m)).Plant (paddle W m) (lid W m) (C.run m) Z

include h over

omit [W.B.Scalar] [SMulCommClass K0 W.E.R W.R] in
private theorem Scene.bud_red [NeZero m] [NeZero n] (e : m ∣ n)
    {Zm : (basin R W z m).Moves} (pm : Bud R C Zm)
    {Zn : (basin R W z n).Moves} (pn : Bud R C Zn) (x p a v b t) :
    (clef W).map (U := Coef.pair n) (V := Coef.pair m) (bellPair e)
      (Zn x p a v b t) =
    Zm x p a v b (((clef W).piano 0).red e t) := by
  by_cases good : Singing w z x ∧ χ.weight p = 1 ∧ 0 < a ∧ 1 ≤ b
  · obtain ⟨hx,hp,ha,hb⟩ := good
    apply Subtype.ext
    change spill W e (Zn x p a v b t).val = _
    rw [pn.val hx hp ha hb, pm.val hx hp ha hb]
    exact h.run_red over C e hx hp a v hb _
  · have zn : Zn x p a v b = 0 := pn.bad good
    have zm : Zm x p a v b = 0 := pm.bad good
    simp [zn,zm]

include cur

private theorem Scene.basin_one (z : ℕ) :
    ∃ Z : ∀ m [NeZero m], (basin R W z m).Moves,
      (w.b z = 1 → ∀ m [NeZero m], (basin R W z m).Smooth chorusKnobs.unary (Z m) ∧
        (2 ≤ m → (basin R W z m).Laws chorusKnobs (Z m))) ∧
      ∀ m n [NeZero m] [NeZero n] (e : m ∣ n) x p a v b t,
        (clef W).map (U := Coef.pair n) (V := Coef.pair m) (bellPair e)
          (Z n x p a v b t) =
        Z m x p a v b (((clef W).piano 0).red e t) := by
  by_cases hz : w.b z = 1
  swap
  · refine ⟨fun _ _ _ _ _ _ _ => 0, fun g => (hz g).elim, ?_⟩
    intros
    exact map_zero _
  obtain ⟨C⟩ := h.carillon hz
  have plant (m) [NeZero m] : ∃ Z : (basin R W z m).Moves, Bud R C Z :=
    Board.plant (E := W.E) (tinted R z (river W m)) (paddle W m) (lid W m)
      (fun D => W.B.slot_le_generated W.E D.1)
      (h.run_smooth over cur C m).toPlays
  choose Z p using plant
  refine ⟨Z, fun _ m _ => ?_, fun m n _ _ e =>
    h.bud_red over C e (p m) (p n)⟩
  rw [basin_eq]
  exact ⟨(p m).smooth (h.run_smooth over cur C m),
    fun hm => (p m).laws (h.river_laws over cur C hm)⟩

theorem Scene.sing :
    Nonempty (Hymn (clef W) (ribbonDye W) (W.B.ember W.E w) χ R) := by
  choose Z ok red using h.basin_one over cur
  exact ⟨⟨chorusKnobs, Z,
    fun hz m _ => (ok _ hz m).1,
    fun hz _ _ hm => (ok _ hz _).2 hm,
    fun z _ _ _ _ => red z _ _⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
