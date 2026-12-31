module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.LyricRule
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.LyricSolve
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.LyricAll

/-!
# Bridge estimate for the concrete Y moves

Final part of finite Y.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Light Slot Filter Pad ED
open Cap hiding Cost
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} {w : Widths} {z : ℕ}
variable {d : Type} [Fintype d] {χ : Chime K d} {M : ℕ}
variable [Division] [TorsionData] [Quartic] [Package] [Code.Phases] [ActorLaws]
variable {W : World (Chart.little K) w χ.weight}

omit [ActorLaws] in
private theorem lyric_box [NeZero M] (h : Scene R W) (s : Seat R w z) (base : Floor s.D)
    {A} {a : Pulse W.B (J M)} {low : Tint W M} (solve : s.Remit low A a) :
    let B := podium R W z M
    ∃ c ∈ B.W s.box, c ∈ low s.box.1 A ∧
      a-c ∈ (B.ker s.e s.x s.y s.box ⊔
        B.W (s.box - s.h • tack K s.x s.v) : Submodule W.E.R _) := by
  have box : Floor s.box := (base.add (.toll ..)).add (.toll ..)
  have read := (h.flick_lit (M := M) s.xy).read s.gently s.box
    (lineout R W M s.x s.y s.e s.box)
  have rr := read.mp le_rfl
  dsimp only
  rw [podium_wire _ _ _ _ box,
    podium_wire _ _ _ _ (box.sub (.toll ..)),← poi_badge]
  obtain ⟨c,hc,low,ok⟩ := solve box
  have sub : lineout R W M s.x s.y s.e s.box ≤
      (podium R W z M).ker s.e s.x s.y s.box := by
    refine le_inf ?_ (le_iInf fun x => le_iInf fun y => le_iInf fun rd => ?_)
    · dsimp only
      rw [box.eq]
      exact rr.1
    · change _ ≤ queue W M (bench (s.box - poi s.x x).1) ⊔
        queue W M (bench (s.box - poi s.y y).1)

      rw [(box.sub (.poi_only ..)).eq,(box.sub (.poi_only ..)).eq]
      exact rr.2 _ _ rd
  exact ⟨c,hc,low,SetLike.le_def.mp (sup_le_sup_right sub _) ok⟩

omit [Division] [TorsionData] [Quartic] [Package] [Code.Phases] [ActorLaws]
  [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private theorem open_pair {x y} (hx : w.b x = 1) (hy : w.b y = 1) (xy : x ≠ y) {τ}
    {P Q : Pole K} (hP : τ < 1 + Pole.width P) (hQ : τ < 1 + Pole.width Q) :
    OpenXY w x y τ (poi x P + poi y Q) := by
  unfold OpenXY spanAt
  simp only [Chart.wide,map_add,Chart.gw_poi]
  simp [xy,xy.symm,hx,hy]
  exact ⟨hP,hQ⟩

variable [RadAPI]

theorem Scene.bridge_rule [NeZero M] (h : Scene R W) (car : Carol W M z)
    {low : Tint W M} (rule : LyricRule R low car)
    (ι : Type) [Fintype ι] :
    (tinted R z low).Bridges ι (bridgeCost (Fintype.card ι)) car.Z := by
  intro x y hx hy xy e τ fair p hp q hq b c f r hr fb fc ff a _ u hu fit
    P Q P₀ Q₀ hP hQ S i j cov T hT l hl H hH
  let L : Rail R w z :=
    { x := x, y := y, hx := hx, hy := hy, xy := xy
      e := e, τ := τ, fair := fair
      D := poi x P + poi y Q
      deck := (Decked.x_only P).add (.y_only Q)
      nn := add_nonneg (poi_nonneg.mpr P₀) (poi_nonneg.mpr Q₀)
      wide := open_pair hx.2 hy.2 xy hP hQ }
  have base : Floor L.D := (Floor.poi_only ..).add (.poi_only ..)
  let ro : Roster ι χ.weight := ⟨p,q,hp,hq,a,b,c,f,r,hr,fb,fc,ff⟩
  let s (v : ↥S) : Seat R w z :=
    { L with
      v := v, h := i v, k := j v
      hh := (cov _ v.property).1
      hk := (cov _ v.property).2.1
      cover := by
        rw [← coin_badge,← coin_badge]
        exact (cov _ v.property).2.2 }
  have pay := h.lyric_all ro L car rule hu fit hT hH (l := l) hl s (fun _ => rfl)

  have sum : (∑ v, (s v).h) = ∑ v ∈ S, i v := S.sum_attach i
  rw [sum] at pay
  intro D
  refine pay.imp ?_
  rintro m ⟨g,mem,ok⟩
  refine ⟨g,?_,fun v hv => ?_⟩
  · change g ∈ (podium R W z M).W D
    rwa [podium_wire _ _ _ _ (show Floor D from base)]
  · exact lyric_box h (s ⟨v,hv⟩) base (ok _)

theorem Scene.span [W.B.Scalar] [SMulCommClass K0 W.E.R W.R] (h : Scene R W) : Span R W := by
  refine ⟨bridgeCost, fun n => lt_of_lt_of_le (by decide) (lyricCost_large _), ?_⟩
  intro M z _ car
  exact h.bridge_rule car (h.rule car)

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
