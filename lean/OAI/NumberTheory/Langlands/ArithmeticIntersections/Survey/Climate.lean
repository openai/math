module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Plot.Pilot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Takeoff
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Api
public import OAI.NumberTheory.Langlands.Search.Input
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench.Marker
import OAI.NumberTheory.Langlands.Search.Clear

/-!
# Paying through all axes
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey
open First Pave Bench Search _root_.Filter

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T} {F : GField}
    {m : o.Axes} {W : o.Width} {g : ℕ} (P : Survey M F m W g)

local notation "w" => W.w * (F.d : ℝ)
local notation "D" => fuel g

variable {S : (fuel g).Ω → Type} [∀ i, CompleteLattice (S i)] [∀ i, Ranked (S i)]
    (H : ∀ i : (fuel g).Ω, Score (P i.2).L → Score (S i))
    (h : ∀ i, S i → EReal)

@[expose] public def rack (i : (fuel g).Ω) := (P i.2).tray ((D).cfg i)

/-- Stagewise information we need for locating the search cut. -/
public structure Climate : Prop where
  valid : P.Valid
  motor : ∀ᶠ (i : (D).Ω) in (D).W.f, M.Motor ((D).cfg i).Λ (H i) (h i)
  lift : ∀ᶠ (i : (D).Ω) in (D).W.f, IsGLift ((D).cfg i).Λ (H i)
  tuple : ∀ᶠ (i : (D).Ω) in (D).W.f, ∀ k : ℕ, ExtendsLift ((D).cfg i).Λ (H i) (2 ^ k)
  budget : ∀ᶠ (i : (D).Ω) in (D).W.f, IsBudget (h i)

@[expose] public def Shape (c : F.G) (d : Block) (r : Fin g → ℝ)
    (f : ∀ n, Score (P n).L) : Prop :=
  ∀ᶠ n in UFrame.omega.f, ∃ s, f n = (P n).simplex c d s r

namespace Climate

variable {P H h} (t : P.Climate H h)
include t

public lemma pos : 0 < w :=
  let ⟨_,hp⟩ := t.valid.plot.exists
  (hp.bench 1).pos

public lemma width : 0 < W.w :=
  pos_of_mul_pos_left t.pos (Nat.cast_nonneg _)

variable [Theory]

public lemma seasons :
    ∀ᶠ (i : (D).Ω) in (D).W.f, (P i.2).Season ((D).cfg i) (H i) (h i) := by
  filter_upwards [(D).snd.tendsto.eventually t.valid.plot, t.valid.budget,
    t.motor, t.budget, tiny g t.pos] with i hp hc hm hb ht
  exact ⟨(hp.bench 1).season ht hm.rank,hp,hm,hb,hc⟩

public lemma pilots {V : Ax g → ℝ} (hv : ∀ j, 0 < V j) {r} (hr : 0 < r) :
    ∀ᶠ (i : (D).Ω) in (D).W.f, (P i.2).Pilot ((D).cfg i) (H i) (h i) r V := by
  filter_upwards [t.seasons, fine g hr hv, t.valid.extra V r hv hr] with i hs hf he
  exact ⟨hs,hf,he⟩

variable [PNT.Chebotarev]

public lemma witness {c d l f} (hd : d.Good w) (hl : 0 ≤ l)
    (hs : P.Shape c d l f)
    {V : Ax g → ℝ} (hv : ∀ j, 0 < V j) (hl' : l ≤ slope V)
    (hv' : V 0 = d.h / F.d * (1 - Real.exp (-d.ℓ)) / W.w) :
    Witness (L := fun n => (P n).L) D H h P.rack f V := by
  refine ⟨hv, fun r hr => ?_⟩
  filter_upwards [t.pilots hv hr,
    (D).flightClear t.width zero_lt_one zero_lt_one hd.ℓ_pos (d.h / F.d) hr,
    (indices g).eventually (((tendsto_const_nhds (x := 1)).div_atTop Z_large).eventually
      (ge_mem_nhds hd.h_pos)), (D).snd.tendsto.eventually hs]
      with i ht hc hn hs
  obtain ⟨s,hs⟩ := hs
  rw [show f i.2 = _ from hs]
  exact (ht.flight c hd s hl hl' hv' hn).route hc

end Climate
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey
