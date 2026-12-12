module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Order.Spacing
public import OAI.AlgebraicGeometry.ZilberPink.Jet.Order.BinaryCost

/-!
# OrderBound: measure one slot
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet.OrderBound

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Nonstandard Availability Grid ValuedLattice Matrix
variable [M : World] [Arith M] [BandRules M]

variable {T W E Q : Type}
    [Fintype T] [DecidableEq T] [FrameIx T]
    [Fintype W] [DecidableEq W] [FrameIx W]
    [Fintype E] [DecidableEq E] [FrameIx E]
    [Fintype Q] [DecidableEq Q] [FrameIx Q]
variable {R : Type} [Fintype R] [FrameIx R]

variable {k β θ : ★ ℝ}
    {v L n r : ℕ} {N : ℕ → ℕ} {b : ValuedLattice (sLog k)} {J K : Band}
    {valve : Matrix (W ⊕ E) T (★ ℤ)} {p : Matrix W Unit (★ ℤ)}
    {d : Measure k β v N b} {X : Case T}

/-- One slot in Betti frame. -/
structure Slot (L n r : ℕ) (θ : ★ ℝ) (R : Type) [Fintype R]
    (J K : Band) (d : Measure k β v N b) (X : Case T)
    (valve : Matrix (W ⊕ E) T (★ ℤ)) (p : Matrix W Unit (★ ℤ)) : Prop where
  profile : Profile k L n X
  stage : Stage k (N (budget L n)) J K
  glass : FlagMaps k L n r R X.F valve p
  awake : 1/2 ≤ β
  pos : 0 ≤ θ
  burn : θ ≤ d.η

omit [BandRules M] in
theorem awake (g : Huge k) (a : 1/2 ≤ β) : BoundLE (Soft k) (Poly (swell k β)) :=
  fun _ _ ⟨n,h⟩ => ⟨n,h.trans (pow_le_pow_left₀ (RealAPI.exp_pos _).le
    (RealAPI.exp_le_exp.mpr (RealAPI.rpow_le_rpow_of_exponent_le g.one_le a)) _)⟩

/-- Visible measurement: quotient by forgetting controller (and
subtracting it tensored with the invariant companion), then
restricting test part to zero. -/
def vision {ρ : ★ ℝ} {b : ValuedLattice ρ} (valve : Matrix (W ⊕ E) T (★ ℤ))
    (x : b.Obj (J.line T)) : b.Obj (J.line W) :=
  pull (J.zMap (matInl W E (★ ℤ))) (push (J.zMap valve) x)

variable (s : Slot L n r θ R J K d X valve p)

include s in
omit [DecidableEq E] in
theorem Slot.lower :
    2 * (J.right (sLog k) - 3*L + θ*n) ≤
     size (pull (J.zMap p) (vision valve (d.run J X))) := by
  have : Giant k := ⟨d.huge⟩
  classical
  obtain ⟨lift,B,prod,b₁,cl,cb,hit⟩ := s.glass.lower
  let Y := tint k L n (-L) B.mulVecLin.range
  let Z := tint k L n (-L) (⊤ : Spot Unit)
  have level : |-(L : ℤ)| ≤ L := by simp
  have lo : Arr (J.zMap lift) (d.run J Y) (d.run J X) :=
    d.arr s.stage.1.1 (tint_costs level).good s.profile.costs.good <|
      tint_lower s.profile cl (by rintro _ ⟨x,rfl⟩; exact hit x)
  have onto : push (J.zMap (matFst Unit R (★ ℤ))) (d.run J Y) = d.run J Z :=
    d.onto s.stage.1 (tint_costs level) (tint_costs level) <|
      tint_onto b₁ (cb.relax (OrderBound.awake d.huge s.awake))
  refine le_trans (b := size (d.run J Z)) ?_ ?_
  · unfold Z
    rw [d.size s.stage.1 (tint_costs level), tint_score, finrank_top,
      Module.finrank_fintype_fun_eq_card]
    have e : (0 : ★ ℝ) ≤ L := by positivity
    simp
    linarith only [mul_nonneg (s.pos.trans s.burn) e,
      mul_le_mul_of_nonneg_right s.burn (show (0 : ★ ℝ) ≤ n by positivity)]
  · apply size_mono
    rw [← onto,vision, ← pull_comp,le_pull, push_arr,
      ← Band.zMap_mul, ← Band.zMap_mul, ← prod,Band.zMap_mul]
    exact (arr_push ..).comp lo

include s in
omit [FrameIx R] in
private theorem upper_aux [Giant k] :
    ∃ S : Spot W, Module.finrank (★ ℂ) S ≤ r ∧
      vision valve (d.run J X) ≤ d.run J (tint k L n L S) := by
  obtain ⟨ret,e,c,u⟩ := s.glass.upper
  let S := (X.F (L+1)).map (ret * valve.map zComplex).mulVecLin
  refine ⟨S,u,?_⟩
  have level : |(L : ℤ)| ≤ L := by simp
  rw [← d.into s.stage.1 (tint_costs level) (tint_costs level)
    (tint_into e (c.relax (OrderBound.awake d.huge s.awake)))]
  refine pull_mono _ ((d.arr s.stage.1.1 s.profile.costs.good
    (tint_costs level).good (tint_upper s.profile s.glass.cost ?_)).push_le)
  intro x hx
  exact Submodule.mem_comap.mpr ⟨x,hx,by rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec]⟩

abbrev stone := algebraMap (★ ℤ) (★ ℤ_[2])

def Minor (k : ★ ℝ) (J K : Band) (A : Matrix W Q (★ ℤ_[2])) : Prop :=
  ∃ cut : Matrix Q W (★ ℤ),
    MaxEntry (Subpower k) (cut.map zReal) ∧
    Reaches K (J.pMap (cut.map stone * A))

include s in
omit [FrameIx R] in
theorem Slot.upper {A : Matrix W Q (★ ℤ_[2])} (m : Minor k J K A) :
    size (pull (J.pMap A) (vision valve (d.run J X))) ≤
    2 * ((J.right (sLog k) + 3*L) * Fintype.card Q + n*r) := by
  have : Giant k := ⟨d.huge⟩
  obtain ⟨cut,c,hot⟩ := m
  obtain ⟨S,u,h⟩ := upper_aux s
  let U := S.map (cut.map zComplex).mulVecLin
  have u' : Module.finrank (★ ℂ) U ≤ r := le_trans (Submodule.finrank_map_le ..) u
  have level : |(L : ℤ)| ≤ L := by simp
  have seen : pull (J.pMap A) (vision valve (d.run J X)) ≤
      pull (J.pMap (cut.map stone * A)) (d.run J (tint k L n L U)) := by
    rw [Band.pMap_mul,pull_comp,Band.pMap_int]
    refine pull_mono _ (le_trans h (d.arr s.stage.1.1 (tint_costs level).good (tint_costs level).good
      (tint_carries (T := U) (S := S) c (fun x hx => ⟨x,hx,rfl⟩))).le_pull)
  refine (size_mono seen).trans ?_
  dsimp only
  rw [hotPull d s.stage (tint_costs level) hot,d.size s.stage.1 (tint_costs level),tint_score]
  have last : d.η * n * (Module.finrank (★ ℂ) U : ★ ℝ) ≤ n * r := by
    nth_rw 2 [← one_mul (n : ★ ℝ)]
    gcongr
    exact d.η_hi
  push_cast
  linarith only [last]

end OAI.AlgebraicGeometry.ZilberPink.Jet.OrderBound
