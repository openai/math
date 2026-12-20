module

public import OAI.NumberTheory.BSD.C08.Induce.API
public import OAI.NumberTheory.BSD.C08.Induce.Mesh
public import OAI.NumberTheory.BSD.C08.Induce.MeasureCross
public import OAI.NumberTheory.BSD.C08.Cross
public import OAI.NumberTheory.BSD.C08.Core.API
public import OAI.NumberTheory.BSD.C08.Scale.API
public import OAI.NumberTheory.BSD.C08.Scale.Gamma
public import OAI.NumberTheory.BSD.C08.Diag.API
public import OAI.NumberTheory.BSD.C07.Profile.API
public import OAI.NumberTheory.BSD.Cat.Grid.RectStage
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.C04.RF.Strong
import OAI.NumberTheory.BSD.C07.Profile.Price
import OAI.NumberTheory.BSD.Prob.Degree.Limits
import OAI.NumberTheory.BSD.Prob.Label.Basic

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace OAI.NumberTheory.BSD.Induce
open AC

public class Gates : Prop where
  core : CoreAPI
  kernelCross : KernelCrossAPI
  masksKernel : MasksKernel
  generic : Masks.GenericAPI
  interp : Masks.InterpolationAPI
  gamma : GammaTheory
  gammaLaws : GammaLaws
  diag : DiagTheory
  scale : ScaleAPI
  sharp : SharpAPI
  slot : SlotAPI
  stable : StableAPI
  bag : BagAPI

namespace Gates
attribute [scoped instance]
  core kernelCross masksKernel generic interp
  gamma gammaLaws diag scale sharp slot stable bag
end Gates

open scoped Gates

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {x : RDiag A pr} {G : PhaseGroup}
  {M : Masks x G} {R : Rot V G}

public structure Ready (M : Masks x G) (R : Rot V G) : Prop where
  masks : M.Good R
  full : x.Full V

namespace Ready
variable [Gates] [A.Ambient] [R.Rich]
  {C : A.Bundle} {X Y : C.Cut}
  {B : Box} {K : SlotKey G} {P Q : Profile G}
  (d : Ready M R)
include d

-- For a uniform context of hypotheses in the induction proof.
set_option linter.unusedSectionVars false

public theorem tinyTape (hr : x.rho = 0) (w : ℝ) (X Y : (x.tape w ⊗ᵦ C).Cut) :
    X = Y := by
  have e : (x.tape w ⊗ᵦ C).rank = 0 := by
    rw [Bundle.rank_tens, d.full.tape_rank, hr, zero_mul, zero_mul]
  have l := (len_eq_zero.mp e).le
  exact le_antisymm (le_top.trans (l.trans bot_le)) (le_top.trans (l.trans bot_le))

public theorem auxPre (hy : R.Code C Y) : (x.rten C).Pre V :=
  d.full.toPre.rten hy.neutral

variable (hy : R.Code C Y)
include hy

public theorem tape_clear (w : ℝ) :
    (x.tape w ⊗ᵦ C).Clear (M.tapeLift R w C Y) := by
  rcases x.rho_nonneg.eq_or_lt with hr | hr
  · rw [d.tinyTape hr.symm w (M.tapeLift R w C Y) ⊥]
    exact ⟨(d.auxPre hy).tape_neutral w, Bundle.deg_bot _⟩
  rw [M.tapeLift_def]
  exact (d.masks.kernel hr).clear_Γ w hy.core

public theorem tape_rad (p : pr) {a b : ℝ} (h : a ≤ b) :
    ((x.rten C).trad p h).fiber.comap (M.tapeLift R b C Y) = M.tapeLift R a C Y := by
  rcases x.rho_nonneg.eq_or_lt with hr | hr
  · exact d.tinyTape hr.symm a _ _
  have g := d.masks.kernel hr
  rw [M.tapeLift_def, M.tapeLift_def]
  exact (g.Γ_eq_comap_tape g _
    ⟨1, zero_lt_one, fun P _ _ => (d.masks.tape.comap_trad p h P).symm⟩ hy.core).symm

public theorem growing (B : Box) :
    ((x.rten C).slotRad B).Growing (M.played R B C Y) where
  exists_prime := V.exists_prime
  law := (d.auxPre hy).slot_law B
  bij p _ _ h := ((d.auxPre hy).sharp B p h).bijective
  grows p {a b} h := by
    change ((x.rten C).srad B p h).fiber.map _ ≤ _
    unfold Masks.played
    rw [← Obj.Hom.comp_map, ← Bundle.Hom.comp_fiber, ← (d.auxPre hy).eval_rad,
      Bundle.Hom.comp_fiber, Obj.Hom.comp_map]
    exact Obj.Hom.map_mono _ ((Obj.Hom.gc _ _ _).mpr (d.tape_rad hy p h).ge)

public theorem rad (B : Box) (p : pr) {a b : ℝ} (h : a ≤ b) :
    ((x.rten C).srad B p h).fiber.map (M.hat R B a C Y) = M.hat R B b C Y := by
  rw [M.hat_def, M.hat_def]
  exact (d.growing hy B).rad p h

public theorem res {D : Box} (h : D ≤ B) (w : ℝ) :
    ((x.rten C).res h w).fiber.map (M.hat R B w C Y) = M.hat R D w C Y := by
  rw [M.hat_def, M.hat_def]
  exact (d.growing hy B).natural_map (d.growing hy D) ((x.rten C).res h)
    ((d.auxPre hy).res_rad h) (fun v => by
      unfold Masks.played
      rw [← Obj.Hom.comp_map, ← Bundle.Hom.comp_fiber, (d.auxPre hy).res_eval]) w

public theorem natural {a b} (e : REdge pr a b) :
    ((x.rten C).map e).fiber.map (M.liftRF R C Y a) ≤ M.liftRF R C Y b := by
  cases e with
  | rad row e =>
    cases row with
    | none => exact (Obj.Hom.gc _ _ _).mpr (d.tape_rad hy e.p e.le).ge
    | some B => exact (d.rad hy B e.p e.le).le
  | res h w => exact (d.res hy h w).le
  | eval B w =>
    change M.played R B C Y w ≤ M.hat ..
    rw [M.hat_def]
    exact (d.growing hy B).le_envelope w

/-! ### Ranks -/

public theorem tape_length (w : ℝ) :
    len (M.tapeLift R w C Y) = x.rho * C.D.callOn Y (-w) := by
  rcases x.rho_nonneg.eq_or_lt with hr | hr
  · rw [← hr, zero_mul]
    exact len_eq_zero.mpr (d.tinyTape hr.symm w _ _)
  rw [M.tapeLift_def]
  exact (d.masks.kernel hr).len_Γ w hy.core

public theorem masked (w : ℝ) (P : Profile G) :
    len (M.tapeLift R w C Y ⊓ (M.tapeKer w P ⊗ₛ ⊤)) =
      x.rho * C.D.callOn Y (-(w - P.mass)) := by
  rcases x.rho_nonneg.eq_or_lt with hr | hr
  · rw [← hr, zero_mul]
    exact len_eq_zero.mpr (d.tinyTape hr.symm w _ _)
  rw [M.tapeLift_def]
  exact (d.masks.kernel hr).len_mask_Γ w hy.core P

omit hy in
public theorem evalKer (C : A.Bundle) (w : ℝ) (hp : P ≤ B.profile G) :
    ((x.rten C).eval B w).fiber.comap (M.slotKer B w P ⊗ₛ ⊤) = M.tapeKer w P ⊗ₛ ⊤ := by
  rw [d.masks.tape.tapeKer_one_box w hp]
  exact Obj.Hom.comap_tens_top_of_flat _ _ C.fiber.flat

theorem projected (w : ℝ) (hp : P ≤ B.profile G) :
    gap (M.played R B C Y w) (M.slotKer B w P ⊗ₛ ⊤) =
      x.rho * (C.D.callOn Y (-w) - C.D.callOn Y (-(w - P.mass))) := by
  rw [Masks.played, Obj.Hom.gap_map, d.evalKer C w hp, gap_eq, d.masked hy, d.tape_length hy,
    mul_sub]

public theorem eval_length (B : Box) (w : ℝ) :
    len (M.played R B C Y w) =
      x.rho * (C.D.callOn Y (-w) - C.D.callOn Y (-(w - B.m))) := by
  rw [← Box.mass_profile B G, ← d.projected hy w le_rfl,
    d.masks.slot.slotKer_box, Obj.Cut.bot_tens, gap_eq, inf_bot_eq, len_bot, sub_zero]

public theorem call_limit (m : ℝ) :
    Tendsto (fun w => C.D.callOn Y (-(w - m)) - w * len Y)
      atTop (𝓝 (C.price Y - m * len Y)) := by
  have t : Tendsto (fun w => -(w - m)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right atTop (-m) tendsto_id)
  have e := ((C.closed_D.tendsto_putOn hy.good).comp t).add_const (C.D.d Y - m * len Y)
  rw [zero_add] at e
  refine e.congr (fun w => ?_)
  rw [Function.comp_apply, Degree.putOn_eq]
  ring

public theorem call_limit₀ :
    Tendsto (fun w => C.D.callOn Y (-w) - w * len Y) atTop (𝓝 (C.price Y)) := by
  simpa only [zero_mul, sub_zero] using d.call_limit hy 0

omit hy in
theorem radKer (C : A.Bundle) (B : Box) (p : pr) {a b : ℝ} (h : a ≤ b) (P : Profile G) :
    ((x.rten C).srad B p h).fiber.comap (M.slotKer B b P ⊗ₛ ⊤) = M.slotKer B a P ⊗ₛ ⊤ := by
  rw [← d.masks.slot.comap_srad B p h P]
  exact Obj.Hom.comap_tens_top_of_flat _ _ C.fiber.flat

theorem projected_limit (hp : P ≤ B.profile G) (w : ℝ) :
    gap (M.hat R B w C Y) (M.slotKer B w P ⊗ₛ ⊤) = x.rho * P.mass * len Y := by
  obtain ⟨p⟩ := V.exists_prime
  have t := ((d.call_limit₀ hy).sub (d.call_limit hy P.mass)).const_mul x.rho
  rw [sub_sub_cancel, ← mul_assoc] at t
  rw [M.hat_def]
  have g := d.growing hy B
  refine tendsto_nhds_unique_of_eventuallyEq
    ((g.tendsto_earlier p w).gap tendsto_const_nhds) t ?_
  filter_upwards [eventually_ge_atTop w] with b hb
  rw [sub_sub_sub_cancel_right, ← d.projected hy b hp, ← g.map_earlier p hb, Obj.Hom.gap_map,
    d.radKer C B p hb]

public theorem length (B : Box) (w : ℝ) :
    len (M.hat R B w C Y) = (x.slot B w).rank * len Y := by
  rw [d.full.slot_rank, ← Box.mass_profile B G, ← d.projected_limit hy le_rfl w,
    d.masks.slot.slotKer_box, Obj.Cut.bot_tens, gap_eq, inf_bot_eq, len_bot, sub_zero]

omit hy in
public theorem colen (w : ℝ) (hp : P ≤ B.profile G) :
    (x.slot B w).rank - len (M.slotKer B w P) = x.rho * P.mass :=
  (d.masks.slot.colen_slotKer w hp).trans (d.masks.rho_mul_mass P)

public theorem balanced (w : ℝ) (hp : P ≤ B.profile G) :
    len (M.hat R B w C Y ⊓ (M.slotKer B w P ⊗ₛ ⊤)) = len (M.slotKer B w P) * len Y := by
  have e := d.projected_limit hy hp w
  rw [gap_eq, d.length hy, ← d.colen w hp, sub_mul] at e
  exact sub_right_injective e

omit d hy in
theorem leak_map {L N S : A.G.Obj} (f : L ⟶ₒ N) {X : (L ⊗ₒ S).Cut}
    {X' : (N ⊗ₒ S).Cut} (e : (f ⊗ₕ S.id).map X = X')
    {a b : L.Cut} {a' b' : N.Cut} (ea : f.comap a' = a) (eb : f.comap b' = b)
    (z : S.Cut) :
    gap (X ⊓ (b ⊗ₛ ⊤)) (a.cross z) = gap (X' ⊓ (b' ⊗ₛ ⊤)) (a'.cross z) := by
  rw [← e, ← Obj.Hom.map_inf_comap, Obj.Hom.gap_map,
    Obj.Hom.comap_tens_top_of_flat _ _ S.flat, Obj.Hom.comap_cross, Obj.Hom.id_comap, ea, eb]

theorem transfer (w : ℝ) (hp : P ≤ B.profile G) (hq : Q ≤ B.profile G)
    (Z : C.Cut) (e : ℝ) (h : ∀ b,
      gap (M.tapeLift R b C Y ⊓ (M.tapeKer b P ⊗ₛ ⊤)) ((M.tapeKer b Q).cross Z) ≤ e) :
    gap (M.hat R B w C Y ⊓ (M.slotKer B w P ⊗ₛ ⊤)) ((M.slotKer B w Q).cross Z) ≤ e := by
  obtain ⟨p⟩ := V.exists_prime
  rw [M.hat_def]
  have g := d.growing hy B
  apply le_of_tendsto (((g.tendsto_earlier p w).inf_nhds tendsto_const_nhds).gap tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop w] with b hb
  have m (U) := d.masks.slot.comap_srad B p hb U
  rw [leak_map (x.srad B p hb).fiber (g.map_earlier p hb) (m Q) (m P)]
  exact (leak_map (x.eval B b).fiber (X := M.tapeLift R b C Y) rfl
    (d.masks.tape.tapeKer_one_box b hq).symm (d.masks.tape.tapeKer_one_box b hp).symm Z).symm.trans_le
      (h b)

theorem leak {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {B : Box} (w : ℝ) {P Q : Profile G}, P ≤ Q → Q ≤ B.profile G →
      ∀ {z}, (Q - P).Thin z δ →
        gap (M.hat R B w C Y ⊓ (M.slotKer B w P ⊗ₛ ⊤))
            ((M.slotKer B w Q).cross (R.tr C Y z)) ≤
          ε * (len (M.slotKer B w P) - len (M.slotKer B w Q)) := by
  obtain ⟨δ, hδ, h⟩ := hy.core.leak_mask ε hε
  refine ⟨δ, hδ, ?_⟩
  intro B w P Q le hq z thin
  have hp := le.trans hq
  have e : x.rho * (Q.mass - P.mass) = len (M.slotKer B w P) - len (M.slotKer B w Q) := by
    rw [mul_sub, ← d.colen w hp, ← d.colen w hq, sub_sub_sub_cancel_left]
  rw [← e, mul_comm ε]
  refine d.transfer hy w hp hq _ _ (fun b => ?_)
  rcases x.rho_nonneg.eq_or_lt with hr | hr
  · rw [gap_of_le (d.tinyTape hr.symm b _ _).le, ← hr, zero_mul, zero_mul]
  rw [M.tapeLift_def]
  exact h (d.masks.kernel hr) b le thin

public theorem meshLeak (B : Box) (w : ℝ) :
    M.MeshLeak B w (Obj.rect _ _) (R.tr C Y) (M.hat R B w C Y) := by
  intro ε he
  obtain ⟨δ, hδ, h⟩ := d.leak hy he
  exact ⟨δ, hδ, fun step => h w step.le step.hi step.thin⟩

omit hy in
public theorem mesh (B : Box) : M.Mesh B := by
  rcases x.rho_nonneg.eq_or_lt with hr | hr
  · exact d.masks.mesh_of_zero hr.symm
  have g := d.masks.price hr
  intro w δ hd r
  exact d.masks.mesh_of_cost (d.masks.kernel hr).cost_good (g.regular_box hr B)
    (fun _ _ => g.slotGood B) hd (r := r)

public theorem rank_le (B : Box) (w : ℝ) (U : (x.slot B w).Cut) :
    len (M.hat R B w C Y ⊓ (U ⊗ₛ ⊤)) ≤ len U * len Y :=
  Masks.Mesh.rank_le d.masks.toBase (d.mesh B) (d.meshLeak hy B w) hy.core.len_tr U

public theorem narrow (ε : ℝ) (he : 0 < ε) :
    ∃ δ > 0, Narrow M C (fun B w => M.hat R B w C Y) (len Y) ε δ := by
  obtain ⟨δ, hd, h⟩ := d.leak hy he
  refine ⟨δ, hd, fun B low w z F ball hF =>
    ⟨_, (hy.tr z).good, hy.core.len_tr z, ?_⟩⟩
  let P := (B.profile G).cut Fᶜ
  have hp : P ≤ B.profile G := Profile.cut_le _ _
  have thin : (B.profile G - P).Thin z δ := by
    constructor
    · rw [Profile.height_le]
      intro t
      rw [Profile.sub_apply]
      refine max_le ((sub_le_self _ (P.nonneg t)).trans (((B.profile G).le_height t).trans ?_)) hd.le
      rwa [Box.height_profile]
    · intro t pos
      apply le_of_lt
      apply ball
      by_contra hn
      rw [Profile.sub_apply, Profile.cut_apply _ _ hF.compl, Set.indicator_of_mem
        (show t ∈ Fᶜ from hn), sub_self, max_self] at pos
      exact lt_irrefl _ pos
  have s : M.slotKer B w P = M.part B w F := by
    rw [d.masks.slot.slotKer_mask B w hF.compl, Masks.mask, Label.cell_compl _ hF]
    rfl
  have l := h w hp le_rfl thin
  rw [d.masks.slot.slotKer_box, Obj.Cut.bot_cross, len_bot, sub_zero,
    gap_eq, d.balanced hy w hp, inf_assoc, ← Obj.Cut.tens_eq_inf, s] at l
  rwa [gap_eq, Obj.Cut.len_tens, hy.core.len_tr, inf_comm]

end Ready
end OAI.NumberTheory.BSD.Induce
