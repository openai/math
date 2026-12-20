module

public import OAI.NumberTheory.BSD.C07.Profile.Masks

@[expose] public section
noncomputable section

open MeasureTheory OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace OAI.NumberTheory.BSD.Masks
open AC

variable {A : AC} {pr : Set Nat.Primes} {x : RDiag A pr} {G : PhaseGroup}
variable (M : Masks x G)

structure SlotResults : Prop where
  /- masks -/
  label_mass (B : Box) (w : ℝ) :
    (M.label B w).mass = ENNReal.ofReal x.rho • M.law.project (B.profile G)
  part_zone (B : Box) (w : ℝ) :
    M.part B w (B.band.zone G) = ⊤
  mask_zone (B : Box) (w : ℝ) :
    M.mask B w (B.band.zone G) = ⊥
  comap_res_mask {B C : Box} (h : C ≤ B) (w : ℝ) (F : Set (Z G)) :
    (x.res h w).fiber.comap (M.mask C w F) = M.mask B w F ⊔ (x.res h w).fiber.ker
  /- slot kernels -/
  slotKer_anti (B : Box) (w : ℝ) : Antitone (M.slotKer B w)
  slotKer_zero (B : Box) (w : ℝ) : M.slotKer B w 0 = ⊤
  slotKer_sup (B : Box) (w : ℝ) (P Q : Profile G) :
    M.slotKer B w (P ⊔ Q) = M.slotKer B w P ⊓ M.slotKer B w Q
  slotKer_inf (B : Box) (w : ℝ) (P Q : Profile G) :
    M.slotKer B w (P ⊓ Q) = M.slotKer B w P ⊔ M.slotKer B w Q
  preserves_slotKer (B : Box) (w : ℝ) (P : Profile G) :
    (M.label B w).Preserves (M.slotKer B w P)
  slotKer_box (B : Box) (w : ℝ) : M.slotKer B w (B.profile G) = ⊥
  slotKer_mask (B : Box) (w : ℝ) {F : Set (Z G)} (hF : MeasurableSet F) :
    M.slotKer B w ((B.profile G).cut F) = M.mask B w F
  slotKer_cut (B : Box) (w : ℝ) (P : Profile G) {F : Set (Z G)} (hF : MeasurableSet F) :
    M.slotKer B w (P.cut F) = M.slotKer B w P ⊔ M.mask B w F
  local_slotKer (B : Box) (w : ℝ) {F : Set (Z G)} (hF : MeasurableSet F)
      {P Q : Profile G} (h : ∀ z ∈ F, P z ≤ Q z) :
    M.slotKer B w Q ⊓ M.part B w F ≤ M.slotKer B w P
  colen_slotKer {B : Box} (w : ℝ) {P : Profile G} (hP : P ≤ B.profile G) :
    (x.slot B w).rank - len (M.slotKer B w P) = x.rho * M.law.mass P
  colen_slotKer_part {B : Box} (w : ℝ) {P : Profile G} (hP : P ≤ B.profile G)
      {F : Set (Z G)} (hF : MeasurableSet F) :
    len (M.part B w F) - len (M.slotKer B w P ⊓ M.part B w F) =
      x.rho * (M.law.project P).real F
  dist_slotKer {B : Box} (w : ℝ) {P Q : Profile G}
      (hP : P ≤ B.profile G) (hQ : Q ≤ B.profile G) :
    dist (M.slotKer B w P) (M.slotKer B w Q) =
      x.rho * (M.law.mass (P ⊔ Q) - M.law.mass (P ⊓ Q))
  /- restrictions and width -/
  comap_res {B C : Box} (h : C ≤ B) (w : ℝ) (P : Profile G) :
    (x.res h w).fiber.comap (M.slotKer C w P) =
      M.slotKer B w (P ⊓ C.profile G)
  map_res {B C : Box} (h : C ≤ B) (w : ℝ) (P : Profile G) :
    (x.res h w).fiber.map (M.slotKer B w P) = M.slotKer C w P
  ker_res_zone {B C : Box} (h : C ≤ B) (he : C.h = B.h) (w : ℝ) :
    (x.res h w).fiber.ker = M.mask B w (C.band.zone G)
  len_map_res_zone {B C : Box} (h : C ≤ B) (he : C.h = B.h) {w : ℝ}
      {U : (x.slot B w).Cut} (hU : (M.label B w).Preserves U) :
    len ((x.res h w).fiber.map U) = len (U ⊓ M.part B w (C.band.zone G))
  comap_srad (B : Box) (p : pr) {a b : ℝ} (h : a ≤ b) (P : Profile G) :
    (x.srad B p h).fiber.comap (M.slotKer B b P) = M.slotKer B a P
  map_srad (B : Box) (p : pr) {a b : ℝ} (h : a ≤ b) (P : Profile G) :
    (x.srad B p h).fiber.map (M.slotKer B a P) = M.slotKer B b P

structure TapeResults : Prop where
  tapeKer_anti (w : ℝ) : Antitone (M.tapeKer w)
  tapeKer_zero (w : ℝ) : M.tapeKer w 0 = ⊤
  tapeKer_sup (w : ℝ) (P Q : Profile G) : M.tapeKer w (P ⊔ Q) = M.tapeKer w P ⊓ M.tapeKer w Q
  tapeKer_one_box {B : Box} (w : ℝ) {P : Profile G} (hP : P ≤ B.profile G) :
    M.tapeKer w P = (x.eval B w).fiber.comap (M.slotKer B w P)
  tapeKer_box (B : Box) (w : ℝ) : M.tapeKer w (B.profile G) = (x.eval B w).fiber.ker
  map_eval {B : Box} {w : ℝ} (hw : B.m ≤ w) {P : Profile G} (hP : P ≤ B.profile G) :
    (x.eval B w).fiber.map (M.tapeKer w P) = M.slotKer B w P
  comap_trad (p : pr) {a b : ℝ} (h : a ≤ b) (P : Profile G) :
    (x.trad p h).fiber.comap (M.tapeKer b P) = M.tapeKer a P
  colen_tapeKer {B : Box} {w : ℝ} (hw : B.m ≤ w) {P : Profile G} (hP : P ≤ B.profile G) :
    (x.tape w).rank - len (M.tapeKer w P) = x.rho * M.law.mass P
  incr_tapeKer_le (w : ℝ) {P Q : Profile G} (h : P ≤ Q) :
    len (M.tapeKer w P) - len (M.tapeKer w Q) ≤ x.rho * (M.law.mass Q - M.law.mass P)
  colen_tapeKer_le (w : ℝ) (P : Profile G) :
    (x.tape w).rank - len (M.tapeKer w P) ≤ x.rho * M.law.mass P
  dist_tapeKer_le (w : ℝ) (P Q : Profile G) :
    dist (M.tapeKer w P) (M.tapeKer w Q) ≤
      x.rho * (M.law.mass (P ⊔ Q) - M.law.mass (P ⊓ Q))
  incr_tapeKer_width {a b : ℝ} (h : a ≤ b) {P Q : Profile G} (hPQ : P ≤ Q) :
    len (M.tapeKer a P) - len (M.tapeKer a Q) ≤ len (M.tapeKer b P) - len (M.tapeKer b Q)
  le_mass_of_tl (hr : 0 < x.rho) {w : ℝ} {P : Profile G}
      (h : ∀ g : G, M.tapeKer w (P.tl (Z.mk 0 g)) = ⊥) :
    w ≤ P.mass

structure CostResults : Prop where
  /- rationality -/
  slotGood_zero (B : Box) : M.SlotGood B 0
  slotGood_box (B : Box) : M.SlotGood B (B.profile G)
  slotGood_sup {B : Box} {P Q : Profile G} (hP : M.SlotGood B P) (hQ : M.SlotGood B Q) :
    M.SlotGood B (P ⊔ Q)
  slotGood_inf {B : Box} {P Q : Profile G} (hP : M.SlotGood B P) (hQ : M.SlotGood B Q) :
    M.SlotGood B (P ⊓ Q)
  slotGood_iff (B : Box) (w : ℝ) (P : Profile G) :
    M.SlotGood B P ↔ (x.slot B w).Good (M.slotKer B w P)
  slotGood_all {B : Box} {P : Profile G} (hP : P ≤ B.profile G) (hg : M.SlotGood B P)
      (C : Box) :
    M.SlotGood C P
  good_tapeKer {B : Box} (w : ℝ) {P : Profile G} (hP : P ≤ B.profile G) (hg : M.SlotGood B P) :
    (x.tape w).Good (M.tapeKer w P)
  good_tapeKer_iff {B : Box} {w : ℝ} (hw : B.m ≤ w) {P : Profile G} (hP : P ≤ B.profile G) :
    (x.tape w).Good (M.tapeKer w P) ↔ M.SlotGood B P
  /- cost estimates -/
  slotCost_zero (B : Box) (w : ℝ) : M.slotCost B w 0 = 0
  slotCost_box (B : Box) (w : ℝ) : M.slotCost B w (B.profile G) = (x.slot B w).mass
  slotCost_submod {B : Box} (w : ℝ) {P Q : Profile G} (hP : M.SlotGood B P) (hQ : M.SlotGood B Q) :
    M.slotCost B w (P ⊔ Q) + M.slotCost B w (P ⊓ Q) ≤ M.slotCost B w P + M.slotCost B w Q
  mass_minus_price_nonneg {B : Box} {w : ℝ} (hw : B.m ≤ w)
      {X : (x.slot B w).Cut} (hX : (x.slot B w).Good X) :
    0 ≤ (x.slot B w).mass - (x.slot B w).price X
  slotCost_nonneg {B : Box} {w : ℝ} (hw : B.m ≤ w) {P : Profile G} (hg : M.SlotGood B P) :
    0 ≤ M.slotCost B w P
  neg_price_le_slotCost {B : Box} {w : ℝ} (hw : B.m ≤ w) {P : Profile G}
      (hP : P ≤ B.profile G) (hg : M.SlotGood B P) :
    - (x.tape w).price (M.tapeKer w P) ≤ M.slotCost B w P
  loss_le {B : Box} {w : ℝ} (hw : B.m ≤ w) {P : Profile G}
      (hP : P ≤ B.profile G) (hg : M.SlotGood B P) :
    M.slotCost B w P + (x.tape w).price (M.tapeKer w P) ≤ x.evalLoss B w
  sep_of_zero (hr : x.rho = 0) : M.Sep

class GenericAPI : Prop where
  slot {A : AC} [A.Tensor] {pr : Set Nat.Primes} {x : RDiag A pr}
      {G : PhaseGroup} {M : Masks x G} {V : PlaceEnv A pr} (h : M.Base V) :
    M.SlotResults
  tape {A : AC} [A.Tensor] {pr : Set Nat.Primes} {x : RDiag A pr}
      {G : PhaseGroup} {M : Masks x G} {V : PlaceEnv A pr} (h : M.Base V) :
    M.TapeResults
  cost {A : AC} [A.Tensor] {pr : Set Nat.Primes} {x : RDiag A pr}
      {G : PhaseGroup} {M : Masks x G} {V : PlaceEnv A pr} (h : M.Base V) :
    M.CostResults

namespace Base
export GenericAPI (slot tape cost)
end Base

end OAI.NumberTheory.BSD.Masks
