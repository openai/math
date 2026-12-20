module

public import OAI.NumberTheory.BSD.C04.Slot.Defs
public import OAI.NumberTheory.BSD.C04.PlaceEnv
public import OAI.NumberTheory.BSD.C04.RDiag

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology
open OAI.NumberTheory.ShaFiniteness Stage Function

namespace OAI.NumberTheory.BSD
open AC

/-- Slot degree allowance at unit multiplier. -/
def Box.budget (B : Box) (C w : ℝ) : ℝ :=
  B.M * (w + C * B.h * Real.log (2 / B.band.ell))

theorem Box.budget_mono (B : Box) {C D : ℝ} (h : C ≤ D) (w : ℝ) :
    B.budget C w ≤ B.budget D w := by
  unfold Box.budget
  apply mul_le_mul_of_nonneg_left _ B.M_pos.le
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h B.pos.le) B.band.log_pos.le)

namespace BDiag

variable {A : AC} {pr : Set Nat.Primes} (X : RDiag A pr)

section
variable {ι : Type} [Finite ι]

/-- Joint evaluation at generic fibers. -/
def jointFiber (B : ι → Box) (w : ℝ) :
    (X.tape w).fiber ⟶ₒ A.G.pi (fun i => (X.slot (B i) w).fiber) :=
  .pi fun i => (X.eval (B i) w).fiber

@[simp] theorem jointFiber_apply (B : ι → Box) (w : ℝ) (x) (i) :
    X.jointFiber B w x i = (X.eval (B i) w).fiber x := rfl

/-- Joint evaluation on a reduction. -/
def jointRed (v : A.BarePlace) (t : ℝ) (B : ι → Box) (w : ℝ) :
    v.R t (X.tape w) ⟶ₒ A.C.pi (fun i => v.R t (X.slot (B i) w)) :=
  .pi fun i => (X.eval (B i) w).red v t

@[simp] theorem jointRed_apply (v : A.BarePlace) (t : ℝ) (B : ι → Box) (w : ℝ) (x) (i) :
    X.jointRed v t B w x i = (X.eval (B i) w).red v t x := rfl

end

/-- The raw diagram relations: the width-action laws; the composition law
for slot restrictions; compatibility squares. -/
structure RLaw : Prop where
  tape_law : X.tapeRad.RadLaw
  slot_law (B : Box) : (X.slotRad B).RadLaw
  res_id (B : Box) (w : ℝ) : X.res (le_refl B) w = (X.slot B w).id
  res_comp {B C D : Box} (h : D ≤ C) (h' : C ≤ B) (w : ℝ) :
    X.res h w ∘ᵦ X.res h' w = X.res (h.trans h') w
  res_eval {B C : Box} (h : C ≤ B) (w : ℝ) : X.res h w ∘ᵦ X.eval B w = X.eval C w
  res_rad {B C : Box} (h : C ≤ B) (p : pr) {a b : ℝ} (hab : a ≤ b) :
    X.res h b ∘ᵦ X.srad B p hab = X.srad C p hab ∘ᵦ X.res h a
  eval_rad (B : Box) (p : pr) {a b : ℝ} (hab : a ≤ b) :
    X.eval B b ∘ᵦ X.trad p hab = X.srad B p hab ∘ᵦ X.eval B a

/-- Single-width test for crossings at duration `t`, from `B` to `C`. -/
def CanCross (v : A.BarePlace) (t : ℝ) (B C : Box) (w : ℝ) : Prop :=
  ((X.eval B w).red v t).ker ≤ ((X.eval C w).red v t).ker

def DegreeBound (C : ℝ) : Prop :=
  ∀ B w, (X.slot B w).mass ≤ X.rho * B.budget C w

theorem DegreeBound.mono {X : RDiag A pr} {C D : ℝ} (hc : X.DegreeBound C) (h : C ≤ D) :
    X.DegreeBound D :=
  fun B w => (hc B w).trans (mul_le_mul_of_nonneg_left (B.budget_mono h w) X.rho_nonneg)

def kerMass (B : Box) (w : ℝ) : ℝ :=
  A.degree (X.eval B w).obj.ker.sub

def evalLoss (B : Box) (w : ℝ) : ℝ :=
  (X.slot B w).mass + X.kerMass B w

variable [A.Tensor] (V : PlaceEnv A pr)

structure Pre : Prop extends X.RLaw where
  tape_ok : X.tapeRad.IsTape
  slot_rank (B : Box) (w : ℝ) : (X.slot B w).rank = X.rho * B.m
  sharp (B : Box) (p : pr) {a b : ℝ} (h : a ≤ b) :
    (X.srad B p h).Sharp (V.place p)
  lower (B : Box) (p : pr) {a b : ℝ} (h : a ≤ b) :
    (X.srad B p h).red (V.place p) (B.depthLo p (b-a)) = 0
  degree_bound : ∃ C, X.DegreeBound C
  period (p : pr) {s : Finset Band} {x : ℝ} (hs : Band.Parts s x (x + logp p)) {h : ℝ}
    (hh : 0 < h) (t : ℝ) :
    Bijective (X.jointRed (V.place p) t (fun i : s => ⟨i,h,hh⟩) (h * logp p))
  crossing (p : pr) {t : ℝ} {B C : Box} (h : CrossSpec p t B C) :
    ∀ᶠ w in atTop, X.CanCross (V.place p) t B C w

/-- Restriction family conditions, including fullness. -/
structure Full : Prop extends X.Pre V where
  fullness (B : Box) : Tendsto (X.evalLoss B) atTop (𝓝 0)

variable {V X}

theorem Pre.tape_rank (h : X.Pre V) (w : ℝ) :
    (X.tape w).rank = X.rho * max w 0 :=
  h.tape_ok.rank w

theorem Pre.tape_neutral (h : X.Pre V) (w : ℝ) :
    (X.tape w).Neutral :=
  h.tape_ok.neutral w

theorem Pre.rank (h : X.Pre V) (i : RV) :
    (X.obj i).rank = X.rho * i.mass := by
  rcases i with ⟨_ | B,w⟩
  · exact h.tape_rank w
  · exact h.slot_rank B w

end BDiag

namespace BDiag

variable {A : AC} {pr : Set Nat.Primes} {X Y : RDiag A pr}

namespace RLaw

def evalHom (h : X.RLaw) (B : Box) : X.tapeRad ⟶ᴰ X.slotRad B :=
  .ofRad (X.eval B) (h.eval_rad B)

def resHom (h : X.RLaw) {B C : Box} (hC : C ≤ B) : X.slotRad B ⟶ᴰ X.slotRad C :=
  .ofRad (X.res hC) (h.res_rad hC)

@[simp] theorem evalHom_app (h : X.RLaw) (B : Box) (w) :
    (h.evalHom B).app w = X.eval B w := rfl

@[simp] theorem resHom_app (h : X.RLaw) {B C : Box} (hC : C ≤ B) (w) :
    (h.resHom hC).app w = X.res hC w := rfl

theorem resHom_id (h : X.RLaw) (B : Box) :
    h.resHom (le_refl B) = (X.slotRad B).id :=
  Hom.ext (h.res_id B)

theorem resHom_comp (h : X.RLaw) {B C D : Box} (hD : D ≤ C) (hC : C ≤ B) :
    h.resHom hD ∘ᴰ h.resHom hC = h.resHom (hD.trans hC) :=
  Hom.ext (h.res_comp hD hC)

theorem resHom_evalHom (h : X.RLaw) {B C : Box} (hC : C ≤ B) :
    h.resHom hC ∘ᴰ h.evalHom B = h.evalHom C :=
  Hom.ext (h.res_eval hC)

end RLaw

theorem Hom.natural_evalHom (f : X ⟶ᴰ Y) (hx : X.RLaw) (hy : Y.RLaw) (B : Box) :
    f.slotRad B ∘ᴰ hx.evalHom B = hy.evalHom B ∘ᴰ f.tapeRad :=
  Hom.ext (f.natural_eval B)

theorem Hom.natural_resHom (f : X ⟶ᴰ Y) (hx : X.RLaw) (hy : Y.RLaw)
    {B C : Box} (hC : C ≤ B) :
    f.slotRad C ∘ᴰ hx.resHom hC = hy.resHom hC ∘ᴰ f.slotRad B :=
  Hom.ext (f.natural_res hC)

end BDiag
end OAI.NumberTheory.BSD
