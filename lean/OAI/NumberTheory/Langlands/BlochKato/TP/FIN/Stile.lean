module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Festival.Hyp.March
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Setlist
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Plectrum
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Panel.Placed.Pitch

/-! Duality transfer; the critical turnstile at the tip. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function Gauge
section
variable {R X Y W : Type} [Ring R]
 [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
 [AddCommGroup W] [Module R W] {p : ℕ}
 (l : List ℕ) (A : Gauge R p X) (B : Gauge R p Y)
 (z : Module.End R X) (w : Module.End R Y)
 (f : X →ₗ[R] Y)

def Stile : Prop :=
  ∃ g : Y →ₗ[R] X, B.Gain A 0 g ∧
    (∀ x, g (f x) = high p z l x) ∧
    (∀ y, f (g y) = high p w l y) ∧
    (∀ y, g (w y) = z (g y))

variable {l A B z w f}

def Echoes (z : Module.End R X) (w : Module.End R Y) (b : X →ₗ[R] Y) :=
  ∀ x, b (z x) = w (b x)

lemma Stile.comp {C : Gauge R p W} {v : Module.End R W} {b : W →ₗ[R] X}
    (h : Stile l A B z w f)
    (e : Bijective b) (i : C.IsoBall A b)
    (k : Echoes v z b) :
    Stile l C B v w (f ∘ₗ b) := by
  obtain ⟨g,gain,l,r,k'⟩ := h
  let u := (LinearEquiv.ofBijective b e).symm.toLinearMap ∘ₗ g
  have E y : b (u y) = g y := (LinearEquiv.ofBijective b e).apply_symm_apply _
  refine ⟨u,?_,?_,?_,?_⟩
  · intro y hy
    apply (i.ball _).mp
    rw [E]
    exact gain hy

  · intro x
    apply e.injective
    rw [E,high_comm _ _ k,LinearMap.comp_apply,l]
  · intro y
    rw [LinearMap.comp_apply,E,r]
  · intro y
    apply e.injective
    rw [k (u y),E,E,k']

end

open Studio CMP Local ENV BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
  {F : Festival A p I}

open scoped NNReal
namespace Festival.Hyp
variable (h : F.Hyp)
  {b : Board} {D : ℝ≥0} (g : (F.bench b D).Cool (F.pass b))

local notation "Q" => F.bench b D

open Lab

local notation "d" => panel p b
local notation "c" => Route.cold (Bench.toRoute (F.bench b D))
local notation "𝕧" => g.near

-- Scalar solo
def pipe (F : Festival A p I) (b : Board) (D : ℝ≥0) (x L) :=
  solo F.g x L (F.bench b D).cold

-- Patch
def ear (x r L) : (Q).bank 𝕧 ((Q).socket x r L) ≃ₗ[A.E.R]
    (I → ((soil A p x L).Tail c (tuner p) x).L p) :=
  (h.cans (front F b x L) r (-drip K x c)).ear p

def beat (x r L) := (pipe F b D x L).z d (h.ear g x r L)

def jump (x r s L) :
    (Q).bank 𝕧 ((Q).socket x r L) →ₗ[A.E.R] (Q).bank 𝕧 ((Q).socket x s L) :=
  (((Q).jump x r s L c).tail (tuner p) x).L p

variable {x : ℕ} {L L' : Set (Paint K)} {r : ℝ} {T : Finset ℕ}

lemma listen_ok (a : ((Q).socket x r L).Handle p T) :
    (pipe F b D x L).Reads ((Q).staffGauge 𝕧 _)
      (((Q).socket x r L).deep p c (𝕧).u) (h.ear g x r L) :=
  listens h.seated.toCrew («d» := c) F.g a (h.grounds.same (q := Q) a)


lemma band {b : Board} (r : b.Ready) (m : (panel p b).Placed b) :
    PitchBand (panel p b) (b.C / p) b.C := by
  have pp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨m.pitch,div_pos r.cPos pp,r.cPos.le,?_⟩
  rw [mul_assoc,mul_div_cancel₀ _ pp.ne']
  linarith [r.cPos]

variable (m : (panel p b).Placed b)

include m
include h g in
lemma purity (a : ((Q).socket x r L).Handle p T) :
    (pipe F b D x L).Pure d (b.C/p*Real.log p) (b.C*Real.log p) :=
  pure_solo (band g.ready m) F.g h.speed (h.grounds.same (q := Q) a) c

lemma climb (a : ((Q).socket x r L).Handle p T) :
    Climb (((Q).socket x r L).deep p c (𝕧).u) (h.beat g x r L)
      (b.C/p*Real.log p) (b.C*Real.log p) :=
  (h.purity g m a).climb (h.listen_ok g a)

lemma depth (a : ((Q).socket x r L).Handle p T) :
    ((Q).staffGauge 𝕧 _).DepthZ ((Q).line 𝕧 _) (h.beat g x r L) :=
  (h.climb g m a).depthZ g.pos (a.fog_depth _ _ a.axis g.pos)
    ((h.purity g m a).iso_z (h.listen_ok g a))
    (a.tail_flat c (𝕧).u a.axis).budget.gauge_complete


lemma raise (x L) :
    (pipe F b D x L).Raised d F.kit (h.ear g x b.C L) (h.ear g x b.B L)
      (jump g x b.C b.B L) where
  formula z := by
    rw [Panel.next,m.next_eq_rise F.kit b.C]
    exact Ears.glide_down _ p _ _
      (h.jump_glide D (front F b x L) g.ready.c_lt_B.le c) z



omit m in
lemma echoes_raw (j : (cell (F.tier.patch x r b.C) x L).Crop L')
    (k : (cell (A.spools.warp p) x L).Crop L') (a) :
    Echoes (vitalZ F.g h.seated.toCrew d x r b.C L a)
      (vitalZ F.g h.seated.toCrew d x r b.C L' a)
      (j.shear p a (tuner p)) :=
  vitalZ_crop h.seated.toCrew F.g d j k a

omit m in
lemma beat_crop (j : ((Q).socket x r L).Crop L') (k : (soil A p x L).Crop L') :
    Echoes (h.beat g x r L) (h.beat g x r L') (j.shear p c (𝕧).u) :=
  h.echoes_raw j k c

variable {M : Matrix I I (Local.Light p)} (cnt : (panel p b).Counter F.kit M)
include cnt

lemma stile (a : ((Q).socket x b.C L).Handle p T)
    (a' : ((Q).socket x b.B L).Handle p T) :
    Stile ((d).treble F.kit.w)
      ((Q).staffGauge 𝕧 _) ((Q).staffGauge 𝕧 _)
      (h.beat g x b.C L) (h.beat g x b.B L)
      (jump g x b.C b.B L) := by
  have w := h.raise g m x L
  exact ⟨_,(h.purity g m a).dual (h.listen_ok g a) (h.listen_ok g a') M,
    w.left cnt,w.right cnt,Soprano.dual_comm M⟩

lemma stile_leg (e : Edge F.J) :
    Stile ((d).treble F.kit.w)
      ((Q).staffGauge 𝕧 _) ((Q).staffGauge 𝕧 _)
      (h.beat g e.x b.C ∅) (h.beat g e.x b.B (b.part K e .mid))
      (g.dualLeg e) :=
  (h.stile g m cnt (g.hand_tipC e) (g.hand_tipB e)).comp
    (g.beta_bij _ e) (g.beta_gauge _ e)
    (h.beat_crop g ((Q).betaCrop e) (Node.crop_subset (Set.empty_subset _)))


omit m cnt in
private lemma pker {R : Type} [Ring R] {X Y : Tower R}
    (f : X.Hom Y) (p : ℕ) (x) (e : p • x ∈ LinearMap.ker (f.L p)) :
    x ∈ LinearMap.ker (f.L p) := by
  rw [LinearMap.mem_ker,map_nsmul] at e
  rw [LinearMap.mem_ker]
  apply (Y.gauge p).inv.injective
  exact e.trans (smul_zero p).symm

include h in
lemma entry_line (e : Edge F.J) (n : ℕ) (z) :
    (Q).entry 𝕧 e z ∈ (Q).line 𝕧 _ n → z ∈ (Q).line 𝕧 _ n := by
  have held := g.toRig.held
  exact (h.raise g m _ _).reflects cnt (h.purity g m (held.xx e))
    (h.listen_ok g (held.xx e)) (h.listen_ok g (held.y e))
    (show 0 ≤ n * (D:ℝ) from by positivity)
    (pker _ _) z

end Festival.Hyp

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
