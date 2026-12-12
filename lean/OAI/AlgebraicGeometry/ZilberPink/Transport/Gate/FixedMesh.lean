module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Gate.FrequencyRates
public import OAI.AlgebraicGeometry.ZilberPink.Transport.FiniteGates
public import OAI.AlgebraicGeometry.ZilberPink.Transport.Exterior.VerticalSlice
public import OAI.AlgebraicGeometry.ZilberPink.Transport.Exterior.HaarFrame

/-!
The contracts and seats working at fixed mesh, ink and pool, with pads.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Adapter

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights Jet VolumeComparison Puiseux Grid
open OAI.NumberTheory.Transcendence.Schanuel Presentation
open Filter Real
open scoped Matrix.Norms.L2Operator _root_.Topology Alphabet
open DiagramBounds Seating FourierGates Circuit

/-- Every width, page and mode, through the common pool and depth. -/
structure MeshData (p : Pool) (o : Extras) (l : ℕ) (L : TensorBand) where
  g (u : ℕ → ℕ) (i d : ℕ) : Air Bool qbar (L.box u i d)
  chord (u i d) : p.ShearRoutes o l d (g u i d)

namespace MeshData

variable {p : Pool} {o : Extras} {l : ℕ} {L : TensorBand}
    (g : MeshData p o l L)
    (σ : qbar →+* ℂ) {K : Type} [Field K] (φ : K →+* qbar)

abbrev signalAt (S : Bool → ℝ) : L.Signal :=
  fun θ u i d => evalM σ (p.tint S θ) (g.g u i d).val

abbrev fleet (k η : ℝ) (n : ℕ) : Fleet Bool K (L.tab k η n) :=
  fun i => downU φ (g.g (TensorBand.span n) i (TensorBand.tone k η n i))

lemma strike [NumberField K] (cover : ↑o.2.1 ⊆ Set.range φ)
    (k η : ℝ) (n : ℕ) : p.Strike o l φ k η n _ (g.fleet φ k η n) := by
  intro i
  unfold fleet
  rw [Pool.rise (g.chord ..) cover]
  exact g.chord ..

section

variable {k : ℝ} (η : ℝ) (a : ThermalData k) (ℓ : PrescribedBranch K)
  (J T : ℝ)
  (x : Spin → a.c.fuel.A L.X)

abbrev roll (n : ℕ) (θ : ℕ → Spin) : TorchScene.Action a.c.fuel n L.X (TensorBand.slot a.c η n) :=
  ℓ.play a.c.pod.b (σ.comp φ) θ _ (g.fleet φ k η n)

-- Flash.study
abbrev lab (I : a.c.fuel.SynchronizedShift a.c.fuel.A) : Study I where
  X := L.X
  L := _
  H := _
  partition := L.cut
  J := J
  J' := J+T
  mode := TensorBand.slot a.c η
  action n θ := g.roll σ φ η a ℓ n (fun _ => θ)
  seed θ := thaw I.G J (x θ)

def PaidTip (t : unitInterval) (τ : ℝ) : Prop :=
  ∀ I, Tip I.season.L (fun b θ => (g.lab σ φ η a ℓ J T x I).fee b θ t) 0 τ

end

def mute (p : Pool) (o : Extras) (l : ℕ) (L : TensorBand) : MeshData p o l L where
  g _ _ _ := 1
  chord _ _ _ := ⟨.one,by simp⟩

open Classical in
def atBand (R : Region) : MeshData p o l ⟨L.I,R⟩ :=
  if h : R = L.R then h.symm ▸ g else mute ..

lemma atBand_eq : g.atBand L.R = g := dite_eq_left rfl

variable (s : TestPlan) (N : ℕ) (f : ℝ → PrescribedBranch K) (k η : ℝ)

def sale : Contract L.I s K k where
  η := η
  branchAt := f
  gates n z := (g.atBand (s.plan.bin z).r).fleet φ k η n
  M := Pool.fee N

variable [NumberField K] {φ} {β : ℝ} {s N f k η}

lemma paid {X : ℝ} (cover : ↑o.2.1 ⊆ Set.range φ)
    (h : p.Charged l X N)
    (hf : ModeEstimates.Fit k η (f β).S N) (hl : (f β).d = p.e)
    (hd : (f β).S true = k^β) :
    (g.sale φ s N f k η).Paid β X := by
  refine ⟨hd, ?_⟩
  intro Y _ _ d q J t r M hM hform
  have hs : 0 < (f β).S true := hd.symm ▸ Real.rpow_pos_of_pos hf.k_pos _
  rw [← hd]
  exact Pool.setup h hf hs hl (φ := φ)
    (render_all (fun z => (g.atBand _).strike φ cover _ _ _)) hM hform

-- adapts Tail.Boom
lemma lit (a : ThermalData k) (cover : ↑o.2.1 ⊆ Set.range φ)
    (r : p.cutback l ≤ N) (hf : ModeEstimates.Fit k η (f β).S N) (hl : (f β).d = p.e)
    (air : p.Aired σ (f β).S) :
    (g.sale φ s N f k η).Lit β a (σ.comp φ) := by
  constructor
  · intro Y _ _ d q J t n M hM
    exact Pool.view hl air hf a.c.tick a.c.free
      (render_all (fun z => (g.atBand _).strike φ cover _ _ _)) render_known r hM
  intro Y _ _ d q J t M form
  have basic (n) : ((g.sale φ s N f k η).task β d q J t n).A.All
      (p.Strike o l φ k η n) :=
    (render_all (fun z => (g.atBand _).strike φ cover _ _ _)).1
  have get (ε : ℝ) (e : 0 < ε) := Pool.chime o l φ hl air hf a.c.tick a.c.free M e
  constructor
  · intro n
    obtain ⟨_, -, h⟩ := get 1 one_pos
    exact ((h n).fluid _ (basic n)).continuous
  · intro ε pos
    obtain ⟨δ,dp,h⟩ := get (ε/√2) (by positivity)
    refine ⟨δ,dp,fun θ θ' near n => (div_le_iff₀ (uMac_pos hf.k_gt n)).mpr ?_⟩
    rw [uMac,← mul_div_assoc,mul_div_right_comm]
    obtain ⟨L,pos,A,-⟩ := (form n).tepid
    exact (h n).bound _ (basic n) hf.k_pos
      (by rw [a.c.step]; exact (form n).crew.narrow a.c.free)
      (form n).depthA (A.narrow a.c.free) pos a.flagTemplateLaws.out
      (fun _ => θ) (fun _ => θ') (.of_forall fun _ => near)

open Classical in
def keys (L : TensorBand) (a : ThermalData k) (x : Spin → a.c.fuel.A L.X) :
    Spin → BlockStates (JointEstimates L.I) PermutationBound a.c.fuel.A :=
  fun θ _ R _ => if h : R = L.R then (by subst R; exact x θ) else a.c.fuel.A.anchor _ 0

lemma play_key (L : TensorBand) (a : ThermalData k) (x : Spin → a.c.fuel.A L.X) (θ : Spin) :
    keys L a x θ () L.R () = x θ :=
  dite_eq_left rfl

omit [NumberField K] in
lemma plays {J T τ : ℝ} {t : unitInterval} {a : ThermalData k}
    {x : Spin → a.c.fuel.A L.X}
    (lit : (g.sale φ s N f k η).Lit β a (σ.comp φ))
    (hs : s.Fits L.R)
    (tip : g.PaidTip σ φ η a (f β) J T x t τ)
    (pad : (mute p o l ⟨L.I,Region.point 0⟩).PaidTip σ φ η a (f β) J T
      (fun _ => a.c.fuel.A.anchor _ 0) t τ) :
    (g.sale φ s N f k η).Plays β a (σ.comp φ) L.R J T t τ (keys L a x) := by
  have other θ R (h : R ≠ L.R) :
      keys L a x θ () R () = a.c.fuel.A.anchor _ 0 := dite_eq_right h
  refine ⟨lit,other,?_⟩
  have every R (h : R = L.R ∨ R = Region.point 0) :
      (g.atBand R).PaidTip σ φ η a (f β) J T
        (fun θ => keys L a x θ () R ()) t τ := by
    by_cases e : R = L.R
    · subst R
      simp_rw [atBand_eq,play_key]
      exact tip
    · obtain rfl := h.resolve_left e
      rw [atBand,dite_eq_right e]
      simp_rw [fun θ => other θ _ e]
      exact pad
  exact fun I z => every _ (hs z) I

end MeshData
end OAI.AlgebraicGeometry.ZilberPink.Transport.Adapter
