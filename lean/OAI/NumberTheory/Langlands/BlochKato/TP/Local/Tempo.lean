module
public import OAI.NumberTheory.Langlands.BlochKato.TP.RankMetric

/-!
# Flash and speed on a single window; transfer through covering charts
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open Point Stalks Function

variable {p : ℕ} [Fact p.Prime] (S : Stalks p) (D : Stalks.Depth) {E : Point}
variable {X Y : Type} [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]

structure Tempo (deep : ℝ → Submodule E.R X)
    (τ : Light p →+* Module.End E.R X) : Prop where
  send (U : Sector p) (b : TiltO p) (hb : b ≠ 0) (fast : ∀ x ∈ U, D.val ≤ x.h * tv b) (x) :
    τ (U.ind * Light.teich b) x = 0
  ker (U : Sector p) (b : TiltO p) (hb : b ≠ 0) {s : ℝ} (hs : 0 ≤ s) (le : s ≤ D.val)
    (slow : ∀ x ∈ U, x.h * tv b ≤ D.val - s) (x) (hx : τ (Light.teich b) x = 0) :
    τ U.ind x ∈ deep s
  image (U : Sector p) (b : TiltO p) (hb : b ≠ 0) {s : ℝ} (hs : 0 ≤ s) (le : s ≤ D.val)
    (slow : ∀ x ∈ U, x.h * tv b ≤ s) (x) (hx : x ∈ deep s) :
    ∃ y, τ (Light.teich b) y = τ U.ind x

def Tuned (φ : ScriptWord p →+* Module.End E.R X)
    (deep : ℝ → Submodule E.R X) : Prop :=
  E.Firm X ∧ ∃ τ, S.Flash D φ τ ∧ Tempo D deep τ

/-- One tuned chart. -/
structure ScoreChart (ψ : ScriptWord p →+* Module.End E.R Y)
    (tail : ℝ → Submodule E.R Y) where
  X : Type
  [add : AddCommGroup X]
  [modl : Module E.R X]
  φ : ScriptWord p →+* Module.End E.R X
  deep : ℝ → Submodule E.R X
  map : X →ₗ[E.R] Y
  τ : Light p →+* Module.End E.R X
  flash : S.Flash D φ τ
  tempo : Tempo D deep τ
  firm : E.Firm X
  inj : Injective map
  inter (a x) : map (φ a x) = ψ a (map x)
  strict {s} (hs : 0 ≤ s) (le : s ≤ D.val) (x) : map x ∈ tail s ↔ x ∈ deep s

attribute [instance] ScoreChart.add ScoreChart.modl

variable {S D}
variable {ψ : ScriptWord p →+* Module.End E.R Y} {tail : ℝ → Submodule E.R Y}

namespace ScoreChart

/-- Chart criterion with an existential source model. -/
theorem covers {φ : ScriptWord p →+* Module.End E.R X} {deep}
    (t : Tuned S D φ deep)
    (f : X →ₗ[E.R] Y) (inj : Injective f)
    (inter : ∀ a x, f (φ a x) = ψ a (f x))
    (strict : ∀ {s}, 0 ≤ s → s ≤ D.val → ∀ x, f x ∈ tail s ↔ x ∈ deep s)
    (x : X) :
    ∃ c : ScoreChart S D ψ tail, ∃ z, c.map z = f x := by
  obtain ⟨firm,τ,h,k⟩ := t
  exact ⟨⟨X,φ,deep,f,τ,h,k,firm,inj,inter,strict⟩,x,rfl⟩

theorem tends (c : ScoreChart S D ψ tail) (z x) :
    E.Rides (filter p) (fun i => ψ (S.script z i) (c.map x)) (c.map (c.τ z x)) :=
  ((c.flash.tends z x).map c.map).congr (Filter.Eventually.of_forall fun _ => c.inter _ x)

end ScoreChart

namespace Tuned

theorem of_cover (h : ∀ y, ∃ c : ScoreChart S D ψ tail, ∃ x, c.map x = y) :
    Tuned S D ψ tail := by
  have firm : E.Firm Y := by
    intro y w
    obtain ⟨c,x,rfl⟩ := h y
    rw [E.wager_inj c.map c.inj] at w
    rw [c.firm _ w,map_zero]
  have l z : ∃ f : Module.End E.R Y, ∀ y, E.Rides (filter p) (fun i => ψ (S.script z i) y) (f y) := by
    apply linear_limit firm
    intro y
    obtain ⟨c,x,rfl⟩ := h y
    exact ⟨_,c.tends z x⟩
  choose f hf using l
  have i (c : ScoreChart S D ψ tail) z x : f z (c.map x) = c.map (c.τ z x) :=
    firm.unique (hf _ _) (c.tends z x)
  have ext {a b : Module.End E.R Y}
      (e : ∀ (c : ScoreChart S D ψ tail) x, a (c.map x) = b (c.map x)) : a = b := by
    ext y; obtain ⟨c,x,rfl⟩ := h y; exact e c x
  let τ : Light p →+* Module.End E.R Y :=
    { toFun := f
      map_zero' := ext (by simp [i])
      map_one' := ext (by simp [i])
      map_add' := fun a b => ext (by simp [i])
      map_mul' := fun a b => ext (by simp [i]) }
  have i (c : ScoreChart S D ψ tail) z x : τ z (c.map x) = c.map (c.τ z x) := i c z x
  refine ⟨firm,τ,⟨hf,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · intro U
    refine ext fun c x => ?_
    rw [i,c.flash.spot,c.inter]
  · intro kill J U j
    refine ext fun c x => ?_
    rw [Module.End.mul_apply,Module.End.mul_apply,← c.inter,← c.inter,i,i]
    have kill' (x : c.X) : p • x = 0 := c.inj (by rw [map_nsmul,kill,map_zero])
    rw [← Module.End.mul_apply,c.flash.jump kill' J U j,Module.End.mul_apply]
  · intro U b hb fast y
    obtain ⟨c,x,rfl⟩ := h y
    rw [i,c.tempo.send U b hb fast,map_zero]
  · intro U b hb s hs le slow y hy
    obtain ⟨c,x,rfl⟩ := h y
    rw [i,c.strict hs le]
    rw [i] at hy
    exact c.tempo.ker U b hb hs le slow x (c.inj (by rw [hy,map_zero]))
  · intro U b hb s hs le slow y hy
    obtain ⟨c,x,rfl⟩ := h y
    rw [c.strict hs le] at hy
    obtain ⟨x',hx⟩ := c.tempo.image U b hb hs le slow x hy
    exact ⟨c.map x',by rw [i,i,hx]⟩

variable {ι : Type} {Z : ι → Type} [∀ i, AddCommGroup (Z i)] [∀ i, Module E.R (Z i)]

def piRep {A : Type*} [Ring A] (φ : ∀ i, A →+* Module.End E.R (Z i)) :
    A →+* Module.End E.R (∀ i, Z i) where
  toFun a := LinearMap.piMap fun i => φ i a
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' _ _ := by ext; simp
  map_mul' _ _ := by ext; simp

theorem piRep_apply {A : Type*} [Ring A] (φ : ∀ i, A →+* Module.End E.R (Z i)) (a x i) :
    piRep φ a x i = φ i a (x i) := rfl

theorem pi [Finite ι] (φ : ∀ i, ScriptWord p →+* Module.End E.R (Z i))
    (deep : ∀ i, ℝ → Submodule E.R (Z i)) (h : ∀ i, Tuned S D (φ i) (deep i)) :
    Tuned S D (piRep φ) (fun s => Submodule.pi Set.univ fun i => deep i s) := by
  classical
  choose τ g t using (fun i => (h i).2)
  refine ⟨?_,piRep τ,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · intro x hx
    funext i
    exact (h i).1 _ (le_bot_iff.mp ((E.wager_map (LinearMap.proj i) x).trans hx.le))
  · exact fun z x => Rides.pi (fun i => (g i).tends z (x i))
  · intro U
    refine LinearMap.ext fun x => funext fun i => ?_
    rw [piRep_apply,piRep_apply,(g i).spot]
  · intro kill J U j
    refine LinearMap.ext fun x => funext fun i => ?_
    have k (y : Z i) : p • y = 0 := by
      simpa using congrFun (kill (Pi.single i y)) i
    exact DFunLike.congr_fun ((g i).jump k J U j) (x i)
  · intro U b hb fast x
    exact funext (fun i => (t i).send U b hb fast (x i))
  · intro U b hb s hs le slow x hx i _
    exact (t i).ker U b hb hs le slow _ (congrFun hx i)
  · intro U b hb s hs le slow x hx
    choose y hy using fun i => (t i).image U b hb hs le slow _ (hx i (Set.mem_univ i))
    exact ⟨y,funext hy⟩

end Tuned

namespace Stalks.Flash
variable {D' : Stalks.Depth}
variable {φ : ScriptWord p →+* Module.End E.R X}
variable {τ : Light p →+* Module.End E.R X} {σ : Light p →+* Module.End E.R Y}
variable (h : S.Flash D φ τ) (k : S.Flash D' ψ σ)
include h k

theorem inter_limit (s : E.Firm Y)
    (f : X →ₗ[E.R] Y) (z x)
    (hi : ∀ᶠ i in Stalks.filter p, f (φ (S.script z i) x) = ψ (S.script z i) (f x)) :
    f (τ z x) = σ z (f x) :=
  s.unique (((h.tends z x).map f).congr hi) (k.tends z (f x))

theorem inter (s : E.Firm Y)
    (f : X →ₗ[E.R] Y) (hi : ∀ a x, f (φ a x) = ψ a (f x)) (z x) :
    f (τ z x) = σ z (f x) :=
  h.inter_limit k s f z x (Filter.Eventually.of_forall fun _ => hi _ _)

omit k in
theorem comm (s : E.Firm X) (air : Air φ) (a z) :
    Commute (φ a) (τ z) := by
  obtain ⟨n,hn⟩ := air.comm a
  refine LinearMap.ext fun x => h.inter_limit h s (φ a) z x ?_
  filter_upwards [S.script_fresh n] with i hi
  exact DFunLike.congr_fun (hn _ (hi z)).eq x
