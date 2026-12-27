module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BN.Force
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Kit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FactorPrice

/-!
# One-shot standards, completing the kit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace BSD.H.BN

variable {ι K : Type} [NontriviallyNormedField K] {z : Zoom ι} {L D : Type}

/-- One-shot test for one accuracy setting: price bound at one index in all
extensions of the label background (and all allowed local functionals). -/
def passes (A : Archive K D) (u : ℝ) (θ : Temp) (F : Factor Point K L)
    (c : Base) (s : L → D) : Prop :=
  ∀ (S : Shot K) (r : S.L → L), LocalTF θ S.p →
    Factor.pull r F ∣ S.bg → S.bg.Bdd S.p →
      (S.bg * Factor.pull (s ∘ r) (Factor.map (shift c) (A.factor θ))).price S.p ≤
        S.bg.price S.p + ↑((0:ℝ) + u)

lemma slide_twice (F : Factor Point K L) (c d) :
    Factor.map (shift d) (Factor.map (shift c) F) = Factor.map (shift (c+d)) F := by
  rw [Factor.map_map]
  have e : (fun x => shift d (shift c x)) = shift (c+d) := by
    funext x; ext <;> simp [shift,add_assoc]
  rw [e]

lemma passes_shift {A : Archive K D} {u θ F c} {s : L → D} (h : passes A u θ F c s) (d) :
    passes A u θ (Factor.map (shift d) F) (c+d) s := by
  intro S r ok dvd bdd
  have inv : S.p.Invariant (shift (-d)) := ok.invariant _ (isometry_add_right _)
  have dvd' := map_dvd (Factor.map (shift (-d))) dvd
  rw [Factor.pull_map,slide_twice,add_neg_cancel] at dvd'
  have e : shift 0 = id := by
    simp only [shift,add_zero]
    rfl
  rw [e,Factor.map_id] at dvd'
  have bdd' : (Factor.map (shift (-d)) S.bg).Bdd S.p :=
    Factor.bdd_of_eq ((Factor.price_invariant inv _).trans bdd.price_eq)
  rw [← Factor.price_invariant inv,← Factor.price_invariant inv S.bg,map_mul,
    ← Factor.pull_map,slide_twice,add_neg_cancel_right]
  exact h {S with bg := Factor.map (shift (-d)) S.bg} r ok dvd' bdd'

def test (A : Archive K D) (u : ℝ) : Standard K D where
  accepts θ := passes A u θ
  dvd h e S r k d := h S r k ((map_dvd _ e).trans d)
  pull h _ f S r k d := h S (f ∘ r) k (by rw [Factor.pull_pull] at d; exact d)
  shift := passes_shift

lemma passes_iff (A : Archive K D) (F : Reel ι K L) (c : ι → Base) (s : L → D) :
    (∀ u > 0, ∀ᶠ i in z.ul, passes A u (z.t i) (F i) (c i) s) ↔
      (∀ τ : Trial z F, (bg τ.v).Clears →
        (bg τ.v).Upper (pull (τ.feed s) (showAt c A z)) 0) := by
  let R (u : ℝ) i (S : Shot K) (r : S.L → L) :=
    (S.bg * Factor.pull (s ∘ r) (showAt c A z i)).price S.p ≤
      S.bg.price S.p + ↑((0:ℝ) + u)
  exact ⟨fun h τ k u hu => (each_trial (R u)).mp (h u hu) τ k,
    fun h u hu => (each_trial (R u)).mpr fun τ k => h τ k u hu⟩

def suite (t : TestWord K D) (b : ℝ) : Set (Standard K D) :=
  {p | ∃ a < b, ∃ u > 0, p = test ((device t).probe a) u}

lemma Port.suite_iff [Finite L] {F : Reel ι K L} {c} {s : L → D}
    (M : Port z F) (live : z.Live F) (held : z.Holds F (locs c) s)
    (t : TestWord K D) (b : ℝ) :
    Deep b (((M.eval c).comp s).hear t) ↔
      ∀ p ∈ suite t b, ∀ᶠ i in z.ul, p.accepts (z.t i) (F i) (c i) s := by
  rw [M.criterion live held]
  constructor
  · rintro h _ ⟨a,l,u,hue,rfl⟩
    exact (passes_iff _ _ _ _).mpr (fun τ k => h τ k a l) u hue
  · intro h τ k a l
    exact (passes_iff _ _ _ _).mp (fun u hu => h _ ⟨a,l,u,hu,rfl⟩) τ k

variable [IsUltrametricDist K] [CompleteSpace K]

def chosen [Finite L] [Nonempty L] (z : Zoom ι) (F : Reel ι K L) : Port z F :=
  Classical.choice Port.inhabited_port

variable (K) in
def bands : Bands K where
  alg z F := (chosen z F).band
  eval z F := (chosen z F).eval
  probe t b := ((device t).probe b).factor

lemma attach_ping (c : ι → Base) (s : L → D) (t : TestWord K D) (b : ℝ) :
    Reel.attach c s ((bands K).probeReel z t b) = Reel.pull s (ping z c t b) :=
  (Reel.pull_shift ((bands K).probeReel z t b) s c).symm

variable (K) in
lemma valid : (bands K).Laws where
  interp t θ _ _ _ _ _ e := (device t).interp θ e
  atom t b := ⟨suite t b, fun live held => (chosen _ _).suite_iff live held t b⟩
  displaced v h k d e := (chosen _ _).displaced v h k d e
  transport := (chosen _ _).transport
  force live held dvd := by
    rw [attach_ping] at dvd
    exact (chosen _ _).force live held dvd ping_enforces
  fee good held hv hg bound := by
    rw [attach_ping]
    exact (chosen _ _).ping_range good held hv hg bound

variable (K) in
def release : BandKit K := ⟨_,valid K⟩

/-- Use the API band algebras as a port, given the accessor equality. -/
def unlocked [Finite L] [Nonempty L] (A : BandKit K) (e : A = release K)
    (z : Zoom ι) (F : Reel ι K L) : Port z F where
  band := A.val.alg z F
  eval := A.val.eval z F
  deep_iff live u h t b := by subst A; exact (chosen z F).deep_iff live u h t b
  transport := A.property.transport

end BSD.H.BN

end OAI.NumberTheory.BirchSwinnertonDyer
