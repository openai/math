module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Climate
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Cut

/-!
# Calculus of charges

For estimates: at a given cost we can buy a desired property of any ensuing
Sky, for any tilt ≥1. Additive for any finite collection of purchases.
Also constructors for common charges.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


open MeasureTheory NNReal

variable {ι : Type}

structure Future (Y : Sky ι) where
  Z : Sky ι
  f : Y.R →+* Z.R
  moves : Sky.Moves f
  c : ℝ≥0
  tilt : 1 ≤ c

def Future.Pays {Y : Sky ι} {a : ℝ} (s : Future Y) (j : Y.Charge a) : Prop :=
  s.Z.Tick s.c (-j.high) (s.f j.x)

def Sky.Charge.cost {Y : Sky ι} {a : ℝ} (j : Y.Charge a) (μ : Measure (Mom ι)) : ℝ :=
  j.plot.fee μ a (j.high - j.low)

/-- The property P is achievable at this cost, as a consequence of some
finite collection of charges. -/
def Buy (μ : Measure (Mom ι)) (a : ℝ) (Y : Sky ι) (cost : ℝ) (P : Future Y → Prop) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (job : κ → Y.Charge a),
    (∑ k, (job k).cost μ) ≤ cost ∧ ∀ s : Future Y, (∀ k, s.Pays (job k)) → P s

namespace Buy

variable {μ : Measure (Mom ι)} {a : ℝ} {Y : Sky ι} {b c : ℝ} {P Q : Future Y → Prop}

theorem relax (h : Buy μ a Y b P) (hle : b ≤ c) : Buy μ a Y c P :=
  let ⟨κ, inst, job, h₁, h₂⟩ := h
  ⟨κ, inst, job, h₁.trans hle, h₂⟩

theorem imp (h : Buy μ a Y b P) (k : ∀ s, P s → Q s) : Buy μ a Y b Q :=
  let ⟨κ, inst, job, h₁, h₂⟩ := h
  ⟨κ, inst, job, h₁, fun s hs => k s (h₂ s hs)⟩

theorem free (h : ∀ s, P s) : Buy μ a Y 0 P :=
  ⟨Empty, inferInstance, Empty.elim, by simp, fun s _ => h s⟩

theorem add (h : Buy μ a Y b P) (k : Buy μ a Y c Q) :
    Buy μ a Y (b+c) (fun s => P s ∧ Q s) := by
  obtain ⟨κ, i, j, hj, hp⟩ := h
  obtain ⟨κ', i', j', hj', hq⟩ := k
  refine ⟨κ ⊕ κ', inferInstance, Sum.elim j j', ?_,
    fun s hs => ⟨hp s (fun x => hs (.inl x)), hq s (fun x => hs (.inr x))⟩⟩
  rw [Fintype.sum_sum_type]
  exact add_le_add hj hj'

section

variable {I : Type} [Fintype I] {R : I → Future Y → Prop}

theorem sum {cost : I → ℝ} (h : ∀ i, Buy μ a Y (cost i) (R i)) :
    Buy μ a Y (∑ i, cost i) (fun s => ∀ i, R i s) := by
  choose κ inst job hj hr using h
  refine ⟨Σ i, κ i, inferInstance, fun x => job x.1 x.2, ?_,
    fun s hs i => hr i s (fun x => hs ⟨_,x⟩)⟩
  rw [Fintype.sum_sigma]
  exact Finset.sum_le_sum fun i _ => hj i

theorem all (h : ∀ i, Buy μ a Y b (R i)) :
    Buy μ a Y (Fintype.card I * b) (fun s => ∀ i, R i s) := by
  simpa using sum h

theorem tiny (h : ∀ i, ∀ ε > 0, Buy μ a Y ε (R i)) {ε : ℝ} (he : 0 < ε) :
    Buy μ a Y ε (fun s => ∀ i, R i s) := by
  let n := (Fintype.card I : ℝ)
  have hn : 0 < n+1 := by unfold n; positivity
  refine (all (fun i => h i _ (div_pos he hn))).relax ?_
  change n * _ ≤ ε
  rw [← mul_div_assoc, div_le_iff₀ hn]
  linarith

end

/-- Elementary charge. -/
theorem charge (D : Plot ι) {x : Y.R} {l h : ℝ} (hp : D.capped a)
    (hx : Y.has D x) (ha : Y.away x) (hl : Y.better 2 l x) (hle : l ≤ h)
    (hb : D.fee μ a (h-l) ≤ b) :
    Buy μ a Y b (fun s => s.Z.Tick s.c (-h) (s.f x)) := by
  let j : Y.Charge a := ⟨D,l,h,x,ha,hx,hl,hle,hp⟩
  refine ⟨Unit, inferInstance, fun _ => j, ?_, fun _ hs => hs ()⟩
  change j.cost μ ≤ b at hb
  simpa using hb

private theorem rad_cap (p : Page ι) (r : ℝ) (L : Cuts ι) :
    (plot p ((radial,r)::L)).capped a := by
  refine ⟨r, fun ξ h => ?_⟩
  simpa using (((inside_plot ..).mp h.2) radial r (by simp)).le

variable {e : Aspect} {M : ℝ} {x : Y.R} {l h r t : ℝ} {p : Page ι} {j : Side ι}

theorem tail (ht : Temperate μ e M) (ha : 0 < a)
    (hr : 0 < r) (hx : Y.Edge p radial r x)
    (hy : Y.Edge p (-side e j) (-t) x) (hd : 0 < t)
    (hl : Y.better 2 l x) (hle : l ≤ h) (hw : h-l ≤ r) :
    Buy μ a Y (M*r^2 / t^2) (fun s => s.Z.Tick s.c (-h) (s.f x)) := by
  refine charge _ (rad_cap p r [(-side e j, -t)]) ?_ (hy.away (by linarith)) hl hle
    (ht.tail j _ ha hr hw hd ?_)
  · rw [Sky.has_plot]
    intro v d hv
    simp at hv
    rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hx
    · exact hy
  · intro ξ hξ
    replace hξ := (inside_plot ..).mp hξ
    exact ⟨by simpa using hξ radial r (by simp),
      by simpa using hξ (-side e j) (-t) (by simp)⟩

theorem strip (ht : Temperate μ e M) (ha : 0 < a)
    (hr : 0 < r) (hx : Y.Edge p radial r x)
    {u d : ℝ} (hy : Y.Edge p (-side e j) (-t) x) (hz : Y.Edge p (side e j) u x)
    (htu : t ≤ u) (hd : 0 < d) (hgap : d ≤ t ∨ u ≤ -d)
    (hl : Y.better 2 l x) (hle : l ≤ h) (hw : h-l ≤ r) :
    Buy μ a Y (M*r^2*(u-t) / d^3) (fun s => s.Z.Tick s.c (-h) (s.f x)) := by
  have away := hgap.elim (fun h => hy.away (by linarith)) (fun h => hz.away (by linarith))
  refine charge _ (rad_cap p r [(-side e j, -t), (side e j, u)]) ?_ away hl hle
    (ht.signed j _ ha hr hw hd htu hgap ?_)
  · rw [Sky.has_plot]
    intro v b hv
    simp at hv
    rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hx
    · exact hy
    · exact hz
  · intro ξ hξ
    replace hξ := (inside_plot ..).mp hξ
    exact ⟨by simpa using hξ radial r (by simp),
      by simpa using hξ (-side e j) (-t) (by simp),
      hξ _ _ (by simp)⟩

end Buy
end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
