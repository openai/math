module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Integer
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Models.ModelFuel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Related

/-!
# Compatibility bridge

If a chart satisfies the energy axiom and a pair of tests have genuine
degrees on exactly its regular domain, the pair is compatible. We use
a scalar energy criterion after further charging the first direction.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal
open scoped NNReal

universe u

open Chart Join

/-- Scalar input to compatibility: energy criterion. Here the two
models have exactly the same domain. -/
class AxialCriterion : Prop where
  compat {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
      {p : L → Prop} {d f : L → ℝ} {D E : Degree L} {c : ℝ}
      (hd : Models p d D) (he : Models p f E)
      (hD : D.hn.L2) (hE : E.hn.L2)
      (h : ∀ {K : Type} [Fintype K] (u : K → L) (s : K → ℝ),
        (∀ i, p (u i)) → (∀ i, 0 ≤ s i) → ∀ t : ℝ, 0 < t →
        (fuel p (d + bill u s)).toReal + 2*t*(c + ∑ i, s i * f (u i)) ≤
          (fuel p (d + bill u s + t • f)).toReal) :
    D.Compat E c

variable {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
  {D E : Degree L}

omit [CutOK L] in
lemma Models.combine {p : L → Prop} {d f}
    (hd : Models p d D) (he : Models p f E) (t : ℝ≥0) :
    Models p (d + (t:ℝ) • f) (D + t • E) :=
  hd.add (by intro x hx; simp [he.on hx])

lemma Packet.rect_of_related {p : L → Prop} {α : Type*} {P : Packet L α}
    (hd : Models p P.a D) (he : Models p P.b E) (h : Related D E P.e) :
    P.Rect p := by
  intro t ht
  have hr := h.rectangle ⟨t,ht.le⟩
  erw [hd.energy_eq,(hd.combine he _).energy_eq] at hr
  exact hr

namespace AX

variable [AxialCriterion.{u}]
  {ι : Type} [Fintype ι] {c : Chart L ι} {κ : Fin 2 → ℝ} {e : Form (Test ι)}
variable {I J : Type} [Fintype I] [Fintype J]
  {X : Probes ι I} {Y : Probes ι J}

lemma related_reach (h : AX c κ e) {R}
    (hr : (c.packet κ e X Y).Reach (fun x p => c.reg x ∧ X.Allowed Y p) R)
    (hd : Models c.reg R.a D) (he : Models c.reg R.b E) :
    Related D E R.e := by
  obtain ⟨ha,hb⟩ := warm_reach (h.toBaseAX.warm X.mem) (h.toBaseAX.warm Y.mem) hr
  have hD := hd.warm_iff.mp ha
  have hE := he.warm_iff.mp hb
  exact ⟨AxialCriterion.compat hd he hD hE (Rect.axial (h.rect X Y) hr),hD,hE⟩

lemma related_charge (h : AX c κ e)
    (hd : Models c.reg (c.d X.test) D) (he : Models c.reg (c.d Y.test) E)
    {K : Type} [Fintype K] {u : K → L} {r : K → Lor (I × J)}
    (hu : ∀ i, c.reg (u i)) (hr : ∀ i, X.Allowed Y (r i))
    {s t : K → ℝ≥0} (hs : ∀ i, (r i).1 = s i) (ht : ∀ i, (r i).2.1 = t i) :
    Related (D + bonusDeg u s) (E + bonusDeg u t)
      ((c.packet κ e X Y).charge u r).e := by
  apply h.related_reach (X:=X) (Y:=Y)
    (Packet.Reach.refl.charge fun i => ⟨hu i,hr i⟩)
  · simp only [packet_charge_a,hs]
    exact hd.add_bonus u s
  · simp only [packet_charge_b,ht]
    exact he.add_bonus u t

lemma related (h : AX c κ e) {x y} (hx : x ∈ tests ι) (hy : y ∈ tests ι)
    (hd : Models c.reg (c.d x) D) (he : Models c.reg (c.d y) E) :
    Related D E (e x y) := by
  obtain ⟨X,hX⟩ := Probes.exists_eq hx
  obtain ⟨Y,hY⟩ := Probes.exists_eq hy
  have hc : e x y = (c.packet κ e X Y).e := by
    change _ = e X.test Y.test
    rw [hX,hY,h.sym,e.sym x (sym y),h.sym,e.sym]
  rw [hc]
  apply h.related_reach .refl
  · change Models _ (c.d X.test) D
    rw [hX]; exact hd.congr (fun _ hu => (c.deg_sym hu _).symm)
  · change Models _ (c.d Y.test) E
    rw [hY]; exact he.congr (fun _ hu => (c.deg_sym hu _).symm)
