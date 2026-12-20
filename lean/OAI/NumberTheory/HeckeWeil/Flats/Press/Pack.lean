module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Row
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Facts

/-! Reordering the lane-space by an additive equivalence.

For reinterpreting old row on `B × Y × Vec k` after picking a mixer, preserving potential
and contraction.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

variable {B D X Y J : Type} [AddCommGroup X] [AddCommGroup Y]
  (σ : Y ≃+ X)

/-- Position in old coordinates. -/
def sendPos : B × Y ≃ B × X := (Equiv.refl _).prodCongr σ.toEquiv

/-- Reorder frame. -/
def Frame.pack (f : Frame D B X) : Frame D B Y where
  dart b p := (sendPos σ).symm (f.dart b p)

lemma Frame.send_pack (f : Frame D B X) (p z) :
    sendPos σ ((f.pack σ).send p z) = f.send p (sendPos σ z) := by
  simp [send, pack, sendPos]

/-- Reorder fabric. -/
def Fabric.pack (f : Fabric D B X) : Fabric D B Y :=
  ⟨f.graph.pack σ, fun z => f.w (sendPos σ z)⟩

namespace Fabric

variable (f : Fabric D B X)

lemma good_pack (h : f.Good) : (f.pack σ).Good :=
  ⟨fun p z => (sendPos σ).injective (by
    dsimp only [pack]
    rw [Frame.send_pack, Frame.send_pack, h.1]),
    fun z p => by dsimp only [pack]; rw [Frame.send_pack]; exact h.2 _ _⟩

lemma vol_pack [Fintype D] (z p) : (f.pack σ).vol z p = f.vol (sendPos σ z) p := by
  cases p <;> rfl

variable [Fintype X] [Fintype Y]

lemma total_pack : (f.pack σ).total = f.total := by
  funext b p
  exact Equiv.sum_comp σ.toEquiv (fun x => f.w (b, x) p)

variable [Fintype D]

lemma rate_pack : (f.pack σ).rate = f.rate := by
  funext b p
  cases p <;> simp [rate, mean, total_pack, Fintype.card_congr σ.toEquiv]

variable [Fintype B]

lemma W_pack : (f.pack σ).W = f.W :=
  Equiv.sum_comp (sendPos σ) (fun z => ∑ d, f.w z (d, false))

lemma energy_pack : (f.pack σ).energy = f.energy :=
  Equiv.sum_comp (sendPos σ) (fun z => (f.load z : ℝ) ^ 2)

lemma n_pack : (f.pack σ).n = f.n := by
  unfold n live; rw [total_pack, Fintype.card_congr σ.toEquiv]

lemma potential_pack (w) : (f.pack σ).potential w = f.potential w := by
  simp [potential, V, n_pack, energy_pack, W_pack]

end Fabric

namespace Row

variable (r : Row D B X J)

/-- Reorder row. -/
def pack : Row D B Y J := ⟨r.graph.pack σ, r.gate ∘ sendPos σ⟩

lemma web_pack : (r.pack σ).web = r.web.pack σ := rfl

lemma eval_pack [Fintype X] [Fintype Y] [Fintype B] [Fintype D] (e) :
    (r.pack σ).eval (e ∘ sendPos σ) = r.eval e := by
  let ψ (x : Cable D B X → ℕ) (p : Cable D B Y) := x (sendPos σ p.1, p.2)
  have re : Reindex r.input (r.pack σ).input ψ := {
    maps _ h := mem_page.mpr fun p => mem_page.mp h (sendPos σ p.1, p.2)
    inj x _ y _ h := by
      funext ⟨z, d⟩
      obtain ⟨z, rfl⟩ := (sendPos σ).surjective z
      exact congrFun h (z, d)
    card := by rw [card_input, card_input, web_pack, Fabric.W_pack]
  }
  symm; apply re.sum
  intro x _
  symm
  refine Fintype.prod_equiv (sendPos σ) _ _ fun z => ?_
  dsimp only [pack, Function.comp_apply]
  congr 1
  funext ⟨d, t⟩
  cases t
  · rfl
  · simp [Frame.feed, ψ, Frame.send_pack]

end OAI.NumberTheory.HeckeWeil.Flats.Press.Row
