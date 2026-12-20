module

public import OAI.NumberTheory.BSD.C10.Twins.Device.Located
public import OAI.NumberTheory.BSD.C10.Scan.Mold
import OAI.NumberTheory.BSD.Prob.Degree.Opt

/-!
# Locating the maximizers from molds

Their values pass to the limit, since one can compute a maximizing
objective already on the low side and compare it with the limit degree.
The defect check need only concern candidates coming from the low side.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

open HeckeWeil.AR ShaFiniteness Stage Filter
open scoped Topology

variable {G : PhaseGroup} {D : Deck G}

theorem Mold.exists_W {a : D.A.N.Obj} (M : Mold D a) (t) (p : Penalty a.Cut) :
    ∃ V, (D.A.nb a).Good V ∧ V ≤ M.cut ∧
      M.d V + t * len V - (p.push D.A.nG.cut).cost V = M.W t p := by
  let q := p.push D.A.nG.cut
  obtain ⟨V,h⟩ := ((D.A.nb a).closed_D.penalize q).exists_optOn M.cut (-(M.shift+t))
  refine ⟨V,h.reg,h.hi,?_⟩
  have hr : (D.A.nb a).D.reg V := h.reg
  rw [d, add_assoc, ← add_mul, add_sub_right_comm]
  have he := h.eqOn
  rw [Degree.d_penalize _ hr, neg_mul, sub_neg_eq_add] at he
  exact he

variable {A B : Stage} [B.Full] {F : AddFun A B} {X : A.Obj} {Y : B.Obj}
variable {g : F.Link X Y} {δ : Y.Cut → ℝ} {E : Degree Y.Cut}
variable {I : Type} {u : Ultrafilter I} {a : I → D.A.N.Obj}

theorem located_of_mold
    (M : ∀ i, Mold D (a i))
    (c : X.Cut → ∀ i, (a i).Cut)
    (hw : ∀ t (p : Penalty X.Cut),
      Tendsto (fun i => (M i).W t (p.push (fun x => c x i))) u
        (𝓝 (E.pressure t (p.push g.cut))))
    (h : ∀ (V : ∀ i, (D.A.nG.obj (a i)).Cut),
      (∀ i, (D.A.nb (a i)).Good (V i)) → (∀ i, V i ≤ (M i).cut) →
      ∃ U : Y.Cut, δ U = g.defect U ∧
        Tendsto (fun i => len (V i)) u (𝓝 (len U)) ∧
        (∀ x, Tendsto (fun i => gap (V i) (D.A.nG.cut (c x i))) u (𝓝 (gap U (g.cut x)))) ∧
        (∀ d, Tendsto (fun i => (M i).d (V i)) u (𝓝 d) → E.reg U ∧ d ≤ E.d U)) :
    Located g δ E := by
  intro t p
  let q (i) : Penalty (a i).Cut := p.push (fun x => c x i)
  choose V hv hvle hval using (fun i => (M i).exists_W t (q i))
  obtain ⟨U,hδ,hl,hg,hd⟩ := h V hv hvle
  have hcost : Tendsto (fun i => ((q i).push D.A.nG.cut).cost (V i)) u
      (𝓝 ((p.push g.cut).cost U)) := by
    simp only [q, Penalty.push_push, Penalty.push_cost]
    exact p.tendsto_sum (fun x _ => hg x)
  have ht := ((hw t p).add hcost).sub (hl.const_mul t)
  obtain ⟨hr,hle⟩ := hd _ (ht.congr fun i => by
    change (M i).W t (q i) + _ - _ = _
    rw [← hval, sub_add_cancel, add_sub_cancel_right])
  exact ⟨U,hr,hδ, le_antisymm (E.le_pressure hr _ _)
    (le_sub_iff_add_le.mpr (sub_le_iff_le_add.mp hle))⟩

end OAI.NumberTheory.BSD.C10
