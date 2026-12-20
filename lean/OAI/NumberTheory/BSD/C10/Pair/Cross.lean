module

public import OAI.NumberTheory.BSD.MRP.Approx
public import OAI.NumberTheory.BSD.Cat.External.Tensor
import OAI.NumberTheory.BSD.Cat.Ultra.LimitMore

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C10.Pair
open ShaFiniteness Stage Transport HeckeWeil.AR Filter Topology
open scoped ShaFiniteness.Stage.Transport.External

variable {C : Stage} [C.Tensor] [C.Full]

abbrev CrossApprox {x y : C.Obj} (z : (x ⊗ₒ y).Cut) :=
  MRP.Approximable (fun _ : Unit => x) (fun _ : Unit => y) (fun _ _ => z)

namespace CrossApprox
variable {x y : C.Obj}

theorem cross (u : x.Cut) (v : y.Cut) : CrossApprox (u.cross v) :=
  MRP.Approximable.cross _ _

theorem iInf {α : Sort*} (z : α → (x ⊗ₒ y).Cut) (h : ∀ i, CrossApprox (z i)) :
    CrossApprox (⨅ i, z i) :=
  MRP.Approximable.iInf_any h

theorem slot [C.TensorVol] [C.TensorFlat] {z : (x ⊗ₒ y).Cut} (h : CrossApprox z)
    {x' y' : C.Obj} (a : Slot x x') (b : Slot y y') :
    CrossApprox ((a.tens b).cut z) :=
  MRP.Approximable.slot h _ _

end CrossApprox

variable {ι : Type*} {x y : ι → C.Obj}

def UniformApprox (z : ∀ i, (x i ⊗ₒ y i).Cut) :=
  ∀ ε : ℝ, 0 < ε → ∃ n, ∀ i, MRP.Approximates
    (fun _ : Unit => x i) (fun _ : Unit => y i) (fun _ _ => z i) n ε

namespace UniformApprox
variable {z w : ∀ i, (x i ⊗ₒ y i).Cut}

theorem top : UniformApprox (x := x) (y := y) (fun _ => ⊤) :=
  fun _ h => ⟨0, fun _ => MRP.Approximates.top h.le⟩

theorem inf (hz : UniformApprox z) (hw : UniformApprox w) :
    UniformApprox (fun i => z i ⊓ w i) := by
  intro ε h
  obtain ⟨m,hm⟩ := hz _ (half_pos h)
  obtain ⟨n,hn⟩ := hw _ (half_pos h)
  exact ⟨_, fun i => ((hm i).inf (hn i)).mono_error (add_halves ε).le⟩

theorem iInf {α : Type*} [Finite α] (u : ∀ (_ : α) i, (x i ⊗ₒ y i).Cut)
    (h : ∀ j, UniformApprox (u j)) :
    UniformApprox (fun i => ⨅ j, u j i) := by
  classical
  have key (s : Finset α) : UniformApprox (s.inf u) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.inf_empty]; exact top
    | insert _ _ _ ih => rw [Finset.inf_insert]; exact inf (h _) ih
  let := Fintype.ofFinite α
  simpa [Finset.inf_eq_iInf, ← iInf_apply] using key Finset.univ

theorem slot [C.TensorFlat] [C.TensorVol] {r s : C.Obj} {u : (r ⊗ₒ s).Cut}
    (h : CrossApprox u) (a : ∀ i, Slot r (x i)) (b : ∀ i, Slot s (y i)) :
    UniformApprox (fun i => ((a i).tens (b i)).cut u) := by
  intro ε hε
  obtain ⟨n,hn⟩ := h ε hε
  exact ⟨n, fun i => hn.slot (fun _ => a i) (fun _ => b i)⟩

variable {L : Stage} [L.Tensor] [L.Full] {P : Transport (fun _ : ι => C) L}
variable [P.Monoidal] [P.Exact] {X Y : P.External}

theorem limit {l : Ultrafilter ι} (hl : P.Limit l)
    (Z : (X ⊗ₓ Y).Cut)
    (h : UniformApprox (x := X.fin) (y := Y.fin) Z.fin) :
    CrossApprox (x := X.lim) (y := Y.lim) Z.lim := by
  intro ε hε
  obtain ⟨n,hn⟩ := h ε hε
  choose a b hab using hn
  let u (k : Fin n) : X.Cut := ⟨fun i => a i k (), _, rfl⟩
  let v (k : Fin n) : Y.Cut := ⟨fun i => b i k (), _, rfl⟩
  refine ⟨n, fun k _ => (u k).lim, fun k _ => (v k).lim, fun _ _ => ?_⟩
  let w := Finset.univ.inf fun k => (u k).cross (v k)
  suffices H : d1 Z.lim w.lim ≤ ε * (X ⊗ₓ Y).lim.vol by
    rw [External.Cut.finset_inf_lim, Finset.inf_eq_iInf] at H
    simpa [dist_eq_d1] using H
  refine le_of_tendsto_of_tendsto' (hl.tendsto_d1_one Z.link w.link)
    ((hl.tendsto_vol_one (X ⊗ₓ Y).link).const_mul ε) (fun i => ?_)
  rw [External.Cut.finset_inf_fin, Finset.inf_eq_iInf]
  simpa [dist_eq_d1] using hab i () ()

end UniformApprox
end OAI.NumberTheory.BSD.C10.Pair
