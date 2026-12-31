module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Flow
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Thicket.Name

/-!
# Completion from flowing
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Thicket

open Set Filter
open scoped Topology

variable {W : Field} {X Y : W.I → Type}
    [∀ i, MulAction (W.E i).M (X i)] [∀ i, MulAction (W.E i).M (Y i)]

private theorem solveObj [∀ i, Nonempty (Y i)]
    (R : ∀ i, Set (X i × Y i))
    (r : ∀ᶠ i in W.u, (W.E i).Stable (R i))
    (x : Obj W X)
    (h : ∀ᶠ ω in W.F.env, ∃ y, (rep x ω, y) ∈ R (W.F.idx ω)) :
    ∃ y, ∀ᶠ ω in W.F.env, (rep x ω, rep y ω) ∈ R (W.F.idx ω) := by
  obtain ⟨c,x,rfl⟩ := exists_make x
  let Z (i) (p : (Unit → W.d i) × Y i) := ((c i).f (p.1 ()),p.2)
  have eq (i) : (W.E i).Equivar (Z i) := fun m _ => Prod.ext ((c i).eq m _) rfl
  let g (i) (a) := Classical.epsilon (fun y => ((c i).f a,y) ∈ R i)
  choose d hd using fun i => covers_pair (W.E i) (W.κ i) (fun a _ => g i a)
  obtain ⟨y,k⟩ := witness (W := W) d (fun i => Z i ⁻¹' R i)
    (r.mono fun i a => a.preimage (eq i)) (fun _ => x) (by
      filter_upwards [h,rep_make c x] with ω b e
      rw [e] at b
      exact ⟨_,hd _ (W.F.rep x ω) Classical.ofNonempty,Classical.epsilon_spec b⟩)
  refine ⟨make d y,?_⟩
  filter_upwards [k,rep_make c x] with ω b e
  rw [e]; exact b

/-- Realize the output of an equivariant map if its range is covered. -/
private theorem output {α : Type} [Finite α] (d : Charts W Y)
    (f : ∀ i, (α → W.d i) → Y i)
    (eq : ∀ i, (W.E i).Equivar (f i))
    (sub : ∀ᶠ i in W.u, ∀ x, f i x ∈ range (d i).f)
    (x : α → W.F.X) :
    ∃ y, ∀ᶠ ω in W.F.env, rep (make d y) ω =
      f (W.F.idx ω) (fun j => W.F.rep (x j) ω) :=
  witness d (fun i => {p | p.2 = f i p.1})
    (.of_forall (fun i m _ h => (congrArg (m • ·) h).trans (eq i m _).symm)) x
    (((over W).eventually sub).mono fun _ r => ⟨_,r _,rfl⟩)

private theorem pairObj [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)]
    (x : Obj W X) (y : Obj W Y) :
    ∃ z : Obj W (fun i => X i × Y i), ∀ᶠ ω in W.F.env, rep z ω = (rep x ω,rep y ω) := by
  obtain ⟨a,x,rfl⟩ := exists_make x
  obtain ⟨b,y,rfl⟩ := exists_make y
  choose d hd using fun i => covers_pair (W.E i) (W.κ i) (fun p q => ((a i).f p,(b i).f q))
  obtain ⟨z,h⟩ := output (Y := fun i => X i × Y i) d
    (fun i t => ((a i).f (t false),(b i).f (t true)))
    (fun i m _ => Prod.ext ((a i).eq m _) ((b i).eq m _))
    (.of_forall (fun i _ => hd i _ _)) (Bool.rec x y)
  refine ⟨make d z,?_⟩
  filter_upwards [h,rep_make a x,rep_make b y] with ω g r s
  rw [r,s]; exact g

private theorem stoneObj [∀ i, Nonempty (X i)]
    (h : ∀ᶠ i in W.u, Cardinal.mk (X i) ≤ W.κ i) :
    W.F.target.Stone (Obj W X) := by
  let d : Charts W X := fun _ => Classical.epsilon (fun c => Function.Surjective c.f)
  apply W.F.stone.quotient (make_eq d) _ (read_eqs d d)
  intro x
  obtain ⟨c,x,rfl⟩ := exists_make x
  obtain ⟨y,g⟩ := output d (fun i t => (c i).f (t ())) (fun i m _ => (c i).eq m _)
    (h.mono fun i k _ => Classical.epsilon_spec (surj _ _ k) _) (fun _ => x)
  refine ⟨y,ext ?_⟩
  filter_upwards [g,rep_make c x] with ω r s
  rw [s]; exact r

private def predicate (A : ∀ i, Set (X i)) : Set (Obj W X) :=
  {x | ∀ᶠ ω in W.F.env, rep x ω ∈ A (W.F.idx ω)}

private theorem pem (A : ∀ i, Set (X i)) (c : Charts W X) :
    make c ⁻¹' predicate A = one W (fun i => (c i).f ⁻¹' A i) := by
  ext x
  simp only [predicate,one,mem_preimage,mem_ofPred_eq]
  refine eventually_congr ?_
  filter_upwards [rep_make c x] with ω e
  rw [e]; rfl

private theorem reflectObj (A B : ∀ i, Set (X i))
    (b : ∀ᶠ i in W.u, (W.E i).Stable (B i))
    (h : W.F.target.h (predicate A) (predicate B) = 0) :
    predicate A ⊆ predicate B := by
  intro x
  obtain ⟨c,x,rfl⟩ := exists_make x
  have k : W.F.target.Compact (make c ⁻¹' predicate B) := by
    rw [pem]
    exact one_compact W (b.mono fun i s => s.preimage (c i).eq)
  exact W.F.stone.reflect k (A := make c ⁻¹' predicate A)
    (le_zero_iff.mp (((make_eq c).h_preimage_le ..).trans_eq h)) (a := x)

private theorem costObj [∀ i, Nonempty (X i)]
    (A B : ∀ i, Set (X i))
    (a : ∀ᶠ i in W.u, (W.E i).Stable (A i))
    (b : ∀ᶠ i in W.u, (W.E i).Stable (B i)) :
    Tendsto (fun i => W.s i * (W.E i).h (A i) (B i)) W.u
      (𝓝 (W.F.target.h (predicate A) (predicate B))) := by
  let value (c : Charts W X) :=
    W.F.target.h (make c ⁻¹' predicate A) (make c ⁻¹' predicate B)
  have chart (c : Charts W X) : Tendsto
      (fun i => W.s i * (W.E i).h ((c i).f ⁻¹' A i) ((c i).f ⁻¹' B i)) W.u (𝓝 (value c)) := by
    unfold value
    rw [pem,pem]
    exact one_cost W (a.mono fun i s => s.preimage (c i).eq)
      (b.mono fun i s => s.preimage (c i).eq)
  choose d eq using fun i => priced (W.E i) (W.κ i) (A i) (B i)
  have lim : Tendsto (fun i => W.s i * (W.E i).h (A i) (B i)) W.u (𝓝 (value d)) :=
    (chart d).congr fun i => congrArg (W.s i * ·) (eq i)
  suffices value d = W.F.target.h (predicate A) (predicate B) from this ▸ lim
  refine le_antisymm ((make_eq d).h_preimage_le ..) (W.F.target.h_le.mpr ?_)
  intro x hx
  obtain ⟨c,x,rfl⟩ := exists_make x
  have le : value c ≤ value d := le_of_tendsto_of_tendsto' (chart c) lim fun i =>
    mul_le_mul_right ((c i).eq.h_preimage_le ..) _
  exact (W.F.target.le_h (show x ∈ make c ⁻¹' predicate A from hx)
    (make c ⁻¹' predicate B)).trans le

private theorem gather (W : Field) : Nonempty (Transfer W.E W.u W.s W.κ) :=
  ⟨{
    target := W.F.target
    Ω := W.F.Ω
    idx := W.F.idx
    env := W.F.env
    projection := W.F.projection
    Obj := fun X => Obj W X
    inh := by intros; infer_instance
    rep := rep
    eq_of_eventually := ext
    pairing := pairObj
    preserve := preserve
    solve := solveObj
    stone := fun _ => stoneObj
    reflect := fun A B _ => reflectObj A B
    tendsto := costObj
  }⟩

public theorem thicket (f : Flowing) : Completion := by
  intro I E u s κ pos fin
  obtain ⟨F⟩ := f (fun i => free (E i) (κ i)) u s pos fin
  exact gather ⟨_,E,κ,u,s,F⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Thicket
