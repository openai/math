module
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Basic
public import OAI.NumberTheory.BSD.Cat.Ultra.Exact

/-!
# Additive operations for transport squares
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square
open Obj

variable {ι : Type*} {κ : Type*} {C : ι → Stage} {D : κ → Stage} {C' D' : Stage}
variable {ρ : κ → ι} {L : ∀ j, AddFun (C (ρ j)) (D j)} {R : AddFun C' D'}
  {T : Transport C C'} {B : Transport D D'} (σ : Square ρ L R T B)
variable {X X' : ∀ i, (C i).Obj} {x x' : C'.Obj} {Y Y' : ∀ j, (D j).Obj} {y y' : D'.Obj}
  {l : ∀ j, (L j).Link (X (ρ j)) (Y j)} {r : R.Link x y} {t : T.Link X x} {b : B.Link Y y}
  {l' : ∀ j, (L j).Link (X' (ρ j)) (Y' j)} {r' : R.Link x' y'} {t' : T.Link X' x'} {b' : B.Link Y' y'}

variable {σ}
namespace Compat

theorem prod (h : σ.Compat l r t b) (h' : σ.Compat l' r' t' b') :
    σ.Compat (fun j => (l j).prod (l' j)) (r.prod r') (t.prod t') (b.prod b') := by
  rw [compat_iff_mismatch]
  refine Iso.ext fun a => Prod.ext ?_ ?_
  · exact mismatch_test (t.rel_fst t') (b.rel_fst b')
      (fun j => (l j).rel_fst (l' j)) (r.rel_fst r') h a
  · exact mismatch_test (t.rel_snd t') (b.rel_snd b')
      (fun j => (l j).rel_snd (l' j)) (r.rel_snd r') h' a

theorem pi {α : Type} [Finite α]
    {X : α → ∀ i, (C i).Obj} {x : α → C'.Obj}
    {Y : α → ∀ j, (D j).Obj} {y : α → D'.Obj}
    {l : ∀ a j, (L j).Link (X a (ρ j)) (Y a j)} {r : ∀ a, R.Link (x a) (y a)}
    {t : ∀ a, T.Link (X a) (x a)} {b : ∀ a, B.Link (Y a) (y a)}
    (h : ∀ a, σ.Compat (l a) (r a) (t a) (b a)) :
    σ.Compat (fun j => AddFun.Link.pi fun a => l a j) (.pi r) (.pi t) (.pi b) := by
  rw [compat_iff_mismatch]
  refine Iso.ext fun v => funext fun a => ?_
  exact mismatch_test (Link.rel_eval t a) (Link.rel_eval b a)
    (fun j => AddFun.Link.rel_eval (fun a => l a j) a) (AddFun.Link.rel_eval r a) (h a) v

variable [T.Exact] [B.Exact] {U : ∀ i, (X i).Cut} {u : x.Cut} {V : ∀ j, (Y j).Cut} {v : y.Cut}

/-- Cut transfer commutes, even with no exactness hypotheses vertically. -/
theorem cut (h : σ.Compat l r t b) (U : ∀ i, (X i).Cut) :
    r.cut (t.cut U) = b.cut (fun j => (l j).cut (U (ρ j))) := by
  let t₀ := t.sub (t.rel_cut U)
  let l₀ := fun j => (L j).root (U (ρ j)).sub
  let r₀ := R.root (t.cut U).sub
  let b₀ := σ.bottom l₀ r₀ t₀
  have h₀ : σ.Compat l₀ r₀ t₀ b₀ := σ.compat_bottom ..
  have hb := (h₀.relHom h (t.rel_incl (t.rel_cut U))
    (fun j => (l₀ j).rel_map (l j) (U (ρ j)).incl)).mp (r₀.rel_map r _)
  rw [r.cut_eq_map_incl r₀, funext fun j => (l j).cut_eq_map_incl (l₀ j)]
  exact hb.range.eq.symm

theorem relCut (h : σ.Compat l r t b) (ht : t.relCut U u)
    (hl : ∀ j, (l j).relCut (U (ρ j)) (V j)) :
    r.relCut u v ↔ b.relCut V v := by
  unfold AddFun.Link.relCut Link.relCut
  rw [← ht.eq, h.cut, funext fun j => (hl j).eq]

theorem sub [∀ j, (L j).LExact] [R.LExact]
    (h : σ.Compat l r t b) (ht : t.relCut U u) (hb : b.relCut V v)
    (hl : ∀ j, (l j).relCut (U (ρ j)) (V j)) (hr : r.relCut u v) :
    σ.Compat (fun j => (l j).sub (hl j)) (r.sub hr) (t.sub ht) (b.sub hb) :=
  h.of_injective (t.rel_incl ht) (b.rel_incl hb)
    (fun j => (l j).rel_incl (hl j)) (r.rel_incl hr) v.incl_injective

theorem quot [∀ j, (L j).RExact] [R.RExact]
    (h : σ.Compat l r t b) (ht : t.relCut U u) (hb : b.relCut V v)
    (hl : ∀ j, (l j).relCut (U (ρ j)) (V j)) (hr : r.relCut u v) :
    σ.Compat (fun j => (l j).quot (hl j)) (r.quot hr) (t.quot ht) (b.quot hb) :=
  h.of_surjective (t.rel_proj ht) (b.rel_proj hb)
    (fun j => (l j).rel_proj (hl j)) (r.rel_proj hr) v.proj_surjective

end Compat
end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square
