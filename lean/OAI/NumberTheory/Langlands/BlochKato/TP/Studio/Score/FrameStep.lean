module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Score.Crate

/-!
# Snapshots: tail quasi-isomorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Score

open Lens DC

variable {R : Type} [Ring R]

lemma quasi_criterion {X Y : DC R} (f : X ⟶d Y) (i : Function.Injective f.f)
    (strip : ∀ x y, Y.d y = f.f x → ∃ a z, y = f.f a + Y.d z) :
    f.Quasi := by
  intro k
  constructor
  · apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro u hu
    obtain ⟨x,hp,hx,rfl⟩ := X.exists_cls u
    rw [LinearMap.mem_ker, f.H_cls k hx,
      Y.cls_eq_zero (f.homog hp) (f.cycle hx)] at hu
    obtain ⟨y,hy⟩ := hu
    obtain ⟨a,z,rfl⟩ := strip _ _ hy
    rw [map_add, Y.dd, add_zero, f.d_f] at hy
    exact (X.cls_eq_zero hp hx).mpr ⟨a,i hy⟩
  · intro v
    obtain ⟨y,_,hy,rfl⟩ := Y.exists_cls v
    obtain ⟨x,z,rfl⟩ := strip 0 y (by rw [hy,map_zero])
    have hx : X.d x = 0 := i (by simpa using hy)
    exact ⟨X.cls k x, by rw [f.H_cls k hx, Y.cls_add k (f.cycle hx) (Y.dd _), Y.cls_d, add_zero]⟩

variable {M D : Type} [AddCommGroup M] [Module R M] [AddCommMonoid D]
variable (s : Score D) {p : D → Submodule R M}

/-- Channel Mayer–Vietoris identities for insertion of layer `n`. -/
def Clear (p : D → Submodule R M) (n : ℕ) : Prop :=
  ∀ i : Dot n,
    p (s.bill i.l) ⊓ p (s.bill i.r) ≤ p (s.bill i) ∧
    p (s.bill i.b) ≤ p (s.bill i.l) ⊔ p (s.bill i.r)

def thread (hp : s.Ramp p) (n) :
    (s.crate hp n).cx ⟶d (s.crate hp (n+1)).cx :=
  (step R M n).restrict _ _ (s.step_crate hp)

lemma clear_quasi (hp : s.Ramp p) (n) (h : s.Clear p n) : (s.thread hp n).Quasi := by
  apply quasi_criterion
  · intro x y e
    exact Subtype.ext (step_inj R M n (congrArg Subtype.val e))
  intro x y hy
  have peel (i : Dot n) :
      ∃ a b, a ∈ p (s.bill i.l) ∧ b ∈ p (s.bill i.r) ∧ a - b = y.val i.b := by
    obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp ((h i).2 ((s.mem_crate hp _).mp y.2 _))
    exact ⟨a,-b,ha,(p _).neg_mem hb,by rw [sub_neg_eq_add,e]⟩
  choose l r hl hr e using peel
  let z : (s.crate hp (n+1)).cx := ⟨glue l r 0,(s.mem_crate hp _).mpr (by
    rintro (i|i|i)
    · exact hl i
    · exact hr i
    · exact (p _).zero_mem)⟩

  let C := (s.crate hp (n+1)).cx
  let w : C := y - C.d z
  have wb : both w.val = 0 := by
    change both (y.val - delta R M _ (glue l r 0)) = 0
    rw [both_sub, delta_succ, both_glue, both_glue, left_glue, right_glue, map_zero, sub_zero,
      sub_eq_zero]
    exact (funext e).symm
  have dw : C.d w = (s.thread hp n).f x := by
    rw [show w = _ from rfl, ← hy, map_sub, C.dd, sub_zero]
  have lr : left w.val = right w.val := by
    have db : both (delta R M _ w.val) = 0 := congrArg (fun u : C => both u.val) dw
    rwa [delta_succ, both_glue, wb, map_zero, sub_zero, sub_eq_zero] at db
  have a : left w.val ∈ (s.crate hp n).space := by
    rw [mem_crate]
    intro i
    have wh := (s.mem_crate hp _).mp w.2
    exact (h i).1 ⟨wh _, by rw [lr]; exact wh _⟩
  refine ⟨⟨_,a⟩,z, sub_eq_iff_eq_add.mp (Subtype.ext ?_)⟩
  change w.val = glue (left w.val) (left w.val) 0
  exact ternary rfl lr.symm wb

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Score
