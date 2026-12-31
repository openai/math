module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Typed.Fits.Valid
public import OAI.NumberTheory.Langlands.BlochKato.Price.Room

/-!
# Matching typed supplies
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Typed
open Filter
open scoped Classical

variable {O I K : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
variable {C : Pre O K s} {D : Panel K C.S} (R : Fits C.toBase D)

theorem supplies {X Y : Fmt C.S} {α : Type} (x : α → D.T X) (y : α → D.T Y) :
    C.Gives s (R.ink ∘ x) (R.ink ∘ y) ↔ ∃ f : Mor X Y, ∀ j, D.map f (x j) = y j := by
  constructor
  · rintro ⟨p,_,a,h⟩
    let b i := if i ∈ p then a i else X i
    have eb : C.toBase.op p b = C.toBase.op p a :=
      C.toBase.op_congr fun _ hi => ite_eq_left hi
    let f : Mor X Y :=
      { val := fun i => Y i * (b i * X i)
        l := fun i => by rw [← mul_assoc,Y.idem]
        r := fun i => by rw [mul_assoc,mul_assoc,X.idem]
        fin := by
          have he : ∀ᶠ i in cofinite, i ∉ p := by simp [eventually_cofinite]
          filter_upwards [X.fin,Y.fin,he] with i hx hy hi
          have eq : b i = X i := ite_eq_right hi
          rw [eq,X.idem,hx,hy,(C.S i).idem (C.S i).obj_e] }
    refine ⟨f, fun j => R.inj ?_⟩
    obtain ⟨q,hq,hpq⟩ := (f.eventually_source.and (eventually_ge_atTop p)).exists
    have ex := C.toBase.op_fix (p := q) (fun i _ => R.fixed (x j) i)
    have ey := C.toBase.op_fix (p := q) (fun i _ => R.fixed (y j) i)
    have ea : C.toBase.op q b (R.ink (x j)) = R.ink (y j) := by
      rw [C.toBase.op_of_subset hpq, eb]
      · exact h j
      · intro i _ hi
        rw [show b i = X i from ite_eq_right hi, R.fixed (x j) i]
    rw [R.action f q hq]
    unfold f
    dsimp only
    rw [← C.toBase.op_op,← C.toBase.op_op,ex,ea,ey]
  · rintro ⟨f,h⟩
    obtain ⟨p,hp⟩ := f.eventually_source.exists
    refine ⟨p, fun i _ => i.2, f, fun j => ?_⟩
    rw [Function.comp_apply,Function.comp_apply, ← R.action _ _ hp,h]

theorem at_patch {α : Type} [Finite α] (v : α → C.V) (p : Set I) :
    (∀ j, C.Lives p (v j)) ↔
      ∃ X : Fmt C.S, (∀ i, i.val ∉ p → X i = (C.S i).e) ∧
        ∀ j, ∃ x : D.T X, R.ink x = v j := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := C.valid.localize_all v
    let r := q.filter fun i => i.val ∈ p
    obtain ⟨X,g,e⟩ := Fmt.on_patch (p := r)
      (P := fun i a => ∀ j, C.act i a (v j) = v j)
      (fun i _ => C.toBase.seat C.valid.support i v)
    refine ⟨X, fun i hi => e i (by simp [r,hi]), fun j => (R.image X _).1 ?_⟩
    intro i
    by_cases hi : i ∈ r
    · exact g i hi j
    rw [e i hi]
    by_cases hp : i.val ∈ p
    · exact hq j i (fun a => hi (Finset.mem_filter.mpr ⟨a,hp⟩))
    · exact h j i hp
  · rintro ⟨X,e,g⟩ j i hi
    obtain ⟨x,h⟩ := g j
    rw [← e i hi,← h,R.fixed x i]

end Typed
end OAI.NumberTheory.Langlands.BlochKato.Price
