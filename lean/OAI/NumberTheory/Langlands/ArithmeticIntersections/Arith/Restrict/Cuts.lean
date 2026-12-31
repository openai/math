module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict.Returns
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TokenRange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict.Reflection
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Availability of subobjects
-/

@[expose] public section

noncomputable section

open Set Function Filter Cardinal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict

open scoped Ac
open Token

variable {R S : Arith}

def Has (D : Set R.Token) (s : Side) {X : s.cat R} (U : Sb X) : Prop :=
  ∃ (Y : s.cat R) (f : Mor Y X), Token.arr s f ∈ D ∧ f.range = U

variable {D : Set R.Token} {s : Side}

theorem has_reflect {X : s.cat R} (U : Sb X) : Reflects fun D => Has D s U := by
  unfold Has
  ec_reflect

theorem has_ranges {X : s.cat R} : Ranges fun D (U : Sb X) => Has D s U where
  small _ D sz := by
    let P := {U : Sb X | Has D s U}
    choose Y f h e using fun u : P => u.property
    let g (u : P) : D := ⟨Token.arr s (f u), h u⟩
    refine (mk_le_of_injective (f := g) ?_).trans sz
    intro a b eq
    have aux {Y Z : s.cat R} {f : Mor Y X} {g : Mor Z X}
        (h : Token.arr s f = Token.arr s g) : f.range = g.range := by
      cases h
      rfl
    exact Subtype.ext ((e a).symm.trans ((aux (congrArg Subtype.val eq)).trans (e b)))
  top := fun ⟨Y, f, _, e⟩ => ⟨Y, f, trivial, e⟩
  conv x m _ := by
    rintro ⟨Y, f, h, e⟩
    exact (rangesArr.conv x m f h).mono fun _ t => ⟨Y, f, t, e⟩

theorem has_of_lands (m : Map S R) (h : ∀ t, m.token t ∈ D)
    (s : Side) {X : s.cat S} (U : Sb X) :
    Has D s ((s.functor m).toAF.sub U) :=
  ⟨_, _, h (.arr s U.incl), rfl⟩

theorem has_image (m : Map S R) (s : Side) {X : s.cat S} (U : Sb X) :
    Has (range m.token) s ((s.functor m).toAF.sub U) :=
  has_of_lands m (fun _ => mem_range_self _) s U

theorem side_exact (m : Map S R) (s : Side) : (s.functor m).toAF.Exact :=
  match s with
  | .g => m.exactG
  | .c => m.exactC

theorem has_lift {m : Map S R} (i : Injective m.token)
    {X : s.cat S} {U : Sb (s.functor m X)} (h : Has (range m.token) s U) :
    ∃ V, (s.functor m).toAF.sub (X := X) V = U := by
  obtain ⟨Y, f, ⟨t, h⟩, rfl⟩ := h
  cases t <;> try contradiction
  rename_i s' Z X' g
  rw [Map.token] at h
  cases (Token.arr.inj h).1
  cases m.obj_inj i _ (eq_of_heq (Token.arr.inj h).2.2.1)
  cases h
  exact ⟨g.range, (side_exact _ _).sub_range g⟩

namespace Maneuver

variable (w : Maneuver D)

theorem gives (i) (s : Side) {X : s.cat R} (U : Sb X) :
    Has D s ((s.functor (w.f i)).toAF.sub U) :=
  has_of_lands _ (w.lands _) _ U

theorem sub_stable {X : s.cat R} {U : Sb X} (h : Has D s U) :
    ∀ᶠ i in w.l, HEq ((s.functor (w.f i)).toAF.sub U) U := by
  obtain ⟨Y, f, h, rfl⟩ := h
  filter_upwards [w.fixed h] with i hi
  rw [(side_exact _ _).sub_range]
  exact aux hi
where
  aux {Y Y' X X' : s.cat R} {f : Mor Y X} {f' : Mor Y' X'}
      (e : Token.arr s f = Token.arr s f') : HEq f.range f'.range := by cases e; rfl

theorem seq_stable {α : Type} (base : α → s.cat R) (a : α) (b : w.I → α)
    (p : ∀ a, (ℕ → Sb (base a)) → Prop)
    (ba : ∀ᶠ i in w.l, b i = a)
    (U : ℕ → Sb (base a)) (h : ∀ n, Has D s (U n))
    (V : ∀ i, ℕ → Sb (base (b i)))
    (hv : ∀ i n, HEq (V i n) ((s.functor (w.f i)).toAF.sub (U n)))
    (hp : ∀ i, p (b i) (V i)) :
    p a U := by
  obtain ⟨i, e, r⟩ := (ba.and (eventually_countable_forall.mpr fun n => w.sub_stable (h n))).exists
  suffices ∀ y (Z : ℕ → Sb (base y)), y = a → (∀ n, HEq (Z n) (U n)) → p y Z → p a U from
    this _ (V i) e (fun n => (hv i n).trans (r n)) (hp i)
  rintro _ Z rfl h
  rw [funext (fun n => eq_of_heq (h n))]
  exact id

end Maneuver
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict
