module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Active
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Mountain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Ordinary
import Mathlib.LinearAlgebra.Multilinear.Curry

/-! Extracting activation from directed prices. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open ArithmeticIntersections.Measurements.Directed
open Tensor (Format)
open scoped Ac

/-- Operator algebras allowed in activation. -/
@[expose] public def represented (C : Ac.{0}) [Abel C] [Measured C] : Club where
  ok A _ _ := ∃ X : C, 0 < len C X ∧ Nonempty (A →+* Mor X X)

variable {C : Ac.{0}} [Tensor C] [QLinear C] [Abel C] [Measured C]
  {A E : Type} [Ring A] [Algebra ℚ A] [NormedAddCommGroup E]
  {p : Price C E} (hp : p.Alpine)
  {X Y : C} {s t : ℝ} (hst : s ≤ t)
  {I : Type} [Finite I]

private abbrev line (X : C) (s : ℝ) : Ports C := .leaf X s

omit [QLinear C] [Abel C] [Measured C] [Finite I] [NormedAddCommGroup E] in
private theorem ready (hst : s ≤ t) (F : Format (E × ℝ) I) (f : I → Mor X X) :
    Allowed (fun _ => True) (line X s) (line X t) F 0 f :=
  ⟨fun _ => trivial, fun _ => trivial, .const _, fun _ => .forward fun _ _ => hst⟩

include hp in
private theorem product_pos (hx : 0 < len C X) (hy : 0 < len C Y) :
    0 < len C (X ⊗ₒ Y) := by
  apply lt_of_le_of_ne ((len C).nonneg _)
  intro h
  have wx := hp.warm X hx 0 0 le_rfl 0 0
  have wy := hp.warm Y hy 0 0 le_rfl 0 0
  let F : Format (E × ℝ) Unit := .triv
  have a := hp.law.tensor (ready (le_refl 0) F (fun _ => aid X))
    (ready (le_refl 0) F (fun _ => aid Y))
  have b : ∀ _ : Unit × Unit, aid X ⊗ₐ aid Y = 0 :=
    fun _ => (tMap_aid ..).trans (len_faithful C _ h.symm)
  rw [show (fun _ : Unit × Unit => aid X ⊗ₐ aid Y) = 0 from funext b] at a
  simp only [Pi.zero_apply] at a
  rw [hp.law.zero (fun _ => trivial) (fun _ => trivial) (.const _)] at a
  exact (WithBot.add_ne_bot.mpr ⟨wx.ne', wy.ne'⟩) a.symm

section
omit [Abel C] [Measured C]

private theorem qleft (q : ℚ) (f : Mor X X) (g : Mor Y Y) :
    (q • f) ⊗ₐ g = q • (f ⊗ₐ g) :=
  map_rat_smul (AddMonoidHom.mk' (· ⊗ₐ g) (fun _ _ => add_tMap ..)) q f

private def snoc {n : ℕ} (f : A →+* Mor X X)
    (g : MultilinearMap ℚ (fun _ : Fin n => A) (Mor Y Y)) :
    MultilinearMap ℚ (fun _ : Fin (n+1) => A) (Mor (X ⊗ₒ Y) (X ⊗ₒ Y)) :=
  LinearMap.uncurryLeft (AddMonoidHom.mk'
    (fun a => (AddMonoidHom.mk' (f a ⊗ₐ ·) (tMap_add _)).toRatLinearMap.compMultilinearMap g)
    (fun a b => MultilinearMap.ext fun v => by
      change f (a+b) ⊗ₐ g v = (f a ⊗ₐ g v) + (f b ⊗ₐ g v)
      rw [map_add, add_tMap])).toRatLinearMap

end

include hp

private theorem power (hx : 0 < len C X) (f : A →+* Mor X X) (n : ℕ) :
    ∃ (Y : C) (g : MultilinearMap ℚ (fun _ : Fin n => A) (Mor Y Y)),
      0 < len C Y ∧ g 1 = 1 ∧ ∀ u v, g (u*v) = g u * g v := by
  induction n with
  | zero => exact ⟨X, .constOfIsEmpty _ _ 1, hx, rfl, fun _ _ => (one_mul 1).symm⟩
  | succ n ih =>
    obtain ⟨Y, g, hy, ho, hm⟩ := ih
    refine ⟨_, snoc f g, product_pos hp hx hy, ?_, fun u v => ?_⟩
    · change (f 1 ⊗ₐ g 1) = _
      rw [ho, map_one]
      exact tMap_aid ..
    · let u' := Fin.tail u
      let v' := Fin.tail v
      change (f (u 0 * v 0) ⊗ₐ g (u' * v')) = (f (u 0) ⊗ₐ g u') * (f (v 0) ⊗ₐ g v')
      rw [map_mul, hm]
      exact tMap_seq ..

public theorem represented_stable : (represented C).Stable := by
  rintro B _ _ ⟨X, hx, ⟨f⟩⟩ ι _
  let := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  obtain ⟨Y, g, hy, ho, hm⟩ := power hp hx f (Fintype.card ι)
  exact ⟨{
    dst := Mor Y Y
    ok := ⟨Y, hy, ⟨.id _⟩⟩
    run := g.domDomCongr e
    one := ho
    mul u v := hm (u ∘ e) (v ∘ e)
  }⟩

include hst in
private theorem prop (X : C) (F : Format (E × ℝ) I) (f : I → ℚ) :
    p.val (line X s) (line X t) F 0 (fun i => f i • aid X) =
      p.ordinary.eval F f + p.cost (line X s) (line X t) (aid X) := by
  have a := Price.allowed_quoteRat (good := fun _ : C => True) (F := F) (s := 0) (.const 0) f
  have b := ready (E := E) hst .triv (fun _ : Unit => aid X)
  rw [hp.law.ordinary_eval]
  unfold Price.quoteRat Price.cost
  rw [← hp.law.tensor a b, ← hp.law.rewire (a.tensor b) (.symm (.lunit _)) (.lunit _)]
  refine (hp.law.reindex (ready hst F _) (Equiv.prodPUnit I).symm (by simp) (by simp)
    (fun i => ?_)).symm
  change (tLUnit X).inv ≫ₐ ((f i • aid (tUnit C)) ⊗ₐ aid X) ≫ₐ (tLUnit X).hom = _
  rw [qleft, tMap_aid, Mor.qsmul_seq, Mor.seq_qsmul]
  simp

private theorem instant (s : ℝ) (a : I → Mor X X) :
    p.val (line X s) (line X s) (.single (0,s)) 0 a ≤ 0 := by
  rw [hp.law.instant _ _ (fun _ => trivial) (fun _ => trivial) .leaf .leaf]
  exact ciSup_le' fun i => by simpa using hp.size (a i) 0 0

variable {U V : Type} [Fintype U] [Fintype V]

open Classical in
private def route (z : V × (I × U × V) × U) : Option I :=
  if z.1 = z.2.1.2.2 ∧ z.2.2 = z.2.1.2.1 then some z.2.1.1 else none

omit hp [Finite I] [Fintype U] [Fintype V] in
private theorem routable {Z : Type} (x y : Z) (F : Format Z I)
    (live : V × (I × U × V) × U → Prop) :
    Erasure ((Format.single y).prod ((slot x y F).prod (.single x))) F live route := by
  constructor
  · intro i _ hi
    simp only [route, ite_eq_right_iff, reduceCtorEq] at hi ⊢
    rcases not_and_or.mp hi with ne|ne
    · refine ⟨y, fun j _ h hn => ne ?_⟩
      rw [h.1 (by simp), h.2.1.2.2 (by simp)]
      exact hn.1
    · refine ⟨x, fun j _ h hn => ne ?_⟩
      rw [h.2.2 (by simp), h.2.1.2.1 (by simp)]
      exact hn.2
  · intro i j _ _ k l hik hjl z h
    dsimp [route] at hik hjl
    split at hik <;> cases hik
    split at hjl <;> cases hjl
    exact h.2.1.1

omit hp [Tensor C] [Abel C] [Measured C] in
private theorem collapse (ρ : A →+* Mor X X) {b : U → A} {a : V → A}
    {r : I × U × V → ℚ} {f : I → ℚ} (h : Plays b a r (fun i => f i • 1)) :
    (fun i => f i • aid X) =
      eraseSum route (fun z => ρ (a z.1) ≫ₐ (r z.2.1 • aid X) ≫ₐ ρ (b z.2.2)) := by
  let := Fintype.ofFinite I
  funext i
  have k := congrArg ρ (h i)
  simp only [map_rat_smul, map_one, map_mul, map_sum] at k
  refine k.trans ?_
  rw [← Fintype.sum_prod_type', eraseSum, finsum_eq_sum_of_fintype]
  refine Fintype.sum_of_injective (fun z => (z.2,(i,z),z.1)) (by
    intro z w h; exact congrArg (fun y => y.2.1.2) h) _ _ ?_ ?_
  · rintro ⟨v', ⟨k,u,v⟩, u'⟩ hn
    rw [ite_eq_right]
    simp only [route]
    split
    · rintro ⟨⟩
      obtain ⟨rfl,rfl⟩ := ‹v' = v ∧ _›
      exact hn ⟨(u',v'), rfl⟩
    · simp
  · simp [route, Mor.mul_def]

include hst

public theorem alpine_active : Activates (represented C) p.ordinary (0,t) (0,s) := by
  rintro B _ _ ⟨X, hx, ⟨ρ⟩⟩ I U V _ _ _ F b a r f h
  have warm : p.cost (line X s) (line X t) (aid X) ≠ ⊥ := (hp.warm X hx _ _ hst ..).ne'
  apply (WithBot.add_le_add_iff_right warm).mp
  rw [← prop hp hst, ← prop hp hst, collapse ρ h]
  have e := ready (le_refl s) (.single ((0:E),s)) (fun v => ρ (a v))
  have j := ready (le_refl t) (.single ((0:E),t)) (fun u => ρ (b u))
  have m := ready hst (slot (0,t) (0,s) F) (fun i => r i • aid X)
  refine (hp.law.erase_le (e.seq (m.seq j)) route (routable ..)
    (t := 0) (.const _) (by simp)).trans ((hp.law.seq e (m.seq j)).trans ?_)
  refine (add_le_add (instant hp ..) (hp.law.seq m j)).trans ?_
  rw [zero_add]
  exact add_le_of_nonpos_right (instant hp ..)

end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
