module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Act
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction

/-!
# Label functions of places at the root
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
open _root_.CategoryTheory CategoryTheory P2 P4

variable {C : Context} {v : Place ℚ}

namespace Wheel
variable (a : Wheel C (.laur v))

abbrev tinge (x : Paint) : PlaceOver v := x a.val.root • PlaceOver.origin v

lemma label_tinge {α : Type*} {f : PlaceOver v → α} (h : IsLocallyConstant f) :
    (Node.laur v).Label a.val.face (fun x => f (a.tinge x)) := by
  constructor
  · exact h.comp_continuous ((continuous_paint _).smul continuous_const)
  · rintro x y ⟨d,hd,r⟩
    rw [tinge, tinge, ← Node.Agree.laur_iff.mp (r _ a.val.root_mem),
      mul_smul, PlaceOver.smul_origin_eq_iff.mpr hd]

end Wheel

namespace Sheet
variable (D : Sheet C) (a : Wheel C (.laur v)) {M N P Q : FAb}

abbrev tint (f : PlaceOver v → (M ⟶ N)) :=
  D.act a (fun x => f (a.tinge x))

lemma tint_const (f : M ⟶ N) : D.tint a (fun _ => f) = (D.V a).map f :=
  D.act_const a f

variable {f : PlaceOver v → (M ⟶ N)}

@[reassoc]
lemma tint_tint {g : PlaceOver v → (N ⟶ Q)} (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) :
    D.tint a f ≫ D.tint a g = D.tint a (fun x => f x ≫ g x) :=
  D.act_act a (a.label_tinge hf) (a.label_tinge hg)

@[reassoc] lemma map_tint (hf : IsLocallyConstant f) (j : P ⟶ M) :
    (D.V a).map j ≫ D.tint a f = D.tint a (fun x => j ≫ f x) := by
  rw [← tint_const]
  exact D.tint_tint a (.const j) hf

@[reassoc] lemma tint_map (hf : IsLocallyConstant f) (j : N ⟶ Q) :
    D.tint a f ≫ (D.V a).map j = D.tint a (fun x => f x ≫ j) := by
  rw [← tint_const]
  exact D.tint_tint a hf (.const j)

@[reassoc] lemma tint_map_eq {g : PlaceOver v → (P ⟶ Q)} (hf : IsLocallyConstant f)
    (hg : IsLocallyConstant g) {j : N ⟶ Q} {k : M ⟶ P}
    (e : ∀ x, f x ≫ j = k ≫ g x) :
    D.tint a f ≫ (D.V a).map j = (D.V a).map k ≫ D.tint a g := by
  rw [tint_map _ _ hf, map_tint _ _ hg, funext e]

lemma tint_entry (hf : IsLocallyConstant f) (j : P ⟶ M) (k : N ⟶ Q) :
    (D.V a).map j ≫ D.tint a f ≫ (D.V a).map k =
      D.tint a (fun x => j ≫ f x ≫ k) := by
  rw [tint_map _ _ hf]
  exact D.map_tint a (hf.comp (· ≫ k)) j

variable {D a} {E : Sheet C} {b : Wheel C (.laur v)}

@[reassoc] lemma tint_move_map {g : PlaceOver v → (P ⟶ Q)} (hf : IsLocallyConstant f)
    (hg : IsLocallyConstant g) (i : D ≤ E) (j : a.val ≤ b.val)
    (l : N ⟶ Q) (r : M ⟶ P)
    (e : ∀ x, Good b.val x → f (a.tinge x) ≫ l = r ≫ g (b.tinge x)) :
    D.tint a f ≫ (move i (le_refl _) j).app N ≫ (E.V b).map l =
      (move i (le_refl _) j).app M ≫ (E.V b).map r ≫ E.tint b g := by
  have f' := a.label_tinge hf
  have g' := b.label_tinge hg
  have k := f'.mono le_rfl j.1
  rw [map_tint _ _ hg, tint, act_move_assoc i _ j f', ← act_const, act_act _ _ k (.const l)]
  exact congrArg (_ ≫ ·) (E.act_ext b (k.map (· ≫ l)) (g'.map (r ≫ ·)) e)

end Sheet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
