module

public import OAI.NumberTheory.BSD.C06.Diagonal.Test

/-!
# Zero marker test error gives genuine action

Moreover every candidate relation is exactly the graph, as needed
to transfer preservation conditions.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RawActs

open ShaFiniteness Stage Obj HeckeWeil.AR
open scoped Corr

variable {C : Stage}

section
variable {X Y : C.Obj}

private theorem exists_arrow (r : Corr X Y)
    (ht : ⊤ ≤ r.cut ⊔ (X.fst Y).ker) (hi : r.cut ⊓ (X.fst Y).ker ≤ ⊥) :
    ∃ f : X ⟶ₒ Y, f.corr = r := by
  apply r.exists_corr_iff.mpr
  simp only [Corr.le_def, Corr.diag_apply, Corr.trans_apply, Corr.rev_apply]
  constructor
  · rw [sup_comm, ← Hom.comap_map, ← r.dom_def] at ht
    rintro x _ rfl
    have hm : x ∈ r.dom := @ht (x, 0) trivial
    obtain ⟨y, hy⟩ := Corr.mem_dom.mp hm
    exact ⟨y, hy, hy⟩
  · rintro y z ⟨x, hy, hz⟩
    have he : ((x - x, y - z) : X ×ₒ Y) = 0 :=
      hi ⟨Corr.sub hy hz, Hom.mem_ker.mpr (sub_self x)⟩
    exact sub_eq_zero.mp (congrArg (X.snd Y) he)

private theorem arrow_cover (f g : X ⟶ₒ Y)
    (h : ⊤ ≤ f.corr.cut ⊔ g.corr.cut ⊔ (X.snd Y).ker) :
    f.range ⊔ g.range = ⊤ := by
  rw [sup_comm, ← Hom.comap_map, Hom.map_sup, ← Corr.range_def, ← Corr.range_def,
    Hom.corr_range, Hom.corr_range] at h
  exact top_unique fun y _ => @h (0, y) trivial

private theorem arrow_eq {f g : X ⟶ₒ Y} (h : f.corr.cut ≤ g.corr.cut) :
    f = g :=
  Hom.ext fun x => (Hom.mem_graph.mp (h (f.graph_mem x))).symm

end

variable {α β : Type} [Finite α] {M : MarkAlg} {e : α ↪ β}
  {X : Herm β ℚ → C.Obj} {r : RawActs M e X}
  {D : WallAct WallPos.weight X} {K : C.Scalars Kalg}

private def Passes (r : RawActs M e X) (D : WallAct WallPos.weight X) (K : C.Scalars Kalg) :=
  ∀ {A B} (p : Probe M e A B),
    let v := r.pair D (fun _ c => K.map _ c) p
    v.1 ≤ v.2

namespace Passes

variable (h : Passes r D K)

private theorem arrow (h : Passes r D K)
    (a : M.Lbl α) (A B) (ha : A + a.wt.pad e = B) :
    ∃ f : X A ⟶ₒ X B, f.corr = Corr.ofCut (r a ha) :=
  exists_arrow _ (h (.total a ha)) (h (.indet a ha))

private def op (h : Passes r D K) (a : M.Lbl α) : GOp X X :=
  GOp.create (a.wt.pad e) fun A B ha => Exists.choose (arrow h a A B ha)

private theorem as_corr (a : M.Lbl α) {A B} (ha : A + a.wt.pad e = B) :
    ((h.op a).run A B).corr = Corr.ofCut (r a ha) := by
  unfold op
  rw [GOp.run_create _ _ ha]
  exact (h.arrow a A B ha).choose_spec

private theorem degree (a : M.Lbl α) : (h.op a).deg = a.wt.pad e := rfl

private theorem add {a b c : M.Lbl α} (hs : a.AddRel b c) (A B) :
    (h.op c).run A B = (h.op a).run A B + (h.op b).run A B := by
  by_cases ha : A + a.wt.pad e = B
  · have hb := hs.1 ▸ ha
    have hc := hs.2.1 ▸ ha
    apply Eq.symm
    apply arrow_eq
    rw [Hom.corr_add, h.as_corr _ ha, h.as_corr _ hb, h.as_corr _ hc]
    exact h (.add a b c hs ha hb hc)
  · rw [(h.op a).off ha,
        (h.op b).off (by rwa [h.degree, ← hs.1]),
        (h.op c).off (by rwa [h.degree, ← hs.2.1]),
        add_zero]

private theorem run_zero (a : M.Lbl α) (ha : a.val = 0) (A B) :
    (h.op a).run A B = 0 :=
  left_eq_add.mp (h.add (a:=a) (b:=a) (c:=a) ⟨rfl, rfl, by simp [ha]⟩ A B)

private theorem scalar (A) (c : Kalg) :
    (h.op (M.scalar α c)).run A A = K.map (X A) c := by
  apply Eq.symm
  apply arrow_eq
  rw [h.as_corr (M.scalar α c) (show A + _ = A by simp)]
  exact h (.scalar A c)

private theorem one : h.op 1 = 1 := by
  apply GOp.ext_on (by simp [h.degree])
  intro A B hAB
  simp [h.degree] at hAB
  subst B
  rw [show (1 : M.Lbl α) = M.scalar α 1 by ext <;> simp, h.scalar, map_one, GOp.run_one]
  rfl

private theorem mul (s t : M.Lbl α) :
    h.op (s * t) = h.op s * h.op t := by
  apply GOp.ext_on (by simp [h.degree, Herm.pad_add, add_comm])
  intro A E hm
  rw [h.degree] at hm
  let B := A + t.wt.pad e
  have ht : A + t.wt.pad e = B := rfl
  have hs : B + s.wt.pad e = E := by
    rw [← ht, ← hm, MarkAlg.Lbl.wt_mul, Herm.pad_add, add_assoc, add_comm (t.wt.pad e)]
  rw [GOp.run_mul_right _ _ (show A + _ = B from ht)]
  by_cases vs : s.val = 0
  · rw [h.run_zero s vs, h.run_zero (s*t) (by simp [vs]), Hom.zero_comp]
  by_cases vt : t.val = 0
  · rw [h.run_zero t vt, h.run_zero (s*t) (by simp [vt]), Hom.comp_zero]
  apply Eq.symm
  apply arrow_eq
  rw [Corr.corr_comp, h.as_corr t ht, h.as_corr s hs, h.as_corr _ hm]
  exact h (.mul s t (M.wt_nonneg s.mem vs) (M.wt_nonneg t.mem vt) ht hs hm)

private def action : MarkerAct M (Herm.padAdd e) X where
  op := h.op
  deg := h.degree
  add := h.add
  mul := h.mul
  one := h.one

private theorem commutes : h.action.Commutes D := by
  intro s p
  change h.op s * D p = D p * h.op s
  apply GOp.ext_on (by simp [add_comm])
  intro A B' hm
  rw [GOp.deg_mul, D.deg, h.degree] at hm
  let B := A + s.wt.pad e
  let A' := A + p.weight
  have hs : A + s.wt.pad e = B := rfl
  have hA : A + p.weight = A' := rfl
  have hs' : A' + s.wt.pad e = B' := by rw [← hA, add_assoc, hm]
  have hB : B + p.weight = B' := by rw [← hs, add_assoc, add_comm _ p.weight, hm]
  rw [GOp.run_mul_right (h.op s) _ (show A + _ = A' by rw [D.deg]),
      GOp.run_mul_right _ _ (show A + _ = B from hs)]
  apply Eq.symm
  apply arrow_eq
  rw [Corr.corr_comp, Corr.corr_comp, h.as_corr s hs, h.as_corr s hs']
  exact h (.wall s p hs hs' hA hB)

private theorem cover : h.action.Cover := by
  intro s t hp B hPD
  change (h.op s).range B ⊔ (h.op t).range B = ⊤
  let A := B - s.wt.pad e
  have hs : A + s.wt.pad e = B := sub_add_cancel ..
  have ht : A + t.wt.pad e = B := by rwa [← hp.1.1]
  rw [(h.op s).range_eq hs, (h.op t).range_eq ht]
  apply arrow_cover
  rw [h.as_corr s hs, h.as_corr t ht]
  exact h (.cover s t hp hs ht hPD)

end Passes

/-- Vanishing errors give a genuine action. -/
public theorem exists_marker [C.Strict]
    (r : RawActs M e X) (D : WallAct WallPos.weight X) (K : C.Scalars Kalg)
    (hz : ∀ t, r.err D (fun _ c => K.map _ c) t = 0)
    (inc : Herm α ℚ →+ Herm β ℚ)
    (hinc : ∀ w, inc w = w.pad e) :
    ∃ m : MarkerAct M inc X,
      m.Linear K ∧ m.Commutes D ∧ m.Cover ∧
      ∀ (s : M.Lbl α) {A B} (hs : A + s.wt.pad e = B),
        r s hs = ((m s).run A B).graph := by
  have he : inc = Herm.padAdd e := AddMonoidHom.ext hinc
  subst inc
  have h : Passes r D K := fun p => gap_eq_zero.mp (hz p.test)
  exact ⟨h.action, fun c A => h.scalar A c, h.commutes, h.cover,
    fun s _ _ hs => congrArg Corr.cut (h.as_corr s hs).symm⟩

end OAI.NumberTheory.BSD.RawActs
