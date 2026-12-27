module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Value
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Tests
import OAI.NumberTheory.BirchSwinnertonDyer.Limits

/-!
# Arc values detected on pieces — the other use of Beat's color cuts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Stars Raw P2 P4 _root_.CategoryTheory CategoryTheory Limits SharedCat FM

variable {C : Context} {D : Sheet C} {M : FAb} {n : Node}

private lemma cut_ext {u : BinaryCut ℝ G} (t : u.Within (n.Ok C.model.axes))
    {x y : Val D ⟨_,t.parent⟩ M}
    (l : step (show (⟨_,t.parent⟩ : Wheel C n) ≤ ⟨_,t.left⟩ from u.toLeft) x =
      step (show _ ≤ ⟨_,t.left⟩ from u.toLeft) y)
    (r : step (show (⟨_,t.parent⟩ : Wheel C n) ≤ ⟨_,t.right⟩ from u.toRight) x =
      step (show _ ≤ ⟨_,t.right⟩ from u.toRight) y) :
    x = y := by
  have h := ((D.subdivisionV n M).pullback _ t).map Pro.const
  refine h.el_ext ?_ ?_
  · rw [arrow,Sheet.systemV_map]; exact l
  · rw [arrow,Sheet.systemV_map]; exact r

private def Same {a : Wheel C n} (x y : Val D a M) (b : Wheel C n) : Prop :=
  ∃ h : a ≤ b, step h x = step h y

private lemma Same.eq {a} {x y : Val D a M} {b : Wheel C n}
    (e : Same x y b) {h : a ≤ b} : step h x = step h y := e.choose_spec

private lemma Same.mono {a} {x y : Val D a M} {b c : Wheel C n}
    (e : Same x y b) (h : b ≤ c) : Same x y c :=
  let ⟨k,ek⟩ := e
  ⟨k.trans h,by rw [← step_step x k h,ek,step_step]⟩

private lemma same_cut {a} {x y : Val D a M}
    {u : BinaryCut ℝ G} (t : u.Within (n.Ok C.model.axes)) (h : a ≤ (⟨_,t.parent⟩ : Wheel C n))
    (l : Same x y ⟨_,t.left⟩)
    (r : Same x y ⟨_,t.right⟩) : Same x y ⟨_,t.parent⟩ :=
  ⟨h,cut_ext t (by rw [step_step,step_step]; exact l.eq)
    (by rw [step_step,step_step]; exact r.eq)⟩

variable {B : Block C} {i j : B.J} {w : Window} {v : Place ℚ}
variable {F E : Level} {γ : F.G}

lemma to_piece (f : F ≤ E) {η : E.G} (e : Level.restr f η = γ) :
    B.localArc (v:=v) i j γ w ≤ B.localArc i j η w := by
  apply edge_anti
  intro g
  by_cases h : E.res g = η
  · subst η; rw [Level.restr_res] at e
    rw [Spoke.single_eq e,Spoke.single_eq rfl]
  · rw [Spoke.single_ne h]
    simp only [Spoke.single]; split <;> simp

lemma piece_ext (ij : i ≠ j) (f : F ≤ E) {x y : Val D (B.localArc (v:=v) i j γ w) M}
    (e : ∀ η : E.G, ∀ g : Level.restr f η = γ, step (to_piece f g) x = step (to_piece f g) y) :
    x = y := by
  classical
  have one {η : E.G} (h : Level.restr f η = γ) :
      Same x y (B.localArc i j η w) := ⟨_,e _ h⟩
  have aux (t : Finset E.G) (ht : ∀ η ∈ t, Level.restr f η = γ) :
      Same x y (B.path i j (fine_sector sees_local (short_local (w:=w)) t)) := by
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨η,h⟩ := Level.surjective_restr f γ
      exact (one h).mono (edge_anti (fun _ => by simp [sector]))
    | @insert η t fresh ih =>
      refine same_cut (hue_within sees_local short_local i j (different ij) fresh) ?_
        ((ih (fun _ h => ht _ (Finset.mem_insert_of_mem h))).mono le_setWind)
        ((one (ht _ (Finset.mem_insert_self ..))).mono le_setWind)
      change edge _ _ _ ≤ edge _ _ (sector w (insert η t))
      refine edge_anti (fun g => ?_)
      rw [sector]
      split
      next h =>
        have eq := ht _ h
        rw [Level.restr_res] at eq
        rw [Spoke.single_eq eq]
      next => simp
  let t := Finset.univ.filter (fun η => Level.restr f η = γ)
  have ok := aux t (fun _ h => (Finset.mem_filter.mp h).2)
  have done : Same x y (B.localArc i j γ w) :=
    ok.mono (edge_anti (fun _ => by simp [sector,t,Spoke.single]))
  simpa using done.eq (h:=le_rfl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
