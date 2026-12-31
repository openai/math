module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Board

/-!
# Inverse limit recovery with a collar loss
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


open Function DC

section DC

variable {R : Type} [Ring R] {W Y : DC R} {i : ℤ}

/-- Lifting against the differential with one prescribed value downstairs. -/
private lemma right_lift (f : W ⟶d Y) (epi : Surjective f.f)
    (hi : Surjective (f.H i)) {w : W} {y : Y}
    (b : ∃ u, W.p i u = u ∧ W.d u = w)
    (p : Y.p i y = y) (e : Y.d y = f.f w) :
    ∃ u, W.p i u = u ∧ W.d u = w ∧ f.f u = y := by
  obtain ⟨u,pu,rfl⟩ := b
  obtain ⟨a,ha⟩ := hi (Y.cls i (y-f.f u))
  obtain ⟨x,px,dx,rfl⟩ := W.exists_cls a
  have d : Y.d (y-f.f u) = 0 := by rw [map_sub, f.d_f, e, sub_self]
  have dd : Y.d (y-f.f u-f.f x) = 0 := by rw [map_sub,d,f.cycle dx,sub_self]
  have pp : Y.p i (y-f.f u-f.f x) = y-f.f u-f.f x := by
    rw [map_sub,map_sub,p,f.homog px,f.homog pu]
  obtain ⟨v,hv⟩ := (Y.cls_eq_zero pp dd).mp (by
    rw [Y.cls_sub _ d (f.cycle dx), ← f.H_cls _ dx, ha, sub_self])
  obtain ⟨z,rfl⟩ := epi v
  refine ⟨W.p i (W.d z) + x + u, by rw [map_add,map_add,pp_self,px,pu],?_,?_⟩
  · rw [map_add,map_add,dx,W.p_cycle _ (W.dd z),add_zero,zero_add]
  · rw [map_add,map_add,← f.p_f, ← f.d_f,hv,pp,sub_add_cancel,sub_add_cancel]

variable {X : DC R} {U V : ℕ → DC R} {d : ∀ n, U (n+1) ⟶d U n}
  {u : ∀ n, X ⟶d U n} {s : ∀ n, U n ⟶d V n}

structure Recovery (u : ∀ n, X ⟶d U n) (d : ∀ n, U (n+1) ⟶d U n)
    (s : ∀ n, U n ⟶d V n) : Prop where
  down (n) (x) : (d n).f ((u (n+1)).f x) = (u n).f x
  sep {x y} : (∀ n, (s n).f ((u n).f x) = (s n).f ((u n).f y)) → x = y
  lift (z : ∀ n, U n) (hz : ∀ n, (d n).f (z (n+1)) = z n) :
    ∃ x, ∀ n, (s n).f ((u n).f x) = (s n).f (z n)

namespace Recovery

variable (r : Recovery u d s) (epi : ∀ n, Surjective (d n).f)

include r epi

private lemma differential (h : ∀ n, Surjective ((d n).H i)) (x : X) (y₀ : U 0)
    (p : (U 0).p i y₀ = y₀) (e : (U 0).d y₀ = (u 0).f x)
    (b : ∀ n, ∃ y, (U n).p i y = y ∧ (U n).d y = (u n).f x) :
    ∃ y, X.d y = x ∧ (s 0).f ((u 0).f y) = (s 0).f y₀ := by
  let P (n) := {y : U n // (U n).p i y = y ∧ (U n).d y = (u n).f x}
  have step (n) (y : P n) : ∃ z : P (n+1), (d n).f z = y := by
    obtain ⟨z,pz,dz,f⟩ := right_lift (d n) (epi n) (h n) (b (n+1))
      y.2.1 (by rw [r.down]; exact y.2.2)
    exact ⟨⟨z,pz,dz⟩,f⟩
  choose f hf using step
  let ys : ∀ n, P n := Nat.rec ⟨y₀,p,e⟩ f
  obtain ⟨y,hy⟩ := r.lift (fun n => (ys n).val) (fun n => hf n (ys n))
  refine ⟨y,r.sep (fun n => ?_),hy 0⟩
  rw [← Hom.d_f,← Hom.d_f,hy,Hom.d_f,(ys n).2.2]

lemma bijective (b : ∀ j ≤ i, ∀ n, Bijective ((d n).H j))
    (k : Injective ((s 0).H i)) :
    Bijective ((u 0).H i) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr ?_
    intro a ha
    have hz (n) : (u n).H i a = 0 := by
      induction n with
      | zero => exact ha
      | succ n ih =>
        have : (d n).comp (u (n+1)) = u n := Hom.ext_apply (r.down n)
        apply (b i le_rfl n).1
        rw [map_zero,← LinearMap.comp_apply,← Hom.comp_H,this,ih]
    obtain ⟨x,px,dx,rfl⟩ := X.exists_cls a
    have pass := fun n => (U n).exists_primitive (i-1) (sub_add_cancel i 1)
      ((u n).homog px) ((u n).cycle dx) (by rw [← Hom.H_cls _ _ dx,hz])
    obtain ⟨y,p,e⟩ := pass 0
    obtain ⟨z,dz,_⟩ := r.differential epi (fun n => (b (i-1) (by omega) n).2)
      x y p e pass
    exact (X.cls_eq_zero px dx).mpr ⟨z,dz⟩
  · intro a
    obtain ⟨y,p,dy,rfl⟩ := (U 0).exists_cls a
    obtain ⟨x,dx,h⟩ := r.differential epi (fun n => (b i le_rfl n).2)
      0 y p (by rw [dy,map_zero]) (fun n => ⟨0,by simp⟩)
    refine ⟨X.cls i x,k ?_⟩
    rw [(u 0).H_cls _ dx,(s 0).H_cls _ ((u 0).cycle dx),(s 0).H_cls _ dy,h]

end Recovery
end DC

namespace Board

variable {E : Point} {D : Deck} {X Y Z : Board E D}

def Same (f : X.Hom Y) := ∀ i, i ≤ (D.n:ℤ)-3 → Bijective ((map f).H i)

lemma Same.comp {f : X.Hom Y} {g : Y.Hom Z} (hg : Same g) (hf : Same f) :
    Same (g.comp f) := by
  intro i h
  have : map (g.comp f) = (map g).comp (map f) := Hom.ext_apply (map_comp f g)
  rw [this,Hom.comp_H]
  exact (hg i h).comp (hf i h)

lemma Same.self : Same (Sys.Hom.id X) := by
  intro i _
  have : map (Sys.Hom.id X) = X.total.id := Hom.ext_apply map_id
  rw [this,id_H]
  exact bijective_id

variable {U V : ℕ → Board E D}

lemma recover (u : ∀ n, X.Hom (U n)) (d : ∀ n, (U (n+1)).Hom (U n))
    (s : ∀ n, (U n).Hom (V n))
    (down : ∀ n, (d n).comp (u (n+1)) = u n)
    (sep : ∀ i x, (∀ n, (s n).app i ((u n).app i x) = 0) → x = 0)
    (lift : ∀ i (z : ∀ n, (U n).val i), (∀ n, (d n).app i (z (n+1)) = z n) →
      ∃ x, ∀ n, (s n).app i ((u n).app i x) = (s n).app i (z n))
    (epi : ∀ n i, Surjective ((d n).app i))
    (steps : ∀ n, Same (d n)) (base : Same (s 0)) :
    Same (u 0) := by
  suffices r : Recovery (fun n => map (u n)) (fun n => map (d n)) (fun n => map (s n)) from
    fun i h => r.bijective (fun n => map_surj _ (epi n))
      (fun j l n => steps n j (l.trans h)) (base i h).1
  constructor
  · exact fun n x => by rw [← map_comp,down]
  · intro x y e
    funext I h
    apply sub_eq_zero.mp
    apply sep ⟨I,h.down⟩
    intro n
    rw [map_sub,map_sub,sub_eq_zero]
    have := congrFun (congrFun (e n) I) h
    simp only [map,Sys.Hom.cell_total] at this
    exact this
  · intro z hz
    choose x hx using fun I (h : PLift (D.strip.live I)) =>
      lift ⟨I,h.down⟩ (fun n => z n I h) (fun n => by
        have := congrFun (congrFun (hz n) I) h
        rw [map,Sys.Hom.cell_total] at this
        exact this)
    refine ⟨x,fun n => ?_⟩
    funext I h
    simp only [map,Sys.Hom.cell_total]
    exact hx I h n

end Board

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
