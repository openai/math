module
public import OAI.NumberTheory.EllipticRank.PlateBuild.Pad

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.PlateBuild
open OAI.NumberTheory.RankCircuits NSA Growth Engine HX Little
set_option synthInstance.maxSize 4096

open Scale
attribute [local implicit_reducible] Knobs.prod Knobs.pi font
variable {D G : Scale} {kx : Sig G} {C : HX G kx} {h : D ≤ G} {X : C.Obj}
variable {p : Plate h X}
variable {A B R T : Wire D}

variable {g k : File p} {x y : Sigil p A} {U : Region letters}
variable (l : Line R)

/-- Project variables onto a region. -/
abbrev panel (l : Line R) (U : Region letters) : on h X R ⟶ₕ on h X R :=
  run h X (pad l U)

lemma panel_in (i : x.val.On U) : (scan l x).comp (panel l U) = scan l x :=
  (scan_cut l U x).symm.trans (congrArg _ (Subtype.ext i.cut_eq))

lemma panel_out (i : x.val.On Uᶜ) : (scan l x).comp (panel l U) = 0 :=
  (scan_cut l U x).symm.trans ((congrArg _ (Subtype.ext i.cut_zero)).trans (scan_empty l))

lemma panel_pre (g : File p) (U : Region letters) :
    (panel l U).preimage (sol l g) = sol l (load (stable_cut U) g) :=
  (sol_load _ _ _ _ _ (fun _ _ => scan_cut ..)).symm

lemma cut_in (i : g.val.On U) : load (stable_cut U) g = g := Subtype.ext i.cut_eq

lemma pre_out (i : g.val.On Uᶜ) : (panel l U).preimage (sol l g) = ⊤ := by
  ext a
  simp only [Hom.mem_preimage, mem_sol, Obj.Sub.mem_top, iff_true]
  intro c s
  have h : (parse c).val.On Uᶜ :=
    (Guard.expr_see_on (cr c.val) c.val.offset _).mp (by rw [parsed]; exact i _ s)
  rw [test,Hom.mem_preimage,←Hom.comp_apply,panel_out l h]
  simp

lemma height_tri (i : g.val.On Uᶜ) (k : File p) :
    height l g + height l (load (stable_cut U) k) ≤ height l (merge g k) := by
  have e : p.length ((panel l U).preimage (sol l g)) -
      p.length ((panel l U).preimage (sol l (merge g k))) ≤
      p.length (sol l g) - p.length (sol l (merge g k)) :=
    inc_pre (pad l U) (tight_sol ..) (tight_sol ..) (by rw [sol_merge]; exact inf_le_left)
  rw [sol_merge,Hom.preimage_inf,pre_out _ i,top_inf_eq,panel_pre] at e
  rw [height,height,height,sol_merge]
  linarith only [e]

/-- Lower bound using regional restriction: the second guard with variables restricted to
the region must be paid even on top of any first guard supported outside it. -/
lemma price_tri (i : g.val.On Uᶜ) (k : File p) :
    price g + price (load (stable_cut U) k) ≤ price (merge g k) := by
  let t := spine g ⊔ spine (load (stable_cut U) k)
  rw [price_at (t := t) (g := g) le_sup_left,
    price_at (t := t) (g := load (stable_cut U) k) le_sup_right]
  exact (height_tri _ i k).trans (height_le _)

lemma price_separate (i : g.val.On U) (j : k.val.On Uᶜ) :
    price (merge g k) = price g + price k :=
  le_antisymm (price_merge _ _) (by
    have w := price_tri (show g.val.On Uᶜᶜ by simpa) k
    rwa [cut_in j] at w)

lemma reach_separate (i : g.val.On U) (j : k.val.On Uᶜ) (m : x.val.On U) (n : y.val.On Uᶜ) :
    reach l (merge g k) (less x y) = reach l g x ⊔ reach l k y := by
  rw [reach,sol_merge,scan_less,reach,reach]
  apply le_antisymm
  · rw [Hom.image_le,Obj.Sub.le_iff]
    intro a s
    obtain ⟨s,t⟩ := Obj.Sub.mem_inf.mp s
    rw [Hom.mem_preimage,Hom.sub_apply]
    exact Obj.Sub.sub_mem _
      (Obj.Sub.le_iff.mp le_sup_left (Hom.mem_image.mpr ⟨_,s,rfl⟩))
      (Obj.Sub.le_iff.mp le_sup_right (Hom.mem_image.mpr ⟨_,t,rfl⟩))
  apply sup_le
  · rw [Hom.image_le,Obj.Sub.le_iff]
    intro a s
    rw [Hom.mem_preimage,Hom.mem_image]
    refine ⟨panel l U a,?_,?_⟩
    · rw [←Hom.mem_preimage,Hom.preimage_inf,pre_out l j,inf_top_eq,panel_pre,cut_in i]
      exact s
    · rw [Hom.sub_apply,←Hom.comp_apply,panel_in l m,←Hom.comp_apply,panel_out l n]
      simp

  · rw [Hom.image_le,Obj.Sub.le_iff]
    intro a s
    rw [Hom.mem_preimage,Hom.mem_image]
    refine ⟨-(panel l Uᶜ a),?_,?_⟩
    · apply Obj.Sub.neg_mem
      rw [←Hom.mem_preimage,Hom.preimage_inf,
        pre_out l (show g.val.On Uᶜᶜ by simpa),top_inf_eq,panel_pre,cut_in j]
      exact s
    · rw [Hom.apply_neg,Hom.sub_apply,←Hom.comp_apply,
        panel_out l (show x.val.On Uᶜᶜ by simpa),←Hom.comp_apply,panel_in l n]
      simp

/-- Difference of outputs on disjoint variables gives join. -/
lemma scope_separate (i : g.val.On U) (j : k.val.On Uᶜ) (m : x.val.On U) (n : y.val.On Uᶜ) :
    scope (merge g k) (less x y) = scope g x ⊔ scope k y := by
  apply le_antisymm
  · rw [scope,reach_separate _ i j m n]
    exact sup_le_sup (reach_le _) (reach_le _)
  apply sup_le
  · refine le_trans ?_ (reach_le (line (spine g ⊔ keysOf x)))
    rw [scope,reach_separate _ i j m n]
    exact le_sup_left
  · refine le_trans ?_ (reach_le (line (spine k ⊔ keysOf y)))
    rw [scope,reach_separate _ i j m n]
    exact le_sup_right

end OAI.NumberTheory.EllipticRank.PlateBuild
