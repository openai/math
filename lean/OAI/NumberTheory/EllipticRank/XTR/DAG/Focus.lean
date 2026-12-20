module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Tight
public import OAI.NumberTheory.EllipticRank.XTR.BaseSpec

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

theorem width_mod {a b : V.Sector} (ha : v.south ≤ a) (hb : b ≤ v.north) :
    D.Mod ((b.lo.leak a.hi) / v.unit).val := by
  have le := (Sub.leak_mono_left hb.1 a.hi).trans (Sub.leak_anti_right _ ha.2)
  have l := div_le_div_of_nonneg_right le v.unit_pos.le
  have p := div_nonneg (Sub.leak_nonneg b.lo a.hi) v.unit_pos.le
  rtrop only [p,l,v.bound]

variable {W : C.Obj} (P : Recipient E)

theorem focus (s : O.Sector) (e : s.obj ≃ₕ W)
    (hp : ∀ w : v.Window, P w.obj w.Live) :
    ∃ v' : Vertical D V W, ∀ w : v'.Window, P w.obj w.Live := by
  obtain ⟨l,tl,el⟩ := v.lift_one s.lo
  obtain ⟨u,tu,eu,ord⟩ : ∃ u, v.Tight u ∧ v.pass u = s.hi ∧ l ≤ u := by
    obtain ⟨u,tu,eu⟩ := v.lift_one s.hi
    exact ⟨_,v.tight_sup tl tu,by rw [v.pass_sup tl tu,el,eu,sup_eq_right.mpr s.le],le_sup_left⟩
  let b : Band G V := { v.toBand with
    south := l, north := u, ord := ord, sl_south := tl.2.2, sl_north := tu.2.2 }
  have out {x} (h : b.Tight x) : v.Tight x :=
    ⟨tl.1.trans h.1,h.2.1.trans tu.2.1,h.2.2⟩
  have up {x} (h : b.Tight x) : s.up (s.down (v.pass x)) = v.pass x :=
    s.up_down_of_between (el.symm.trans_le (v.pass_mono tl (out h) h.1))
      ((v.pass_mono (out h) tu h.2.1).trans_eq eu)
  let pass x := e.image (s.down (v.pass x))
  have de {x y} (h : b.Tight x) (k : b.Tight y) :
      (pass y).dim - (pass x).dim = (v.pass y).dim - (v.pass x).dim := by
    conv_rhs => rw [←up h, ←up k]
    simp [pass,s.dim_up]
  let v' : Vertical D V W := {
    toBand := b
    coarse := v.coarse
    fine := v.fine
    pass := pass
    unit := v.unit
    unit_pos := v.unit_pos
    bound := v.width_mod tl.1 tu.2.1
    width := by
      intro x y h k g
      rw [de h k]
      exact v.width (out h) (out k) g
    pass_legal := by
      intro I inst x lx h
      change Legal (fun i => e.image (s.down (v.send _ (out (h i)))))
      legal
    pass_inf := by
      intro x y h k
      unfold pass
      rw [v.pass_inf (out h) (out k),← e.image_inf]
      congr 1
      conv_lhs => rw [← up h,← up k,← s.up_inf,s.down_up]
    pass_sup := by
      intro x y h k
      unfold pass
      rw [v.pass_sup (out h) (out k),← Hom.image_sup]
      congr 1
      conv_lhs => rw [← up h,← up k,← s.up_sup,s.down_up]
    onto := by
      intro I inst y ly
      obtain ⟨x,lx,t,p⟩ := v.onto (y := fun i => s.up (e.symm.image (y i))) (by legal)
      refine ⟨fun i => x i ⊓ u ⊔ l,by legal,fun i =>
        ⟨le_sup_right,sup_le inf_le_right ord,
          (v.tight_sup (v.tight_inf (t i) tu) tl).2.2⟩, fun i => ?_⟩
      unfold pass
      rw [v.pass_sup (v.tight_inf (t i) tu) tl, v.pass_inf (t i) tu,
        el,eu,p,inf_eq_left.mpr (s.le_hi _),sup_eq_left.mpr (s.lo_le _),
        s.down_up,e.image_symm_image] }
  refine ⟨v',fun w => ?_⟩
  let z : v.Window :=
    ⟨w.L,w.H,out w.tight_L,out w.tight_H,w.ord,by
      rw [←de w.tight_L w.tight_H]
      exact w.large⟩
  have eq : w.Live = z.Live := by
    funext x
    apply propext
    constructor
    · rintro ⟨a,t,k⟩
      exact ⟨a,out t,k⟩
    · rintro ⟨a,t,g,h,k⟩
      exact ⟨a,⟨w.tight_L.1.trans g,h.trans w.tight_H.2.1,t.2.2⟩,g,h,k⟩
  rw [eq]
  exact hp z

end OAI.NumberTheory.RankCircuits.XTR.Vertical

namespace OAI.NumberTheory.RankCircuits.XTR

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

theorem Equipped.focus {P : Recipient E} (h : Equipped O P)
    {W : C.Obj} (hw : Stack O W) :
    ∃ (V : E.Obj) (v : Vertical ledgerD V W),
      V.IDC iterCap ∧ ∀ w : v.Window, P w.obj w.Live := by
  obtain ⟨I,_,_,s,⟨e⟩⟩ := hw
  obtain ⟨V,v,idc,hp⟩ := h.issues I
  obtain ⟨u,k⟩ := v.focus P s e hp
  exact ⟨V,u,idc,k⟩

end OAI.NumberTheory.RankCircuits.XTR
