module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Cast
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Flash
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Combine
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.StateBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.PreRen
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals

/-!
# Projectors in the slot at padded lanes
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet WallDom PP

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

namespace State.Valid

variable {d : State W P E} {c : ℝ} {A : HMat ℕ} {v : QRow ℕ}
  (h : d.Valid c)
include h

private theorem sharp : d.lights.Sharp d where
  proj a r B w g b := by
    obtain ⟨s, ⟨_,x,rfl⟩,r⟩ := (a.occurs.and r.large).exists
    exact (h.shine x r B w g b _ (fun _ => rfl)).1
  correct s := {
    proj := fun a r B w g b => (h.shine a r B w g b _ (fun _ => rfl)).1
    ker := fun a r B w g b => (h.shine a r B w g b _ (fun _ => rfl)).2
  }
  equiv σ _ v a r B w g b := by
    obtain ⟨s, ⟨X,x,rfl⟩,u⟩ := (a.occurs.and r.large).exists
    have k := h.respects (Set.mem_univ σ)
    have f := h.focus x u _ (fun _ => rfl)
    have bij := ren_bijOn σ.inj s
    have g' := h.focus (x.ren bij.mapsTo) (u.ren bij) _
      (fun _ => X.span_ren _ _ σ.inj)
    rw [offset_image _ σ.inj] at g'
    exact f.intertwine g' (k.on a) (k.cut a r B w) g b

/-- An atom supported away from the row preserves both packets without changing the row. -/
private theorem keeps {u : Atom} {s t} (hu : u.Valid) (on : u.On t)
    (dis : Disjoint t s) (a : Width A) (r : PacketRow s v) (B w g b) :
    ((W.gv P (.slot B w)).arr (d.arrow u A)).map (d.cut A B w v g b) ≤
      d.cut (u.go A) B w v g b := by
  have row : Row v := ⟨_,r⟩
  cases u with
  | wall p =>
    obtain ⟨z,⟨X,x,rfl⟩,r',p'⟩ := (a.occurs.and (row.large.and (Allowed.large hu))).exists
    rw [Atom.go_wall, add_assoc]
    exact (h.basic z).map_wall x p' r' ..
  | perm σ =>
    have fixed : v.renR σ = v :=
      (r.cols.renR_congr (g := id) (fun _ => FPerm.On.fix on dis)).trans v.renR_id
    have k := (h.respects (Set.mem_univ σ)).cut a row B w g b
    rw [fixed] at k
    exact k

/-- Lane-wise projectors intertwine the pure-wall quiver after padding. -/
private theorem lamp (G : Grid) (a : Width A) (row : Row v) (B w g b) :
    let l := (d.wallStack G A).map (W.gv P (.slot B w))
    l.Hom l (fun x : Lane G =>
      d.lights (x.stack A) B w (v.renR x.arity.up) g b) := by
  obtain ⟨s,⟨X,xv,rfl⟩,r⟩ := (a.occurs.and row.large).exists
  have ren (x : Lane G) := r.ren (ren_bijOn x.arity.up.injective s)
  have f (x : Lane G) :
      d.Focus (x.stack (offset s X)) (v.renR x.arity.up) (X.span s v) := by
    rw [← x.offset_combine]
    exact h.focus (x.combine_valid xv)
      ((ren x).mono Finset.subset_union_right) _
      (fun pd => x.tail_span xv pd r.cols)
  constructor
  · exact fun x => (f x B w g b).1.toOn
  · intro (x : Lane G) (y : Lane G) (e : Lane.Edge x y)
    refine (f x).intertwine (f y) (h.dia.on.wallStack a e) (fun j t => ?_) g b
    have k := h.keeps e.valid e.support (x.arity.disjoint s)
      (x.width_stack a) (ren x) B w j t
    rw [e.go_stack] at k
    rw [← e.arity]
    exact k

private theorem spotlight (M : Meter W) : Spotlight d M d.lights := by
  intro A v a r B w g b
  let l := d.wallStack M.g A
  let F := W.gv P (.slot B w)
  let p (x : Lane M.g) := d.lights (x.stack A) B w (v.renR x.arity.up) g b
  have hom : (l.map F).Hom (l.map F) p := h.lamp M.g a r B w g b
  let X y := W.νη.ob (M.coeff.ob y)
  constructor
  · rintro ⟨x,y⟩
    let S := l.ob x ⋆[W.ract P] M.coeff.ob y
    change p x * (X y).id :ₒ F.ob S ⟶ F.ob S
    rw [show F.ob S = F.ob (l.ob x) * X y from W.ob_gv_star ..]
    exact (hom.on x).mul ⟨rfl,rfl⟩
  · rintro ⟨x,y⟩ ⟨x',y'⟩ ⟨e,m⟩
    let f := (l.map F).arr e
    let k := W.νη.arr (M.coeff.arr m)
    let z := F.arr (l.arr e ⋆[W.ract P] M.coeff.arr m)
    have a₁ : z = f * k := W.arr_gv_star ..
    have u : f :ₒ (l.map F).ob x ⟶ (l.map F).ob x' :=
      F.arr_on (h.dia.on.wallStack a e)
    have j : k :ₒ X y ⟶ X y' := W.νη.arr_on (M.valid m)
    have nat : f ⊚ p x = p x' ⊚ f := hom.nat e
    change z ⊚ (p x * (X y).id) = (p x' * (X y').id) ⊚ z
    rw [a₁, ← Arr.comp_mul_comp, ← Arr.comp_mul_comp, nat,
      Arr.comp_id j.src,Arr.id_comp j.tgt]
    · exact u.tgt.trans (hom.on _).src.symm
    · exact j.tgt
    · exact (hom.on _).tgt.trans u.src.symm
    · exact j.src.symm

end State.Valid

public theorem sight : Sight where
  see M _ h := ⟨_, h.sharp, h.spotlight M⟩

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
