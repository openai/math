module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Orchard
import OAI.NumberTheory.Langlands.BlochKato.Square.RankEval
import OAI.NumberTheory.Langlands.BlochKato.Square.Germ

/-!
# Every grove yields valid families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section

namespace Grove

variable {C : Canopy} {D : DivSys} {O : Orchard C D} (G : Grove O)

private def proj (w) : CompleteLatticeHom C.Crown (C.b.Leaf w) where
  toFun x := x w
  map_sSup' s := by rw [sSup_apply, sSup_image, iSup_subtype]
  map_sInf' s := by rw [sInf_apply, sInf_image, iInf_subtype]

private def evalAt (w) : CompleteLatticeHom G.sub (C.b.Leaf w) :=
  (proj w).comp G.sub.subtype

private theorem meetCont : MeetCont G.sub where
  inf_iSup_dir hd x := by
    apply Subtype.ext
    funext w
    exact inf_iSup_eval (G.evalAt w) hd x

private theorem modular : IsModularLattice G.sub where
  sup_inf_le_assoc_of_le {_} y {_} h w :=
    IsModularLattice.sup_inf_le_assoc_of_le (y.val w) (h w)

private def cut (p : D.pr) (x : G.sub) : G.sub :=
  ⟨C.shift (O.A.ink p) x, (G.shift ..).mpr x.property⟩

private theorem cut_range {p} {x} (hx : x ≤ G.cut p ⊤) : ∃ y, G.cut p y = x := by
  obtain ⟨y,hy⟩ := C.range (O.A.ink p) hx
  have hm : y ∈ G.sub := (G.shift ..).mp (hy ▸ x.property)
  exact ⟨⟨y,hm⟩, Subtype.ext hy⟩

private def int : IntFam D where
  carrier := G.sub
  modular := G.modular
  meetCont := G.meetCont
  ell w := rankEval (G.evalAt w)
  lower _ := rankEval_lower _
  upper _ := rankEval_upper _
  reflect h w := gap_nonpos.mp (ENNReal.ofReal_eq_zero.mp (h w))
  free_rank w := by
    change ENNReal.ofReal (gap (⊤ : C.b.Leaf w) ⊥) = _
    simp [gap, C.b.whole]
  cut := G.cut
  cut_zero x := by
    apply Subtype.ext
    change C.shift (O.A.ink 0) x.val = x.val
    rw [O.A.zero, C.zero]
  cut_add {p q} hp hq x := by
    apply Subtype.ext
    change C.shift (O.A.ink (p+q)) x.val = _
    rw [O.A.add hp hq, C.add]
    rfl
  cut_le {_} _ x := (G.nat x.property).shift_le _
  cut_range _ := G.cut_range
  ell_cut w {p} hp x y := by
    rw [← O.A.wt hp]
    have h := C.gap_shift (O.A.ink p) x.val y.val (w - C.wt (O.A.ink p))
    rw [sub_add_cancel] at h
    exact congrArg ENNReal.ofReal h
  scalar d := ⟨_, G.scalar d⟩
  scalar_zero := Subtype.ext O.zero
  scalar_sup hd he := Subtype.ext (O.sup hd he)
  cut_scalar hp hd := Subtype.ext (O.shift hp hd)

theorem harvest : ∃ I, Nonempty (Harvest G I) :=
  ⟨G.int, ⟨{
    emb := G.sub.subtype
    inj := G.sub.subtype_injective
    range _ := ⟨fun h => ⟨⟨_,h⟩,rfl⟩, by rintro ⟨x,rfl⟩; exact x.property⟩
    scalar _ := rfl
    cut _ _ := rfl
    ell _ _ _ := rfl }⟩⟩

private theorem germ {x} (hx : x ∈ G.sub) (u) : O.A.germ u x ∈ G.sub := by
  apply G.sub.sInfClosed'
  rintro _ ⟨v,rfl⟩
  exact G.gen v.room hx

end Grove

variable {C : Canopy} {D : DivSys} {O : Orchard C D}
  {G : Grove O} {I : IntFam D} (H : Harvest G I)

include H in
theorem Harvest.valid : I.Valid where
  cost hd := by
    obtain ⟨c,h⟩ := O.cost hd
    refine ⟨c,fun w => ?_⟩
    rw [H.length, H.scalar]
    exact ⟨ENNReal.ofReal_le_ofReal (h w).1, ENNReal.ofReal_le_ofReal (h w).2⟩
  detect {x d} _ hd hx := by
    rw [← H.le_iff, H.scalar] at hx
    obtain ⟨i,a,c,hc,h⟩ := O.detect (H.nat _) hd hx
    refine ⟨i,a,c,hc,fun B => ?_⟩
    obtain ⟨b,hb,hg⟩ := h B
    refine ⟨b,hb,?_⟩
    rw [H.ell,H.scalar]
    exact ENNReal.ofReal_le_ofReal hg
  generate {x} _ u := by
    obtain ⟨n,hn⟩ := (H.range _).mp (G.germ (H.mem x) u)
    refine ⟨n, ?_, ?_, ?_⟩
    · rw [← H.le_iff, hn]
      exact O.A.germ_le _ (H.nat _)
    · rw [H.ell_zero, hn]
      exact O.A.germ_full _ _
    · intro i w a ha hw
      obtain ⟨p,q,hp,hq,wp,wq,split⟩ := O.rich i ha
      refine ⟨_,_,hp,hq,wp,wq,?_⟩
      rw [H.ell_zero, map_sup, H.cut, H.cut, hn]
      exact O.A.germ_span u (H.nat _) O.rich ha split w hw

end OAI.NumberTheory.Langlands.BlochKato.Square
