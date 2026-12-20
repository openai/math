module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.StateBasic
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Transport
import OAI.NumberTheory.BSD.RADCOM.C06.PP.Cost
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Map
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.ActionLength

/-!
# Neutral scaling of states
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet PP

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

local notation "a₀" => W.ract P

theorem gv_right (Y : W.N.Ob) (j : SlotV) (f : (W.R P).Arr) :
    (W.gv P j).arr (f ⋆[a₀] Y.id) =
      (W.gv P j).arr f * (W.νη.ob Y).id :=
  (W.arr_gv_star P j f Y.id).trans
    (congrArg _ (W.νη.arr_idT Y))

namespace State

def right (d : State W P E) (Y : W.N.Ob) : State W P E where
  ob A := d.ob A ⋆[a₀] Y
  arrow u A := d.arrow u A ⋆[a₀] Y.id
  cut A B w v g b := d.cut A B w v g b * (W.νη.ob Y).full

theorem right_window (d : State W P E) Y s :
    (d.right Y).window s = (d.window s).right Y := rfl

namespace Valid

variable [PacketRF.Transport] {d : State W P E} {c : ℝ}
  (h : d.Valid c) (Y : W.N.Ob)
include h

theorem right : (d.right Y).Valid (c * Y.rk) := by
  let F := (a₀).right Y
  have k σ := h.respects (Set.mem_univ σ)
  refine {
    nonneg := mul_nonneg h.nonneg Y.rk_nonneg
    basic := fun s => (h.basic s).right _
    triangle := fun s => (h.triangle s).map F
    respects := ?_
    one := fun hA => (congrArg F.arr (h.one hA)).trans (F.arr_idT _)
    mul := ?_ }
  · intro σ _
    refine ⟨fun hA => F.arr_on ((k σ).on hA), ?_, ?_⟩
    · intro p A hp hA
      have e := congrArg F.arr ((k σ).wall hp hA)
      rw [F.arr_compT ((h.on_wall hp hA).tgt.trans
        ((k σ).on (hA.add hp.wt)).src.symm),
        F.arr_compT (((k σ).on hA).tgt.trans
          (h.on_wall (hp.ren σ.inj) (hA.ren σ)).src.symm)] at e
      exact e
    · intro A v hA hv B w g b
      change ((W.gv P (.slot B w)).arr (d.perm σ A ⋆[a₀] Y.id)).map
        (d.cut A B w v g b * (W.νη.ob Y).full) ≤ _
      rw [gv_right, Arr.map_mul_id _ le_rfl]
      · exact mul_le_mul' ((k σ).cut hA hv B w g b) le_rfl
      · rw [Map.src_arr, ((k σ).on hA).src]
        exact h.cut_le hA hv ..
  · intro A hA σ τ hs ht
    have e := congrArg F.arr (h.mul hA hs ht)
    rw [F.arr_compT (((k τ).on hA).tgt.trans ((k σ).on (hA.ren τ)).src.symm)] at e
    exact e

theorem play_right (M : Meter W) (t) :
    ((d.right Y).play M).cost t = Y.rk * (d.play M).cost t := by
  let F := (a₀).right Y
  let f (l : M.Q.Lane) :=
    ((d.wallRep M.g).ob l.1).id ⋆[a₀] (Y.swap (M.coeff.ob l.2))
  have iso : ((d.right Y).play M).Hom ((d.play M).map F) f := by
    constructor
    · intro l
      let X := (d.wallRep M.g).ob l.1
      change f l :ₒ X ⋆[a₀] Y ⋆[a₀] M.coeff.ob l.2 ⟶ X ⋆[a₀] M.coeff.ob l.2 ⋆[a₀] Y
      rw [(a₀).assoc_ob,(a₀).assoc_ob]
      exact (a₀).on_star ⟨rfl,rfl⟩ (Ob.swap_on ..)
    · intro l l' e
      let g := (d.wallRep M.g).arr e.1
      let v := M.coeff.arr e.2
      change g ⋆[a₀] v ⋆[a₀] Y.id ⊚ f l =
        f l' ⊚ (g ⋆[a₀] Y.id ⋆[a₀] v)
      dsimp only [f]
      have j : Y.id :ₒ Y ⟶ Y := ⟨rfl,rfl⟩
      have og := h.dia.on.wallRep e.1
      have ov := M.valid e.2
      rw [(a₀).assoc_arr,(a₀).assoc_arr]
      dsimp only [g,v]
      rw [← (a₀).comp_star_comp, ← (a₀).comp_star_comp,
        Arr.comp_id og.src, Arr.id_comp og.tgt, Ob.swap_nat_on j ov]
      · exact og.tgt
      · exact ((j.mul ov).tgt.trans (Ob.swap_on ..).src.symm)
      · exact og.src.symm
      · exact (Ob.swap_on ..).tgt.trans (ov.mul j).src.symm
  have v := h.play M
  rw [iso.cost_eq ((h.right Y).play M) (v.map F) (fun _ =>
    (a₀).iso_star (Ob.iso_id _) (Ob.iso_swap ..))]
  exact v.cost_map F _ (fun _ => ((a₀).rk_star ..).trans (mul_comm ..)) _

theorem cash_right (M : Meter W) :
    (d.right Y).cash M = Y.rk • d.cash M := by
  funext j
  cases j with
  | price s r v => exact ((h.basic s).price_right Y v).trans (mul_comm ..)
  | pp t => exact h.play_right Y M t
  | dummy => exact (mul_zero _).symm

end Valid
end State
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
