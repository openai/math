module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.MovieBasic
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Transport
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.API
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.StdOps
import OAI.NumberTheory.BSD.RADCOM.C06.PP.Cost

/-!
# Direct sum propagation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet


private theorem comp_addator {C R G : Sheet} (F : C.Map R) (H : R.Map G) [F.Total]
    [H.Total] [H.StrictAdd] (X Y) :
    (H.comp F).addator X Y = H.arr (F.addator X Y) := by
  rw [Map.comp_addator _ _ ((H.comp F).dom_all _) ((H.comp F).dom_all _),H.addator_eq_idT]
  exact Arr.id_comp (by rw [H.tgt_arr,F.tgt_addator,H.ob_plusT])

private theorem im_plus {C G : Sheet} {F : C.Map G} [F.Total] {p}
    (n : Natural F F p) (X Y) :
    (F.addator X Y).map (p (X ⊞ Y)).im =
      (F.ob X).box (F.ob Y) (p X).im (p Y).im := by
  rw [← Arr.im_comp,n.plus,(F.iso_addatorT _ _).epi.im_comp,
    Arr.im_plus,(n.on X).tgt,(n.on Y).tgt]
  rw [F.tgt_addator,Arr.src_plus,(n.on X).src,(n.on Y).src]

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

namespace Movie
variable {C : Sheet} {d : Deck C W P} {S T : C.Ob}
  {A : HMat ℕ} {p : Wall ℤ} {v : QRow ℕ}

variable (x : Movie d E) {s : Finset ℕ}

theorem plus_iso (s) (S T) :
    (x.window (S ⊞ T) s).Iso s ((x.window S s).plus (x.window T s))
      (fun A => (d.pad (offset s A)).addator S T) where
  wall := {
    on _ := ⟨Map.src_addator .., Map.tgt_addator ..⟩
    comm hA hp := (x.window_nat hA hp).plus S T
    iso _ := Map.iso_addatorT .. }
  cut_eq hA hv B w g b := by
    rw [← comp_addator]
    exact im_plus (x.projections_nat hA hv B w g b) S T

theorem cost_plus (M : Meter W) (S T) (t) :
    ((x.frame (S ⊞ T)).play M).cost t =
      ((x.frame S).play M).cost t + ((x.frame T).play M).cost t := by
  have i : ((x.frame (S ⊞ T)).play M).Hom
      ((x.frame S).play M ⊞ (x.frame T).play M)
      (fun y => (d.output M y).addator S T) :=
    ⟨fun _ => ⟨Map.src_addator ..,Map.tgt_addator ..⟩,
      fun _ _ e => ((x.play_nat M e).plus S T).symm⟩
  have v := x.play_valid M
  exact (i.cost_eq (v _) ((v _).plus (v _)) (fun _ => Map.iso_addatorT ..) _).trans
    ((v _).cost_plus (v _) _)

variable [C.Length] {M : Meter W} {cash : Cash E M.Q}

namespace Origin
variable {x : Movie d E}

theorem sum [PacketRF.Transport] (h : x.Origin M cash)
    (s₁ : x.Star M cash S) (s₂ : x.Star M cash T) :
    x.Star M cash (S ⊞ T) := by
  have b₁ (s) : (x.window S s).Basic s S.rk := s₁.valid.basic s
  have b₂ (s) : (x.window T s).Basic s T.rk := s₂.valid.basic s
  have plus s := (b₁ s).plus (b₂ s)
  have t s := x.typed (S ⊞ T) s
  have i s := (x.plus_iso s S T).symm (t s) (plus s).typed
  refine h.star (h.valid ⟨Ob.rk_nonneg _, fun s => ?_, fun s => ?_⟩) ?_
  · rw [Ob.rk_plus]
    exact (plus s).iso (t s) (i s)
  · exact (i s).wall.triangle (t s).wall
      ((s₁.valid.triangle s).plus (s₂.valid.triangle s) (x.typed S s).wall (x.typed T s).wall)
  · rw [Ob.rk_plus,add_smul, ← s₁.cost, ← s₂.cost]
    funext j
    cases j with
    | price s r v =>
      exact ((plus s).price_iso (t s) (i s) v).trans ((b₁ s).price_plus (b₂ s) v)
    | pp t => exact x.cost_plus M S T t
    | dummy => exact (zero_add _).symm

end Origin
end Movie
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
