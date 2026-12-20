module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Seed
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.StateLimit
import OAI.NumberTheory.BSD.RADCOM.C06.PP.CostUP
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.ActionLength

/-!
# Cash compactness by internal limits

The PP-cost tests transport as well: the coefficient quiver fits into
the pins of one machine, yielding a natural isomorphism of the limit
play.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer
open Sheet Filter PP
open scoped Topology

variable {W : Coh}

private def arrows (M : Meter W) : Set W.N.Arr :=
  Set.range (fun x => (M.coeff.ob x).id) ∪
    Set.range (fun p : Σ x y, M.S.Edge x y => M.coeff.arr p.2.2)

private instance (M : Meter W) : Small.{0} (arrows M) := by
  unfold arrows; infer_instance

variable [W.Coords] {P : GoodSet} [W.RRegular P]
  [UPTheory] {ι : Type} {U : Ultrafilter ι}

private theorem star_fit {X : ι → (W.R P).Ob}
    (hx : UP.Fits U X) (Y : W.N.Ob) :
    UP.Fits U (fun i => X i ⋆[W.ract P] Y) :=
  .of_tendsto (((UP.ob_rk hx).mul_const Y.rk).congr
    (fun i => ((W.ract P).rk_star (X i) Y).symm))

private theorem cost_limit {E : Curve} {C : Controls E}
    {d : ι → State W P E} (hd : Admissible C U d (fun _ => Set.univ))
    {M : Meter W} {L : Machine W P U} (h : L.Laws C (arrows M))
    (t : Test M.Q) :
    Tendsto (fun i => ((d i).play M).cost t) U
      (𝓝 (((L.state d).play M).cost t)) := by
  have val (i) : (d i).Valid 1 := hd.symm i
  let w (i) := (d i).wallRep M.g
  let X (x : Lane M.g) (i) := (w i).ob x
  have hx (x) : UP.Fits U (X x) := hd.fits x.valid
  have fits : Rep.Fits U (fun i => (d i).play M) :=
    ⟨fun x => star_fit (hx x.1) (M.coeff.ob x.2),
      .of_forall fun i => (val i).play M⟩
  let u := Rep.ul U (fun i => (d i).play M)
  have uv : u.Valid := fits.valid_ul
  have pin (x) : (M.coeff.ob x).id ∈ arrows M := .inl ⟨x,rfl⟩
  let f (x : M.Q.Lane) := L.act (X x.1) (M.coeff.ob x.2)
  have hm : (u.map L.F).Hom ((L.state d).play M) f := by
    refine ⟨fun x => h.act.on (pin x.2) (hx x.1), ?_⟩
    intro x y p
    have pe : M.coeff.arr p.2 ∈ arrows M := .inr ⟨⟨x.2,y.2,p.2⟩,rfl⟩
    have on (i) : (w i).arr p.1 :ₒ X x.1 i ⟶ X y.1 i :=
      (val i).dia.on.wallRep p.1
    exact h.act.natural (pin x.2) (pin y.2) pe (M.valid p.2) (hx _) (hx _)
      (.of_forall on)
  have hi (x) : (f x).Iso := h.act.iso (pin x.2) (hx x.1)
  have eq : (u.map L.F).cost t = u.cost t := by
    rw [uv.cost_map_len, L.F.len_arr] <;> simp [Rep.cost]
  rw [← hm.cost_eq (uv.map L.F) ((h.state_valid hd).play M) hi, eq]
  exact fits.tendsto t

public theorem cashCompact : CashCompact where
  compact := by
    intro W _ P _ E M C c H hc ι U _ x hx hb
    choose d hd e using hx
    obtain ⟨L,h⟩ := H U (arrows M)
    have adm : Admissible C U d (fun _ => Set.univ) := by
      refine ⟨hd, fun _ => .of_forall fun _ => trivial, ?_⟩
      intro s r hr
      obtain ⟨t,ht⟩ := hc.bdd hb hr
      refine ⟨t, ht.mono fun i hi => ?_⟩
      rw [← e] at hi
      exact hi
    refine ⟨_, ⟨_, h.state_valid adm, rfl⟩, ?_⟩
    intro j t ht
    have ht' : ∀ᶠ i in U, (d i).cash M j ≤ t :=
      ht.mono fun i hi => by rw [e]; exact hi
    cases j with
    | price s r hr => exact (h.result (adm.controlled s)).price hr ht'
    | pp p => exact le_of_tendsto (cost_limit adm h p) ht'
    | dummy => exact ht'.exists.choose_spec

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
