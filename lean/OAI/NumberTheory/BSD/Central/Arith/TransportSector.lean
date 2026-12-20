module

public import OAI.NumberTheory.BSD.Central.Arith.Projects
public import OAI.NumberTheory.BSD.C03.Transport.Place

/-! # Sectors under transport -/

public section

open OAI.NumberTheory.ShaFiniteness Stage Obj Filter

namespace OAI.NumberTheory.BSD.AC.Transport

variable {ι : Type*} {u : Ultrafilter ι}
    {A : ι → AC} {B : AC} [∀ i, (A i).Tensor] [B.Tensor]
    {P : Transport u A B}

namespace BarePlaceLink

variable {v x : ∀ i, (A i).BarePlace} {v' x' : B.BarePlace}
    (hv : P.BarePlaceLink v v') (hx : P.BarePlaceLink x x')
    {X : ∀ i, (A i).Bundle} {X' : B.Bundle}

theorem down (h : ∀ᶠ i in (u : Filter ι), (v i).Each (x i)) (h' : v'.Each x')
    (t : ℝ) (l : P.Link X X') :
    (l.red hv t).relHom (l.red hx t)
      (fun i => (v i).down (x i) t (X i).obj) (v'.down x' t X'.obj) := by
  apply P.up_relHom.mp
  apply (l.rel_red_proj hv t).of_comp_surjective (v'.proj_surjective _ _)
  rw [h'.down_comp_proj]
  exact P.rel_congr (l.rel_red_proj hx t) (h.mono fun _ hi => (hi.down_comp_proj ..).symm)

variable (h : ∀ᶠ i in (u : Filter ι), (v i).Branch (x i)) (h' : v'.Branch x')
include hv hx h h'

theorem into (t : ℝ) (l : P.Link X X') :
    (l.red hx t).relHom (l.red hv t)
      (fun i => (v i).into (x i) t (X i).obj) (v'.into x' t X'.obj) := by
  show _ = _
  apply h'.eq_into
  apply ((P.up_relHom.mpr (hv.down hx (h.mono fun _ hi => hi.each) h'.each t l)).comp
    (P.up_relHom.mpr ((l.red hx t).rel_map _ _))).unique
  exact P.rel_congr (P.up (l.red hx t)).rel_id (h.mono fun _ hi => (hi.down_into ..).symm)

theorem block {Y : ∀ i, (A i).Bundle} {Y' : B.Bundle} {s t} {l : P.Link X X'} {m : P.Link Y Y'}
    {f f'} (hf : (l.red hv s).relHom (m.red hv t) f f') :
    (l.red hx s).relHom (m.red hx t) (fun i => (v i).block (x i) (f i)) (v'.block x' f') :=
  (hv.down hx (h.mono fun _ hi => hi.each) h'.each t m).comp (hf.comp (hv.into hx h h' s l))

theorem sel_red (t : ℝ) (l : P.Link X X') :
    (l.red hv t).relHom (l.red hv t) (fun i => (x i).sel _) (x'.sel _) := by
  rw [← h'.into_down]
  have e := (hv.into hx h h' t l).comp
    (hv.down hx (h.mono fun _ hi => hi.each) h'.each t l)
  exact P.up_relHom.mp (P.rel_congr (P.up_relHom.mpr e) (h.mono fun _ hi => hi.into_down ..))

theorem part_red (t : ℝ) (l : P.Link X X') :
    (l.red hv t).relCut (fun i => (x i).part _) (x'.part _) :=
  (hv.sel_red hx h h' t l).range

end BarePlaceLink

theorem PlaceLink.of_projects {v x : ∀ i, (A i).Place} {v' x' : B.Place}
    (hv : P.PlaceLink v v') (h : ∀ᶠ i in (u : Filter ι), (v i).Projects (x i))
    (h' : v'.Projects x')
    (hx : P.BarePlaceLink (fun i => x i) x') : P.PlaceLink x x' := by
  refine ⟨hx, ?_⟩
  intro t Y Y' l U U' hur
  rw [← h'.spec]
  refine Eq.trans (P.T_cut_congr _ ?_)
    ((hv.bare.down hx (h.mono fun _ hi => hi.each) h'.each t l).map (hv.spec t l hur)).eq
  exact h.mono fun _ hi => (hi.spec ..).symm

end OAI.NumberTheory.BSD.AC.Transport
