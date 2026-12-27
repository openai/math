module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Paint

/-!
## Equivariance of standardness

Our anchor is equivariant under the realization group's action. Thus
exact tables move under that action, hence also standard parts.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Support.Anchor

open Probe Probe.RAb

variable {P : Probe.{0}} {σ : P.Relabel}

abbrev csIso {x y : P.RAb} (d : σ.Iso x y) :
    σ.up.Iso ((cs P).obj x) ((cs P).obj y) :=
  Relabel.Iso.star _ _ (fun _ => d)

lemma conj_map {x y : P.RAb} (d : σ.Iso x x) (d' : σ.Iso y y) (f : x ⟶ y) :
    (csIso d).conj (csIso d') ((cs P).map f) = (cs P).map (d.conj d' f) :=
  Relabel.Iso.conj_starMap _ _ (fun _ => d) (fun _ => d') (fun _ => f)

variable {X : P.up.RAb}

@[expose] def Moves (a : Anchor X) (e : σ.up.Iso X X) : Prop :=
  ∃ d : σ.Iso a.base a.base, e.conj (csIso d) a.map = a.map

lemma Moves.exact {a : Anchor X} {e : σ.up.Iso X X} (ha : a.Moves e)
    {S} (h : a.Exact S) : a.Exact (e.part S) := by
  obtain ⟨d,hd⟩ := ha
  obtain ⟨A,h⟩ := h
  refine ⟨d.part A,?_⟩
  rw [←hd, ←Relabel.Iso.part_image, h]
  exact Relabel.Iso.part_star _ _ (fun _ => d) _

variable {I : Type} [Finite I] {M : I → P.up.RAb}

attribute [local instance_reducible] tuple in
lemma moves_tuple (r : ∀ i, Anchor (M i)) (e : ∀ i, σ.up.Iso (M i) (M i))
    (h : ∀ i, (r i).Moves (e i)) :
    (tuple r).Moves (Relabel.Iso.pi e) := by
  choose d hd using h
  refine ⟨Relabel.Iso.pi d, (csLimit _).hom_ext ?_⟩
  rintro ⟨i⟩
  change _ ≫ (cs P).map (proj _ i) = _ ≫ (cs P).map (proj _ i)
  rw [← tuple_proj]
  conv_lhs => arg 2; rw [← Relabel.Iso.conj_proj d i, ← conj_map]
  erw [← Relabel.Iso.conj_comp, ← tuple_proj,
    Relabel.Iso.conj_comp _ (e i), Relabel.Iso.conj_proj, hd]

lemma Sub.moves {Y} {b : Anchor Y} (s : b.Sub X)
    (e : σ.up.Iso X X) (e' : σ.up.Iso Y Y) (d : σ.Iso s.src s.src) (d' : σ.Iso b.base b.base)
    (hb : e'.conj (csIso d') b.map = b.map)
    (hi : e.conj e' s.i = s.i) (hj : d.conj d' s.j = s.j) :
    s.anchor.Moves e := by
  refine ⟨d, (cancel_mono ((cs P).map s.j)).mp ?_⟩
  erw [s.anchor_fac, ← hj, ← conj_map, ← Relabel.Iso.conj_comp, s.anchor_fac,
    Relabel.Iso.conj_comp _ e', hi, hb]

end BSD.P3.Support.Anchor

namespace BSD.P2.Realization

open Probe Probe.RAb P3 P3.Support P3.Vol

variable (R : Realization) (g : R.Γ)

theorem moves_modAnchor (m) :
    (R.modAnchor m).Moves (σ := R.ρ g) ((R.modAction m).act g) := by
  let M := CoeffMod.cyc m
  let d := (R.baseAction M).act g
  have h : d.sub ((R.rect .base).group R.q M) = _ :=
    (R.symm_maps_q g).sub_group (R.symm_maps_rect g .base) M
  exact (R.labelSub .base M).moves _ ((R.upAction M).act g) (d.restrict h) d
    (R.conj_intoUp g M) (R.conj_embed g M .base) (d.restrict_conj h)

end BSD.P2.Realization

namespace BSD.Probe.Relabel.Iso

open RAb

variable {P : Probe.{0}} {σ : P.Relabel} {X Y : P.RAb}
  (e : σ.Iso X X) (d : σ.Iso Y Y) (I : Type)

theorem conj_tuple (f : X ⟶ Y) (h : e.conj d f = f) :
    (pi (fun _ : I => e)).conj (pi (fun _ : I => d)) (piMap (fun _ => f)) =
      piMap (fun _ => f) := by
  refine pi_ext fun i => ?_
  conv_lhs => rw [← conj_proj (fun _ => d) i]
  rw [← conj_comp]
  change (pi (fun _ => e)).conj d (proj (fun _ => X) i ≫ f) = _
  rw [conj_comp _ e,h,conj_proj]
  rfl

open P3.Support Power

theorem part_coords [Finite I] (A : Subobject (Power X I)) :
    (pi (fun _ => e)).part (coords A) = coords ((e.power I).sub A) := by
  have h : (e.power I).conj (pi (fun _ => e)) (tupleIso X I).hom = (tupleIso X I).hom := by
    refine pi_ext fun i => ?_
    conv_lhs => rw [← conj_proj (fun _ => e) i]
    rw [← conj_comp, tupleIso_hom_proj, power_π]
  change (pi (fun _ => e)).part (A.push (tupleIso X I).hom).part = _
  rw [← sub_part, sub_push (e.power I), h]; rfl

end BSD.Probe.Relabel.Iso

namespace BSD.P3.Support.Grid

open Probe Probe.RAb Vol

variable {P : Probe.{0}} {X : P.up.RAb} {Y : Ban ℝ P.up} (g : Grid X Y)
  {σ : P.Relabel} (e : σ.up.Iso X X) (d : Ban.Reiso σ.up Y Y)
  (he : g.a.Moves e) (hd : e.conj d.toIso g.i = g.i)

include he hd

lemma move_good (T) (h : g.Good T) : g.Good (d.part T) := by
  obtain ⟨n,hn,A,hA,rfl⟩ := h
  rw [Relabel.Iso.part_image e,mesh,Relabel.Iso.conj_comp _ d.toIso,hd,d.conj_scalar]
  exact ⟨n,hn,_,he.exact hA,rfl⟩

lemma move_standard (hs : σ.up.scale = 1) {lc T} (h : (g.tables lc).Standard T) :
    (g.tables lc).Standard (d.part T) := by
  intro R r hR hr
  have db (r) : d.part (Y.gauge.ball r) = Y.gauge.ball r := d.part_ball r
  have move {A B} (hp : Y.gauge.Prec A B r) : Y.gauge.Prec (d.part A) (d.part B) r := by
    refine ⟨hp.nonneg,?_⟩
    rw [← db, ← d.part_add, d.h_part, hs, ENNReal.coe_one, one_mul]
    exact hp.le
  obtain ⟨U,hU,p,q⟩ := h hR hr
  refine ⟨_, g.move_good e d he hd U hU, ?_, move q⟩
  rw [← db, ← map_inf]
  exact move p

end BSD.P3.Support.Grid

namespace BSD.P2.Realization

open Probe Probe.RAb P3 P3.Support Power P3.Vol

variable (R : Realization) (g : R.Γ) {I : Type} [Finite I]

theorem paint_move {A : Subobject (Power R.W.arch.obj I)} (h : R.paint.localPP.Good A) :
    R.paint.localPP.Good (((R.archAction.act g).power I).sub A) := by
  change (R.paint.atArity I).Standard (coords _)
  rw [← Relabel.Iso.part_coords]
  let e := Relabel.Iso.pi (fun _ : I => (R.modAction 0).act g)
  let d := Ban.Reiso.pi (fun _ : I => R.archAction.reiso g)
  refine (R.grid.tuple I).move_standard (σ := R.ρ g) e d ?_ ?_ (R.ρ_scale g) h
  · exact Anchor.moves_tuple _ _ (fun _ => R.moves_modAnchor g 0)
  · exact ((R.modAction 0).act g).conj_tuple (R.archAction.act g) I _ (R.conj_incl g)

theorem paint_operator_move {f : End R.W.arch} (h : R.paint.Operator f) :
    R.paint.Operator (R.archAction.operPerm g f) := by
  have k := R.paint_move g (A := graphRel f.coeHom.hom) h
  rw [Relabel.Iso.sub_graphRel] at k
  exact k

theorem paint_disc_move {A : Subobject (Power (R.Wmod 0) I)}
    (h : R.paint.disc.Good A) :
    R.paint.disc.Good ((((R.modAction 0).act g).power I).sub A) := by
  have k := R.paint_move g (A := A.push (powerMap I R.wincl)) h
  rw [Relabel.Iso.sub_push (((R.modAction 0).act g).power I),
    Relabel.Iso.power_powerMap, R.conj_incl] at k
  exact k

theorem paint_finite_move (m) {A : Subobject (Power (R.Wmod m) I)}
    (h : (R.paint.finite m).Good A) :
    (R.paint.finite m).Good ((((R.modAction m).act g).power I).sub A) := by
  rw [R.paint.descends m] at h ⊢
  have k := R.paint_disc_move g h
  rw [Relabel.Iso.sub_pull _ (((R.modAction m).act g).power I),
    Relabel.Iso.power_powerMap, R.conj_trans] at k
  exact k

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
