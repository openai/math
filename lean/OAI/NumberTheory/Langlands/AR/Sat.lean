module

public import OAI.NumberTheory.Langlands.AR.Maps
public import OAI.NumberTheory.Langlands.AR.Stationary
import Mathlib.Algebra.Group.Prod

/-!
# Saturation by integral arrows

Doesn't change the rows, generic or window objects. Adds arrows for all generic maps
satisfying the integrality test. Also identifies arrows giving the same generic map.

Paper 7 "Integral maps and a determinant inequality".
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR

open scoped Ac

variable {I : Type} {n : I → ℝ} (R : AR n) {X Y Z : R.C}

/-- Integral generic arrow (degree test on graph). -/
def Integral (f : Mor (R.gen X) (R.gen Y)) : Prop :=
  R.d X ⊤ ≤ R.d (bip X Y) (R.gen.graphSb f)

theorem integral_map (f : Mor X Y) : R.Integral (R.gen.map f) :=
  (R.d_graphSb f).ge

/-- Saturated arrows property. -/
structure Saturated : Prop where
  faithful : R.gen.Faithful
  exists_lift : ∀ {X Y : R.C} (f : Mor (R.gen X) (R.gen Y)),
    R.Integral f → ∃ g, R.gen.map g = f

/-- Integral generic arrow with its window companions. -/
structure Ready (f : Mor (R.gen X) (R.gen Y))
    (g : ∀ v, Mor (R.win v X) (R.win v Y)) : Prop where
  integral : R.Integral f
  sp_graph : ∀ v a b, R.sp v (R.gen.graphSb f) a b =
    (R.winAt v a b).graphSb ((g v).seg a b)

theorem ready_map (f : Mor X Y) : R.Ready (R.gen.map f) (fun v => (R.win v).map f) :=
  ⟨R.integral_map f, fun v => R.sp_graphSb v f⟩

theorem Ready.unique {R : AR n} {X Y : R.C} {f : Mor (R.gen X) (R.gen Y)} {g g'}
    (h : R.Ready f g) (h' : R.Ready f g') : g = g' :=
  funext fun v => Mor.seg_ext fun a b =>
    (R.winAt v a b).graphSb_inj.mp ((h.sp_graph v a b).symm.trans (h'.sp_graph v a b))

namespace Sat

/-- Closure properties of ready arrows. -/
structure OK : Prop where
  exists_ready : ∀ {X Y : R.C} {f : Mor (R.gen X) (R.gen Y)},
    R.Integral f → ∃ g, R.Ready f g
  add : ∀ {X Y : R.C} {f f' : Mor (R.gen X) (R.gen Y)} {g g'},
    R.Ready f g → R.Ready f' g' → R.Ready (f + f') (g + g')
  neg : ∀ {X Y : R.C} {f : Mor (R.gen X) (R.gen Y)} {g},
    R.Ready f g → R.Ready (-f) (-g)
  seq : ∀ {X Y Z : R.C} {f : Mor (R.gen X) (R.gen Y)} {f' : Mor (R.gen Y) (R.gen Z)} {g g'},
    R.Ready f g → R.Ready f' g' → R.Ready (f ≫ₐ f') (fun v => g v ≫ₐ g' v)
  sp : ∀ {X Y : R.C} {f : Mor (R.gen X) (R.gen Y)} {g} {U V},
    R.Ready f g → f.push U ≤ V → ∀ v a b, ((g v).seg a b).push (R.sp v U a b) ≤ R.sp v V a b
  d_iso : ∀ {X Y : R.C} (e : IsoA (R.gen X) (R.gen Y)),
    R.Integral e.hom → R.Integral e.inv → ∀ U, R.d Y (e.hom.push U) = R.d X U
  natural : ∀ (S : R.Stationary) {X Y : R.C} {f : Mor (R.gen X) (R.gen Y)} {g},
    R.Ready f g → ∀ v s,
      (Win.map (S.shift v s)).map (g v) ≫ₐ ((S.iso v s).app Y).hom =
        ((S.iso v s).app X).hom ≫ₐ (Win.shift _ s).map (g v)

theorem ready_zero (X Y : R.C) : R.Ready (0 : Mor (R.gen X) (R.gen Y)) 0 := by
  have h := R.ready_map (0 : Mor X Y)
  rw [AF.map_zero] at h
  simpa [Pi.zero_def] using h

theorem ready_aid (X : R.C) : R.Ready (aid (R.gen X)) (fun _ => aid _) := by
  simpa using R.ready_map (aid X)

end Sat

/-- API assumption (proved separately). -/
class SatAPI : Prop where
  ok {I : Type} {n : I → ℝ} (R : AR n) : Sat.OK R

variable [SatAPI]

namespace Sat

def hom (X Y : R.C) :
    AddSubgroup (Mor (R.gen X) (R.gen Y) × (∀ v, Mor (R.win v X) (R.win v Y))) where
  carrier := {p | R.Ready p.1 p.2}
  zero_mem' := ready_zero ..
  add_mem' := (SatAPI.ok R).add
  neg_mem' := (SatAPI.ok R).neg

def map (f : Mor X Y) : hom R X Y :=
  ⟨⟨R.gen.map f, fun v => (R.win v).map f⟩, R.ready_map f⟩

theorem ready (p : hom R X Y) : R.Ready p.val.1 p.val.2 := p.property

theorem ext {f g : hom R X Y} (h : f.val.1 = g.val.1) : f = g := by
  have hf := ready R f
  rw [h] at hf
  exact Subtype.ext (Prod.ext h (hf.unique (ready R g)))

def cat : Ac where
  Carrier := R.C
  Hom X Y := hom R X Y
  id X := ⟨⟨_, _⟩, ready_aid R X⟩
  seq f g := ⟨⟨_, _⟩, (SatAPI.ok R).seq (ready R f) (ready R g)⟩
  id_seq f := ext R (Mor.aid_seq f.val.1)
  seq_id f := ext R (Mor.seq_aid f.val.1)
  seq_assoc f g h := ext R (Mor.seq_assoc f.val.1 g.val.1 h.val.1)
  add_seq f g h := ext R (Mor.add_seq f.val.1 g.val.1 h.val.1)
  seq_add f g h := ext R (Mor.seq_add f.val.1 g.val.1 h.val.1)
  zero := 0
  id_zero := ext R <| show aid (R.gen 0) = 0 by rw [← R.gen.map_aid, Mor.aid_zero, AF.map_zero]
  plus := bip
  fst := map R bip.fst
  snd := map R bip.snd
  inl := map R bip.inl
  inr := map R bip.inr
  inl_fst X Y := ext R <| (R.gen.map_seq bip.inl bip.fst).symm.trans (by simp; rfl)
  inl_snd X Y := ext R <| (R.gen.map_seq bip.inl bip.snd).symm.trans (by simp)
  inr_fst X Y := ext R <| (R.gen.map_seq bip.inr bip.fst).symm.trans (by simp)
  inr_snd X Y := ext R <| (R.gen.map_seq bip.inr bip.snd).symm.trans (by simp; rfl)
  total X Y := ext R (R.gen.map_bip_total X Y)

@[instance_reducible]
def gen : AF (cat R) R.G where
  obj X := R.gen X
  map f := f.1.1
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

@[instance_reducible]
def win (v : I) : AF (cat R) (Win (R.L v)) where
  obj X := R.win v X
  map f := f.1.2 v
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

end Sat

/-- Arrow saturation of an arithmetic system. -/
@[instance_reducible]
def sat : AR n where
  n_pos := R.n_pos
  C := Sat.cat R
  G := R.G
  L := R.L
  gen := Sat.gen R
  win := Sat.win R
  win_law := R.win_law
  sp := R.sp
  sp_strict := R.sp_strict
  sp_natural v _ _ f _ _ h := (SatAPI.ok R).sp (Sat.ready R f) h v
  d := R.d
  d_bdd := R.d_bdd
  d_usc := R.d_usc
  d_bot := R.d_bot
  d_top_ne_bot := R.d_top_ne_bot
  d_bip := R.d_bip
  d_iso e := (SatAPI.ok R).d_iso ((Sat.gen R).iso e)
    (Sat.ready R e.hom).integral (Sat.ready R e.inv).integral
  angle := R.angle

theorem ready_sat {X Y : R.sat.C} (f : Mor X Y) :
    R.Ready (X := X) (Y := Y) (R.sat.gen.map f) (fun v => (R.sat.win v).map f) :=
  Sat.ready R f

theorem saturated_sat : R.sat.Saturated where
  faithful := fun _ _ _ _ h => Sat.ext R h
  exists_lift {X Y} f h := by
    obtain ⟨g, hg⟩ := (SatAPI.ok R).exists_ready (X := X) (Y := Y) (f := f) h
    exact ⟨⟨⟨f, g⟩, hg⟩, rfl⟩

/-- Inclusion into the saturation. -/
@[instance_reducible]
def fill : AF R.C R.sat.C where
  obj X := X
  map := Sat.map R
  map_aid X := Sat.ext R (R.gen.map_aid X)
  map_seq f g := Sat.ext R (R.gen.map_seq f g)
  map_add f g := Sat.ext R (R.gen.map_add f g)

theorem genMap_fill (f : Mor X Y) : R.sat.gen.map (R.fill.map f) = R.gen.map f := rfl

theorem winMap_fill (v : I) (f : Mor X Y) :
    (R.sat.win v).map (R.fill.map f) = (R.win v).map f := rfl

variable {R}

/-- Arrow constructor from a ready pair. -/
@[instance_reducible]
def Ready.arrow {X Y : R.C} {f : Mor (R.gen X) (R.gen Y)} {g} (h : R.Ready f g) :
    Mor (R.fill X) (R.fill Y) :=
  ⟨⟨f, g⟩, h⟩

theorem Flat.sat (h : R.Flat) : R.sat.Flat where
  d_nonpos := h.d_nonpos
  d_top := h.d_top

/-- Stationarity extends to the saturation. -/
@[instance_reducible]
def Stationary.sat (S : R.Stationary) : R.sat.Stationary where
  clock := S.clock
  move_sp := S.move_sp
  shift := S.shift
  shift_exact := S.shift_exact
  len_shift := S.len_shift
  iso v s := {
    app := (S.iso v s).app
    natural f := (SatAPI.ok R).natural S (R.ready_sat f) v s
  }
  move_eq := S.move_eq

section
omit [SatAPI]

variable {X Y : R.C}

/-- Arrow constructor in a saturated system. -/
def Saturated.lift (h : R.Saturated) (f : Mor (R.gen X) (R.gen Y)) (hf : R.Integral f) :
    Mor X Y :=
  (h.exists_lift f hf).choose

@[simp]
theorem Saturated.gen_lift (h : R.Saturated) (f : Mor (R.gen X) (R.gen Y)) (hf : R.Integral f) :
    R.gen.map (h.lift f hf) = f :=
  (h.exists_lift f hf).choose_spec

open bip

/-- A projector with neutral kernel and image is integral. -/
theorem Flat.integral_idem (h : R.Flat) (e : Mor (R.gen X) (R.gen X)) (he : e ≫ₐ e = e)
    (hk : R.d X e.ker = 0) (hr : R.d X e.range = 0) :
    R.Integral e := by
  have g : R.gen.graphSb e =
      R.gen.prodSb e.ker ⊥ ⊔ R.gen.graphOver (R.gen.map (aid X)) e.range := by
    rw [AF.map_aid]
    apply le_antisymm
    · intro v hv
      let x := (R.gen.map fst).act v
      have hv' : R.gen.pair x (e x) = v := by
        rw [(show e x = (R.gen.map snd).act v from hv)]
        exact R.gen.pair_eta _
      have hx : x - e x ∈ e.ker := by
        rw [Mor.mem_ker, Mor.map_sub, ← Mor.seq_apply e e, he, sub_self]
      exact ⟨R.gen.pair (x - e x) 0, (R.gen.pair_mem_prodSb).mpr ⟨hx, by simp⟩,
        R.gen.pair (e x) (e x), (R.gen.pair_mem_graphOver).mpr ⟨⟨x,rfl⟩, by simp⟩,
        by rw [AF.pair_add_pair, sub_add_cancel, zero_add, hv']⟩
    · apply sup_le
      · intro v hv
        rw [AF.mem_prodSb, Mor.mem_ker, Sb.mem_bot] at hv
        exact (R.gen.mem_graphSb).mpr (hv.1.trans hv.2.symm)
      · intro v hv
        rw [AF.mem_graphOver, Mor.aid_apply] at hv
        obtain ⟨x, hx⟩ := hv.1
        rw [AF.mem_graphSb, ← hv.2, ← hx, ← Mor.seq_apply, he]
  rw [Integral, h.d_top, g, h.d_sup_zero (by rw [d_prodSb, hk, d_bot, add_zero])
    (by rw [d_graphOver, hr])]

end

end OAI.NumberTheory.Langlands.AR
