module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Meridian
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GraphReturns
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FoldReturns

/-!
# Climate for winding

Two ways to wind arrows: as a row-coordinate leg (projection
or insertion), or via strict propagation. Here we combine them
to get all needed estimates for archimedean comparison.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Graph

open P3 Vol Paired Depth Rec Fold Compare

variable {P : Probe.{0}} [P.Saturated]

section

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
  [Linear ℝ C] [HasTower C] [TowerCost C] {X Y : DSeq C}

omit [Linear ℝ C] [HasTower C] [TowerCost C] in
private lemma free {A B D : C} (e : B = D) {f : A ⟶ B} (h : ocost f 0 = 0) :
    ocost (f ≫ eqToHom e) 0 = 0 := by subst e; simpa

lemma emits_row {f : Mat X Y} (h : f.RowCoord) (s : Speed) :
    ∃ g, Emits f (X.level s) (Y.level s) g ∧ ocost g 0 = 0 := by
  have ex (y : Y.ι) : ∃ r : X.tower ⟶ Y.obj y, ocost r 0 = 0 ∧
      HasSum (fun x => X.rProj (X.level s) x ≫ f y x) (Real.exp (Y.level s y) • r) := by
    rcases h.cases y with p|⟨x,d,⟨e,he⟩,z⟩
    · exact ⟨0,by simp,by simp [p]⟩
    refine ⟨_, free e (X.ocost_tπ x), ?_⟩
    rw [← Linear.smul_comp, ← he,
      ← show X.level s x = Y.level s y from congrArg s.atDepth (congrArg (fun i : ℤ => (i : ℝ)) d)]
    exact hasSum_single x (fun x' n => by rw [z x' n,comp_zero])
  choose f hf hh using ex
  obtain ⟨g,hg,e⟩ := TowerCost.lift Y f hf
  refine ⟨g,fun y => ?_,hg⟩
  rw [DSeq.rProj, Linear.comp_smul,e]
  exact hh y

end

variable (w : Speed)

lemma foldable_row {𝕜 : Type} [RCLike 𝕜] (X Y : ℤ → PropCat (Ban 𝕜 P)) (k : Offset)
    {f : ∀ i, X i ⟶ Y (k.l i)} (h : ∀ i, (f i).mat.RowCoord) :
    Foldable X Y w w k f := by
  choose g hg e using fun i => emits_row (h i) w
  exact foldable_of_ocost_zero X Y w w k f hg e

lemma swift_fleeting {𝕜 : Type} [RCLike 𝕜]
    {X Y : ℤ → PropCat (Ban 𝕜 P)} {k : Offset} {f : ∀ i, X i ⟶ Y (k.l i)}
    (h : Returns.Swift X (fun i => Y (k.l i)) w w f) (y : Sparse Y) :
    Fleeting X Y w k f :=
  ⟨_, h.foldable_fast k y⟩

variable {X Y Z : Lane P}

abbrev sunlit (X : Lane P) := fun i => sun (X i)

lemma Rate.quick {f : ∀ i, X i ⟶ Y i} (h : Rate 1 f) (x : clearDay X) (y : clearDay Y) :
    Returns.Swift (sunlit X) (sunlit Y) w w (fun i => shine (x i) (f i)) := by
  obtain ⟨l,b,p⟩ := h
  refine Returns.Fuel.quick ?_ x y (fun _ => le_refl 1) (w.diag_gap zero_lt_one)
  exact ⟨_,fun _ => b,.const .., ((Lat.visible P).mixed (.const ..) p.toRWt).toPWt x⟩

lemma Rate.swift {f : ∀ i, X i ⟶ Y i} (h : Rate 1 f) (x : clearDay X) (y : clearDay Y) :
    Returns.Swift (tops X) (tops Y) w w (fun i => high (x i) (f i)) :=
  (h.quick w x y).map (PropCat.complexify_preserves P)

private lemma dim_complex (v : Lat P) : v.arch.complex.rank ≤ 2 * load v := by
  rw [Ban.rank_complex, ← v.finite.ofReal_dim]

lemma sparse_tops (h : LeanLanes X) : Sparse (tops X) :=
  h.map_double (s := Ban.rank) (fun v => v.arch.complex) (fun _ _ => dim_complex _)

/-- Nonnegative depths and thinness. -/
structure Airy (X : Lane P) : Prop where
  day : clearDay X
  lean : LeanLanes X

lemma Breezy.airy (h : Breezy X) : Airy X := ⟨h.warm,h.lean⟩

lemma Airy.sparse (h : Airy X) : Sparse (tops X) :=
  sparse_tops h.lean

lemma Rate.fleeting (k : Offset) {f : ∀ i, X i ⟶ Y (k.l i)}
    (h : Rate 1 f) (x : clearDay X) (y : Airy Y) :
    Fleeting (tops X) (tops Y) w k (fun i => high (x i) (f i)) :=
  swift_fleeting w (h.swift w x (fun _ => y.day _)) y.sparse

lemma high_id {x : Strong P} (h : Day x) : high h (𝟙 _) = 𝟙 _ :=
  (noon P).map_id (⟨x,h⟩ : Strip Day)

lemma high_sub {x y : Strong P} (h : Day x) (f g : x ⟶ y) :
    high h (f - g) = high h f - high h g := by
  exact (congrArg (PropCat.complexify P).map (shine_sub h f g)).trans (Functor.map_sub _)

lemma Rate.foldable_end (f : ∀ i, X i ⟶ X i)
    (h : Rate 1 (fun i => f i - 𝟙 _)) (x : Airy X) :
    Foldable (tops X) (tops X) w w .id (fun i => high (x.day i) (f i)) :=
  ((h.fleeting w .id x.day x).foldable.add (.id ..) |>.congr
    (fun _ => by rw [high_sub, high_id, sub_add_cancel]) (fun _ => rfl)).foldable

abbrev cold (X : Lane P) := ∀ i x, (X i).seq.d x ≤ 0

lemma Rate.foldable_cold (k : Offset) {f : ∀ i, X i ⟶ Y (k.l i)}
    (h : Rate 0 f) (x : clearDay X) (y : Airy Y) (b : cold X) :
    Foldable (tops X) (tops Y) w w k (fun i => high (x i) (f i)) :=
  let h' : Rate 1 f := ChargeAt.hurry h 1 (fun i => .inl (b i))
  (h'.fleeting w k x y).foldable

lemma foldable_clean (k : Offset) {f : ∀ i, X i ⟶ Y (k.l i)}
    (h : ∀ i, (f i).mat.RowCoord) (x : clearDay X) :
    Foldable (tops X) (tops Y) w w k (fun i => high (x i) (f i)) :=
  foldable_row _ _ _ _ (fun i =>
    (h i).map (Lat.archFunctor P ⋙ Ban.complexify P))


abbrev crown (x : clearDay X) (y : clearDay Y) (z : clearDay Z)
    (g : ∀ i, SumFrame (X i) (Y i) (Z i)) (i : ℤ) :
    SumFrame (tops X i) (tops Y i) (tops Z i) :=
  (Strip.frame (.pin x i) (.pin y i) (.pin z i) (g i)).image (noon P)

lemma fan_clean (x : clearDay X) (y : clearDay Y) (z : clearDay Z)
    {g : ∀ i, SumFrame (X i) (Y i) (Z i)} (h : ∀ i, Clean (g i)) :
    ∃ t, Fan w (crown x y z g) t :=
  Fold.Fan.mk_of
    (foldable_clean w .id (fun i => (h i).inl) x)
    (foldable_clean w .id (fun i => (h i).inr) y)
    (foldable_clean w .id (fun i => (h i).fst) z)
    (foldable_clean w .id (fun i => (h i).snd) z)

lemma Staff.fan (x : Airy X) (y : Airy Y) (z : Airy Z)
    {g : ∀ i, SumFrame (X i) (Y i) (Z i)} (h : Staff g)
    (a : cold X) (b : cold Y) (c : cold Z) :
    ∃ t, Fan w (crown x.day y.day z.day g) t :=
  Fold.Fan.mk_of
    (h.inl.foldable_cold w .id x.day z a)
    (h.inr.foldable_cold w .id y.day z b)
    (h.fst.foldable_cold w .id z.day x c)
    (h.snd.foldable_cold w .id z.day y c)

/-! ## Flight estimates -/

private lemma high_raises {x : Strong P} (h : Day x) {f : x ⟶ x}
    (r : ∀ i j, (f - 𝟙 _).mat i j ≠ 0 → x.seq.d j < x.seq.d i) :
    Raises _ (high h (f - 𝟙 _)).mat := by
  intro i j le
  have e : (f - 𝟙 _).mat i j = 0 := by_contra fun n => (r i j n).not_ge le
  exact (congrArg (Lat.archFunctor P ⋙ Ban.complexify P).map e).trans (Functor.map_zero ..)


lemma Rate.ghost (x : Airy X) (f : ∀ i, X i ⟶ X i)
    (h : Rate 1 (fun i => f i - 𝟙 _))
    (r : ∀ i y z, (f i - 𝟙 _).mat y z ≠ 0 → (X i).seq.d z < (X i).seq.d y)
    {g} (l : Folds (tops X) (tops X) w w .id (fun i => high (x.day i) (f i)) g)
    (i) (e : IsIso (g i)) :
    Ghost (g i) := by
  have k : Folds (tops X) (tops X) w w .id
      (fun i => high (x.day i) (f i - 𝟙 _)) (fun i => g i - 𝟙 _) :=
    (l.sub (.id ..)).congr (fun _ => by rw [high_sub, high_id]) (fun _ => rfl)
  have p := h.swift w x.day x.day
  refine ⟨e,k.fast p x.sparse i,?_⟩
  simpa using k.L_zero p x.sparse x.day (fun j => high_raises _ (r j)) i (by simpa)

namespace Flight.Economy

variable {S N : Lane P} {G : Flight X S N} (h : Economy G)

lemma transit (f : cold G.F) (z : cold G.Z) (n : cold N) :
    Transit h.rise w where
  base := fan_clean w h.port.warm h.resi.warm h.initial.warm h.legs
  plus := fan_clean w h.initial.warm h.aux.warm h.stable.warm h.extn
  core := h.core.fan w h.resi.airy h.aux.airy h.final.airy f z n
  u := (h.u.fleeting w .id h.port.warm h.aux.airy).foldable
  v := (h.v.fleeting w .id h.aux.warm h.port.airy).foldable
  A := h.A.foldable_end w _ h.port.airy
  back := h.back_dev.foldable_end w _ h.port.airy

theorem temper (f : cold G.F) (z : cold G.Z) (n : cold N) :
    h.Temper w :=
  let p := h.transit w f z n
  ⟨p, fun i => h.A.ghost w h.port.airy _ h.jump p.folds_A i
    (Iso.isIso_hom (p.fly.A i))⟩

end Flight.Economy


lemma Reduction.temper {R : Slots (Seed P)} {a : Pre (Seed.raised R)} {sl : Sleeve R}
    (k : Reduction a sl) :
    k.economy.Temper w :=
  k.economy.temper w (fun _ _ => le_refl _) (fun _ _ => le_refl _) (fun _ _ => le_refl _)


/-! ## Slots -/

lemma Seed.bin_load {x y : Seed P} (g : BinSum x y) :
    load g.pt.out = load x.out + load y.out :=
  (congrArg ENNReal.ofReal (Ban.dim_iso
    ((forget P ⋙ Lat.archFunctor P).mapIso (g.iso (bin x y))))).trans (sum_load x y)

lemma Seed.lean_term {s : Slots (Seed P)} (h : LeanLanes (raised s).lane) :
    LeanLanes (raised s).term := by
  refine Bound.LaneDecay.thin ?_ (fun _ => ENNReal.ofReal_ne_top)
  exact ((h.offset .pred).laneDecay.add h.laneDecay).of_le (fun i => (bin_load (s.sum i)).le)

variable {A : Slots (Strong P)}

abbrev Neat (A : Slots (Strong P)) := ∀ i, Clean (A.sum i).fixed

lemma Neat.lean_term (n : Neat A) (l : LeanLanes A.lane) :
    LeanLanes A.term :=
  Clean.lean n (l.offset .pred) l

lemma Neat.echo (n : Neat A) (i) : (echo A.sum i).mat.RowCoord := by
  have h {x y : Strong P} (e : x = y) : (eqToHom e).mat.RowCoord := by
    subst e; exact Mat.RowCoord.id _
  exact (h _).comp (n _).inl

abbrev Minor (A : Slots (Strong P)) :=
  EasySlots (A.image (SCat.forget (Lat.tameSys P) .H))

lemma Minor.echo (m : Minor A) : Rate 0 (echo A.sum) :=
  (EasySlots.echo m).congr (fun _ => (image_echo ..).symm)

lemma Minor.fst (m : Minor A) : Rate 0 (fun i => (A.sum i).fst) := m.sum.fst
lemma Minor.snd (m : Minor A) : Rate 0 (fun i => (A.sum i).snd) := m.sum.snd
lemma Minor.inr (m : Minor A) : Rate 0 (fun i => (A.sum i).inr) := m.sum.inr

namespace Strip.Zone

variable (h : Zone Day A)

lemma high_echo (i) : high (h.lane i) (echo A.sum i) = echo h.crest.sum i :=
  (congrArg (high _) (h.echo_here _).symm).trans (image_echo h.here.sum (noon P) i)

lemma high_d0 (i) : high (h.term i) (A.d0 i) = h.crest.d0 i :=
  (congrArg (noon P).map (h.d0 i).symm).trans (Slots.map_d0 ..)

lemma coil_neat (n : Neat A) : Nonempty (Coil w h.crest) :=
  Coil.mk_of
    ((foldable_clean w .suc n.echo h.lane).congr h.high_echo (fun _ => rfl))
    (foldable_clean w .id (fun i => (n i).inr) h.lane)
    (foldable_clean w .pred (fun i => (n i).fst) h.term)
    (foldable_clean w .id (fun i => (n i).snd) h.term)


lemma coil_core (m : Minor A) (x : LeanLanes A.lane) (y : LeanLanes A.term)
    (a : cold A.lane) (b : cold A.term) :
    Nonempty (Coil w h.crest) :=
  let t : Airy A.term := ⟨h.term,y⟩
  let l : Airy A.lane := ⟨h.lane,x⟩
  Coil.mk_of
    ((m.echo.foldable_cold w .suc h.lane t a).congr h.high_echo (fun _ => rfl))
    (m.inr.foldable_cold w .id h.lane t a)
    (m.fst.foldable_cold w .pred h.term l b)
    (m.snd.foldable_cold w .id h.term l b)

lemma warm (n : Neat A) (x : LeanLanes A.lane) {d : Rising A}
    (dev : Rate 1 (fun i => d i - A.d0 i)) :
    Warm w h.crest (h.slope d) where
  coil := h.coil_neat w n
  sparse := sparse_tops x
  dev := (dev.fleeting w .suc h.term ⟨h.term,n.lean_term x⟩).congr
    (fun _ => by rw [high_sub, h.high_d0])

end Strip.Zone


/-! ## A column supported at a single index -/
section
variable {𝕜 : Type} [RCLike 𝕜]

lemma Dot.decays {x : Ban 𝕜 P} {y : PropCat (Ban 𝕜 P)} (f : dot x ⟶ y)
    (hy : y.seq.toShape.Nonneg) :
    PDecays f.mat ((dot x).seq.level w) (y.seq.level w) := by
  obtain ⟨l,r,h⟩ := f.bound
  have hw := w.pos
  obtain ⟨u,hu,lt⟩ := exists_between (show 0 < w / Real.exp (-l.a/2) by positivity)
  let s : Speed := ⟨u,hu⟩
  rw [show (dot x).seq.level w = (dot x).seq.level s from
    funext (by rintro ⟨⟩; rw [Dot.level, Dot.level])]
  exact h.decays (fun _ => le_refl _) hy ((lt_div_iff₀ (Real.exp_pos _)).mp lt)

/-- A single column out of a finite dot suffices for rapid
approximability. No lane-uniform estimates required here. -/
lemma pulse (x : ℤ → Ban 𝕜 P) (y : ℤ → PropCat (Ban 𝕜 P)) (k : Offset)
    (f : ∀ n, dot (x n) ⟶ y (k.l n))
    (hf : ∀ n, n ≠ 0 → f n = 0)
    (hx : (x 0).Finite) (hy : ∀ n, (y n).seq.toShape.Nonneg) :
    Fleeting (Dot.row x) y w k f := by
  let X := Dot.topRow x
  let Y (n) := (y n).seq.tower
  let g (n) : X n ⟶ Y (k.l n) :=
    (f n).mat.emit ((dot (x n)).seq.level w) ((y _).seq.level w)
  have e (n) := (Dot.decays w (f n) (hy _)).emits
  have z (n) (hn : n ≠ 0) : g n = 0 :=
    (e n).unique (by rw [hf n hn]; exact Emits.zero)
  let m (i : ZMod 2) : parity X i ⟶ parity Y (k.p i) :=
    if h : ((0 : ℤ) : ZMod 2) = i then
      pπ X 0 i h ≫ g 0 ≫ pι Y _ _ (k.follows h)
    else 0
  have t : Rolls (X := X) (Y := Y) k g m := by
    refine ⟨fun n i hi => ?_⟩
    by_cases hn : n = 0
    · subst n
      unfold m
      rw [_root_.dite_eq_left hi, Category.assoc, Category.assoc, pι_pπ_self, Category.comp_id]
    · rw [z n hn, comp_zero]
      unfold m
      split
      · rw [Category.assoc, Category.assoc, pι_pπ_ne _ _ _ _ _ _ (k.l_injective.ne (Ne.symm hn)),
          comp_zero, comp_zero]
      · rw [zero_comp]
  refine ⟨m, ⟨g, e, t⟩, fun i => ?_⟩
  unfold m
  split
  · exact Dyad.Fast.comp_left (.finite_source
      ((Ban.finite_iff_of_iso (Dot.openIso _)).mpr hx)) _
  · exact .zero
end

private lemma across
    (d x : ℤ → PropCat (Ban ℂ P)) (r : ℤ → Ban ℂ P)
    (b : ∀ i, SumFrame (d i) (dot (r i)) (x i))
    (hb : Foldable x (Dot.row r) w w .id (fun i => (b i).snd))
    (z : IsZero (d 0)) (hr : (r 0).Finite) (hx : ∀ i, (x i).seq.toShape.Nonneg)
    (m : ∀ i, x i ⟶ x (i+1)) (hm : ∀ i, i ≠ 0 → m i = 0) :
    Fleeting x x w .suc m := by
  refine ((pulse w r x .suc (fun i => (b i).inr ≫ m i)
    (fun i hi => by rw [hm i hi, comp_zero]) hr hx).pre hb).congr (fun i => ?_)
  by_cases hi : i = 0
  · subst i
    have := (b 0).isIso_inr z
    exact (cancel_epi (b 0).inr).mp (by simp)
  · simp [hm i hi]

/-! ## Setting the stage -/

namespace Pre.Dawn

variable {R : Slots (Strong P)} {a : Pre R} (l : a.Dawn)

abbrev slope : Rising l.sky.crest := mapUp (PropCat.complexify P) l.d

lemma slope_sq : Square l.slope := l.sq.map _

end Pre.Dawn

namespace Pre

variable {R : Slots (Strong P)}

/-- Additional information on the input. -/
structure Porch (a : Pre R) : Prop where
  door : Strip.Zone Day a.D
  bead : Strip.Zone Day R
  yard : Strip.Zone Day a.X
  left : Neat a.D
  right : Minor R
  whole : Neat a.X
  dev : Rate 1 (fun i => a.d i - a.X.d0 i)

namespace Porch

variable {a : Pre R} (p : Porch a)

abbrev realLayers : Layers p.door.bright p.bead.bright p.yard.bright :=
  (p.yard.layers p.door p.bead a.base).image (sunrise P)

abbrev cxLayers := p.realLayers.image (PropCat.complexify P)
abbrev Stance (l : a.Dawn) := Skew p.realLayers l.d

variable {l : a.Dawn}

abbrev left_up (k : p.Stance l) := (k.image (PropCat.complexify P)).port l.slope_sq
abbrev right_up (k : p.Stance l) := (k.image (PropCat.complexify P)).resi l.slope_sq

end Porch
end Pre

namespace Pre.Porch

open Returns
variable {R : Slots (Strong P)} {a : Pre R} (p : Porch a) {l : a.Dawn} (k : p.Stance l)

local notation "ι" => PropCat.complexify P

lemma left_map : (k.port l.sq).map ι = p.left_up k := by
  exact (Pair.mk.injEq ..).mpr ⟨rfl, heq_of_eq (Blocks.map_ofD _ ι _)⟩

lemma right_map : (k.resi l.sq).map ι = p.right_up k := by
  exact (Pair.mk.injEq ..).mpr ⟨rfl, heq_of_eq (Blocks.map_ofD _ ι _)⟩

lemma swift_m (fast : FastSlots _ _ k.m) :
    Returns.Swift _ _ w w (k.image ι).m :=
  let ⟨_,pos,h⟩ := fast
  (h.quick p.door.term p.bead.term (fun _ => le_rfl) (w.diag_gap pos)).map
    (PropCat.complexify_preserves P)

end Pre.Porch

namespace Pre.Porch

variable {M : Slots (Seed P)} {a : Pre (Seed.raised M)} (p : Porch a)
  {l : a.Dawn} (k : p.Stance l) (fast : FastSlots _ _ k.m)

local notation "ι" => PropCat.complexify P

/-- The new column in degree zero is still warm. -/
lemma rewarm (l : a.Dawn) (r : a.Ready)
    (left : Nonempty (Coil w p.door.crest))
    (right : Nonempty (Coil w p.bead.crest))
    (fan : ∃ g, Fan w p.cxLayers.lane g) :
    Warm w p.yard.crest l.slope := by
  have t := p.yard.warm w p.whole r.initial.lean p.dev
  have m : Fleeting p.yard.crest.term p.yard.crest.term w .suc
      (fun i => l.slope i - p.yard.slope a.d i) := by
    obtain ⟨g,h⟩ := fan
    refine across w _ _ (fun i => (M.term i).out.arch.complex) p.cxLayers.seat
      ((h.terms (L := p.cxLayers) left.some right.some t.coil.some).snd.foldable)
      ((ι).map_isZero (shining_zero (p.door.term _) a.zero))
      (Lat.finite _).complex p.yard.term _ (fun i hi => ?_)
    exact sub_eq_zero.mpr (congrArg (ι).map (l.unchanged i hi))
  exact ⟨t.coil,t.sparse,(m.add t.dev).congr (fun _ => sub_add_sub_cancel ..)⟩

include fast

lemma weather (r : a.Ready) : (k.image ι).Weathervane w :=
  let fan := fan_clean w p.door.lane p.bead.lane p.yard.lane r.legs
  let left := p.door.coil_neat w p.left
  let right := p.bead.coil_core w p.right r.seed.lean (Seed.lean_term r.seed.lean)
    (fun _ _ => le_refl _) (fun _ _ => le_refl _)
  ⟨p.rewarm w l r left right fan, swift_fleeting w (p.swift_m w k fast)
    (sparse_tops (Seed.lean_term r.seed.lean)), fan,left,right,
    sparse_tops r.port.lean,sparse_tops r.seed.lean⟩

variable {sl : Sleeve M} {b : Reduction a sl} {t : Telex (Lat.archFunctor P)}
  (mt : b.Meridian l t) (ha : t.tune.Returned)
include mt ha

lemma left_volume {r : ℝ}
    (hv : Measure w (p.right_up k).blocks r) :
    ∃ d : Winding (p.left_up k) w, Volume d.pair (2 * t.tune.shift - r) := by
  have h := p.weather w k fast b.ready
  obtain ⟨x⟩ := h.total.winding l.slope_sq
  obtain ⟨d⟩ := h.port_warm.winding ((k.image ι).d_sq l.slope_sq)
  obtain ⟨y⟩ := h.resi_warm.winding ((k.image ι).r_sq l.slope_sq)
  have m := mt.measure (b.temper w) ha
  rw [Dawn.x, Blocks.map_ofD] at m
  exact ⟨d,(h.shear_volume l.slope_sq x d y (hv.winding y)).mp
    (m.winding x)⟩

end Pre.Porch
end BSD.P4.Graph

end OAI.NumberTheory.BirchSwinnertonDyer
