module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Easel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Headers.Billed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.License

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive

/-! # The residue gauge tower split in integral arithmetic -/

namespace BSD.P4
open Wide Depth Log Rec Shore Headers

section
variable {C : Type*} [Category* C] [Preadditive C]

def frameSplit {A B T : C} (u : SumFrame A B T) : Splitting u.inl u.snd :=
  ⟨_,_,u.inl_snd,u.inl_fst,u.inr_snd,u.total⟩

lemma splits_pair {A B D E H K : C} {f : A ⟶ D} {g : D ⟶ H} {f' : B ⟶ E} {g' : E ⟶ K}
    (p : Splits f g) (q : Splits f' g') (a : BinSum A B) (b : BinSum D E) (c : BinSum H K) :
    Splits (a.map b f f') (b.map c g g') := by
  obtain ⟨p⟩ := p
  obtain ⟨q⟩ := q
  refine ⟨⟨b.map a p.r q.r, c.map b p.s q.s, ?_, ?_, ?_, ?_⟩⟩
  · rw [BinSum.map_map,p.zero,q.zero,BinSum.map_zero]
  · rw [BinSum.map_map,p.i_r,q.i_r,BinSum.map_id]
  · rw [BinSum.map_map,p.s_p,q.s_p,BinSum.map_id]
  · rw [BinSum.map_map,BinSum.map_map,← BinSum.map_add,p.total,q.total,BinSum.map_id]

lemma Wide.Splits.iso_zero {A B D : C} {f : A ⟶ B} {g : B ⟶ D}
    (t : Splits f g) (z : IsZero D) : IsIso f := by
  obtain ⟨t⟩ := t
  refine ⟨_,t.i_r,?_⟩
  conv_rhs =>
    rw [← t.total,z.eq_of_src t.s 0,comp_zero,add_zero]

end

namespace Rec
variable {R : P2.Realization}

abbrev yesterday : Billed R .dry ⥤ Billed R .dry where
  obj X := ⟨_,X.easy.reindex _ (poly_minus 1)⟩
  map f := ⟨_, (RWt.reindex f.bill _).mono (poly_minus 1)⟩

instance : (yesterday (R := R)).Additive where
  map_add := by intros; rfl

abbrev Spread.bid {X Y Z : Billed R .dry}
    {s : ∀ i, SumFrame (X.obj i) (Y.obj i) (Z.obj i)}
    (k : Spread s) : SumFrame X Y Z where
  fst := ⟨_,k.fst⟩
  snd := ⟨_,k.snd⟩
  inl := ⟨_,k.inl⟩
  inr := ⟨_,k.inr⟩
  inl_fst := Billed.ext fun i => (s i).inl_fst
  inl_snd := Billed.ext fun i => (s i).inl_snd
  inr_fst := Billed.ext fun i => (s i).inr_fst
  inr_snd := Billed.ext fun i => (s i).inr_snd
  total := Billed.ext fun i => (s i).total

lemma yesterday_app {X Y : Billed R .dry} (f : X ⟶ Y) (i) :
    (yesterday.map f).app i = f.app (i-1) := rfl

lemma Spread.bid_app {X Y Z X' Y' Z' : Billed R .dry}
    {s : ∀ i, SumFrame (X.obj i) (Y.obj i) (Z.obj i)}
    {s' : ∀ i, SumFrame (X'.obj i) (Y'.obj i) (Z'.obj i)}
    (k : Spread s) (k' : Spread s') (f : X ⟶ X') (g : Y ⟶ Y') (i) :
    ((k.bid (Z := Z)).bin.map (k'.bid (Z := Z')).bin f g).app i =
      (s i).bin.map (s' i).bin (f.app i) (g.app i) := rfl
end Rec

namespace Basin.Yardstick
variable {B : Basin} (M : B.Yardstick) {X Y Z : Primary} (f : X ⟶ Y)
    {s t : ℝ} (a : r₀.ν ≤ s) (b : s ≤ t)

abbrev wax (s : ℝ) (X : Primary) : Billed B.R .dry :=
  ⟨(M.canvas X s).lane,Bill.source (m := .dry) (M.dryX (𝟙 X) s)⟩

abbrev waxMap (s) : M.wax s X ⟶ M.wax s Y := ⟨_, M.dryX f s⟩

abbrev wick (X : Primary) : Billed B.R .dry :=
  ⟨_, ((M.good X).step b).easy.lane⟩

abbrev torch (B : Basin) (X : Primary) : Billed B.R .dry :=
  ⟨_, (B.refrain X).easy_lamp⟩

abbrev beam (X : Primary) : Billed B.R .dry :=
  ⟨_, ((M.good X).trim a).easy.lane⟩

abbrev sky (X : Primary) : Billed B.R .dry :=
  ⟨_, ((M.good X).trim a).easy.term⟩

abbrev sail (X) : SumFrame (M.wax s X) (M.wick b X) (M.wax t X) :=
  ((M.good X).rig (M.weather X) M.tidy b).bid

abbrev glow (X) : SumFrame (torch B X) (M.wick a X) (M.beam a X) :=
  ((M.good X).hem a).bid

abbrev shine (X) : SumFrame (yesterday.obj (M.beam a X)) (M.beam a X) (M.sky a X) :=
  ((M.good X).trim a).spread.bid

def wickMap : M.wick b X ⟶ M.wick b Y :=
  (M.sail b X).inr ≫ M.waxMap f t ≫ (M.sail b Y).snd

lemma wickMap_app (n) : (M.wickMap f b).app n = M.gK f b n := by
  change (M.sheet b X n).inr ≫ M.gX f t n ≫ (M.sheet b Y n).snd = _
  rw [M.sheet_r,SumFrame.inr_snd_assoc]

lemma sail_l : (M.sail b X).inl ≫ M.waxMap f t = M.waxMap f s ≫ (M.sail b Y).inl :=
  Billed.ext (M.sheet_l f b)

lemma sail_r : (M.sail b X).snd ≫ M.wickMap f b = M.waxMap f t ≫ (M.sail b Y).snd :=
  Billed.ext fun n => by
    rw [Billed.comp_app,wickMap_app]
    exact (M.sheet_r f b n).symm

abbrev torchMap (B : Basin) (f : X ⟶ Y) : torch B X ⟶ torch B Y :=
  ⟨_, B.dry_lamp f⟩

def beamMap : M.beam a X ⟶ M.beam a Y :=
  (M.glow a X).bin.map (M.glow a Y).bin (torchMap B f) (M.wickMap f a)

lemma beamMap_app (n) : (M.beamMap f a).app n = M.gR f a n := by
  rw [beamMap,glow,glow,Spread.bid_app]
  change (M.bed a X n).bin.map (M.bed a Y n).bin (B.bearingLamp f n)
    ((M.wickMap f a).app n) = _
  rw [wickMap_app]
  apply (M.bed a Y n).hom_ext
  · rw [bed_l,SumFrame.map_fst]
  · rw [bed_r,SumFrame.map_snd]

def skyMap : M.sky a X ⟶ M.sky a Y :=
  (M.shine a X).bin.map (M.shine a Y).bin
    (yesterday.map (M.beamMap f a)) (M.beamMap f a)

lemma skyMap_app (i) : (M.skyMap f a).app i = M.dia f a i := by
  rw [skyMap,shine,shine,Spread.bid_app]
  rw [yesterday_app,M.beamMap_app,M.beamMap_app]
  rfl

section
variable {f} {g : Y ⟶ Z} (h : Coeff.Designated f.hom g.hom)
include h

lemma waxMap_splits (s) : Splits (M.waxMap f s) (M.waxMap g s) := by
  obtain ⟨k,u,v⟩ := M.cutX h s
  exact ⟨Billed.split _ _ k u v⟩

lemma wickMap_splits : Splits (M.wickMap f b) (M.wickMap g b) :=
  ⟨Splitting.finishRight (frameSplit (M.sail b X)) (frameSplit (M.sail b Y)) (frameSplit (M.sail b Z))
    (M.waxMap_splits h s).some (M.waxMap_splits h t).some
    (M.sail_l f b) (M.sail_l g b) (M.sail_r f b) (M.sail_r g b)⟩

lemma beamMap_splits : Splits (M.beamMap f a) (M.beamMap g a) := by
  unfold beamMap
  refine splits_pair ?_ (M.wickMap_splits a h) _ _ _
  obtain ⟨k,u,v⟩ := B.lamp_splits f g h
  exact ⟨Billed.split _ _ k u v⟩

lemma skyMap_splits : Splits (M.skyMap f a) (M.skyMap g a) := by
  unfold skyMap
  have k := M.beamMap_splits a h
  exact splits_pair ⟨k.some.map yesterday⟩ k _ _ _

end

abbrev stairs (X : Primary) : Billed B.R .dry :=
  ⟨_, ((M.good X).step b).easy.term⟩

abbrev cloud (X) : SumFrame (M.sky a X) (M.stairs b X) (M.sky (a.trans b) X) :=
  ((M.good X).up (M.weather X) M.tidy a b).bid

lemma skyMap_cloud :
    (M.cloud a b X).inl ≫ M.skyMap f (a.trans b) = M.skyMap f a ≫ (M.cloud a b Y).inl :=
  Billed.ext fun i => by
    simp only [Billed.comp_app,skyMap_app]
    exact M.lift_dia f a b i

end Basin.Yardstick

namespace Basin

/-- A cofinal choice of compact stages. -/
structure Mast where
  s : ℕ → ℝ
  mono : Monotone s
  ge (n) : r₀.ν ≤ s n
  cofinal (t) : ∃ n, t ≤ s n

def highmast : Mast where
  s n := max r₀.ν n
  mono _ _ e := max_le_max_left _ (by exact_mod_cast e)
  ge _ := le_max_left ..
  cofinal t := (exists_nat_ge t).imp fun _ e => e.trans (le_max_right ..)

variable {B : Basin}
namespace Yardstick

variable (M : B.Yardstick) (p : Mast)
    {X Y Z : Primary} (f : X ⟶ Y)

abbrev board (X : Primary) : ℕ ⥤ Billed B.R .dry where
  obj n := M.sky (p.ge n) X
  map {i _} e := (M.cloud (p.ge i) (p.mono e.le) X).inl
  map_id n := Billed.ext (M.lift_id (p.ge n) X)
  map_comp {i _ _} e h := Billed.ext fun j =>
    (M.lift_comp (p.ge i) (p.mono e.le) (p.mono h.le) X j).symm

def boardMap : M.board p X ⟶ M.board p Y where
  app n := M.skyMap f (p.ge n)
  naturality i _ e := M.skyMap_cloud f (p.ge i) (p.mono e.le)

lemma boardMap_splits {f : X ⟶ Y} {g : Y ⟶ Z} (h : Coeff.Designated f.hom g.hom) :
    Splits (M.boardMap p f) (M.boardMap p g) :=
  sweep _ _ (fun n => M.skyMap_splits (p.ge n) h) fun n =>
    ⟨⟨_,(M.cloud (p.ge n) (p.mono (Nat.le_succ n)) Z).inl_fst⟩⟩

end Yardstick

lemma yardstick (B : Basin) (p : Profile) (hp : Profile.Tidy p) : ∃ M : B.Yardstick, M.p = p := by
  obtain ⟨t, ht⟩ := hp.supp
  let S : Finset (FPlace ℚ) := t.preimage Place.finite (fun _ _ _ _ e => by injection e)
  have sup (i) : Support S (p i) :=
    fun _ h => Classical.byContradiction fun e =>
      h (Finset.mem_preimage.mpr (ht i (Finsupp.mem_support_iff.mpr e)))
  let a : Route S := ⟨p,hp,sup⟩
  have hx (X) : Weather (B.lane X) := (B.fair_lane X).fleet
  refine ⟨⟨p,hp,hx,_,(fun X => (B.refrain X).good_envelope (hx X) hp),?_,?_⟩,rfl⟩
  · exact fun f s => ((B.stamp f).port s a).bill.dry
  · intro X Y Z f g h s
    obtain ⟨t⟩ := (B.licensed h).port s a
    exact ⟨fun i => t.map (Billed.eval i), t.r.bill.dry, t.s.bill.dry⟩

def yardstick₀ (B : Basin) : B.Yardstick := (B.yardstick 0 Profile.tidy_zero).choose

/-! ## Loosen the gauge and recover all stages of the canonical tower -/

variable (B) {X Y : Primary}

abbrev clouded (X : Primary) (s : ℝ) : Billed B.R .safe :=
  ⟨_, ((B.refrain X).easy_slot s).term⟩

abbrev shiftCloud (X : Primary) (s t : ℝ) : B.clouded X s ⟶ B.clouded X t :=
  ⟨_,core_safe ((B.refrain X).charge_slide s t)⟩

lemma shiftCloud_id (X s) : B.shiftCloud X s s = 𝟙 _ :=
  Billed.ext ((B.refrain X).stack.slide_id s)

lemma shiftCloud_comp (X) {s t u : ℝ} (h : min s u ≤ t) :
    B.shiftCloud X s t ≫ B.shiftCloud X t u = B.shiftCloud X s u :=
  Billed.ext ((B.refrain X).stack.slide_comp h)

lemma unshiftCloud (X) {s t : ℝ} (h : s ≤ t) :
    B.shiftCloud X s t ≫ B.shiftCloud X t s = 𝟙 _ := by
  rw [B.shiftCloud_comp X ((min_le_left ..).trans h),shiftCloud_id]

lemma upper_safe (f : X ⟶ Y) {t : ℝ} (a : r₀.ν ≤ t) :
    Safe intParam (B.bearingDia f t) := by
  let M := B.yardstick₀
  refine Bill.congr (m := .safe) (Bill.comp (M.flag_inv a X)
    (Bill.comp (M.skyMap f a).bill.safe (M.flag_hom a Y))) fun i => ?_
  rw [M.skyMap_app, M.tie, Iso.inv_hom_id_assoc]

lemma bearingDia_safe (f : X ⟶ Y) (s : ℝ) : Safe intParam (B.bearingDia f s) := by
  let t := max s r₀.ν
  refine Bill.congr (Bill.comp (B.shiftCloud X s t).bill
    (Bill.comp (B.upper_safe f (le_max_right ..)) (B.shiftCloud Y t s).bill)) fun i => ?_
  change (B.refrain X).stack.slide .. ≫ _ ≫ (B.refrain Y).stack.slide .. = _
  rw [bearing_slide, ← assoc,
    Stack.slide_comp _ ((min_le_left ..).trans (le_max_left ..)), Stack.slide_id, id_comp]

abbrev cloudedMap (f : X ⟶ Y) (s) : B.clouded X s ⟶ B.clouded Y s :=
  ⟨_, B.bearingDia_safe f s⟩

lemma shiftCloud_comm (f : X ⟶ Y) (s t) :
    B.shiftCloud X s t ≫ B.cloudedMap f t = B.cloudedMap f s ≫ B.shiftCloud Y s t :=
  (Billed.ext (B.bearing_slide f s t)).symm

variable (p : Mast)

abbrev horizon (X : Primary) : ℕ ⥤ Billed B.R .safe where
  obj n := B.clouded X (p.s n)
  map _ := B.shiftCloud X _ _
  map_id _ := B.shiftCloud_id ..
  map_comp e _ := (B.shiftCloud_comp _ ((min_le_left ..).trans (p.mono e.le))).symm

abbrev horizonMap (f : X ⟶ Y) : B.horizon p X ⟶ B.horizon p Y where
  app _ := B.cloudedMap f _
  naturality _ _ _ := B.shiftCloud_comm f _ _

namespace Yardstick
variable {B} (M : B.Yardstick)

abbrev loosen :=
  (Functor.whiskeringRight ℕ (Billed B.R .dry) _).obj (Billed.mist _)

abbrev untie (X) : loosen.obj (M.board p X) ≅ B.horizon p X :=
  NatIso.ofComponents (fun i => {
    hom := ⟨_, M.flag_hom (p.ge i) X⟩
    inv := ⟨_, M.flag_inv (p.ge i) X⟩
    hom_inv_id := Billed.ext (fun j => (M.flag (p.ge i) X j).hom_inv_id)
    inv_hom_id := Billed.ext (fun j => (M.flag (p.ge i) X j).inv_hom_id) })
    (fun {i _} e => Billed.ext (M.tuck (p.ge i) (p.mono e.le) X))

lemma untie_comm (f : X ⟶ Y) :
    loosen.map (M.boardMap p f) ≫ (M.untie p Y).hom =
      (M.untie p X).hom ≫ B.horizonMap p f :=
  NatTrans.ext (funext fun n => Billed.ext fun i => by
    change (M.skyMap f (p.ge n)).app i ≫ _ = _
    rw [M.skyMap_app]
    exact M.tie f (p.ge n) i)

end Yardstick

lemma via_iso {C : Type*} [Category* C] [Preadditive C] {A D E A' D' E' : C}
    {u : A ⟶ D} {v : D ⟶ E} {u' : A' ⟶ D'} {v' : D' ⟶ E'}
    (t : Splitting u v) (a : A ≅ A') (d : D ≅ D') (e : E ≅ E')
    (h : u ≫ d.hom = a.hom ≫ u') (k : v ≫ e.hom = d.hom ≫ v') :
    Splits u' v' := by
  refine ⟨t.retract _ _ _ _ _ _ a.inv_hom_id d.inv_hom_id e.inv_hom_id ?_ ?_ h.symm k.symm⟩
  · rw [← cancel_mono d.hom,assoc,d.inv_hom_id,comp_id,assoc,h,a.inv_hom_id_assoc]
  · rw [← cancel_mono e.hom,assoc,e.inv_hom_id,comp_id,assoc,k,d.inv_hom_id_assoc]

variable {Z : Primary} {f : X ⟶ Y}

lemma horizonMap_splits {g : Y ⟶ Z} (h : Coeff.Designated f.hom g.hom) :
    Splits (B.horizonMap p f) (B.horizonMap p g) :=
  via_iso ((B.yardstick₀.boardMap_splits p h).some.map Yardstick.loosen)
    _ _ _ (B.yardstick₀.untie_comm p f) (B.yardstick₀.untie_comm p g)

lemma cloudedMap_splits {g : Y ⟶ Z} (h : Coeff.Designated f.hom g.hom) (s) :
    Splits (B.cloudedMap f s) (B.cloudedMap g s) := by
  obtain ⟨n,a⟩ := highmast.cofinal s
  let k : Splitting (B.cloudedMap f (highmast.s n)) (B.cloudedMap g (highmast.s n)) :=
    (B.horizonMap_splits highmast h).some.map ((evaluation ℕ _).obj n)
  exact ⟨k.retract _ _ _ _ _ _ (B.unshiftCloud X a) (B.unshiftCloud Y a) (B.unshiftCloud Z a)
    (B.shiftCloud_comm f _ _).symm (B.shiftCloud_comm g _ _).symm
    (B.shiftCloud_comm f _ _) (B.shiftCloud_comm g _ _)⟩

lemma clouded_unit (s) : IsZero (B.clouded .unit s) :=
  (IsZero.iff_id_eq_zero _).mpr <| Billed.ext fun i => (B.unit_term s i).eq_of_src _ _

lemma isIso_clouded {g : Y ⟶ Primary.unit} (h : Coeff.Designated f.hom g.hom) (s) :
    IsIso (B.cloudedMap f s) :=
  (B.cloudedMap_splits h s).iso_zero (B.clouded_unit s)

lemma isIso_bearingDia {g : Y ⟶ Primary.unit} (h : Coeff.Designated f.hom g.hom) (s i) :
    IsIso (B.bearingDia f s i) :=
  have := B.isIso_clouded h s
  (Billed.eval i).map_isIso (B.cloudedMap f s)

end Basin
end BSD.P4

/-! ## Realizing the tower -/

namespace BSD.P4.Basin
open Wide Headers
variable {B : Basin} {C : Type*} [Category* C] {F : Billed B.R .safe ⥤ C}

/-- Colimit of the real-indexed tower under F. -/
structure Receiver (F : Billed B.R .safe ⥤ C) (X : Primary) (x : C) where
  ι (s) : F.obj (B.clouded X s) ⟶ x
  comm {s t} (p : s ≤ t) : F.map (B.shiftCloud X s t) ≫ ι t = ι s
  desc {w} (f : ∀ s, F.obj (B.clouded X s) ⟶ w)
    (h : ∀ {s t} (_ : s ≤ t), F.map (B.shiftCloud X s t) ≫ f t = f s) :
    ∃ g, ∀ s, ι s ≫ g = f s
  ext {w} (g h : x ⟶ w) : (∀ s, ι s ≫ g = ι s ≫ h) → g = h

namespace Receiver
variable {X Y Z : Primary} {x y z : C} (P : Receiver F X x) (Q : Receiver F Y y)

@[instance_reducible]
def rise (p : Mast) : Rise F (B.horizon p X) x where
  ι n := P.ι (p.s n)
  comm h := P.comm (p.mono h)
  ext g h e := P.ext g h fun s => by
    obtain ⟨n,a⟩ := p.cofinal s
    rw [← P.comm a, assoc,assoc,e]
  desc {w} f h := by
    let u s := (p.cofinal s).choose
    let l (s) (n) := F.map (B.shiftCloud X s (p.s n)) ≫ f n
    have le (s n m) (a : s ≤ p.s n) (b : n ≤ m) : l s n = l s m := by
      unfold l
      rw [← h b]
      rw [← F.map_comp_assoc]
      rw [show (B.horizon p X).map (homOfLE b) = B.shiftCloud X _ _ from rfl,
        B.shiftCloud_comp _ ((min_le_left ..).trans a)]
    have all (s n) (a : s ≤ p.s n) : l s (u s) = l s n :=
      (le s _ _ (p.cofinal s).choose_spec (le_max_left ..)).trans
        (le _ _ _ a (le_max_right ..)).symm
    obtain ⟨g,e⟩ := P.desc (fun s => l s (u s)) fun {s t} h => by
      rw [all s (u t) (h.trans (p.cofinal t).choose_spec)]
      unfold l
      rw [← F.map_comp_assoc,B.shiftCloud_comp _ ((min_le_left ..).trans h)]
    exact ⟨g, fun n => by rw [e,all _ n le_rfl]; unfold l; rw [B.shiftCloud_id,F.map_id,id_comp]⟩

abbrev Covers (f : X ⟶ Y) (m : x ⟶ y) : Prop :=
  ∀ s, P.ι s ≫ m = F.map (B.cloudedMap f s) ≫ Q.ι s

lemma exists_covers (f : X ⟶ Y) : ∃ m, P.Covers Q f m :=
  P.desc (fun s => F.map (B.cloudedMap f s) ≫ Q.ι s)
    (fun h => by rw [← F.map_comp_assoc, B.shiftCloud_comm, F.map_comp_assoc,Q.comm h])

lemma splits [Preadditive C] [F.Additive] (R : Receiver F Z z)
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : Coeff.Designated f.hom g.hom)
    (a : x ⟶ y) (b : y ⟶ z) (e : P.Covers Q f a) (i : Q.Covers R g b) : Splits a b :=
  riseSplit (P.rise highmast) (Q.rise highmast) (R.rise highmast)
    (B.horizonMap_splits highmast h).some a b (fun _ => e _) (fun _ => i _)

lemma isIso {f : X ⟶ Y} {g : Y ⟶ Primary.unit}
    (h : Coeff.Designated f.hom g.hom) (a : x ⟶ y) (e : P.Covers Q f a) : IsIso a := by
  have k0 (s) := B.isIso_clouded h s
  obtain ⟨b,i⟩ := Q.desc (fun s => inv (F.map (B.cloudedMap f s)) ≫ P.ι s)
    fun {s t} k => by
      rw [← cancel_epi (F.map (B.cloudedMap f s)), ← F.map_comp_assoc,
        ← B.shiftCloud_comm,F.map_comp_assoc,IsIso.hom_inv_id_assoc,P.comm k,
        IsIso.hom_inv_id_assoc]
  refine ⟨b,P.ext _ _ (fun s => ?_),Q.ext _ _ (fun s => ?_)⟩
  · rw [← assoc,e,assoc,i,IsIso.hom_inv_id_assoc,comp_id]
  · rw [← assoc,i,assoc,e,IsIso.inv_hom_id_assoc,comp_id]

end Receiver
end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
