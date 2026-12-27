module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Reactor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide.Pilot

/-! # Stage decompositions from interval panels -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open Category Preadditive

namespace BSD.P4

open Rect

variable {C : Type*} [Category C] [Preadditive C]
  {D : Type*} [Category D] [Preadditive D]
  {i j k : Slab} {s t u : ℝ}

namespace Rect.Panel

variable (P : Panel C)

lemma map_move (F : C ⥤ D) [F.Additive] (a b) :
    F.map (P.move a b) = (P.post F).move a b :=
  F.map_comp ..

/-- Composition through an interval containing the intersection acts like a
direct passage. -/
@[reassoc]
lemma move_move (h : j ≤ i ⊔ k) : P.move i j ≫ P.move j k = P.move i k := by
  have a : i ⊔ j ≤ i ⊔ k := sup_le le_sup_left h
  have b : j ⊔ k ≤ i ⊔ k := sup_le h le_sup_right
  have e : i ⊔ k = i ⊔ j ⊔ (j ⊔ k) :=
    le_antisymm (sup_le (le_sup_of_le_left le_sup_left)
      (le_sup_of_le_right le_sup_right)) (sup_le a b)
  rw [move, move, assoc, diamond_assoc _ _ _ a b e, pad_pad, proj_proj_assoc]
  rfl

lemma left_move (i : Slab) (c) :
    P.move i (i.left c) ≫ P.move (i.left c) i +
      P.move i (i.right c) ≫ P.move (i.right c) i = 𝟙 _ := by
  rw [move_down _ (i.le_left c), move_down _ (i.le_right c), move_up _ (i.le_left c),
    move_up _ (i.le_right c), halves]

lemma span (l : s ≤ t) (r : t ≤ u) :
    P.move ⟨s,u⟩ ⟨s,t⟩ ≫ P.move ⟨s,t⟩ ⟨s,u⟩ +
      P.move ⟨s,u⟩ ⟨t,u⟩ ≫ P.move ⟨t,u⟩ ⟨s,u⟩ = 𝟙 _ := by
  let i : Slab := ⟨s,u⟩
  rw [← show i.left t = ⟨s,t⟩ by simp [Slab.left,i,min_eq_right r],
    ← show i.right t = ⟨t,u⟩ by simp [Slab.right,i,max_eq_right l]]
  exact P.left_move ..

end Rect.Panel

namespace Rec

/-- Positive lanes are intervals of an additive family; additionally we
pair an exceptional lane zero, representing the Lie padding.
This packages chosen frames splitting both pieces. -/
structure Cuff (R : Stack C) where
  band : ℤ → Panel C
  mute {n} : n ≤ 0 → ∀ i, IsZero ((band n).K i)
  lamp : ℤ → C
  dark {n} : n ≠ 0 → IsZero (lamp n)
  hem (s : ℝ) (n) :
    SumFrame (lamp n) ((band n).K ⟨R.base,s⟩) ((R.slot s).lane n)
  fst s t n : R.move s t n ≫ (hem t n).fst = (hem s n).fst
  snd s t n : R.move s t n ≫ (hem t n).snd =
    (hem s n).snd ≫ (band n).move ⟨R.base,s⟩ ⟨R.base,t⟩

namespace Cuff

attribute [reassoc] fst snd

variable {R : Stack C} (X : Cuff R)

@[instance_reducible]
def image (F : C ⥤ D) [F.Additive] : Cuff (R.image F) where
  band n := (X.band n).post F
  mute h i := F.map_isZero (X.mute h i)
  lamp n := F.obj (X.lamp n)
  dark h := F.map_isZero (X.dark h)
  hem s n := (X.hem s n).image F
  fst s t n := (F.map_comp ..).symm.trans (congrArg F.map (X.fst ..))
  snd s t n := by
    refine (F.map_comp ..).symm.trans ((congrArg F.map (X.snd ..)).trans ?_)
    rw [F.map_comp, Panel.map_move]
    rfl

@[reassoc] lemma inl (s t n) : (X.hem s n).inl ≫ R.move s t n = (X.hem t n).inl :=
  (X.hem t n).hom_ext (by simp [fst]) (by simp [snd])

@[reassoc] lemma inr (s t n) :
    (X.hem s n).inr ≫ R.move s t n =
    (X.band n).move ⟨R.base,s⟩ ⟨R.base,t⟩ ≫ (X.hem t n).inr :=
  (X.hem t n).hom_ext (by simp [fst]) (by simp [snd])

def enter (s : ℝ) (i : Slab) (n) : (X.band n).K i ⟶ (R.slot s).lane n :=
  (X.band n).move i ⟨R.base,s⟩ ≫ (X.hem s n).inr

def exit (s : ℝ) (i : Slab) (n) : (R.slot s).lane n ⟶ (X.band n).K i :=
  (X.hem s n).snd ≫ (X.band n).move ⟨R.base,s⟩ i

lemma map_enter (F : C ⥤ D) [F.Additive] (s i n) :
    F.map (X.enter s i n) = (X.image F).enter s i n := by
  rw [enter,F.map_comp,Panel.map_move]
  rfl

lemma map_exit (F : C ⥤ D) [F.Additive] (s i n) :
    F.map (X.exit s i n) = (X.image F).exit s i n := by
  rw [exit,F.map_comp,Panel.map_move]
  rfl

@[reassoc] lemma enter_exit (h : (⟨R.base,s⟩ : Slab) ≤ i ⊔ j) (n) :
    X.enter s i n ≫ X.exit s j n = (X.band n).move i j := by
  simp [enter,exit,Panel.move_move _ h]

@[reassoc] lemma enter_all (s n) :
    X.enter s ⟨R.base,s⟩ n = (X.hem s n).inr := by simp [enter, Panel.move_self]

@[reassoc] lemma exit_all (s n) :
    X.exit s ⟨R.base,s⟩ n = (X.hem s n).snd := by simp [exit, Panel.move_self]

@[reassoc] lemma enter_move (h : min i.hi t ≤ s) (n) :
    X.enter s i n ≫ R.move s t n = X.enter t i n := by
  unfold enter
  rw [assoc,inr,Panel.move_move_assoc]
  exact ⟨le_max_right ..,h⟩

@[reassoc] lemma move_exit (h : min s i.hi ≤ t) (n) :
    R.move s t n ≫ X.exit t i n = X.exit s i n := by
  unfold exit
  rw [snd_assoc,Panel.move_move]
  exact ⟨le_max_left ..,h⟩

@[reassoc] lemma enter_zero (h : s ≤ i.lo ∨ i.hi ≤ R.base) (n) :
    X.enter s i n = 0 := by rw [enter,Panel.move_zero,zero_comp]; exact h.symm

@[reassoc] lemma exit_zero (h : s ≤ i.lo ∨ i.hi ≤ R.base) (n) :
    X.exit s i n = 0 := by rw [exit,Panel.move_zero,comp_zero]; exact h

@[reassoc] lemma pad_enter (h : i ≤ j) (s n) :
    (X.band n).pad h ≫ X.enter s i n = X.enter s j n :=
  (X.band n).pad_move_assoc ..

@[reassoc] lemma exit_proj (h : i ≤ j) (s n) :
    X.exit s i n ≫ (X.band n).proj h = X.exit s j n := by
  simp [exit,Panel.move_proj]

lemma up_total (hs : R.base ≤ s) (h : s ≤ t) (n) :
    R.move t s n ≫ R.move s t n +
      X.exit t ⟨s,t⟩ n ≫ X.enter t ⟨s,t⟩ n = 𝟙 _ := by
  apply (X.hem t n).hom_ext
  · simp [fst,enter]
  · rw [add_comp,assoc,snd,snd_assoc]
    unfold exit enter
    simpa [← comp_add] using congrArg ((X.hem t n).snd ≫ ·) ((X.band n).span hs h)

@[instance_reducible]
def up (hs : R.base ≤ s) (h : s ≤ t) (n) :
    SumFrame ((R.slot s).lane n) ((X.band n).K ⟨s,t⟩) ((R.slot t).lane n) where
  fst := R.move t s n
  snd := X.exit t ⟨s,t⟩ n
  inl := R.move s t n
  inr := X.enter t ⟨s,t⟩ n
  inl_fst := R.move_ret h n
  inl_snd := by rw [move_exit,exit_zero]; exacts [.inl le_rfl, min_le_right ..]
  inr_fst := by rw [enter_move,enter_zero]; exacts [.inl le_rfl, min_le_left ..]
  inr_snd := by
    rw [enter_exit,Panel.move_self]
    exact ⟨hs.trans (le_max_left ..), min_le_left ..⟩
  total := X.up_total hs h n

lemma map_up (F : C ⥤ D) [F.Additive] (hs : R.base ≤ s) (h : s ≤ t) (n) :
    (X.up hs h n).image F = (X.image F).up hs h n :=
  SumFrame.ext rfl (X.map_exit ..)

end Cuff

/-! ## Layout -/

structure Bolt (C : Type*) [Category C] [Preadditive C] where
  base : ℝ
  gain : ℝ
  nonneg : 0 ≤ gain
  band : ℤ → Panel C
  mute {n} : n ≤ 0 → ∀ i, IsZero ((band n).K i)
  lamp : ℤ → C
  dark {n} : n ≠ 0 → IsZero (lamp n)
  bin (x y : C) : BinSum x y

namespace Bolt

variable (b : Bolt C)

abbrev cell (s n) := b.bin (b.lamp n) ((b.band n).K ⟨b.base,s⟩)

abbrev slot (s : ℝ) : Slots C where
  lane n := (b.cell s n).pt
  sum _ := b.bin _ _

def move (s t n) : (b.slot s).lane n ⟶ (b.slot t).lane n :=
  (b.cell s n).map (b.cell t n) (𝟙 _) ((b.band n).move ..)

abbrev lie (s) : b.lamp 0 ≅ (b.slot s).lane 0 where
  hom := (b.cell s 0).inl
  inv := (b.cell s 0).fst
  hom_inv_id := (b.cell s 0).inl_fst
  inv_hom_id := (b.cell s 0).fixed.fst_inl (b.mute le_rfl _)

lemma vacant (s) {n} (hn : n ≠ 0) (z : IsZero ((b.band n).K ⟨b.base,s⟩)) :
    IsZero ((b.slot s).lane n) := by
  rw [IsZero.iff_id_eq_zero, ← show (b.cell s n).fst ≫ (b.cell s n).inl = 𝟙 _
    from (b.cell s n).fixed.fst_inl z,
    (b.dark hn).eq_of_tgt (b.cell s n).fst 0,zero_comp]

@[instance_reducible]
def stack : Stack C where
  base := b.base
  gain := b.gain
  gain_nonneg := b.nonneg
  J := b.lamp 0
  slot := b.slot
  move := b.move
  move_id s n := by rw [move,Panel.move_self,BinSum.map_id]
  move_comp h n := by
    unfold move
    rw [BinSum.map_map,Panel.move_move,id_comp]
    exact ⟨le_max_left ..,h⟩
  neg _ _ hn := b.vacant _ hn.ne (b.mute hn.le _)
  low hs _ hn := b.vacant _ hn.ne' ((b.band _).empty hs)
  lie := b.lie
  lie_move s t := by simp [move]

@[instance_reducible]
def cuff : Cuff b.stack where
  band := b.band
  mute := b.mute
  lamp := b.lamp
  dark := b.dark
  hem s n := (b.cell s n).fixed
  fst s _ n := ((b.cell s n).map_fst ..).trans (comp_id _)
  snd s _ n := (b.cell s n).map_snd ..

end Bolt
end Rec
end BSD.P4

/-! ## Totalizing the interval calculus of a Tide -/

namespace BSD.P4.Rec

open Rect Wide

variable {V : Type} [Nontrivial V] {C : Type*} [Category C] [Preadditive C]

/-- An Atlas provided with values even on reversed intervals. -/
structure Wing (T : Tide V C) where
  K : Slab → C
  empty {i} : i.hi ≤ i.lo → IsZero (K i)
  read {q r : ℝ} (h : q ≤ r) : T.Form (K ⟨q,r⟩)
  splits {q r} (h : q ≤ r) {a} (ha : (T.X q).High a) (hb : (T.X r).High a) :
    Splits (T.alpha h ha hb) ((read h).atE r hb)
  nested {q r q' r'} (h : q ≤ r) (h' : q' ≤ r') (hq : q ≤ q') (hr : r' ≤ r) :
    ∃ p, ∀ (t : ℝ) {a} (ha : (T.X t).High a),
      (read h).atE t ha ≫ p = (read h').atE t ha

namespace Wing

variable {T : Tide V C} (W : Wing T)
  {i j k l : Slab}

abbrev atlas : T.Atlas where
  step h := ⟨_, W.read h, W.splits h⟩
  nested := W.nested

theorem back (a : i ≤ j) (h : j.lo ≤ j.hi) : i.lo ≤ i.hi :=
  (a.1.trans h).trans a.2

def proj (a : i ≤ j) : W.K i ⟶ W.K j :=
  if h : j.lo ≤ j.hi then W.atlas.proj (back a h) h a.1 a.2 else 0

def pad (a : i ≤ j) : W.K j ⟶ W.K i :=
  if h : j.lo ≤ j.hi then W.atlas.inject (back a h) h a.1 a.2 else 0

lemma proj_eq (a : i ≤ j) (h : j.lo ≤ j.hi) :
    W.proj a = W.atlas.proj (back a h) h a.1 a.2 :=
  _root_.dite_eq_left h

lemma pad_eq (a : i ≤ j) (h : j.lo ≤ j.hi) :
    W.pad a = W.atlas.inject (back a h) h a.1 a.2 :=
  _root_.dite_eq_left h

lemma proj_id (i) : W.proj (le_refl i) = 𝟙 _ := by
  rcases le_total i.lo i.hi with h | h
  · rw [W.proj_eq _ h]
    exact W.atlas.proj_self _
  · exact (W.empty h).eq_of_src ..

lemma proj_proj (a : i ≤ j) (b : j ≤ k) :
    W.proj a ≫ W.proj b = W.proj (a.trans b) := by
  rcases le_total k.lo k.hi with h | h
  · rw [W.proj_eq _ (back b h),W.proj_eq _ h,W.proj_eq _ h]
    exact W.atlas.proj_proj ..
  · exact (W.empty h).eq_of_tgt ..

lemma pad_pad (b : j ≤ k) (a : i ≤ j) :
    W.pad b ≫ W.pad a = W.pad (a.trans b) := by
  rcases le_total k.lo k.hi with h | h
  · rw [W.pad_eq _ (back b h),W.pad_eq _ h,W.pad_eq _ h]
    exact W.atlas.inject_inject ..
  · exact (W.empty h).eq_of_src ..

lemma pad_proj (a : i ≤ j) : W.pad a ≫ W.proj a = 𝟙 _ := by
  rcases le_total j.lo j.hi with h | h
  · rw [W.pad_eq _ h,W.proj_eq _ h]
    exact W.atlas.inject_proj ..
  · exact (W.empty h).eq_of_src ..

lemma off (a : i ≤ j) (b : i ≤ k) (d : j.hi ≤ k.lo ∨ k.hi ≤ j.lo) :
    W.pad a ≫ W.proj b = 0 := by
  rcases le_total j.hi j.lo with h|h
  · exact (W.empty h).eq_of_src ..
  rcases le_total k.hi k.lo with g|g
  · exact (W.empty g).eq_of_tgt ..
  rw [W.pad_eq _ h,W.proj_eq _ g]
  rcases d with d | d
  · apply W.atlas.inject_above; exact d
  · apply W.atlas.inject_below; exact d

lemma on_inner (a : i ≤ j) (b : i ≤ k) (c : j ≤ k) :
    W.pad a ≫ W.proj b = W.proj c := by
  rw [← W.proj_proj a c,← assoc,W.pad_proj,id_comp]

def strip (a : i ≤ j) := W.proj a ≫ W.pad a

lemma strip_all (a : i ≤ j) (b : j ≤ i) : W.strip a = 𝟙 _ := by
  obtain rfl := le_antisymm a b
  have := W.pad_proj a
  rw [W.proj_id,comp_id] at this
  rw [strip,W.proj_id,id_comp,this]

lemma strip_void (a : i ≤ j) (b : j.hi ≤ j.lo) : W.strip a = 0 := by
  rw [strip,(W.empty b).eq_of_tgt (W.proj _) 0,zero_comp]

lemma strip_halves (i : Slab) (c : ℝ) :
    W.strip (i.le_left c) + W.strip (i.le_right c) = 𝟙 _ := by
  rcases le_total c i.lo with l|l
  · rw [strip_void,strip_all,zero_add]
    · exact ⟨max_le le_rfl l,le_rfl⟩
    · exact (min_le_right ..).trans l
  rcases le_total i.hi c with r|r
  · rw [strip_all,strip_void,add_zero]
    · exact r.trans (le_max_right ..)
    · exact ⟨le_rfl,le_min le_rfl r⟩
  have aux {j k} (a : i ≤ j) (b : i ≤ k)
      (e : j = ⟨i.lo,c⟩) (f : k = ⟨c,i.hi⟩) :
      W.strip a + W.strip b = 𝟙 _ := by
    subst j k
    unfold strip
    rw [W.proj_eq a l,W.proj_eq b r,W.pad_eq a l,W.pad_eq b r]
    exact (W.atlas.subdivision l r).total
  apply aux
  · simp [Slab.left,min_eq_right r]
  · simp [Slab.right,max_eq_right l]

lemma joint {A} (x y : A ⟶ W.K i) (c : ℝ)
    (l : x ≫ W.proj (i.le_left c) = y ≫ W.proj (i.le_left c))
    (r : x ≫ W.proj (i.le_right c) = y ≫ W.proj (i.le_right c)) :
    x = y := by
  rw [← comp_id x,← comp_id y,← W.strip_halves i c,comp_add,comp_add]
  unfold strip
  rw [reassoc_of% l,reassoc_of% r]

-- Inside/outside test as in Rect.SightLaw.step_joint
lemma test {A} (x y : A ⟶ W.K i) (j : Slab)
    (p : ∀ k (a : i ≤ k), j ≤ k → x ≫ W.proj a = y ≫ W.proj a)
    (q : ∀ k (a : i ≤ k), j.hi ≤ k.lo ∨ k.hi ≤ j.lo → x ≫ W.proj a = y ≫ W.proj a) :
    x = y := by
  refine W.joint x y j.lo (q _ _ (.inr (min_le_right ..))) (W.joint _ _ j.hi ?_ ?_) <;>
    rw [assoc,assoc,W.proj_proj]
  · exact p _ _ ⟨le_max_right ..,min_le_right ..⟩
  · exact q _ _ (.inl (le_max_right ..))

lemma diamond (a : i ≤ j) (b : i ≤ k) (u : j ≤ l) (v : k ≤ l)
    (e : l = j ⊔ k) :
    W.pad a ≫ W.proj b = W.proj u ≫ W.pad v := by
  subst l
  apply W.test _ _ j
  · intro t d c
    rw [assoc,assoc,W.proj_proj,W.on_inner a _ c,W.on_inner v d (sup_le c d),W.proj_proj]
  · intro t d ht
    rw [assoc,assoc,W.proj_proj,W.off a _ ht,W.off v d,comp_zero]
    exact ht.imp (fun h => (min_le_left ..).trans h) (fun h => h.trans (le_max_left ..))

abbrev panel : Panel C where
  K := W.K
  proj := W.proj
  pad := W.pad
  empty := W.empty
  proj_id := W.proj_id
  proj_proj := W.proj_proj
  pad_pad := W.pad_pad
  pad_proj := W.pad_proj
  diamond := W.diamond
  halves := W.strip_halves

variable {U : Tide V C} (Z : Wing U) (f : T ⟶ U)

abbrev Follows : Prop := W.atlas.Respects Z.atlas f

variable {W Z f} (h : W.Follows Z f)

namespace Follows

def map (i) : W.K i ⟶ Z.K i :=
  if a : i.lo ≤ i.hi then (h a).map else 0

lemma map_eq (a : i.lo ≤ i.hi) : h.map i = (h a).map :=
  _root_.dite_eq_left a

@[reassoc] lemma proj (a : i ≤ j) :
    h.map i ≫ Z.proj a = W.proj a ≫ h.map j := by
  rcases le_total j.hi j.lo with b|b
  · exact (Z.empty b).eq_of_tgt ..
  rw [W.proj_eq a b,Z.proj_eq a b,h.map_eq b,h.map_eq (back a b)]
  exact Tide.Atlas.Respects.map_proj h ..

@[reassoc] lemma pad (a : i ≤ j) :
    h.map j ≫ Z.pad a = W.pad a ≫ h.map i := by
  rcases le_total j.hi j.lo with b|b
  · exact (W.empty b).eq_of_src ..
  rw [W.pad_eq a b,Z.pad_eq a b,h.map_eq b,h.map_eq (back a b)]
  exact Tide.Atlas.Respects.map_inject h ..

@[reassoc] lemma move (i j) :
    h.map i ≫ Z.panel.move i j = W.panel.move i j ≫ h.map j :=
  (h.proj_assoc le_sup_left (Z.pad le_sup_right)).trans
    ((congrArg (W.proj _ ≫ ·) (h.pad le_sup_right)).trans (assoc ..).symm)

end Follows

end Wing

variable {D : Type*} [Category D] [Preadditive D] {v : V}
  {X : XTide v C} {P : Pack C} {F : C ⥤ D} [F.Additive]

@[instance_reducible]
def wingPilot (p : X.Pilot P F) : Wing ((X.push F).toTide) where
  K i := F.obj (X.layer P i.lo i.hi)
  empty h := F.map_isZero (X.isZero_layer P h)
  read := p.read
  splits h _ ha hb := (p.atlas.step h).splits ha hb
  nested := p.atlas.nested

lemma wing_atlas (p : X.Pilot P F) :
    (wingPilot p).atlas = p.atlas := rfl

end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
