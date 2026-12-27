module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ping
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Exhaust

/-! # Positive tails versus stage windows -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive



namespace BSD.P4.Rect.Panel
open SharedCat Rec

variable {C : Type*} [Category* C] [Abelian C] (P : Panel C)
variable {a b : ℝ} {i : Slab}
attribute [local instance_reducible] IP.const PIP.const

@[reassoc] lemma vPut_get (i) {j : Slab} (h : a ≤ j.lo) :
    P.vPut a i ≫ P.vGet h = PIP.const.map (P.move i j) := by
  rw [vPut, vGet, ← Functor.map_comp, P.E.put_get]
  exact congrArg _ (P.move_post IP.const _ _)

lemma shave_right (h : a ≤ b) {u} (k : b ≤ u) (s) :
    P.E.shave a u ≫ P.E.get (I:=⟨b,s⟩) h =
      P.E.get (I:=⟨u,s⟩) (h.trans k) ≫
        P.ip.pad (show (⟨b,s⟩ : Slab) ≤ ⟨u,s⟩ from ⟨k,le_rfl⟩) := by
  let i : Slab := ⟨b,s⟩
  rw [Roll.shave, assoc, Roll.jump_eval (I:=i), Roll.jump_get_assoc]
  have e (j : Slab) (eq : j = ⟨u,s⟩) (v : a ≤ j.lo) (w : i ≤ j) :
      P.E.get v ≫ P.ip.pad w =
        P.E.get (I:=⟨u,s⟩) (h.trans k) ≫
          P.ip.pad (show (⟨b,s⟩ : Slab) ≤ ⟨u,s⟩ from ⟨k,le_rfl⟩) := by
    subst j; rfl
  exact e _ (by simp [i, Slab.right, max_eq_right k]) _ _
  exact h.trans (le_max_left ..)

@[reassoc] lemma trim_right (h : a ≤ b) {u} (k : b ≤ u) (s) :
    (P.trim a).tail u ≫ P.vGet (I:=⟨b,s⟩) h =
      P.vGet (I:=⟨u,s⟩) (h.trans k) ≫
        PIP.const.map (P.pad (show (⟨b,s⟩ : Slab) ≤ ⟨u,s⟩ from ⟨k,le_rfl⟩)) := by
  change Pro.const.map _ ≫ _ = _
  rw [vGet, ← Functor.map_comp, P.shave_right h k, Pro.const.map_comp]
  rfl

lemma trim_band_always (h : a ≤ i.lo) :
    (P.trim a).band i.lo (max i.lo i.hi) = P.vGet h ≫ P.vPut a i := by
  rcases le_total i.lo i.hi with k | k
  · rw [max_eq_right k, trim_band P h k]
  · rw [max_eq_left k, Trim.band_self,
      (PIP.const.map_isZero (P.empty k)).eq_of_tgt (P.vGet h) 0, zero_comp]

lemma vPut_below (a b) :
    (P.trim a).Below b (P.vPut a ⟨a,b⟩) := by
  rw [Trim.Below, trim_tail, vPut, vJump, ← Functor.map_comp_assoc, P.E.put_jump (I:=⟨a,b⟩) le_rfl,
    P.E.put_zero (I:=⟨a,b⟩) le_rfl, Functor.map_zero, zero_comp]

@[reassoc] lemma trim_self (a) : (P.trim a).tail a = 𝟙 _ := by
  rw [trim_tail,vJump_self,id_comp]

lemma trim_exhaust (a) : Exhaust (P.trim a).Below := by
  apply Trim.exhaust _ (isColimitOfPreserves Pro.const (P.eColim a))
  · exact fun i => ⟨i,P.vPut_below a i⟩
  · intro b X x h
    refine ⟨b,x ≫ P.vGet (a:=a) (I:=⟨a,b⟩) le_rfl,?_⟩
    change _ ≫ P.vPut a ⟨a,b⟩ = _
    erw [assoc, ← trim_band_always, Trim.band, comp_sub, trim_self, comp_id,
      (h.mono (le_max_right ..)).tail, sub_zero]

end BSD.P4.Rect.Panel

namespace BSD.P4.Rec

open Rect Shore SharedCat

attribute [local instance_reducible] IP.const PIP.const

variable {R : P2.Realization} {C : Type*} [Category* C] [Abelian C]
variable (J : Fog R ⥤ C)

@[instance_reducible] def rime : Fog R ⥤ PIP C :=
  { mist J ⋙ Pro.const with
    obj X := Pro.const.obj ((mist J).obj X)
    map f := Pro.const.map ((mist J).map f) }

instance [J.Additive] : (rime J).Additive :=
  inferInstanceAs ((mist J ⋙ Pro.const).Additive)

namespace Loom

variable [J.Additive] {r : Radii} {X : ℤ → Shore R} (L : Loom r X)

/-- Realized slab panels at lanes. -/
abbrev deckPanel (n : ℤ) := (sheet (L.pilot n)).post J

/-- Blade legs: the positive part of stack stages sits inside full tails. Start
of tails can be any point at or below ν; we will use zero. -/
def pour (a s n) :
    (rime J).obj ((L.stack.slot s).lane n) ⟶ (L.deckPanel J n).V a :=
  (rime J).map (L.cut r.ν s n) ≫ (L.deckPanel J n).vPut a ⟨r.ν,s⟩

variable {a : ℝ} (h : a ≤ r.ν)

def absorb (s n) :
    (L.deckPanel J n).V a ⟶ (rime J).obj ((L.stack.slot s).lane n) :=
  (L.deckPanel J n).vGet (I:=⟨r.ν,s⟩) h ≫ (rime J).map (L.raise r.ν s n)

lemma pour_zero (a s) : L.pour J a s 0 = 0 := by
  rw [pour, (L.cuff.mute (n:=0) le_rfl ⟨r.ν,s⟩).eq_of_tgt (L.cut ..) 0, Functor.map_zero,
    zero_comp]

lemma absorb_zero (s) : L.absorb J h s 0 = 0 := by
  rw [absorb, (L.cuff.mute (n:=0) le_rfl ⟨r.ν,s⟩).eq_of_src (L.raise ..) 0, Functor.map_zero,
    comp_zero]

@[reassoc] lemma absorb_pour (s n) :
    L.absorb J h s n ≫ L.pour J a s n =
      ((L.deckPanel J n).trim a).band r.ν (max r.ν s) := by
  rw [pour, absorb, assoc, ← Functor.map_comp_assoc,
    raise_base, cut_base, SumFrame.inr_snd, (rime J).map_id, id_comp]
  exact ((L.deckPanel J n).trim_band_always _).symm

@[reassoc] lemma pour_absorb {n} (hn : n ≠ 0) (s t) :
    L.pour J a s n ≫ L.absorb J h t n = (rime J).map (L.stack.move s t n) := by
  rw [pour, absorb, assoc, Panel.vPut_get_assoc]
  have e (i j) : PIP.const.map ((L.deckPanel J n).move i j) =
      (rime J).map ((L.cuff.band n).move i j) :=
    congrArg PIP.const.map ((L.cuff.band n).map_move J i j).symm
  rw [e]
  have ll : (L.cuff.band n).move ⟨r.ν,s⟩ ⟨r.ν,t⟩ ≫ L.raise r.ν t n =
      L.raise r.ν s n ≫ L.stack.move s t n := by
    rw [raise_base, raise_base]
    exact (L.cuff.inr s t n).symm
  rw [← Functor.map_comp (f := (L.cuff.band n).move _ _), ll, ← Functor.map_comp,
    cut_raise_assoc _ _ hn]

@[reassoc] lemma trim_absorb {u} (k : r.ν ≤ u) (s n) :
    ((L.deckPanel J n).trim a).tail u ≫ L.absorb J h s n =
      (L.deckPanel J n).vGet (I:=⟨u,s⟩) (h.trans k) ≫ (rime J).map (L.raise u s n) := by
  rw [absorb, Panel.trim_right_assoc _ h k]
  have e : (⟨r.ν,s⟩ : Slab) ≤ ⟨u,s⟩ := ⟨k, le_rfl⟩
  change _ ≫ (rime J).map ((L.cuff.band n).pad e) ≫ _ = _
  rw [← Functor.map_comp, raise, L.cuff.pad_enter e]
  rfl

variable (S : Set Nat.Primes)

abbrev ping (n) := sonar J S (L.pilot n)

abbrev test (a n) := (L.ping J S n).scan a

@[reassoc] lemma p_absorb (s n) :
    (L.test J S a n).p ≫ L.absorb J h s n =
      (L.ping J S n).vRead ⟨r.ν,s⟩ ≫ (rime J).map (L.raise r.ν s n) :=
  (L.ping J S n).scan_get_assoc (i:=⟨r.ν,s⟩) h _

@[reassoc] lemma p_trim_absorb {u} (k : r.ν ≤ u) (s n) :
    (L.test J S a n).p ≫ (L.test J S a n).tail u ≫ L.absorb J h s n =
      (L.ping J S n).vRead ⟨u,s⟩ ≫ (rime J).map (L.raise u s n) := by
  change _ ≫ ((L.deckPanel J n).trim a).tail _ ≫ _ = _
  rw [L.trim_absorb J h k]
  exact (L.ping J S n).scan_get_assoc (i:=⟨u,s⟩) (h.trans k) _

end Loom

section

variable {X : Shore R} (p : X.QPilot)
variable {S : Set Nat.Primes} {b : Caps} (hb : Support S b)

/-- Inclusion as realized in PIP. -/
abbrev freeze (J : Fog R ⥤ C) (X : Shore R) (q : ℝ) (hb : Support S b) :
    (rime J).obj ((fog R).obj (X.Γ q b)) ⟶ Pro.const.obj (X.mer J S) :=
  Pro.const.map (X.ι J q hb)

variable [J.Additive]

@[reassoc] lemma freeze_vRead (q i) :
    freeze J X q hb ≫ (sonar J S p).vRead i = (rime J).map (glance p i q b) :=
  (Pro.const.map_comp ..).symm.trans (congrArg _ (ι_beep ..))

@[reassoc] lemma freeze_scan (a q) :
    freeze J X q hb ≫ ((sonar J S p).scan a).p =
      (rime J).map (glance p ⟨a,q⟩ q b) ≫ (sonar J S p).panel.vPut a _ := by
  change Pro.const.map _ ≫ Pro.const.map _ = Pro.const.map _ ≫ Pro.const.map _
  rw [← Functor.map_comp, ← Functor.map_comp, (sonar J S p).hose_put _ a q]
  · change Pro.const.map (_ ≫ beep _ _ _ _ ≫ _) = _
    rw [ι_beep_assoc]
  · intro j h
    change _ ≫ beep _ _ _ _ = _
    rw [ι_beep, glance_low _ h, Functor.map_zero]

end

variable {X : Shore R} (p : X.QPilot)

/-- Section of glance (extended also to empty slabs). -/
def cup (i : Slab) (b) :
    (sheet p).K i ⟶ (fog R).obj (X.Γ i.hi b) :=
  if h : i.lo ≤ i.hi then (p.chart.stage h b).inr else 0

@[reassoc] lemma cup_glance (i b) :
    cup p i b ≫ glance p i i.hi b = 𝟙 _ := by
  rcases le_total i.lo i.hi with h | h
  · rw [cup, dite_eq_left h, glance_eq p h]
    exact (p.chart.stage h b).inr_snd
  exact ((sheet p).empty h).eq_of_src ..

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth Wide
lemma charge_cup {I : Type} {z : I → ℝ} {A : I → Shore R} {g : ∀ i, (A i).QPilot}
    (h : Fair z g) (j : Slab) {a} (m : TightPole z a) :
    ChargeAt z 0 (fun i => cup (g i) j (a i)) := by
  by_cases k : j.lo ≤ j.hi
  · exact (easy_stage h k m).inr.congr (fun _ => by rw [cup, dite_eq_left k])
  · exact (ChargeAt.zero (easy_sheet h j) (easy_portFrame h.fleet j.hi m).left).congr
      (fun _ => by rw [cup, dite_eq_right k])

namespace Loom

variable {r : Radii} {Xs : ℤ → Shore R} (L : Loom r Xs)

/-- Lift a pour via a sections slab column. -/
def jug (a : ℝ) (s b n) :
    (L.stack.slot s).lane n ⟶ (fog R).obj ((Xs n).Γ s b) :=
  L.cut a s n ≫ cup (L.pilot n) ⟨a,s⟩ b

@[reassoc] lemma jug_glance (a s b n) :
    L.jug a s b n ≫ glance (L.pilot n) ⟨a,s⟩ s b = L.cut a s n := by
  rw [jug, assoc, cup_glance]
  exact comp_id _

lemma charge_jug (h : Weather Xs) (a s b) :
    ChargedLo 0 (L.jug a s b) :=
  (L.charge_cut a s).then0 (charge_cup (L.fair h) ⟨a,s⟩ (TightPole.const _ b))

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Cuff.exit_wide {D : Type*} [Category D] [Preadditive D]
    {R : Stack D} (B : Cuff R) {a s : ℝ} (e : (⟨a,s⟩ : Slab) ≤ ⟨R.base,s⟩) (n) :
    B.exit s ⟨a,s⟩ n = B.exit s ⟨R.base,s⟩ n ≫ (B.band n).pad e := by
  rw [B.exit_all, Cuff.exit, (B.band n).move_up e]

lemma cut_pad {a s : ℝ} (e : (⟨a,s⟩ : Slab) ≤ ⟨r.ν,s⟩) (n) :
    L.cut a s n = L.cut r.ν s n ≫ (sheet (L.pilot n)).pad (I:=⟨a,s⟩) (J:=⟨r.ν,s⟩) e :=
  L.cuff.exit_wide e n

variable [J.Additive] {S : Set Nat.Primes} {a : ℝ} {b : Caps}

@[reassoc]
lemma jug_scan (h : a ≤ r.ν) (hb : Support S b) (s n) :
    (rime J).map (L.jug a s b n) ≫ freeze J (Xs n) s hb ≫ (L.test J S a n).p =
      L.pour J a s n := by
  have e : (⟨a,s⟩ : Slab) ≤ ⟨r.ν,s⟩ := ⟨h,le_rfl⟩
  rw [freeze_scan J (L.pilot n) hb a s, ← Functor.map_comp_assoc, jug_glance,
    cut_pad _ e, Functor.map_comp, assoc, pour]
  congr 1
  exact (Pro.const.map_comp ..).symm.trans
    (congrArg _ ((L.deckPanel J n).E.pad_put e a))

end Loom
end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
