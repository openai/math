module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Sky
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Air
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Map

/-!
# Comparison from measured sections

A comparison on sections induces a sky comparison. We descend
through the finite section presentations of Air. Everything is
in the rank ultralimit; in particular one can compare diagrams
available only in the limit.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits P2 Subobject SharedCat Filter
open scoped Classical

public abbrev filmReel (R : Realization) (u : Ultrafilter ℕ) :=
  Ultra.stdInf (fun _ => R.sat.RAb) u

public theorem twistRot_base {I : Type} {p : Nat.Primes} (α) (P : Pole) :
    let D : Absolute.T I p := .base (ordinary _ P)
    twistRot α D = D :=
  Twist.ext (funext fun _ => poleRot_ordinary ..) rfl

open Absolute

variable {R : Realization} {u : Ultrafilter ℕ}

namespace Canopy

section
variable (R u)

abbrev i₀ : Cinema R ⥤ R.sat.RAb := ObjectProperty.ι _

theorem sameLength : (reel R u).SameLength (filmReel R u) id (fun _ => i₀ R) := by
  refine Ultra.sameLength tendsto_id ?_
  exact Eventually.of_forall fun _ X => (LengthInf.ofReal_len X).symm

abbrev i : (reel R u).Raw ⥤ (filmReel R u).Raw :=
  (reel R u).rawMap _ _ _ (sameLength R u).respects.zero

end

local instance faith : (i R u).Faithful := by
  apply Serre.faithful_of_detects_zero
  intro X h
  rw [← elen_eq_zero, ← (sameLength R u).elen_rawMap X]
  exact elen_eq_zero.mpr h

local instance full : (i R u).Full := by
  apply Functor.SubobjectSurjective.full_of_faithful
  intro X S
  obtain ⟨T, rfl⟩ := (filmReel R u).rawCut_surjective _ S
  choose W hW using show ∀ l, ∃ W : Subobject (X.rep l), W.fmap (i₀ R) = T l from
    fun l => ambient_surjective _
  refine ⟨(reel R u).rawCut X W, ?_⟩
  rw [Ultra.fmap_rawMap_rawCut]
  exact congrArg _ (funext hW)

theorem i_map {X Y : (reel R u).Raw} (f : ∀ l, X.rep l ⟶ Y.rep l) :
    (i R u).map ((reel R u).rawArrow X Y f) =
      (filmReel R u).rawArrow ((i R u).obj X) ((i R u).obj Y) (fun l => (f l).hom) :=
  Ultra.rawMap_rawArrow ..

end Canopy

variable [R.World] {z : ℝ} {c p : Nat.Primes} {n n' : ℕ}
variable {I : Type} [Fintype I] [LinearOrder I]

public abbrev uSec (u) (A : ℕ → Drama R z c p n) (B : Block z I) (D : T I p) :
    (filmReel R u).Raw :=
  ⟨fun l => (Γ ((A l).X B)).obj D⟩

namespace Canopy

variable (u) (A : ℕ → Drama R z c p n) (B : Block z I)

abbrev val (s) := (i R u).obj (uObj u A B s)

def up {D D'} (h : D ≤ D') : uSec u A B D ⟶ uSec u A B D' :=
  (filmReel R u).rawArrow _ _ (fun l => (Γ ((A l).X B)).map (homOfLE h))

def air (s : State p I) (r) : uSec u A B (s.gust r) ⟶ val u A B s :=
  (filmReel R u).rawArrow _ _ (fun l => (A l).air B s r)

def step {s t} (h : s ≤ t) : val u A B s ⟶ val u A B t :=
  (filmReel R u).rawArrow _ _ (fun l => ((A l).arr B h).hom)

theorem epi_air {s : State p I} {r} (h : s.High r) : Epi (air u A B s r) :=
  (filmReel R u).epi_rawArrow _ _ <| Eventually.of_forall (fun l => (A l).epi_air B h)

theorem air_pin (s : State p I) (r) (e) (he : e ∈ s.box.pins) :
    up u A B (sub_le_self _ e.2) ≫ air u A B s r = 0 := by
  rw [up, air, Ultra.rawArrow_comp_rawArrow]
  exact (filmReel R u).rawArrow_eq_zero _ _ <|
    Eventually.of_forall (fun l => (A l).air_pin B s r e he)

@[reassoc]
theorem square {s t} {r r'} (h : s ≤ t) (k : r ≤ r') :
    air u A B s r ≫ step u A B h =
      up u A B (State.gust_mono h k) ≫ air u A B t r' := by
  unfold up air step
  rw [Ultra.rawArrow_comp_rawArrow, Ultra.rawArrow_comp_rawArrow]
  exact congrArg _ (funext fun l => (A l).air_natural B h k)

theorem step_rfl (s) : step u A B (le_refl s) = 𝟙 _ := by
  rw [step, ← (filmReel R u).rawArrow_id]
  exact congrArg _ (funext fun l => congrArg _ ((A l).arr_refl B s))

theorem kernel_air {s : State p I} {r} (h : s.High r) :
    kernelSubobject (air u A B s r) ≤
      s.box.pins.toFinset.sup fun e =>
        imageSubobject (up u A B (sub_le_self (s.gust r) e.2)) := by
  rw [air, ← Ultra.rawCut_kernel]
  have g := (filmReel R u).rawCut_mono (uSec u A B _) (fun l => (A l).kernel_air B h)
  rw [Ultra.rawCut_finset_sup] at g
  apply g.trans
  apply Finset.sup_mono_fun
  intro e _
  rw [up, ← Ultra.rawCut_image]

variable {u A B} {A' : ℕ → Drama R z c p n'} {α : ℝ}

structure Cover (u) (A : ℕ → Drama R z c p n) (A' : ℕ → Drama R z c p n')
    (B : Block z I) (α : ℝ) where
  app {D D'} : twistRot α D = D' → (uSec u A B D ⟶ uSec u A' B D')
  nat {D D' E E'} (hD : twistRot α D = D') (hE : twistRot α E = E')
      (h : D ≤ E) (h' : D' ≤ E') :
    up u A B h ≫ app hE = app hD ≫ up u A' B h'

variable (η : Cover u A A' B α)
variable {s s' t t' : State p I} {r : ℕ}

namespace Cover

attribute [reassoc] nat

theorem one (hs : s.rot α = s') (hr : s.High r) :
    ∃ f : val u A B s ⟶ val u A' B s',
      air u A B s r ≫ f = η.app (State.gust_rot α hs r) ≫ air u A' B s' r := by
  have h : kernelSubobject (air u A B s r) ≤
      kernelSubobject (η.app (State.gust_rot α hs r) ≫ air u A' B s' r) := by
    apply (kernel_air u A B hr).trans
    refine Finset.sup_le fun e he => image_le_kernel_iff.mpr ?_
    obtain ⟨d, hd, he⟩ := State.pins_rot _ hs _ (List.mem_toFinset.mp he)
    have hh : twistRot α (s.gust r - e.val) = s'.gust r - d.val := by
      rw [map_sub, State.gust_rot α hs, he]
    rw [η.nat_assoc hh _ _ (sub_le_self _ d.2), air_pin _ _ _ _ _ _ hd, comp_zero]
  have := epi_air u A B hr
  refine ⟨_, Abelian.comp_epiDesc _ _ (image_le_kernel_iff.mp ?_)⟩
  rw [imageSubobject_mono]
  exact h

theorem exists_base (hs : s.rot α = s') :
    ∃ f : val u A B s ⟶ val u A' B s', ∀ r,
      air u A B s r ≫ f = η.app (State.gust_rot α hs r) ≫ air u A' B s' r := by
  obtain ⟨m, hm⟩ := s.eventually_high.exists
  obtain ⟨f, hf⟩ := η.one hs hm
  refine ⟨f, fun r => ?_⟩
  obtain ⟨k, hk, mk, rk⟩ :=
    (s.eventually_high.and ((eventually_ge_atTop m).and (eventually_ge_atTop r))).exists
  obtain ⟨g, hg⟩ := η.one hs hk
  have small (l : ℕ) (hle : l ≤ k) :
      air u A B s l ≫ g = η.app (State.gust_rot α hs l) ≫ air u A' B s' l := by
    have i := square u A B (le_refl s) hle
    rw [step_rfl, Category.comp_id] at i
    rw [i, Category.assoc, hg,
      η.nat_assoc (State.gust_rot α hs l) _ _ (State.gust_mono (le_refl s') hle),
      ← square _ _ _ le_rfl hle, step_rfl, Category.comp_id]
  have := epi_air u A B hm
  rw [(cancel_epi _).mp (hf.trans (small m mk).symm)]
  exact small r rk

def base (hs : s.rot α = s') : val u A B s ⟶ val u A' B s' :=
  (η.exists_base hs).choose

@[reassoc]
theorem air_base (hs : s.rot α = s') (r) :
    air u A B s r ≫ η.base hs =
      η.app (State.gust_rot α hs r) ≫ air u A' B s' r :=
  (η.exists_base hs).choose_spec r

theorem natural (hs : s.rot α = s') (ht : t.rot α = t') (h : s ≤ t) (h' : s' ≤ t') :
    step u A B h ≫ η.base ht = η.base hs ≫ step u A' B h' := by
  obtain ⟨r, hr⟩ := s.eventually_high.exists
  have := epi_air u A B hr
  rw [← cancel_epi (air u A B s r), ← Category.assoc, square _ _ _ h le_rfl,
    Category.assoc, air_base, air_base_assoc,
    η.nat_assoc (State.gust_rot α hs r) _ _ (State.gust_mono h' le_rfl),
    ← square _ _ _ h' le_rfl]

end Cover

variable (u A B)

def drop (s) : uSec u A B s.tw ⟶ val u A B s :=
  (filmReel R u).rawArrow _ _ (fun l => (A l).drop B s)

theorem drop_air (s : State p I) (r) :
    drop u A B s = up u A B (s.le_gust r) ≫ air u A B s r := by
  rw [drop, up, air, Ultra.rawArrow_comp_rawArrow]
  exact congrArg _ (funext fun l => ((A l).air_drop B s r).symm)

def tick : (i R u).obj (uW u R c n) ⟶
    uSec u A B (State.base R p I).tw :=
  (filmReel R u).rawArrow _ _ (fun l => ((A l).ticket B).hom)

theorem pass :
    (i R u).map ((reel R u).rawArrow (uW u R c n)
        (uObj u A B (.base ..)) (fun l => ((A l).pass B).hom)) =
      tick u A B ≫ drop u A B (.base ..) := by
  rw [i_map, tick, drop, Ultra.rawArrow_comp_rawArrow]
  rfl

variable {u A B}

namespace Cover

theorem drop_base (hs : s.rot α = s') (hd : twistRot α s.tw = s'.tw) :
    drop u A B s ≫ η.base hs = η.app hd ≫ drop u A' B s' := by
  rw [drop_air _ _ _ s 0, drop_air _ _ _ s' 0, Category.assoc, air_base,
    η.nat_assoc hd _ _ (s'.le_gust _)]

attribute [local instance] faith full

def sky (θ : uW u R c n ⟶ uW u R c n')
    (hθ : tick u A B ≫ η.app (show twistRot α (State.base R p I).tw = (State.base R p I).tw
      from twistRot_base ..) = (i R u).map θ ≫ tick u A' B) :
    Sky u A A' B α θ where
  app hs := (i R u).preimage (η.base hs)
  naturality hs ht h h' := by
    apply (i R u).map_injective
    rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage,
      Functor.map_preimage, i_map, i_map]
    exact η.natural hs ht h h'
  pass := by
    apply (i R u).map_injective
    rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, pass, pass]
    rw [Category.assoc, drop_base _ _ (twistRot_base ..), ← Category.assoc, hθ,
      Category.assoc]

end Cover
end Canopy


variable (u)

public abbrev uWire (u) (R : Realization) (c : Nat.Primes) (n : ℕ) : (filmReel R u).Raw :=
  ⟨fun _ => R.Wmod (c.val ^ n)⟩

public theorem canopy (A : ℕ → Drama R z c p n) (A' : ℕ → Drama R z c p n')
    (B : Block z I) (α : ℝ) (θ : W R c n ⟶ W R c n')
    (η : ∀ {D D'}, twistRot α D = D' → (uSec u A B D ⟶ uSec u A' B D'))
    (hη : ∀ {D D' L L'} (hD : twistRot α D = D') (hL : twistRot α L = L')
      (h : D ≤ L) (h' : D' ≤ L'),
      (filmReel R u).rawArrow (uSec u A B D) (uSec u A B L)
          (fun l => (Γ ((A l).X B)).map (homOfLE h)) ≫ η hL =
        η hD ≫ (filmReel R u).rawArrow _ _ (fun l => (Γ ((A' l).X B)).map (homOfLE h')))
    (tick : (filmReel R u).rawArrow (uWire u R c n)
        (uSec u A B (.base (ordinary _ R.ref))) (fun l => ((A l).ticket B).hom) ≫
        η (twistRot_base ..) =
      (filmReel R u).rawArrow _ _ (fun l => θ.hom ≫ ((A' l).ticket B).hom)) :
    Nonempty (Sky u A A' B α ((reel R u).rawArrow _ _ (fun _ => θ))) := by
  let cvr : Canopy.Cover u A A' B α := ⟨η, hη⟩
  refine ⟨cvr.sky _ ?_⟩
  unfold Canopy.tick
  rw [Canopy.i_map, Ultra.rawArrow_comp_rawArrow]
  exact tick

public theorem canopy_const (A : Drama R z c p n) (A' : Drama R z c p n')
    (B : Block z I) (α : ℝ) (θ : W R c n ⟶ W R c n')
    (η : ∀ {D D'}, twistRot α D = D' →
      ((Γ (A.X B)).obj D ⟶ (Γ (A'.X B)).obj D'))
    (hη : ∀ {D D' L L'} (hD : twistRot α D = D') (hL : twistRot α L = L')
      (h : D ≤ L) (h' : D' ≤ L'),
      (Γ (A.X B)).map (homOfLE h) ≫ η hL =
        η hD ≫ (Γ (A'.X B)).map (homOfLE h'))
    (tick : (A.ticket B).hom ≫ η (twistRot_base ..) = θ.hom ≫ (A'.ticket B).hom) :
    Nonempty (Sky u (fun _ => A) (fun _ => A') B α
      ((reel R u).rawArrow _ _ (fun _ => θ))) := by
  refine canopy _ _ _ _ _ θ (fun hD => (filmReel R u).rawArrow _ _ (fun _ => η hD)) ?_ ?_
  · intro D D' L L' hD hL h h'
    rw [Ultra.rawArrow_comp_rawArrow, Ultra.rawArrow_comp_rawArrow]
    exact congrArg _ (funext fun _ => hη hD hL h h')
  · rw [Ultra.rawArrow_comp_rawArrow]
    exact congrArg _ (funext fun _ => tick)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
