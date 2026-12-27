module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rig.Down
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiasPull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BumpLight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.SensorNear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectSensors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.SensorDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Reflection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Sound

/-!
# Reflection square for coefficient houses

House objects at the expanded plot map onto a near category, whose
faithful realization lives in Dias. The ordinary house maps faithfully into it
via echo. This gives a square down from ordinary seeing
(`discern`) to near seeing (`hears`).

This square is descending, by generic sensor descent, restored across
the partial loss of structure on passing through the entropy functor.

Usage:

* `mist R b B`: Seen → Dias by pulling to bumped then haze.
  For u : ordinary `Rig (saw ...)`, `u.misty`: Rig on `listenQ`,
  i.e. with representative at bumped.
* Represented u,v: `Rig.descend_lift`, `descend_lsm`, `descend_lse`:
  reflect lifting predicates on seen arrows via mist and misty.
  `descend_mono`, `descend_epi`: given a split mono or split epi seen
  arrow to or from a represented u, and a (possibly different)
  splitting after mist whose projector lifts on u.misty, the other
  end can be rigged such that the given arrow lifts split.
* `House.hears`: faithful, from actual near quotient.
  Change of lifting functor from listenQ to hears:
  via `Rig.Above (House.tip ..)`; see `above_higher`,
  `above_echo`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4

open Log P2 _root_.CategoryTheory CategoryTheory

variable {α β I : Type} (R : Realization) [R.World] (b : Budget α)
    (B : α → AxBlock ℝ I)

abbrev mist : Seen R b B ⥤ Dias R b :=
  Seen.pull b.bump Prod.fst ⋙ haze R b (fun i => B i.1)

namespace Rig

variable {R b B}
section
variable {X Y : Seen R b B} {u : Rig (saw R b B) X} {v : Rig (saw R b B) Y} {f : X ⟶ Y}

abbrev misty (u : Rig (saw R b B) X) :
    Rig (listenQ R b (fun i => B i.1)) ((mist R b B).obj X) :=
  (u.pull Prod.fst b.linLe_bump.le).hazy

lemma Lift.misty (h : u.Lift v f) : u.misty.Lift v.misty ((mist R b B).map f) :=
  (h.pull _ _).hazy

lemma LIso.misty {e} (h : u.LIso v e) :
    u.misty.LIso v.misty ((mist R b B).mapIso e) :=
  (h.pull _ _).hazy

lemma LSM.misty (h : u.LSM v f) : u.misty.LSM v.misty ((mist R b B).map f) :=
  (h.pull _ _).hazy

lemma LSE.misty (h : u.LSE v f) : u.misty.LSE v.misty ((mist R b B).map f) :=
  (h.pull _ _).hazy

end

section
variable {D : α × ℕ → AxBlock ℝ I}
variable {X Y : Seen R b.bump D} {u : Rig (saw R b.bump D) X} {v : Rig (saw R b.bump D) Y}
variable {f : (haze R b D).obj X ⟶ (haze R b D).obj Y}
variable (r : β → α)

lemma lift_hazy_iff :
    u.hazy.Lift v.hazy f ↔ ∃ g, u.Lift v g ∧ (haze R b D).map g = f := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_, u.lift_ap v x, (ap_after (u := u) (v := v) (haze R b D) x).symm⟩
  · rintro ⟨_,h,rfl⟩
    exact h.hazy

abbrev hazyPull (u : Rig (saw R b.bump D) X) :=
  (u.pull (Prod.map r id) (Budget.Le.refl (b.comp r).bump)).hazy

lemma Lift.hazyPull (h : u.hazy.Lift v.hazy f) :
    (u.hazyPull r).Lift (v.hazyPull r) ((Dias.pull r).map f) := by
  obtain ⟨g,hg,rfl⟩ := lift_hazy_iff.mp h
  exact lift_hazy_iff.mpr ⟨_, hg.pull _ _, (haze_pull_map r g).symm⟩

lemma LSM.hazyPull (h : u.hazy.LSM v.hazy f) :
    (u.hazyPull r).LSM (v.hazyPull r) ((Dias.pull r).map f) :=
  let ⟨k,hk,e⟩ := h.exists_ret
  ⟨h.lift.hazyPull r, _, hk.hazyPull r, ((Dias.pull r).map_comp f k).symm.trans
    ((congrArg _ e).trans ((Dias.pull r).map_id _))⟩

end
end Rig
end BSD.P4

namespace BSD.P4
open Log P2 _root_.CategoryTheory CategoryTheory

variable {α I : Type} (R : Realization) [R.World] (b : Budget α)
    (B : α → AxBlock ℝ I)

namespace House

abbrev discern : House R b B ⥤ Seen R b B :=
  reps _ ⋙ saw R b B

abbrev observations : House R b B ⥤ Ent R α :=
  R.eyes.sense

def compare :
    observations R b B ≅ discern R b B ⋙ scrub R b B :=
  NatIso.ofComponents (fun X => Pi.isoMk fun p =>
    let s : Sonde R b B := p
    without_expected_type s.sense.applyReps.symm.app (s.change.obj X))
    (fun {_ _} f => funext fun p =>
      let s : Sonde R b B := p
      s.sense.applyReps.inv.naturality (s.change.map f))

end House

variable {R b B}

local instance (s : Sonde R b B) : (reps _ ⋙ s.sense.apply).Faithful :=
  Functor.Faithful.of_iso s.sense.applyReps.symm

lemma scrub_injective {X Y : Seen R b B}
    (hx : ∀ s, (reps _).essImage (X s))
    (hy : ∀ s, (reps _).essImage (Y s)) :
    Function.Injective ((scrub R b B).map (X := X) (Y := Y)) :=
  fun _ _ h => funext fun s =>
    injective_map_represented (F := s.sense.apply) (hx s) (hy s) (congrFun h s)

lemma scrub_injective_rig {X Y}
    (u : Rig (House.discern R b B) X)
    (v : Rig (House.discern R b B) Y) :
    Function.Injective ((scrub R b B).map (X := X) (Y := Y)) :=
  scrub_injective u.represented_post.sense v.represented_post.sense

lemma House.compare_pull_hom {β} {c : Budget β} (r : β → α)
    (le : (b.comp r).Le c) (x : House R b B) :
    (House.compare R c (fun i => B (r i))).hom.app ((House.pull B r le).obj x) =
      (Ent.pull r).map ((House.compare R b B).hom.app x) :=
  rfl

end BSD.P4

namespace BSD.P4
open P2 Log SharedCat _root_.CategoryTheory CategoryTheory

section
variable {D : Type*} {C : D → Type*} [∀ d, Category* (C d)] [∀ d, Abelian (C d)]
    {A : Type*} [Ring A] {α : Type} (L : Plot A) {r : Rank A} (b : Budget α)
    (S : α → Subring A) {F : SensorSystem A C}
    (h : F.Measures r)

def rankSquare :
    r.echo b ⋙ h.realize b.error ≅ F.sense (L := L) (S := S) ⋙ F.echo b :=
  .refl _

lemma rankSquare_applyNear {x y : VP L b S} (g : (r.echo b).obj x ⟶ (r.echo b).obj y) :
    (h.realize b.error).map g = Rig.Down.applyNear (rankSquare L b S h) g :=
  ((Category.id_comp _).trans (Category.comp_id _)).symm

lemma rankSquare_down (hf : F.Faithful) (hc : Complete L r) (hs : ∀ i, r.Closed (S i)) :
    Rig.Down (rankSquare L b S h) :=
  .of_apply _
    (fun f g hg => h.descend hf hc hs f g ((rankSquare_applyNear ..).trans hg))
    (fun i k ek g hg => h.descend_mono hf hc hs i k ek g ((rankSquare_applyNear ..).trans hg))
    (fun i k ek g hg => h.descend_epi hf hc hs i k ek g ((rankSquare_applyNear ..).trans hg))

def rankTip {S' : α × ℕ → Subring A} :
    r.Q (b := b.bump) b.error ⋙ h.realize b.error ≅
      F.sense (L := L) (S := S') ⋙ F.toSizeSystem.Q b.error :=
  .refl _

end

variable {α I : Type} (R : Realization) [R.World] (b : Budget α)
    (B : α → AxBlock ℝ I)
    (D : α × ℕ → AxBlock ℝ I)

namespace House

abbrev Near := R.rankA.Near b.error R.plot b.bump (fun i => R.live (D i).s)

abbrev Q : House R b.bump D ⥤ Near R b D :=
  R.rankA.Q b.error

abbrev hears : Near R b D ⥤ Dias R b :=
  R.eyes_measures.realize b.error

abbrev echo : House R b B ⥤ Near R b (fun i => B i.1) :=
  R.rankA.echo b

def square :
    echo R b B ⋙ hears R b (fun i => B i.1) ≅
      discern R b B ⋙ mist R b B :=
  Rig.Down.along (rankSquare R.plot b (fun i => R.live (B i).s) R.eyes_measures)
    (compare R b B)

def tip :
    Q R b D ⋙ hears R b D ≅ reps _ ⋙ listenQ R b D :=
  Rig.Down.along (rankTip R.plot b R.eyes_measures (S' := fun i => R.live (D i).s))
    (compare R b.bump D)

lemma descends : Rig.Down (square R b B) :=
  without_expected_type (rankSquare_down R.plot b (fun i => R.live (B i).s) R.eyes_measures
    R.eyes_faithful R.complete_plot (fun _ => R.palette_closed _)).restore
    (compare R b B) scrub_injective_rig

lemma reflects : ReflectsGInv (echo R b B) :=
  Complete.reflectsGInv R.complete_plot (fun _ => R.palette_closed _) b

lemma tip_higher_hom (x : House R b B) :
    (tip R b (fun i => B i.1)).hom.app ((pull B Prod.fst b.linLe_bump.le).obj x) =
      (square R b B).hom.app x :=
  rfl

end House

namespace Rig

variable {R b D}
variable {X : Dias R b}

def higher (u : Rig (listenQ R b D) X) (h : u.Represented) : Rig (House.hears R b D) X :=
  (u.extract h).advance (House.tip R b D)

lemma above_higher {u : Rig (listenQ R b D) X} (h : u.Represented) :
    u.Above (House.tip R b D) (u.higher h) :=
  ((u.extract h).above _).replace (lIso_extract h)

end Rig

namespace Rig

variable {R b B}
variable {X Y : Seen R b B}

abbrev echo (u : Rig (House.discern R b B) X) := u.push (House.square R b B)

def echoReps (u : Rig (House.discern R b B) X) :
    Rig (reps _ ⋙ listenQ R b (fun i => B i.1)) ((mist R b B).obj X) :=
  ⟨(House.pull B Prod.fst b.linLe_bump.le).obj u.rep, u.post.misty.iso⟩

lemma advance_echoReps (u : Rig (House.discern R b B) X) :
    u.echoReps.advance (House.tip ..) = u.echo :=
  rfl

lemma above_echo (u : Rig (House.discern R b B) X) :
    u.post.misty.Above (House.tip ..) u.echo :=
  ⟨u.echoReps,u.echoReps.post.lIso_refl,u.advance_echoReps⟩

lemma LIso.misty_same {u v : Rig (saw R b B) X} (h : u.LIso v (.refl _)) :
    u.misty.LIso v.misty (.refl _) := by
  rw [← (mist R b B).mapIso_refl]
  exact h.misty

variable {u : Rig (saw R b B) X} {v : Rig (saw R b B) Y}

lemma above_echo_extract (hu : u.Represented) :
    u.misty.Above (House.tip ..) (u.extract hu).echo :=
  (u.extract hu).above_echo.replace (lIso_extract hu).misty_same

variable {f : X ⟶ Y}

lemma descend_lift (hu : u.Represented) (hv : v.Represented)
    (h : u.misty.Lift v.misty ((mist R b B).map f)) : u.Lift v f :=
  (lift_extract_iff hu hv).mp ((House.descends ..).desc
    (((above_echo_extract hu).lift (above_echo_extract hv)).mp h))

lemma descend_lsm (hu : u.Represented) (hv : v.Represented)
    (h : u.misty.LSM v.misty ((mist R b B).map f)) : u.LSM v f :=
  (lsm_extract_iff hu hv).mp ((House.descends ..).lsm (House.reflects ..)
    (((above_echo_extract hu).lsm (above_echo_extract hv)).mp h))

lemma descend_lse (hu : u.Represented) (hv : v.Represented)
    (h : u.misty.LSE v.misty ((mist R b B).map f)) : u.LSE v f :=
  (lse_extract_iff hu hv).mp ((House.descends ..).lse (House.reflects ..)
    (((above_echo_extract hu).lse (above_echo_extract hv)).mp h))

lemma descend_mono (hv : v.Represented) (i : X ⟶ Y) (hi : IsSplitMono i)
    (k) (hk : v.misty.Lift v.misty (k ≫ (mist R b B).map i))
    (e : (mist R b B).map i ≫ k = 𝟙 _) :
    ∃ u : Rig (saw R b B) X, u.Represented ∧ u.LSM v i := by
  have h := above_echo_extract hv
  obtain ⟨u,g,hg,eg⟩ := (House.descends R b B).mono hi ((h.lift h).mp hk) e
  exact ⟨u.post,u.represented_post, (lsm_post_iff.mpr (eg ▸ lsm_ap _ _ g)).replace
    u.post.lIso_refl (lIso_extract hv)⟩

lemma descend_epi (hu : u.Represented) (i : X ⟶ Y) (hi : IsSplitEpi i)
    (k) (hk : u.misty.Lift u.misty ((mist R b B).map i ≫ k))
    (e : k ≫ (mist R b B).map i = 𝟙 _) :
    ∃ v : Rig (saw R b B) Y, v.Represented ∧ u.LSE v i := by
  have h := above_echo_extract hu
  obtain ⟨v,g,hg,eg⟩ := (House.descends R b B).epi hi ((h.lift h).mp hk) e
  exact ⟨v.post,v.represented_post, (lse_post_iff.mpr (eg ▸ lse_ap _ _ g)).replace
    (lIso_extract hu) v.post.lIso_refl⟩

end Rig
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
