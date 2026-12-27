module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Represented
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Booth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Oracle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Paths

/-!
# Badges

For comparing over the sharp ring and its relaxed variant.
Bookkeeping: representing sections with a simultaneous sensing rig,
detecting arrows after sensing.

-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P5.Windfall.Restore

open _root_.CategoryTheory CategoryTheory
open P2 P4

variable {P Q : Type*} [Category.{0} P] [Category.{0} Q]
  [Preadditive P] [Preadditive Q] {S S' : Type*} [Category* S] [Category* S']

structure Badge (F : P ⥤ S) (X : Obj P) (s : S) where
  test : Rig F s
  iso : (reps P).obj test.rep ≅ X

namespace Badge

variable {F : P ⥤ S} {X Y Z : Obj P} {s t r : S}

abbrev back (x : Badge F X s) : Rig (reps P) X :=
  ⟨x.test.rep, x.iso⟩

variable (x : Badge F X s) (y : Badge F Y t) (z : Badge F Z r)

include x in
lemma represented : (reps P).essImage X := ⟨_, ⟨x.iso⟩⟩

def Sees (f : X ⟶ Y) (g : s ⟶ t) : Prop :=
  ∃ k, x.test.ap y.test k = g ∧ x.back.ap y.back k = f

lemma sees_id : x.Sees x (𝟙 X) (𝟙 s) :=
  ⟨𝟙 _, Rig.ap_id _, Rig.ap_id _⟩

variable {x y z} {f : X ⟶ Y} {g : s ⟶ t}

lemma Sees.lift (h : x.Sees y f g) : x.test.Lift y.test g :=
  let ⟨_, e, _⟩ := h
  ⟨_, e⟩

lemma Sees.comp {f' : Y ⟶ Z} {g' : t ⟶ r} (h : x.Sees y f g) (k : y.Sees z f' g') :
    x.Sees z (f ≫ f') (g ≫ g') := by
  obtain ⟨_, rfl, rfl⟩ := h
  obtain ⟨_, rfl, rfl⟩ := k
  exact ⟨_, Rig.ap_comp x.test y.test z.test _ _, Rig.ap_comp x.back y.back z.back _ _⟩

lemma Sees.congr {f' : X ⟶ Y} {g' : s ⟶ t} (h : x.Sees y f g) (e : f = f') (e' : g = g') :
    x.Sees y f' g' :=
  e ▸ e' ▸ h

lemma Sees.eq [F.Faithful] {f' : X ⟶ Y} {g' : s ⟶ t} (h : x.Sees y f g) (k : x.Sees y f' g')
    (e : g = g') : f = f' := by
  obtain ⟨_, rfl, rfl⟩ := h
  obtain ⟨_, rfl, rfl⟩ := k
  exact congrArg _ (x.test.ap_injective _ e)

lemma exists_sees (h : x.test.Lift y.test g) : ∃ f, x.Sees y f g :=
  let ⟨_, e⟩ := h
  ⟨_, _, e, rfl⟩

lemma sees (x : Badge F X s) (y : Badge F Y t) (f : X ⟶ Y) : ∃ g, x.Sees y f g := by
  obtain ⟨k, h⟩ := (reps P).map_surjective (x.iso.hom ≫ f ≫ y.iso.inv)
  refine ⟨_, k, rfl, (Rig.ap_eq_iff ..).mpr ?_⟩
  erw [h]
  simp [back]

lemma Sees.inv {a : X ≅ Y} {e : s ≅ t} (h : x.Sees y a.hom e.hom) :
    y.Sees x a.inv e.inv := by
  obtain ⟨g, hg⟩ := y.sees x a.inv
  obtain ⟨k, left, right⟩ := h.comp hg
  have : k = 𝟙 _ := by
    apply x.back.ap_injective x.back
    exact right.trans (a.hom_inv_id.trans (Rig.ap_id x.back).symm)
  subst k
  refine hg.congr rfl ((cancel_epi e.hom).mp ?_)
  rw [e.hom_inv_id, ← left]
  exact Rig.ap_id _

lemma Sees.lIso {a : X ≅ Y} {e : s ≅ t} (h : x.Sees y a.hom e.hom) : x.test.LIso y.test e :=
  ⟨h.lift, h.inv.lift⟩

lemma exists_iso [F.Faithful] {e : s ≅ t} (h : x.test.LIso y.test e) :
    ∃ a : X ≅ Y, x.Sees y a.hom e.hom := by
  obtain ⟨f, hf⟩ := exists_sees h.hom
  obtain ⟨g, hg⟩ := exists_sees h.inv
  exact ⟨⟨f, g, (hf.comp hg).eq x.sees_id e.hom_inv_id, (hg.comp hf).eq y.sees_id e.inv_hom_id⟩, hf⟩

lemma Sees.split_epi [F.Faithful] (h : x.Sees y f g)
    (he : x.test.LSE y.test g) : IsSplitEpi f := by
  obtain ⟨_, hu, eu⟩ := he.exists_sec
  obtain ⟨_, hf⟩ := exists_sees hu
  exact IsSplitEpi.mk' ⟨_, (hf.comp h).eq y.sees_id eu⟩

/-! ### Using comparison isos or change of category -/

variable {F' : Q ⥤ S'} {H : S ⥤ S'} {G : P ⥤ Q} [G.Additive]
    (σ : G ⋙ F' ≅ F ⋙ H)

def push (x : Badge F X s) :
    Badge F' ((Obj.change G).obj X) (H.obj s) :=
  ⟨x.test.push σ, (Obj.change G).mapIso x.iso⟩

lemma Sees.push (h : x.Sees y f g) :
    (x.push σ).Sees (y.push σ) ((Obj.change G).map f) (H.map g) := by
  obtain ⟨k, rfl, rfl⟩ := h
  refine ⟨G.map k, Rig.ap_push σ k, ?_⟩
  rw [Rig.ap, Rig.ap, Functor.map_comp, Functor.map_comp]
  rfl

/-! ### Extracting from object rigs -/

variable {E : Obj P ⥤ S} {u : Rig E s} {v : Rig E t}

def extract (hu : u.Represented) :
    Badge (reps P ⋙ E) u.rep s :=
  ⟨u.extract hu, u.extractIso hu⟩

def Fits (u : Rig E s) (x : Badge (reps P ⋙ E) u.rep s) : Prop :=
  E.map x.iso.hom ≫ u.iso.hom = x.test.iso.hom

lemma fits_extract (hu : u.Represented) : Fits u (extract hu) := rfl

lemma Fits.sees {x : Badge (reps P ⋙ E) u.rep s} {y : Badge (reps P ⋙ E) v.rep t}
    (hx : Fits u x) (hy : Fits v y) {k : u.rep ⟶ v.rep} (e : u.ap v k = g) :
    x.Sees y k g := by
  obtain ⟨_, w, _, rfl⟩ := x.sees y k
  refine ⟨w, (Rig.ap_eq_iff ..).mpr ?_, rfl⟩
  erw [← hx, ← hy]
  change E.map ((reps P).map w) ≫ E.map y.iso.hom ≫ v.iso.hom =
    (E.map x.iso.hom ≫ u.iso.hom) ≫ g
  rw [Category.assoc, ←(Rig.ap_eq_iff ..).mp e, ←Functor.map_comp_assoc, ←Functor.map_comp_assoc]
  exact congrArg (fun f => E.map f ≫ v.iso.hom) (Rig.iso_ap x.back y.back w).symm

end Badge

end BSD.P5.Windfall.Restore
end

/-!
# Joining on a badge

Restoration via sensing. Find the comparison
isomorphism as soon as both badges give the same rig (up to LIso).
Arrows on sharp and relaxed sides that echo the same sensed arrow
automatically match, so this will both enforce naturality and later
detect prices.
-/

@[expose] public noncomputable section

namespace BSD.P5.Windfall.Restore

open P2 P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

variable {α β I : Type} {R : Realization} [R.World]
  {b : Budget α} {B : α → AxBlock ℝ I}

abbrev Screen (R : Realization) (α : Type) := (horizon R).Ent α

abbrev listen (R : Realization) [R.World] (b : Budget α) (B : α → AxBlock ℝ I) :
    Shed R b B ⥤ Screen R α := (dawn R).sense b B

lemma faithful : (listen R b B).Faithful := (dawn R).sense_faithful b B

abbrev Tag := Badge (listen R b B)

/-- Tag in the comparison system for an ordinary object. -/
abbrev LooseTag (a : Obj (House R b B)) :=
  Tag ((Obj.change (step R b B)).obj a)

abbrev release : Obj (Shed R b B) ⥤ Obj (Shed R b.loose B) :=
  Obj.change (booth R b B).relax

namespace Badge

variable {X Y : Obj (Shed R b B)} {s t : Screen R α}
  {x : Tag X s} {y : Tag Y t}
  {d : Budget β} (q : β → α) (le : (b.comp q).Le d)

abbrev pullF : Shed R b B ⥤ Shed R d (fun i => B (q i)) := VP.reparam q le

@[instance_reducible]
def pullCore (x : Tag X s) :
    Tag ((Obj.change (pullF q le)).obj X) ((SensorPi.pull q).obj s) :=
  ⟨⟨(pullF q le).obj x.test.rep, (SensorPi.pull q).mapIso x.test.iso⟩,
   (Obj.change (pullF q le)).mapIso x.iso⟩

lemma test_pullCore (x : Tag X s) :
    (x.pullCore q le).test = x.test.push ((dawn R).pullSense b B q le) := by
  refine congrArg (fun i => Rig.mk _ i) ?_
  exact (Iso.refl_trans _).symm

lemma Sees.pullCore {f : X ⟶ Y} {g} (h : x.Sees y f g) :
    (x.pullCore q le).Sees (y.pullCore q le) ((Obj.change (pullF q le)).map f)
      ((SensorPi.pull q).map g) := by
  obtain ⟨k, rfl, rfl⟩ := h
  exact ⟨(pullF q le).map k, rfl, rfl⟩

abbrev pull (x : Tag X s) := x.pullCore q .rfl

abbrev releaseTag (x : Tag X s) : Tag (release.obj X) s :=
  x.pullCore id b.linLe_loose.le

lemma Sees.pull {f : X ⟶ Y} {g} (h : x.Sees y f g) :
    (x.pull q).Sees (y.pull q) ((Obj.change (pullF q .rfl)).map f)
      ((SensorPi.pull q).map g) :=
  h.pullCore q .rfl

lemma Sees.releaseTag {f : X ⟶ Y} {g} (h : x.Sees y f g) :
    x.releaseTag.Sees y.releaseTag (release.map f) g :=
  h.pullCore id b.linLe_loose.le

lemma release_lsm {g} (h : x.test.LSM y.test g) :
    x.releaseTag.test.LSM y.releaseTag.test g := by
  rw [releaseTag, releaseTag, test_pullCore, test_pullCore]
  exact h.push _

end Badge

section Joining

variable {s t : Screen R α} {a c : Obj (House R b.loose B)}
    {X Y : Obj (Shed R b B)}

abbrev Joint (x : Tag X s) (u : LooseTag a s)
    (i : release.obj X ≅ (Obj.change (step R b.loose B)).obj a) : Prop :=
  x.releaseTag.Sees u i.hom (𝟙 _)

lemma exists_joint {x : Tag X s} {u : LooseTag a s}
    (h : x.releaseTag.test.LIso u.test (.refl _)) : ∃ i, Joint x u i :=
  have : (listen R b.loose B).Faithful := faithful
  Badge.exists_iso h

lemma square {x : Tag X s} {u : LooseTag a s}
    {y : Tag Y t} {v : LooseTag c t}
    {i j} (hi : Joint x u i) (hj : Joint y v j)
    {f : a ⟶ c} {k : X ⟶ Y} {g : s ⟶ t}
    (h : x.Sees y k g) (l : u.Sees v ((Obj.change (step R b.loose B)).map f) g) :
    release.map k ≫ j.hom = i.hom ≫ (Obj.change (step R b.loose B)).map f :=
  have : (listen R b.loose B).Faithful := faithful
  (h.releaseTag.comp hj).eq (hi.comp l)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- Ward has badges seeing its comparison. -/
def Joined (p : Ward (booth R b B) a) (x : Tag p.rep s) (u : LooseTag a s) : Prop :=
  Joint x u p.iso

variable {p : Ward (booth R b B) a} {r : Ward (booth R b B) c}
  {x : Tag p.rep s} {u : LooseTag a s}
  {y : Tag r.rep t} {v : LooseTag c t}

variable (hp : Joined p x u) (hr : Joined r y v)
include hp hr

lemma Joined.matches {f : a ⟶ c} {k : p.rep ⟶ r.rep} {g}
    (h : x.Sees y k g) (l : u.Sees v ((Obj.change (step R b.loose B)).map f) g) :
    p.Match r f k :=
  (Ward.match_iff ..).mpr (square hp hr h l)

lemma Joined.pIso {i : a ≅ c} {g}
    (h : x.test.LIso y.test g)
    (l : u.Sees v ((Obj.change (step R b.loose B)).map i.hom) g.hom) :
    p.PIso r i :=
  have : (listen R b B).Faithful := faithful
  let ⟨_, hk⟩ := Badge.exists_iso h
  (hp.matches hr hk l).pIso

lemma Joined.pse {f : a ⟶ c} {g}
    (h : x.test.LSE y.test g)
    (l : u.Sees v ((Obj.change (step R b.loose B)).map f) g) :
    p.PSE r f :=
  have : (listen R b B).Faithful := faithful
  let ⟨_, hk⟩ := Badge.exists_sees h.lift
  (hp.matches hr hk l).pse (hk.split_epi h)

end Joining

end BSD.P5.Windfall.Restore
end

/-!
# Pulling the join

We use span keys (forgetting index) to control indices across
strict squares. This also keeps definitional comparisons short.
-/

@[expose] public noncomputable section

namespace BSD.P5.Windfall.Restore

open P2 P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

namespace Badge

variable {P Q U : Type 1} [Category.{0} P] [Category.{0} Q] [Category.{0} U]
  [Preadditive P] [Preadditive Q] [Preadditive U]
  {S : Type*} [Category* S]
  {F : P ⥤ S} {X X' Y Y' : Obj P} {s t : S}

abbrev key (x : Badge F X s) := SpanKey.mk x.iso

structure Agrees (x : Badge F X s) (x' : Badge F X' s) : Prop where
  test : x.test = x'.test
  key : x.key = x'.key

lemma Agrees.eq {x y : Badge F X s} (h : Agrees x y) : x = y := by
  rcases x with ⟨u, i⟩
  rcases y with ⟨v, j⟩
  cases (show u = v from h.test)
  exact congrArg (Badge.mk u) (eq_of_heq (SpanKey.mk.inj h.key).2.2)

lemma Sees.agrees
    {x : Badge F X s} {x' : Badge F X' s}
    {y : Badge F Y t} {y' : Badge F Y' t}
    {f : X ≅ Y} {f' : X' ≅ Y'} {g}
    (h : x.Sees y f.hom g)
    (hx : Agrees x x') (hy : Agrees y y')
    (k : SpanKey.mk f = SpanKey.mk f') :
    x'.Sees y' f'.hom g := by
  cases k
  rwa [← hx.eq, ← hy.eq]

lemma Sees.from_clear
    {x : Badge F X s} {y : Badge F Y s} {Z}
    {f : X ≅ Y} (h : Agrees x y)
    (k : SpanKey.mk f = SpanKey.mk (Iso.refl Z)) :
    x.Sees y f.hom (𝟙 _) := by
  cases k
  rw [← h.eq]
  exact x.sees_id

variable {Q' : Type 1} [Category.{0} Q'] [Preadditive Q']
lemma keys
    (a : P ⥤ Q) (b : Q ⥤ U) (c : P ⥤ Q') (d : Q' ⥤ U)
    [a.Additive] [b.Additive] [c.Additive] [d.Additive]
    (e : a ⋙ b = c ⋙ d) (k : SpanKey (Obj P)) :
    (k.map (Obj.change a)).map (Obj.change b) =
      (k.map (Obj.change c)).map (Obj.change d) := by
  change k.map (Obj.change (a ⋙ b)) = k.map (Obj.change (c ⋙ d))
  congr 2

end Badge

variable {α β I : Type} {R : Realization} [R.World]
  {b : Budget α} {B : α → AxBlock ℝ I}

/-- Badge for an ordinary scanner. -/
abbrev Insignia := Badge (House.discern R b B)

abbrev echo (R : Realization) [R.World] (b : Budget α) (B : α → AxBlock ℝ I) :=
  (horizon R).scrub b B

namespace Badge

lemma agrees_release
    {X : Obj (Shed R b B)} {s} (x : Tag X s) (q : β → α) :
    Agrees (x.releaseTag.pull q) (x.pull q).releaseTag :=
  ⟨rfl, keys (booth R b B).relax (pullF q .rfl) (pullF q .rfl)
    (booth R (b.comp q) (fun i => B (q i))).relax rfl x.key⟩

variable {a : Obj (House R b B)} {s}
    {d : Budget β} (q : β → α) (le : (b.comp q).Le d)
    (u : Insignia a s)

abbrev loose : LooseTag a ((echo R b B).obj s) :=
  u.push ((dawn R).square b B)

@[instance_reducible]
def redo :
    Insignia ((Obj.change (House.pull B q le)).obj a) ((Seen.pull d q).obj s) :=
  ⟨⟨(House.pull B q le).obj u.test.rep, (Seen.pull d q).mapIso u.test.iso⟩,
    (Obj.change (House.pull B q le)).mapIso u.iso⟩

lemma agrees_loose :
    Agrees (u.loose.pullCore q le) (u.redo q le).loose :=
  ⟨rfl, keys (step R b B) (pullF q le) (House.pull B q le)
    (step R d (fun i => B (q i))) rfl u.key⟩

end Badge

lemma Joined.pull {a : Obj (House R b.loose B)} {s}
    {p : Ward (booth R b B) a} {u : Insignia a s} {x : Tag p.rep ((echo R b.loose B).obj s)}
    (h : Joined p x u.loose) (q : β → α) :
    Joined (p.pull q) (x.pull q) (u.redo q .rfl).loose :=
  (Badge.Sees.pull q h).agrees (x.agrees_release q)
    (u.agrees_loose q .rfl) (p.pull_routed q).key.symm

lemma joined_premium {a : Obj (House R b B)} {s} (u : Insignia a s) :
    Joined (premium R b B a) u.loose (u.redo id b.linLe_loose.le).loose :=
  Badge.Sees.from_clear (u.agrees_loose ..) (premium_clear R b B a true).key

end BSD.P5.Windfall.Restore
end

/-!
# Stamping a represented rig

Turns the Dawn tint into a badge; handles the pull compatibility including on
reindexing into a larger budget (for transferring marker comparisons).
-/

@[expose] public noncomputable section

namespace BSD.P5.Windfall.Restore

open P2 P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

variable {α β I : Type} {R : Realization} [R.World]
  {b : Budget α} {B : α → AxBlock ℝ I}

section

variable {X Y : Seen R b B} {u : Rig (saw R b B) X} {v : Rig (saw R b B) Y}

abbrev sign (h : u.Represented) : Insignia u.rep X := Badge.extract h

abbrev stamp (h : u.Represented) : LooseTag u.rep ((echo R b B).obj X) :=
  (sign h).loose

lemma stamp_sees (h : u.Represented) (k : v.Represented)
    {f g} (e : u.ap v f = g) :
    (stamp h).Sees (stamp k)
      ((Obj.change (step R b B)).map f) ((echo R b B).map g) :=
  ((Badge.fits_extract h).sees (Badge.fits_extract k) e).push _

lemma stamp_lsm (h : u.Represented) (k : v.Represented)
    {f} (l : u.LSM v f) :
    (stamp h).test.LSM (stamp k).test ((echo R b B).map f) :=
  (dawn R).tint_lsm h k l

lemma stamp_lIso (h : u.Represented) (k : v.Represented)
    {i} (l : u.LIso v i) :
    (stamp h).test.LIso (stamp k).test ((echo R b B).mapIso i) :=
  ⟨(dawn R).tint_lift h k l.hom, (dawn R).tint_lift k h l.inv⟩

variable {d : Budget β} (q : β → α) (le : (b.comp q).Le d)

private lemma fits (h : u.Represented) :
    Badge.Fits (u.pull q le) ((sign h).redo q le) := rfl

lemma stamp_sees_reindex (h : u.Represented)
    {z : Rig (saw R d (fun i => B (q i))) ((Seen.pull d q).obj X)} (k : z.Represented)
    {f} (e : (u.pull q le).ap z f = 𝟙 _) :
    ((sign h).redo q le).loose.Sees (stamp k)
      ((Obj.change (step R d (fun i => B (q i)))).map f) (𝟙 _) :=
  (((fits q le h).sees (Badge.fits_extract k) e).push ((dawn R).square ..)).congr rfl
    ((echo R d (fun i => B (q i))).map_id _)

end

end BSD.P5.Windfall.Restore
end

end OAI.NumberTheory.BirchSwinnertonDyer
