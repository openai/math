module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Arms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelEcho

/-!
# Wings starting from the ordinary trails

We have functors to Dias:

* `mist`: from seen objects over j.B,
* `ferry`: from seen objects over j.A; includes tensoring by the spare.

Here we recast wing data as maps between the corresponding images of
the ordinary trails; this is a definitional change on objects and maps.
For rigging we move to using the catalog at ordinary (non-bumped)
plots. Thus for instance a marker of the factoring object can be treated
as "old rig sent by ferry" (including rigging).

We focus on wires and singly-marked spots at the insertion axis.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 Log SharedCat Short Factor _root_.CategoryTheory CategoryTheory ShelfSpot

universe u v w h

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞}
    {α β I : Type} {b : Budget α} [Finite I] [LinearOrder I]
    {S : Drapery.{u,v,w,h} R} (C : Catalog R M n) (j : Job R M n b I S)
    {D E : OTb b I}

section
omit [Finite I] [LinearOrder I]

@[instance_reducible] def Horizon.mist (H : Horizon R) (b : Budget α) (A : α → AxBlock ℝ I) :
    Seen R b A ⥤ H.Dias b :=
  Seen.pull b.bump Prod.fst ⋙ H.haze b (A ∘ Prod.fst)

section
variable (H : Horizon R) (b : Budget α) (A : α → AxBlock ℝ I)
open CategoryTheory.Limits

instance : PreservesFiniteLimits (H.mist b A) :=
  inferInstanceAs (PreservesFiniteLimits (H.scrub b A ⋙ H.size.echo b))
instance : PreservesFiniteColimits (H.mist b A) :=
  inferInstanceAs (PreservesFiniteColimits (H.scrub b A ⋙ H.size.echo b))
instance : (H.mist b A).Additive := Functor.additive_of_preserves_binary_products _
end

namespace Rig

abbrev rise {B : α → AxBlock ℝ I} {X : Seen R b B} (z : Rig (saw R b B) X) :=
  z.pull Prod.fst b.linLe_bump.le

lemma LIso.same_hazy {B : α × ℕ → AxBlock ℝ I} {X : Seen R b.bump B}
    {u v : Rig (saw R b.bump B) X} (h : u.Same v) :
    (S.hazy u).Same (S.hazy v) :=
  (S.lIso h).congr ((S.haze b B).map_id _)

end Rig

variable {j} {v : Sail j} (r : v.Coat)

namespace Factor.Sail
variable (v)

abbrev boat : Seen R b j.A ⥤ Seen R b.bump j.bump.B :=
  Seen.pull b.bump Prod.fst ⋙ (Seen.tensor j.bump.fork).left v.piece

abbrev ferry : Seen R b j.A ⥤ S.Dias b :=
  v.boat ⋙ S.haze b j.bump.B

end Factor.Sail

namespace Rig

variable {X Y : Seen R b j.A}

abbrev boat (z : Rig (saw R b j.A) X) (r : v.Coat) :
    Rig (saw R b.bump j.bump.B) (v.boat.obj X) :=
  r.tensor (tensorSquare j.bump.fork) z.rise

abbrev ferry (z : Rig (saw R b j.A) X) (r : v.Coat) :
    Rig j.via (v.ferry.obj X) :=
  S.hazy (boat z r)

variable {x : Rig (saw R b j.A) X} {y : Rig (saw R b j.A) Y}
    {f : X ⟶ Y}

lemma Lift.boat (h : x.Lift y f) :
    (x.boat r).Lift (y.boat r) (v.boat.map f) :=
  r.lift_id.tensor (tensorSquare j.bump.fork) (h.pull Prod.fst b.linLe_bump.le)

lemma Represented.boat (h : x.Represented) (hr : r.Represented) :
    (x.boat r).Represented :=
  hr.tensor (tensorSquare j.bump.fork) (h.pull Prod.fst b.linLe_bump.le)

end Rig

end

namespace Factor

namespace Job

/-- P-trail in Dias. -/
def pq : Trail (ShelfSpot b I) (S.Dias b) :=
  j.p.map (S.mist b j.B)

/-- P-marker rig in Dias. -/
abbrev pqm (D s) : Rig j.via (j.pq (mark j.x D s)) :=
  S.hazy (j.pm C D s).rise

abbrev ow (D) : Rig (saw R b j.A) (j.o (wire D)) :=
  j.oldRig C _ Panel.safe_nil

abbrev om (D s) : Rig (saw R b j.A) (j.o (mark j.x D s)) :=
  j.oldRig C _ (mark_safe _ _ _)

end Job

variable {j}

namespace Sail
variable (v : Sail j) (r : v.Coat)

/-- Factoring W-trail in Dias. -/
def wq : Trail (ShelfSpot b I) (S.Dias b) :=
  j.o.map v.ferry

/-- W-marker rig. -/
abbrev wm (D s) : Rig j.via (v.wq (mark j.x D s)) :=
  (j.om C D s).ferry r

end Sail

namespace Wing

variable {v : Sail j} (u : Wing v)

-- Internal bundle to do a single definitional transfer along the
-- (definitional) equality of trails.
structure Draft (P W : Trail (ShelfSpot b I) (S.Dias b)) where
  f {D₀} (h : j.Wide D₀) : P (wire D₀) ⟶ W (wire D₀)
  g {D₀} (h : j.Wide D₀) : W (wire D₀) ⟶ P (wire (j.up D₀))
  fg {D₀} (h : j.Wide D₀) : f h ≫ g h = P.hop (wi (j.le_up D₀))
  nf {D₀ E₀} (h : j.Wide D₀) (k : j.Wide E₀) (l : D₀ ≤ E₀) :
    P.hop (wi l) ≫ f k = f h ≫ W.hop (wi l)
  ng {D₀ E₀} (h : j.Wide D₀) (k : j.Wide E₀) (l : D₀ ≤ E₀) :
    W.hop (wi l) ≫ g k = g h ≫ P.hop (wi (j.up_mono l))
  p (C : Catalog R M n) (D₀ s) : Rig j.via (P (mark j.x D₀ s))
  w (C : Catalog R M n) (r : v.Coat) (D₀ s) : Rig j.via (W (mark j.x D₀ s))
  rf {C : Catalog R M n} {r D₀} {h : j.Wide D₀} {s} (k : u.Ready C r h s) :
    (p C D₀ s).Reads (w C r D₀ s) (P.hop (rd ..)) (f h ≫ W.hop (rd ..))
  rg {C : Catalog R M n} {r D₀} {h : j.Wide D₀} {s} (k : u.Ready C r h s) :
    (w C r D₀ s).Reads (p C (j.up D₀) s) (W.hop (rd ..)) (g h ≫ P.hop (rd ..))

def draftQ : u.Draft j.pQ v.wQ :=
  ⟨u.F, u.G, u.shift, u.natF, u.natG, (fun C => j.pmQ C), (fun C => v.wmQ C),
    Ready.readF, Ready.readG⟩

def draft : u.Draft j.pq v.wq :=
  u.draftQ

def f (h : j.Wide D) : j.pq (wire D) ⟶ v.wq (wire D) :=
  u.draft.f h

def g (h : j.Wide D) : v.wq (wire D) ⟶ j.pq (wire (j.up D)) :=
  u.draft.g h

@[reassoc]
lemma fg (h : j.Wide D) :
    u.f h ≫ u.g h = j.pq.hop (wi (j.le_up D)) :=
  u.draft.fg h

@[reassoc]
lemma nat_f (h : j.Wide D) (k : j.Wide E) (l : D ≤ E) :
    j.pq.hop (wi l) ≫ u.f k = u.f h ≫ v.wq.hop (wi l) :=
  u.draft.nf h k l

@[reassoc]
lemma nat_g (h : j.Wide D) (k : j.Wide E) (l : D ≤ E) :
    v.wq.hop (wi l) ≫ u.g k = u.g h ≫ j.pq.hop (wi (j.up_mono l)) :=
  u.draft.ng h k l

structure Pass (r : v.Coat) (h : j.Wide D) (s) : Prop where
  f : (j.pqm C D s).Reads (v.wm C r D s)
    (j.pq.hop (rd ..)) (u.f h ≫ v.wq.hop (rd ..))
  g : (v.wm C r D s).Reads (j.pqm C (j.up D) s)
    (v.wq.hop (rd ..)) (u.g h ≫ j.pq.hop (rd ..))

end Wing

variable {c : Budget β} (q : β → α) (le : (b.comp q).LinLe c)

/-- Reindex duration. -/
def retime (s : Cut (Ctrl b.u ℝ)) : Cut (Ctrl c.u ℝ) :=
  ⟨Ctrl.reindex q le.lin s.val, fun i => s.2 (q i)⟩

namespace Job
variable (j) (D : OTb b I) (s : Cut (Ctrl b.u ℝ))

lemma pm_pull :
    ((j.pm C D s).pull q le.le).Same
      ((j.reindex q le).pm C (D.reindex q le.lin) (retime q le s)) :=
  C.lIso_wash_pull q le ((mark_safe j.x D s).slot C j.ok₀)
    ((Panel.safe_one _).slot C (j.ok₀.reindex q le)) D
    (mark_openOn R j.B j.x D s) j.pop

lemma old_pull (z : ShelfSpot b I) (h : z.panel.Safe)
    (k : (ShelfSpot.reindex q le z).panel.Safe) :
    ((j.oldRig C z h).pull q le.le).Same
      ((j.reindex q le).oldRig C _ k) :=
  without_expected_type C.lIso_seat_pull q le (h.slot C j.okA)
    (k.slot C (j.okA.reindex q le)) (z.twist + j.Δ.val)

lemma ow_pull :
    ((j.ow C D).pull q le.le).Same
      ((j.reindex q le).ow C (D.reindex q le.lin)) :=
  without_expected_type j.old_pull C q le (wire D) Panel.safe_nil Panel.safe_nil

lemma om_pull :
    ((j.om C D s).pull q le.le).Same
      ((j.reindex q le).om C (D.reindex q le.lin) (retime q le s)) :=
  without_expected_type j.old_pull C q le (mark j.x D s) (mark_safe _ _ _) (Panel.safe_one _)

end Job

variable {v : Sail j} (r : v.Coat)

namespace Wing

variable (u : Wing v)

private lemma same₁ (s) : (j.pqm C D s).Same (u.draft.p C D s) :=
  (j.pm_pull C Prod.fst b.linLe_bump D s).same_hazy (S := S)

private lemma same₂ (s) : (v.wm C r D s).Same (u.draft.w C r D s) :=
  without_expected_type ((r.lIso_refl.tensor (tensorSquare j.bump.fork)
      (j.om_pull C Prod.fst b.linLe_bump D s)).congr (j := .refl _)
        (by simp)).same_hazy (S := S)

variable {C r u}

lemma Ready.pass {h : j.Wide D} {s} (k : u.Ready C r h s) :
    u.Pass C r h s :=
  ⟨(u.draft.rf k).replace (u.same₁ C s).symm (u.same₂ C r s).symm,
   (u.draft.rg k).replace (u.same₂ C r s).symm (u.same₁ C s).symm⟩

end Wing
end Factor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
