module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Spot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.LagoonAct

/-!
# Testing by spies

At a fixed leg slice of any word, a spy projects the shallow window
to a scalar window, with some cost. It does this compatibly on all
slots moored in a list of axes, respecting all disk actions. We may
construct it from a spotlight, hence we have enough spies (even for
the detection modulo a family of disk scalars).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory Limits Surf
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}

abbrev atLeg (l : I → Leg) (t : SBase p I) : STw p I := LegTwist.slice l t

lemma atLeg_paid (l : I → Leg) {t u d : SBase p I} (h : t + d ≤ u) :
    atLeg l t + LegTwist.plain d ≤ atLeg l u :=
  ((LegTwist.slice l).add ..).ge.trans ((LegTwist.slice l).monotone h)

variable [Finite I] [LinearOrder I] (S : Sense R p I)
variable {ps qs : List (Cut (SBase p I))}
variable {rs : List (Cut (STw p I))}

/-- Testing shallow slots on the slice. -/
abbrev raft (X : Wrd I) (l : I → Leg) (ps : List (Cut (SBase p I))) :=
  (LegTwist.slice l).functor ⋙ S.slot X (shallow ps)

/-- Moored on a list. -/
def Harbor (is : List I) (ps : List (Cut (SBase p I))) :=
  ∀ i ∈ is, S.Moored (shallow ps) i

variable {is : List I} {X : Wrd I} {l : I → Leg} {i : I}

lemma Harbor.res {S : Sense R p I} (h : S.Harbor is ps) (k : S.Restr (shallow ps) (shallow qs)) :
    S.Harbor is qs := fun _ hi => (h _ hi).res k

abbrev deckAct (X) (m : S.Moored rs i) (a : Spume p S.n) :=
  (S.sky X).act i (m.live X) a

structure Spy (is : List I) (X : Wrd I) (l : I → Leg) where
  cost : SBase p I
  see ⦃ps : _⦄ (h : S.Harbor is ps) : Sat (S.raft X l ps) (S.pond ps) cost
  restrict ⦃ps qs : _⦄ (h : S.Harbor is ps) (k : S.Restr (shallow ps) (shallow qs)) ⦃s t⦄
      (st : s + cost ≤ t) :
    (S.res X k).app (atLeg l s) ≫ (see (h.res k)).app _ _ st =
      (see h).app _ _ st ≫ (QSlot.res _ _ _ k.pond).app t
  act ⦃ps : _⦄ ⦃i : _⦄ (h : S.Harbor is ps) (m : S.Moored (shallow ps) i) (a) ⦃s t⦄ (st : s + cost ≤ t) :
    (S.deckAct X m a).app (atLeg l s) ≫ (see h).app _ _ st =
      (see h).app _ _ st ≫ (S.pondAct i m.pond a).app t

variable {S}
abbrev Spy.watch (ψ : S.Spy is X l) (h : S.Harbor is ps) {s t} (st : s + ψ.cost ≤ t) :
    (S.slot X (shallow ps)).obj (atLeg l s) ⟶ (S.pond ps).obj t :=
  (ψ.see h).app s t st

@[reassoc] lemma Spy.res_watch (ψ : S.Spy is X l) (h : S.Harbor is ps)
    (k : S.Restr (shallow ps) (shallow qs)) {s t} (st : s + ψ.cost ≤ t) :
    (S.res X k).app (atLeg l s) ≫ ψ.watch (h.res k) st =
      ψ.watch h st ≫ (QSlot.res _ _ _ k.pond).app t :=
  ψ.restrict h k _

@[reassoc] lemma Spy.act_watch (ψ : S.Spy is X l) (h : S.Harbor is ps)
    (m : S.Moored (shallow ps) i) (a) {s t} (st : s + ψ.cost ≤ t) :
    (S.deckAct X m a).app (atLeg l s) ≫ ψ.watch h st =
      ψ.watch h st ≫ (S.pondAct i m.pond a).app t :=
  ψ.act h m a _

variable (S)

private lemma inv_swap {C : Type*} [Category* C] {A B A' B' D : C}
    {i : A ≅ A'} {j : B ≅ B'} {f : A ⟶ B} {g : A' ⟶ B'}
    (h : f ≫ j.hom = i.hom ≫ g) (z : B ⟶ D) :
    g ≫ j.inv ≫ z = i.inv ≫ f ≫ z := by
  rw [← cancel_epi i.hom, Iso.hom_inv_id_assoc, ← Category.assoc, ← h,
      Category.assoc, Iso.hom_inv_id_assoc]

def lagoonSpy (is) : S.Spy is 1 0 where
  cost := 0
  see {_} _ := Sat.ofNat (S.lagoon _).inv
  restrict {_ _} _ k {s _} _ := by
    rw [Sat.ofNat_app, Sat.ofNat_app, Category.assoc, NatTrans.naturality]
    exact inv_swap (res_lagoon k s) _
  act {_ _} _ m a {s _} _ := by
    rw [Sat.ofNat_app, Category.assoc, NatTrans.naturality]
    exact inv_swap (S.pondAct_lagoon m s a) _

lemma lagoonSpy_watch (h : S.Harbor is ps) (s) :
    (S.lagoonSpy is).watch h (add_zero s).le = (S.lagoonAt ps s).inv := by
  exact NatTrans.congr_app (Sat.nat_ofNat (S.lagoon _).inv) s

variable (X l)
abbrev hatch (ps) : QSlot (S.slice X l) ps ≅ S.raft X l ps :=
  QSlot.reindex _ _ (LegTwist.slice l)
abbrev hatchAt (ps s) :
    (QSlot (S.slice X l) ps).obj s ≅ (S.slot X (shallow ps)).obj (atLeg l s) :=
  (S.hatch X l ps).app s

variable {S}

lemma Restr.deck (k : S.Restr (shallow ps) (shallow qs)) :
    QSlot.Restr (S.slice X l) ps qs :=
  QSlot.Restr.reindex (LegTwist.slice l) (k X)

lemma Moored.deck (m : S.Moored (shallow ps) i) :
    QSlot.Live (S.slice X l) [S.unet.c i] ps :=
  QSlot.Live.reindex (LegTwist.slice l) (m.live X)

lemma Harbor.deck (h : S.Harbor is ps) :
    S.unet.Live is (S.slice X l) ps :=
  Net.live_iff.mpr fun _ hi => (h _ hi).deck X l

lemma Harbor.boat (h : S.Harbor is ps) : S.unet.Live is S.mat ps :=
  Net.live_iff.mpr fun _ hi => (h _ hi).pond

lemma hatch_res (k : S.Restr (shallow ps) (shallow qs)) (s) :
    (QSlot.res _ _ _ (k.deck X l)).app s ≫ (S.hatchAt X l qs s).hom =
      (S.hatchAt X l ps s).hom ≫ (S.res X k).app (atLeg l s) :=
  NatTrans.congr_app (QSlot.reindex_res (LegTwist.slice l) (k X)) s

@[reassoc] lemma hatch_act (m : S.Moored (shallow ps) i) (a s) :
    ((S.sliceSky X l).act i (m.deck X l) a).app s ≫ (S.hatchAt X l ps s).hom =
      (S.hatchAt X l ps s).hom ≫ (S.deckAct X m a).app (atLeg l s) :=
  Skylight.pull_hom_app (LegTwist.slice l) S.unet (S.sky X) i a (m.live X) s

variable (S)
def spotSpy (is) (b : X.ι) : S.Spy is X l where
  cost := (S.spot X l is).cost
  see {ps} h := ((S.spot X l is).out h.boat (h.deck X l) b).prepend (S.hatch X l ps).inv
  restrict {_ _} h k {s _} _ := by
    rw [Sat.prepend_app, Sat.prepend_app, Category.assoc]
    refine (inv_swap (hatch_res X l k s) _).trans ?_
    rw [← (S.spot X l is).descend_out h.boat (h.deck X l) k.pond (k.deck X l),
      Sat.res_descend]
    rfl
  act {_ _} h m a {s _} st := by
    rw [Sat.prepend_app, Category.assoc]
    refine (inv_swap (hatch_act X l m a s) _).trans ?_
    rw [← Sat.prepend_app, (S.spot X l is).act_out h.boat (h.deck X l) _ m.pond (m.deck X l)]
    rfl

variable {S X}

abbrev lookout (h : S.Harbor is ps) (b : X.ι) {s t}
    (st : s + (S.spot X l is).cost.val ≤ t) :
    (S.pond ps).obj s ⟶ (S.slot X (shallow ps)).obj (atLeg l t) :=
  ((S.spot X l is).back h.boat (h.deck X l) b).app s t st ≫ (S.hatchAt X l ps t).hom

@[reassoc] lemma act_lookout (h : S.Harbor is ps) (b : X.ι)
    (m : S.Moored (shallow ps) i) (a)
    {s t} (st : s + (S.spot X l is).cost.val ≤ t) :
    (S.pondAct i m.pond a).app s ≫ lookout l h b st =
      lookout l h b st ≫ (S.deckAct X m a).app (atLeg l t) := by
  unfold lookout
  rw [Category.assoc,← hatch_act,← Category.assoc,← Category.assoc]
  refine congrArg (· ≫ _) ?_
  exact congrArg (fun z => z.app _ _ st) ((S.spot X l is).act_back h.boat
    (h.deck X l) _ m.pond (m.deck X l) a b)

omit [Finite I] [LinearOrder I] in
lemma atLeg_mono : Monotone (atLeg l : SBase p I → _) := (LegTwist.slice l).monotone

lemma watch_lookout (h : S.Harbor is ps)
    {s t u} (st : s + (S.spot X l is).cost.val ≤ t) (tu : t + (S.spot X l is).cost.val ≤ u)
    (su : s ≤ u) :
    ∑ b, (S.spotSpy X l is b).watch h st ≫ lookout l h b tu =
      (S.slot X (shallow ps)).map (homOfLE (atLeg_mono l su)) := by
  rw [← cancel_epi (S.hatchAt X l ps s).hom, Preadditive.comp_sum]
  have w (b) : (S.hatchAt X l ps s).hom ≫ (S.spotSpy X l is b).watch h st =
      ((S.spot X l is).out h.boat (h.deck X l) b).app s t st :=
    (S.hatchAt X l ps s).hom_inv_id_assoc _
  simp only [lookout, ← Category.assoc,w]
  rw [← Preadditive.sum_comp, Spotlight.out_back_app]
  exact (S.hatch X l ps).hom.naturality _

@[reassoc] lemma res_deckAct (X) (k : S.Restr (shallow ps) rs)
    (m : S.Moored (shallow ps) i) (a) (t) :
    (S.res X k).app t ≫ (S.deckAct X (m.res k) a).app t =
      (S.deckAct X m a).app t ≫ (S.res X k).app t :=
  NatTrans.congr_app (TowerEnd.res_slot _ _ _ (m.live X) (k X)) t

variable {l} {A B : Chart I ⥤ Obj S.P} {s t : SBase p I}

/-- Test sink annihilating those disk values which already vanish
on the reducing slot. -/
def Sink (X : Wrd I) (k : S.Restr (shallow ps) rs) (σ : (S.pond ps).obj s ⟶ B) : Prop :=
  ∀ ⦃i : I⦄ (m : S.Moored (shallow ps) i) (a), S.deckAct X (m.res k) a = 0 →
      (S.pondAct i m.pond a).app s ≫ σ = 0

lemma sink_lookout (k : S.Restr (shallow ps) rs)
    (h : S.Harbor is ps) (b : X.ι) (st : s + (S.spot X l is).cost.val ≤ t) :
    Sink X k (lookout l h b st ≫ (S.res X k).app (atLeg l t)) := by
  intro i m a ha
  rw [← Category.assoc, act_lookout l h b m, Category.assoc, ← res_deckAct, ha]
  change _ ≫ _ ≫ 0 = 0
  rw [comp_zero, comp_zero]

/-- Regularity in spectator axes. -/
def ClearView (S : Sense R p I) (rs : List (Cut (STw p I))) (is : List I) :=
  ∀ X i, i ∉ is → QSlot.Reg (S.slot X rs) (S.net.c i)

lemma spy_zero (h : S.Harbor is ps) (k : S.Restr (shallow ps) rs) (hr : S.ClearView rs is)
    {z : A ⟶ (S.slot X (shallow ps)).obj (atLeg l s)}
    (hz : ∀ (ψ : S.Spy is X l) ⦃t⦄ (st : s + ψ.cost ≤ t) ⦃B⦄ (σ : (S.pond ps).obj t ⟶ B),
      Sink X k σ → z ≫ ψ.watch h st ≫ σ = 0) :
    z ≫ (S.res X k).app (atLeg l s) = 0 := by
  let c := (S.spot X l is).cost
  let t := s + c.val
  let u := t + c.val
  have su : s ≤ u := (le_add_of_nonneg_right c.2).trans (le_add_of_nonneg_right c.2)
  let F := (LegTwist.slice l).functor ⋙ S.slot X rs
  have rr : QSlot.Reg F c :=
    Spotlight.reg_cost _ _ (fun i hi => QSlot.Reg.reindex (LegTwist.slice l) (hr X i hi))
  have : Mono ((S.slot X rs).map (homOfLE (atLeg_mono l su))) :=
    (rr.add rr).mono_map (homOfLE su) (add_assoc ..).le
  rw [← cancel_mono ((S.slot X rs).map (homOfLE (atLeg_mono l su))), zero_comp,
    Category.assoc, ← NatTrans.naturality,
    ← watch_lookout l h (t := t) le_rfl le_rfl su,
    Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [Category.assoc]
  exact hz _ _ _ (sink_lookout ..)

lemma spy_ext (h : S.Harbor is ps) (k : S.Restr (shallow ps) rs) (hr : S.ClearView rs is)
    {z w : A ⟶ (S.slot X (shallow ps)).obj (atLeg l s)}
    (hz : ∀ (ψ : S.Spy is X l) ⦃t⦄ (st : s + ψ.cost ≤ t) ⦃B⦄ (σ : (S.pond ps).obj t ⟶ B),
      Sink X k σ → z ≫ ψ.watch h st ≫ σ = w ≫ ψ.watch h st ≫ σ) :
    z ≫ (S.res X k).app (atLeg l s) = w ≫ (S.res X k).app (atLeg l s) := by
  rw [← sub_eq_zero, ← Preadditive.sub_comp]
  refine spy_zero h k hr (fun ψ _ st _ σ hσ => ?_)
  rw [Preadditive.sub_comp,hz ψ st σ hσ,sub_self]

lemma spy_detect (h : S.Harbor is ps) (hr : S.ClearView (shallow ps) is)
    {z w : A ⟶ (S.slot X (shallow ps)).obj (atLeg l s)}
    (hz : ∀ (ψ : S.Spy is X l) ⦃t⦄ (st : s + ψ.cost ≤ t),
      z ≫ ψ.watch h st = w ≫ ψ.watch h st) : z = w := by
  have hw := spy_ext h (S.restr_self _) hr (z := z) (w := w) (fun ψ _ st _ _ _ => by
    rw [← Category.assoc,hz,Category.assoc])
  simpa [S.res_self] using hw

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
