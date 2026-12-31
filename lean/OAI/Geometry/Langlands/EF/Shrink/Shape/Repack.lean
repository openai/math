module

public import OAI.Geometry.Langlands.EF.Shrink.Clump
public import OAI.Geometry.Langlands.EF.Shrink.Export

/-!
# Repacking via clumps
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Shape.Repack
open Basket

variable {d k : ℕ}

/-- One event per arc and clump at its common depth. -/
theorem kept_here (d k : ℕ) :
    ((arc d k).prod (Copies k)).Here
      (fun G p => cut (common G p.1).val p.2 = p.2) :=
  (((common_here d k).comp ((arc d k).reach_fst (Copies k))).pair
    ((arc d k).here_snd _)).map fun p => cut p.1.val p.2 = p.2

abbrev carriers (d k : ℕ) := ((arc d k).prod (Copies k)).sub (kept_here d k)

theorem interval_here (d k : ℕ) :
    (carriers d k).Here (fun G t => common G t.val.1) :=
  ((common_here d k).comp ((arc d k).reach_fst (Copies k))).comp
    (((arc d k).prod (Copies k)).reach_sub_val (kept_here d k))

abbrev events (d k : ℕ) := (carriers d k).tag (interval_here d k)

/-- Bundle a clump of copies together. -/
abbrev tile (a : ℕ) (c : Copies k) : Tile where
  Node := Bool
  Dem := {w : Copies k // cut a w = cut a c}
  Sup := Unit
  nonemptyDem := ⟨c, rfl⟩
  dport _ x := x
  sport _ x := x
  keep _ _ := true
  ex_keep _ := ⟨false, rfl⟩
  linked := by
    rintro f h (_|_) (_|_)
    · exact rfl
    · exact h ()
    · exact (h ()).symm
    · exact rfl

abbrev pat (d k : ℕ) : Pattern d k where
  events := events d k
  tile i := tile i.2.val i.1.2

variable (G : Base d k)

def assign (e : (pat d k).Dem G) : G.OldArc :=
  G.copy e.1.val.1 e.2.val

theorem reach_assign (d k : ℕ) :
    (pat d k).demands.Reach (oldArc d k) assign :=
  .rooted _ _ (fun _ _ => rfl)
    ((pat d k).demands.here_key.map fun i => (i.2.val, i.1.1.1))

theorem assign_bijective : Function.Bijective (assign G) := by
  constructor
  · rintro ⟨t,w⟩ ⟨u,z⟩ h
    have hp : t.val.1 = u.val.1 := congrArg G.base h
    have hw : w.val = z.val := congrArg (fun e : G.OldArc => e.1.2) h
    have : t = u := by
      apply Subtype.ext
      refine Prod.ext hp ?_
      calc
        t.val.2 = cut (common G t.val.1).val w.val := (w.property.trans t.property).symm
        _ = cut (common G u.val.1).val z.val := by rw [hw, hp]
        _ = u.val.2 := z.property.trans u.property
    subst u
    rw [Subtype.ext hw]
  · intro e
    let t : (events d k).Obj G :=
      ⟨(G.base e, cut (common G (G.base e)).val e.1.2), cut_cut ..⟩
    exact ⟨⟨t, ⟨e.1.2, (cut_cut ..).symm⟩⟩, rfl⟩

/-! ## Endpoint placement -/

/-- For either end, refer to base slot and copy offset there. -/
def endpoint (side : Bool) : Equiv.Perm G.Arc :=
  if side then G.rot else Equiv.refl _

def offset (side : Bool) (p : G.Arc) : Copies k :=
  if side then G.mask p else 0

def siteAt (side : Bool) (p : G.Arc) (c : Copies k) : (sites d k).Obj G :=
  send G ((endpoint G side p).1, c + offset G side p)

theorem srcAt (p : G.Arc) (c : Copies k) :
    siteAt G false p c = send G (G.copy p c).1 := by
  change send G (p.1,c + 0) = _
  rw [add_zero]
  rfl

theorem dstAt (p : G.Arc) (c : Copies k) :
    siteAt G true p c = send G (G.oldRot (G.copy p c)).1 :=
  rfl

theorem same_site (side : Bool) (p : G.Arc) (c c' : Copies k) :
    siteAt G side p c = siteAt G side p c' ↔
      cut (depth G (endpoint G side p).1) c = cut (depth G (endpoint G side p).1) c' := by
  rw [siteAt, siteAt, send_eq, cut_add, cut_add, add_left_inj]

def place (x : (pat d k).Node G) : (sites d k).Obj G :=
  siteAt G x.2 x.1.val.1 x.1.val.2

theorem reach_place (d k : ℕ) :
    (pat d k).nodes.Reach (sites d k) place := by
  have hk := (pat d k).nodes.here_key
  have h : (pat d k).nodes.Reach (oldArc d k)
      (fun G x => G.copy x.1.val.1 x.1.val.2) :=
    .rooted _ _ (fun _ _ => rfl) (hk.map (fun i => (i.1.1.2,i.1.1.1)))
  have hs := (reach_send d k).comp ((old d k).reach_fst (Fin d))
  refine (Reach.ite (hk.map (fun i => (i.2 : Bool) = false))
    (hs.comp h) (hs.comp ((reach_oldRot d k).comp h))).congr ?_
  rintro G ⟨t,_ | _⟩
  · exact (srcAt G ..).symm
  · exact (dstAt G ..).symm

theorem places (side : Bool) (e : (pat d k).Dem G) :
    place G ((pat d k).dport e side) =
      siteAt G side e.1.val.1 e.2.val := by
  refine (same_site G side e.1.val.1 e.1.val.2 e.2.val).mpr
    (cut_eq_of_le ?_ e.2.property.symm)
  cases side
  · exact common_src G _
  · exact common_dst G _

def layout (d k : ℕ) : (pat d k).Layout (sites d k) where
  send _ := send
  place _ := place
  key_bound := (card_copies _).le
  internal := by rintro _ _ _ ⟨⟩
  reach_send _ := reach_send d k
  reach_place _ := reach_place d k

/-- At a fixed end and output site, the slot identifies the base arc,
and then one bit suffices to disambiguate event clumps. -/
def code (side : Bool) (t : (events d k).Obj G) : Fin d × ZMod 2 :=
  ((endpoint G side t.val.1).2, bit (common G t.val.1).val t.val.2)

theorem unique (side : Bool) (t u : (events d k).Obj G)
    (h : siteAt G side t.val.1 t.val.2 = siteAt G side u.val.1 u.val.2)
    (hc : code G side t = code G side u) : t = u := by
  rcases t with ⟨⟨p,c⟩, ht⟩
  rcases u with ⟨⟨q,c'⟩, hu⟩
  obtain ⟨hslot,hbit⟩ := Prod.mk.inj hc
  have hp : p = q := (endpoint G side).injective <|
    Prod.ext (congrArg (sites d k).root h) hslot
  subst q
  have le : depth G (endpoint G side p).1 ≤ (common G p).val + 1 := by
    cases side
    · exact (le_common G _).1
    · exact (le_common G _).2
  have eq := cut_step le ((same_site G side p c c').mp h) hbit
  exact Subtype.ext (Prod.ext rfl (ht.symm.trans (eq.trans hu)))

theorem degree (b side : Bool) (y : (sites d k).Obj G) :
    ((pat d k).kept b).size (sites d k) ((layout d k).endpt b side) G y ≤ d * 2 := by
  rw [show d * 2 = Nat.card (Fin d × ZMod 2) by simp [Nat.card_eq_fintype_card, ZMod.card]]
  apply Nat.card_le_card_of_injective (fun x => code G side x.val.1)
  rintro ⟨⟨t,i⟩, ht⟩ ⟨⟨u,j⟩, hu⟩ hc
  have := unique G side t u (ht.trans hu.symm) hc
  subst u
  cases show i = j from Subtype.ext (Subsingleton.elim (α := Unit) _ _)
  rfl

theorem fits (n : ℕ) (hn : d * 4 ≤ n) : (layout d k).Fits n := by
  intro b
  refine Basket.Export.total ((layout d k).reach_endpt b _) ((layout d k).reach_endpt b _)
    (fun G y => (Nat.add_le_add (degree G b false y) (degree G b true y)).trans ?_)
  omega

def rule (d k n : ℕ) (hn : d * 4 ≤ n) : Shape d k n 1 :=
  (layout d k).single (fits n hn)
    (fun G => Equiv.ofBijective (assign G) (assign_bijective G))
    (reach_assign d k)
    (fun _ G e => (places G false e).trans (srcAt ..))
    (fun _ G e => (places G true e).trans (dstAt ..))

theorem single_if_marked (t : (events d k).Obj G) (h : G.mark t.val.1.1 = true) :
    Subsingleton ((pat d k).kind t).Dem := by
  have hz : (common G t.val.1).val = 0 :=
    Nat.eq_zero_of_le_zero ((common_src G _).trans_eq (depth_zero G _ h))
  constructor
  intro i j
  apply Subtype.ext
  have he : cut (common G t.val.1).val i.val = cut (common G t.val.1).val j.val :=
    i.property.trans j.property.symm
  simpa only [hz, cut_zero_depth] using he

theorem repacking (d k n : ℕ) (hn : d * 4 ≤ n) : (rule d k n hn).Repacking where
  segments := rfl
  bundle _ := {
    single := inferInstanceAs (Subsingleton Unit)
    parallel := fun _ _ _ => rfl
    retain := fun _ _ => rfl }
  bound := ⟨_, few_sites⟩
  along G t := ⟨t.val.1, (fun _ => rfl), single_if_marked G t⟩

theorem exists_repack (n k : ℕ) :
    ∃ S : Shape (2 ^ n) k (2 ^ (3 + n)) 1, S.Repacking :=
  ⟨_, repacking _ _ _ (by rw [pow_add]; omega)⟩

end Shape.Repack

end OAI.Geometry.Langlands.EF.Shrink
