module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Leg
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Channel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Strip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Contact

/-!
# Thin and thick leg rules via spies

Reduce to the slot imposing just the constituents of the geometry test:
leg pair (thick) or leg + seam (thin). Here we have oscillator regularity
in the spectator axes, so it suffices to test the would-be vanishing on
a looser shallow (exponent-bounded) window, via spies, modulo disk scalars.
The xi scalars are among those we can mod out.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 SharedCat Surf Patch _root_.CategoryTheory CategoryTheory Limits LegTwist
open scoped SharedCat.Cut

/-- Joint image test. -/
private lemma drowned {C T : Type} [Preorder C] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {P : Type*} [Category* P] [Preadditive P] {F : T ⥤ C ⥤ Obj P} {x y : F ⟶ F} {a : Cut T}
    (h : ∀ r v, ∃ vx vy, (test F (Obj.eval r)).shift a v =
      testNat x (Obj.eval r) vx + testNat y (Obj.eval r) vy)
    {B : C ⥤ Obj P} {t} {σ : F.obj t ⟶ B} (hx : x.app t ≫ σ = 0) (hy : y.app t ≫ σ = 0) :
    QSlot.inc F a t ≫ σ = 0 := by
  ext i : 2
  refine (eq_zero_iff_eval _).mpr fun r => ?_
  rw [NatTrans.comp_app,CategoryTheory.Functor.map_comp]
  ext v
  obtain ⟨v,rfl⟩ := testRead_surjective F (Obj.eval r) _ _ v
  obtain ⟨vx,vy,e⟩ := h r v
  change (Obj.eval r).map (σ.app i)
    ((Obj.eval r).map ((QSlot.inc F a t).app i) (testRead F (Obj.eval r) _ _ v)) = 0
  unfold QSlot.inc
  rw [← testRead_shift a v (sub_add_cancel t _),e]
  simp only [map_add, testRead_nat, ← ConcreteCategory.comp_apply,
    ← CategoryTheory.Functor.map_comp, ← NatTrans.comp_app, hx, hy]
  simp

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] {S : Sense R p I}
variable {ps : List (Cut (SBase p I))} {rs : List (Cut (STw p I))}
variable {i j : I} {L : Cut Leg} {X : Wrd I}

lemma clearView_leg_pair (S : Sense R p I) (ne : i ≠ j) (L N : Cut Leg) :
    S.ClearView [legCut i L, legCut j N] [i,j] :=
  S.clearView_holds (holds_pair ne (.leg _ rfl) (.leg _ rfl)) (fun _ => id)

lemma killed_leg_iff (m : S.Moored rs i) :
    S.Killed rs (legCut i L) ↔ ∀ X, S.deckAct X m (Leg.xiA p S.n L) = 0 :=
  forall_congr' fun X => (S.xi_duration_slot X i L (m.live X)).killed_iff

lemma Sink.xi {s} {B : Chart I ⥤ Obj S.P} {σ : (S.pond ps).obj s ⟶ B}
    {k : S.Restr (shallow ps) rs} (h : Sink X k σ)
    (m : S.Moored (shallow ps) i) (hi : S.Killed rs (legCut i L)) :
    (S.pondAct i m.pond (Leg.xiA p S.n L)).app s ≫ σ = 0 :=
  h m _ ((killed_leg_iff (m.res k)).mp hi X)

variable {is : List I}

lemma killed_plain_via_spy (m : S.Harbor is ps) (k : S.Restr (shallow ps) rs)
    (hr : S.ClearView rs is) {a : Cut (SBase p I)}
    (h : ∀ X t B (σ : (S.pond ps).obj t ⟶ B),
      Sink X k σ → QSlot.inc (S.pond ps) a t ≫ σ = 0) :
    S.Killed rs (STw.plainCut a) := by
  intro X y
  suffices H : ∀ l s, (S.slot X rs).map
      (homOfLE (atLeg_mono l (sub_le_self s a.2))) = 0 by
    have he : atLeg y.leg (y.twist - a.val) = y - (STw.plainCut a).val :=
      (LegTwist.slice y.leg).sub ..
    have hx (z : STw p I) (hz : z = atLeg y.leg (y.twist - a.val)) (zy : z ≤ y) :
        (S.slot X rs).map (homOfLE zy) = 0 := by subst z; exact H y.leg y.twist
    exact hx _ he.symm _
  intro l s
  rw [← cancel_epi ((S.res X k).app (atLeg l (s - a.val))), comp_zero, ← NatTrans.naturality]
  refine spy_zero m k hr (fun ψ t st B σ hσ => ?_)
  have sl : s - a.val + ψ.cost ≤ t - a.val := by rw [sub_add_eq_add_sub]; gcongr
  refine ((ψ.see m).pre_assoc (homOfLE (sub_le_self s a.2)) st σ).trans ?_
  rw [← Sat.post _ sl (homOfLE (sub_le_self t a.2)), Category.assoc]
  exact (congrArg (_ ≫ ·) (h X t B σ hσ)).trans comp_zero

lemma vanish_via_spy (m : S.Harbor is ps) (k : S.Restr (shallow ps) rs)
    (hr : S.ClearView rs is) (mj : S.Moored (shallow ps) j) {a : Spume p S.n}
    (h : ∀ t B (σ : (S.pond ps).obj t ⟶ B),
      Sink X k σ → (S.pondAct j mj.pond a).app t ≫ σ = 0) :
    S.deckAct X (mj.res k) a = 0 := by
  suffices H : ∀ l s, (S.deckAct X (mj.res k) a).app (atLeg l s) = 0 from
    NatTrans.ext (funext fun y => H y.leg y.twist)
  intro l s
  rw [← cancel_epi ((S.res X k).app (atLeg l s)), comp_zero,res_deckAct X k mj]
  refine spy_zero m k hr (fun ψ t st B σ hσ => ?_)
  rw [ψ.act_watch_assoc m mj,h t B σ hσ,comp_zero]

lemma harbor_pair (mi : S.Moored rs i) (mj : S.Moored rs j) :
    ∃ ps, S.Harbor [i,j] ps ∧ S.Restr (shallow ps) rs := by
  obtain ⟨m,hi⟩ := mi
  obtain ⟨n,hj⟩ := mj
  refine ⟨[expPin p i m,expPin p j n], ?_, ?_⟩
  · intro k hk; simp at hk; rcases hk with rfl|rfl
    · exact ⟨m,S.killed List.mem_cons_self⟩
    · exact ⟨n,S.killed (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · exact S.restr_cons.mpr ⟨hi,S.restr_cons.mpr ⟨hj,S.restr_nil _⟩⟩

lemma Sink.xi_val {s} {B : Chart I ⥤ Obj S.P} {σ : (S.pond ps).obj s ⟶ B}
    {k : S.Restr (shallow ps) rs} (h : Sink X k σ)
    (m : S.Moored (shallow ps) i) (hi : S.Killed rs (legCut i L))
    {l} (hl : L.val = l) :
    (S.pondAct i m.pond (Leg.xiA p S.n l)).app s ≫ σ = 0 := by
  subst l; exact h.xi m hi

namespace Impl
variable {a b c d : ℝ} {m n : ℕ} {E : Cut Seam}

lemma killed_thick (ne : i ≠ j)
    {hab : a ≤ b} {hcd : c ≤ d} (h : Leg.Thick E a b c d m n)
    (hi : S.Killed rs (legCut i (m • Leg.strip hab)))
    (hj : S.Killed rs (legCut j (n • Leg.strip hcd))) :
    S.Killed rs (edgeCut i j E) := by
  let L := m • Leg.strip hab
  let N := n • Leg.strip hcd
  let qs : List (Cut (STw p I)) := [legCut i L, legCut j N]
  have left : S.Killed qs (legCut i L) := S.killed List.mem_cons_self
  have right : S.Killed qs (legCut j N) := S.killed (by simp [qs])
  obtain ⟨ps,hb,k⟩ := harbor_pair (rs := qs)
    ((S.moored_leg i L).res (by simp [left])) ((S.moored_leg j N).res (by simp [right]))
  have li := hb i List.mem_cons_self
  have rj := hb j (by simp)
  suffices hk : S.Killed qs (STw.plainCut (seamCut i j E)) from
    hk.res (by simp [qs,L,N,hi,hj])
  refine killed_plain_via_spy hb k (S.clearView_leg_pair ne L N)
    (fun X t B σ hσ => ?_)
  refine drowned (x := S.pondAct i li.pond (Leg.xiA p S.n (m • Leg.band a b)))
    (y := S.pondAct j rj.pond (Leg.xiA p S.n (n • Leg.band c d))) ?_
    (hσ.xi_val li left rfl) (hσ.xi_val rj right rfl)
  intro r
  exact thick ne li.pond rj.pond hab hcd h (Obj.eval r)

lemma kill_thin_via (c : S.Channel i j E ps) (k : S.Restr (shallow ps) rs)
    (hr : S.ClearView rs [i,j]) {L N : Cut Leg} {l l'}
    (hi : S.Killed rs (legCut i L)) (hl : L.val = l) (hn : N.val = l')
    (hd : S.pondAct i c.left.pond (Leg.xiA p S.n l) ∣
      S.pondAct j c.right.pond (Leg.xiA p S.n l')) :
    S.Killed rs (legCut j N) := by
  subst l l'
  obtain ⟨f,hf⟩ := hd
  refine (killed_leg_iff (c.right.res k)).mpr fun X =>
    vanish_via_spy c.harbor k hr c.right (fun t B σ hσ => ?_)
  rw [hf,End.mul_def,NatTrans.comp_app,Category.assoc,hσ.xi c.left hi,comp_zero]

/-- Thin control forces compact support unless the source band is empty. -/
private lemma thin_compact (h : Leg.Thin E a b c d) (hab : a < b) :
    E.val.Compact := by
  refine ⟨max (a-c) (d-a), fun z hz => ?_⟩
  obtain ⟨_,lo,hi⟩ := h a ⟨le_rfl,hab⟩ z ((E.2 z).lt_of_ne hz.symm)
  rw [abs_le]
  constructor
  · linarith [le_max_left (a-c) (d-a)]
  · linarith [le_max_right (a-c) (d-a)]

lemma killed_thin (ne : i ≠ j)
    {hab : a ≤ b} (hcd : c ≤ d) (h : Leg.Thin E a b c d)
    (hi : S.Killed rs (legCut i (m • Leg.strip hab)))
    (he : S.Killed rs (edgeCut i j E)) :
    S.Killed rs (legCut j (m • Leg.strip hcd)) := by
  rcases hab.eq_or_lt with rfl|lt
  · refine hi.mono ?_
    have hz : (legCut i 0 : Cut (STw p I)) = 0 := Subtype.ext (map_zero (oneLeg i))
    simp [hz]
  have hc := thin_compact h lt
  let L := m • Leg.strip hab
  let qs : List (Cut (STw p I)) := [legCut i L, edgeCut i j E]
  have left : S.Killed qs (legCut i L) := S.killed List.mem_cons_self
  obtain ⟨r,mr⟩ : S.Moored qs i := (S.moored_leg i L).res (by simp [left])
  have C := S.channel_race ne hc List.mem_cons_self r
  have k := S.restr_race (x := i) (y := j) (E := E) (S.killed (by simp [qs])) mr
  have hr : S.ClearView qs [i,j] := S.clearView_edge ne hc List.mem_cons_self (.leg _ rfl)
  refine Killed.res (ps := qs) ?_ (by simp [qs,L,hi,he])
  exact kill_thin_via C k hr (l := m • Leg.band a b) (l' := m • Leg.band c d) left rfl rfl
    (C.wade.thin ne hab hcd h m)

end Impl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
