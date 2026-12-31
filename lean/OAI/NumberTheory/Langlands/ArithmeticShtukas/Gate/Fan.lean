module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Winder.Inspector
public import OAI.NumberTheory.Langlands.LatticeModifications.Tender.Swift
public import OAI.NumberTheory.Langlands.PassDown
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Setup

/-!
# Fuze criterion for inspection

Assume endpoint and bank terrain at each donor. The wire system and
word test of an endpoint (as a function of angle, high turns and
palette) must be the *same* whether the endpoint is reached by a visit
or via an exposure.

Inspection follows from:

* a literal quote reading visitwise in R,
* passage equivalence at microscopic speed for exposures from G,
* specialization identities over products of angles.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gate

open Filter LatticeModifications Supply WireSys Tender

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {B : Backdrop} {K : Type} [Group K]
  {S : Finset Nat.Primes} {s : Stage g.d.N}
  {I J : Type} {U : UFrame I} {V : UFrame J}

def micron : Micron where
  fast := Fast
  around := fast

lemma pullable : micron.Pullable :=
  fun b h => Fast.reindex h b.reindex

variable (g) in
structure Bank (R : WireSys B.N) where
  wire : WireSys B.N
  turn : R.Spec wire
  mint : (g.d.High → ℤ) → (Col → g.clock.Color) → Quote g.setup wire

variable (K s) in
structure Rig (R G : WireSys B.N) where
  weft : (s.Packet → TimeGroup K) → G.Spec G
  soar : (s.Packet → TimeGroup K) → G.Spec R
  mul (h k) {X} (p : G.pred X) : (soar (h*k)).sp p = (soar k).sp ((weft h).sp p)


variable {R G : WireSys B.N}

instance : Inhabited (Bank g R) :=
  ⟨⟨R,.id R,fun _ _ _ _ _ => True⟩⟩

namespace Rig

variable (r : Rig K s R G) (n : Bank g R)

abbrev probe (h : J → s.Packet → TimeGroup K) :
    Fuze (fun _ : I => G) (fun _ : J => n.wire) :=
  fun _ j => n.turn.comp (r.soar (h j))

def winder : Winder g K s (B.script g.setup G) (B.script g.setup R) where
  weave b h := cable _ (Fuze.drop (fun _ j => r.weft (h j)) b)
  flight b h := cable _ (Fuze.drop (fun _ j => r.soar (h j)) b)

def inspector : Winder.Inspector g K s (B.script g.setup G) (B.script g.setup R) where
  script := B.script _ n.wire
  probe b h := cable _ ((r.probe n h).drop b)
  visit U := cable _ (Fuze.drop (fun _ _ => n.turn) (.id U))
  test U k y a m :=
    Agenda.Checks (agendas (fun i => n.mint (k i) (y.colors i))) U a m.plan

private theorem link (m : ((B.script g.setup R).theme I).Records) (a) :
    Micron.Link (.id U) ((r.inspector n).visit U) a m (promote n.turn m) := by
  refine .of_forall fun i w _ => ?_
  change Tendsto _ (pure i) _
  rw [tendsto_pure_left]
  intro _ h
  change dist (n.turn.sp (m.plan i w)) (n.turn.sp (m.plan i w)) ∈ _
  rw [dist_self]
  exact mem_of_mem_nhds h

private theorem turn {L : Type} {W : UFrame L} (b : U.Branch V) (c : V.Branch W)
    (h : J → s.Packet → TimeGroup K) (p : L → s.Packet → TimeGroup K) :
    Micron.ReelSplice b (r.winder.weave b h) ((r.inspector n).probe c p)
      ((r.inspector n).probe (b.trans c) ((h ∘ c.base) * p)) := by
  have e : Fuze.Triangle b c (fun _ j => r.weft (h j)) (r.probe n p)
      (r.probe n ((h ∘ c.base) * p)) := by
    apply Fuze.Triangle.of_exact
    simp [probe,r.mul]
  exact e.law.mono fun _ h _ => h _

private theorem spot (b : U.Branch V) (h : J → s.Packet → TimeGroup K) :
    Micron.ReelSplice b (r.winder.flight b h) ((r.inspector n).visit V)
      ((r.inspector n).probe b h) := by
  have e : Fuze.Triangle b (.id V) (fun _ j => r.soar (h j)) (fun _ _ => n.turn)
      (r.probe n h) := by
    apply Fuze.Triangle.of_exact
    exact .of_forall fun _ _ _ => rfl
  have k := e.law
  rw [b.trans_id] at k
  exact k.mono fun _ h _ => h _

variable [TopologicalSpace K] [GalCompact K] [Evaluators K]
  (banks : Donor K → Bank g R)
  (rg : Bureau g (Acre g K) (B.script g.setup R))
  (gn : Bureau g Unit (B.script g.setup G))

def Collects :=
  ∀ {I : Type} {U : UFrame I} {c : LongPlan g K I} {x},
    (County.long c).Eligible U x → ∀ᶠ i in U.f, ∀ w m n,
    (∀ v ∈ c.visits, agenda ((banks v.d).mint (v.k i) ((v.foldRamp x).colors i)) w
      ((banks v.d).turn.sp m) n) →
    (rg.request (c.acre i) x.shape (x.colors i)).agenda w m n

private lemma Collects.checks (h : Collects banks rg)
    {c : LongPlan g K I} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I} {a m}
    (hc : (County.long c).Eligible U x)
    (e : ∀ v ∈ c.visits,
      (r.inspector (banks v.d)).test U v.k (v.foldRamp x) a (promote (banks v.d).turn m)) :
    rg.Checks U (County.long c).district x a m := by
  classical
  intro n
  have ev : ∀ᶠ i in U.f, ∀ v ∈ c.visits.toFinset, ∀ w, w ⊆ a i →
      agenda ((banks v.d).mint (v.k i) ((v.foldRamp x).colors i)) w
        ((banks v.d).turn.sp (m.plan i w)) n :=
    (eventually_all_finset _).mpr (fun v hv => e v (List.mem_toFinset.mp hv) n)
  filter_upwards [ev,h hc] with i hi g w hw
  exact g w _ n (fun v hv => hi v (List.mem_toFinset.mpr hv) w hw)


def Reveals (S : Finset Nat.Primes) :=
  ∀ {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V}
    {e : Excursion g K s I} {k x y},
    e.Exposure S b k x y →
    let z := banks e.d
    let l := (r.probe z (e.drives b k)).drop b
    Falls l b ∧
      ∃ p, (gn.patch (g.district s I) x).agenda = agendas p ∧
        FeedsIff l b x.shape p (fun j => z.mint (k j ∘ s.pack) (y.colors j))

theorem inspected
    (c : Collects banks rg) (g : r.Reveals banks gn S) :
    r.winder.Inspected S gn rg micron (r.inspector ∘ banks) where
  probe he := by
    obtain ⟨f,p,m,t⟩ := g he
    refine ⟨f.works, fun hw l => ?_⟩
    rw [Bureau.Takes, Bureau.Checks, m]
    exact t.checks hw l
  visit hc _ e := by
    refine Collects.checks r banks rg c hc fun v hv => ?_
    exact e v hv _ (r.link _ _ _)
  turn _ _ _ _ k := by
    intro i
    rw [k]
    exact r.turn _ _ _ _ _
  spot _ := r.spot _ _ _

end Rig
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gate
