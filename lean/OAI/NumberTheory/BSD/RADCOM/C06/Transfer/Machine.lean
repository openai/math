module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Full
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Action
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Extras
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Map
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet Filter
open scoped Topology

variable {ι : Type} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

/-- Choice of a countable set of control prices for each window. -/
structure Controls (E : Curve) where
  tests : Finset ℕ → Set (PRTest E)
  valid {s r} : r ∈ tests s → r.Valid s
  countable (s) : (tests s).Countable

/-- The packet sequence is eventually basic with factor converging to `c`,
with bounded controls. -/
structure Controlled (C : Controls E) (U : Ultrafilter ι) (s : Finset ℕ)
    (q : ι → PacketRF W P E) (a : ι → ℝ) (c : ℝ) : Prop where
  basic : ∀ᶠ i in U, (q i).Basic s (a i)
  lim : Tendsto a U (𝓝 c)
  bdd : ∀ r ∈ C.tests s, ∃ t, ∀ᶠ i in U, (q i).price s r ≤ t

variable [UPTheory] {U : Ultrafilter ι}

/-- Rank ultrapower. -/
abbrev ultrapower (U : Ultrafilter ι) (C : Sheet) [C.Length] : Sheet :=
  UP U (fun _ => C)

section

variable (W) (P)

/-- Uniformity for the generic evaluation. -/
scoped instance gvUniform (U : Ultrafilter ι) (j : SlotV) :
    UP.Uniform U (fun _ => W.gv P j) :=
  .of_scaling j.scale (Eventually.of_forall fun _ _ _ h =>
    (W.len_gv P j h).trans (mul_comm ..))

/-- Generic evaluation on rank ultrapowers. -/
abbrev ugv (U : Ultrafilter ι) (j : SlotV) :
    (ultrapower U (W.R P)).Map (ultrapower U W.G) :=
  UP.map U (fun _ => W.gv P j)

/-- Internal limit machine. -/
structure Machine (U : Ultrafilter ι) where
  F : (ultrapower U (W.R P)).Map (W.R P)
  [total : F.Total]
  [pp : F.PP]
  [lp : F.LengthPreserving]
  [linear : F.Linear KB]
  act : (ι → (W.R P).Ob) → W.N.Ob → (W.R P).Arr
  Good : SlotV → (ι → (W.R P).Ob) → (ι → W.G.Cut) → Prop
  send : SlotV → (ι → (W.R P).Ob) → (ι → W.G.Cut) → W.G.Cut

attribute [instance] Machine.total Machine.pp Machine.lp Machine.linear

end

namespace Machine

variable (M : Machine W P U)
local notation "R" => W.R P

def ob (X : ι → (R).Ob) : (R).Ob := M.F.ob (UP.ob U X)
def arr (f : ι → (R).Arr) : (R).Arr := M.F.arr (UP.arr U f)

/-- The internal packet limit on raw data. -/
def run (q : ι → PacketRF W P E) : PacketRF W P E where
  X A := M.ob fun i => (q i).X A
  d p A := M.arr fun i => (q i).d p A
  cut A B w v g b := M.send (.slot B w) (fun i => (q i).X A)
    (fun i => (q i).cut A B w v g b)

/-- All valid packet cuts qualify for transport. -/
def Qualified (q : ι → PacketRF W P E) (s : Finset ℕ) : Prop :=
  ∀ ⦃A v⦄, (WallDom.rat s).Valid A → PacketRow s v → ∀ B w g b,
    M.Good (.slot B w) (fun i => (q i).X A)
      (fun i => (q i).cut A B w v g b)

/-- Output behavior on a packet sequence. -/
structure Result (q : ι → PacketRF W P E) (s : Finset ℕ) (c : ℝ) : Prop where
  qualified : M.Qualified q s
  basic : (M.run q).Basic s c
  triangle : (∀ᶠ i in U, (q i).Triangle s) → (M.run q).Triangle s
  price {r : PRTest E} {t : ℝ} : r.Valid s → (∀ᶠ i in U, (q i).price s r ≤ t) →
    (M.run q).price s r ≤ t

/-- Naturality of transport through the machine. -/
def SendLaw : Prop :=
  ∀ ⦃j X Y p q⦄, M.Good j X p → M.Good j Y q →
    ∀ ⦃f⦄, (f :ₒ UP.ob U X ⟶ UP.ob U Y) →
      ((ugv W P U j).arr f).map (UP.cut U p) ≤ UP.cut U q →
      ((W.gv P j).arr (M.F.arr f)).map (M.send j X p) ≤ M.send j Y q

/-- Compatibility with a palette of neutral coefficients. Include all
desired arrows and all needed object identities as pins. -/
structure ActLaws (pins : Set W.N.Arr) : Prop where
  on {N : W.N.Ob} {X} : N.id ∈ pins → UP.Fits U X →
    (M.act X N :ₒ M.ob (fun i => X i ⋆[W.ract P] N) ⟶ M.ob X ⋆[W.ract P] N)
  iso {N : W.N.Ob} {X} : N.id ∈ pins → UP.Fits U X → (M.act X N).Iso
  natural {N N' : W.N.Ob} {g : W.N.Arr} {X Y f} :
    N.id ∈ pins → N'.id ∈ pins → g ∈ pins → (g :ₒ N ⟶ N') →
    UP.Fits U X → UP.Fits U Y → (∀ᶠ i in U, f i :ₒ X i ⟶ Y i) →
    (M.arr f ⋆[W.ract P] g) ⊚ M.act X N =
      M.act Y N' ⊚ M.arr (fun i => f i ⋆[W.ract P] g)
  send {N : W.N.Ob} {j X Y p q} : N.id ∈ pins →
    M.Good j X p → M.Good j Y q →
    (∀ᶠ i in U, Y i = X i ⋆[W.ract P] N ∧ q i = p i * (W.νη.ob N).full) →
    ((W.gv P j).arr (M.act X N)).map (M.send j Y q) =
      M.send j X p * (W.νη.ob N).full

/-- Machine laws at given curve with given controls and pins. -/
structure Laws (C : Controls E) (pins : Set W.N.Arr) : Prop where
  send : M.SendLaw
  act : M.ActLaws pins
  result {q s a c} : Controlled C U s q a c → M.Result q s c

end Machine

/-- Ability to take internal limits at given curve with given controls. -/
def Facility (W : Coh) [W.Coords] (P : GoodSet) [W.RRegular P] {E : Curve}
    (C : Controls E) : Prop :=
  ∀ {ι : Type} (U : Ultrafilter ι) [FreeUl U]
    (pins : Set W.N.Arr) [Small.{0} pins],
    ∃ M : Machine W P U, M.Laws C pins

class MachineTheory [UPTheory] : Prop where
  facility
    (W : Coh) [W.Coords] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [W.Monster]
    (P : GoodSet) [W.RRegular P] (E : Curve) :
    (∀ p : Nat.Primes, p ∈ P → E.Good p) →
    ∃ C : Controls E, Facility W P C

variable {s : Finset ℕ} {q : ι → PacketRF W P E} {C : Controls E} {a : ι → ℝ}
  {c K : ℝ}

omit [UPTheory] in
theorem Controlled.fits (h : Controlled C U s q a c) {A}
    (hA : (WallDom.rat s).Valid A) : UP.Fits U (fun i => (q i).X A) :=
  .of_tendsto ((h.lim.mul_const (A.restr s).detP).congr'
    (h.basic.mono fun _ hi => (hi.wall.rk hA).symm))

omit [UPTheory] in
theorem full_controlled (C : Controls E)
    (h : ∀ᶠ i in U, (q i).Full s c K) :
    Controlled C U s q (fun _ => c) c where
  basic := h.mono fun _ hi => hi.toBasic
  lim := tendsto_const_nhds
  bdd _ hr := ⟨_, h.mono fun _ hi => hi.priceBound (C.valid hr)⟩

theorem Machine.Laws.full {M : Machine W P U} {pins}
    (h : M.Laws C pins) (hq : ∀ᶠ i in U, (q i).Full s c K) :
    (M.run q).Full s c K :=
  let r := h.result (full_controlled C hq)
  ⟨r.basic, hq.exists.choose_spec.K_nonneg, fun _ ht =>
    r.price ht (hq.mono fun _ hi => hi.priceBound ht)⟩

theorem Facility.simple (H : Facility W P C) (U : Ultrafilter ι) [FreeUl U] :
    ∃ M : Machine W P U, M.Laws C ∅ := H U ∅

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
