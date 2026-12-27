module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Machine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Plant.Sepia
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Kinetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Plant.Berths
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Extraction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Potential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Theorem


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

open CategoryTheory Laurent

/-- Archive data for one puncture set. -/
structure Record (X : Machine) (K : Sky X.L) (S : Finset Nat.Primes) where
  s : Scene X.M S
  i : Inventory X.M S X.C X.D s.W.V
  c (I : Finset ℝ) (h : ↑I ⊆ K.axes) : Chronicle (K.look I h).rig s.W
  e (I : Finset ℝ) (h : ↑I ⊆ K.axes) : Thermo.Entry (K.look I h) s (c I h) i

/-- Archive data system. -/
structure Archive (X : Machine) where
  K : Sky X.L
  Ω : Grain X.C.R
  recd (S : Finset Nat.Primes) (_hs : Guard S) : Record X K S

variable {X : Machine} {K : Sky X.L}
  {S T : Finset Nat.Primes}

namespace Record

/-- Chronicle data at one place. -/
structure Local (N : Lookout X.L) where
  V (d : Chart N.w N.I) (a : Shape N.I) (B : FiniteAb) : X.P.Δ
  move {d d' a b} (inc : d ≤ d') (star : a ≤ b) (B : FiniteAb) :
    V d a B ⟶ V d' b B
  map (d a) (B C : FiniteAb) (f : B.obj ⟶ C.obj) :
    V d a B ⟶ V d a C
  act (d a) (B C : FiniteAb) (f : Paint → (B.obj ⟶ C.obj)) :
    V d a B ⟶ V d a C
  tap (d a B) : (N.rig.W d).obj B.obj ⟶ V d a B
  depth (d a B) (k : ℝ) : Subobject (V d a B)

/-- Column of archive data at one place, restricted to entries at S. -/
structure Column (X : Machine) (K : Sky X.L) (S : Finset Nat.Primes) where
  ref : SAC.Place SAC.Qbar
  loc (I h) : Local (K.look I h)
  L : X.M.Entries S → Test → ℝ → Reel X.C X.D
  lmove (U) {a b : Test} (h : a ≤ b) {r t} (g : a.Fits b r t) :
    Roll (L U a r) (L U b t)
  lcoeff {U V} (f : U ⟶ V) (a r) : Roll (L U a r) (L V a r)
  enter (I h U a ha r p n) :
    (loc I h).V (K.look I h).base ((K.look I h).shape a ha) (Thermo.snow U p n) ⟶
      (L U a r).tape p n

/-- Include entries. -/
abbrev up {M : Menu} (h : S ⊆ T) (U : M.Entries S) : M.Entries T :=
  ⟨U.obj, M.entry_mono h _ U.property⟩

/-- Extract the column of data at one place, using only entries at S. -/
def column (R : Record X K T) (v : R.s.W.V) (h : S ⊆ T) : Column X K S where
  ref := R.s.W.ref v
  loc I g :=
    { V := (R.c I g).V (.laur v)
      move := (R.c I g).move le_rfl
      map := (R.c I g).map (.laur v)
      act := fun d a => (R.c I g).act (.laur v) d ⟨a, trivial⟩
      tap := (R.c I g).tap (.laur v)
      depth := (R.c I g).depth v }
  L U a r := R.i.L (up h U) a r v
  lmove U _ _ u _ _ g := R.i.lmove (up h U) u g v
  lcoeff f a r := R.i.lcoeff ⟨f.hom⟩ a r v
  enter I g U a ha r := (R.e I g).enter (up h U) a ha r v

abbrev place (R : Record X K T) (v : R.s.W.V) : SAC.Place ℚ :=
  (R.s.W.place v).val

end Record

/-- Laurent system (archived data) fixed across puncture sets. -/
def Archive.Across (A : Archive X) : Prop :=
  ∀ S hs T ht (h : S ⊆ T) v v',
    (A.recd S hs).place v = (A.recd T ht).place v' →
    (A.recd S hs).column v Finset.Subset.rfl =
      (A.recd T ht).column v' h

/-! ## Tie to Laurent comparison -/

open Impact

variable (H : Archive X)

/-- Complete the Laurent data for this archive. -/
structure Weft where
  many : H.K.axes.Infinite
  wire (I) (live : ↑I ⊆ H.K.axes) (d : Chart H.K.w I) : Wire X.P
  warp (I live d) : Warp (wire I live d) ((H.K.wires I live).W d)
  merlin (S hs I live) : Merlin (H.K.wires I live) (H.recd S hs).s.W
  represents (S hs I live d) :
    Nonempty (((H.recd S hs).c I live).Represents d ((merlin S hs I live).spell d))

variable {H}
  (f : Weft H)
  {A : SAC.Stock H.K.w}
  (G : Scope A X.P H.K.b)
  (g : ∀ I live, G.Certifies (H.K.wires I live))

def Weft.engine (g : ∀ I live, G.Certifies (H.K.wires I live)) : Engine A H.K.b where
  plaza := X.P
  scope := G
  axes := H.K.axes
  many := f.many
  loom I live := ⟨_, f.wire I live, f.warp I live⟩
  certify := g

def Weft.carpet (S) (hs : Guard S) : Carpet (f.engine G g) S where
  world := (H.recd S hs).s.W
  merlin := f.merlin S hs

/-- Laurent comparison results on this archive.
Applies in particular to the scope in `Sky.Compatible`. -/
def Woven (H : Archive X) (A : SAC.Stock H.K.w) : Prop :=
  ∃ w : Weft H, ∀ (G : Scope A X.P H.K.b) g, G.toAlphabet = X.L →
    (w.engine G g).Delivers ∧
    ∀ S hs, (w.carpet G g S hs).Proper

/-! ## Certification -/

/-- Certified plant at S via this record. -/
structure Record.Valid (R : Record X K S) (hs : Guard S) (Ω : Grain X.C.R) : Prop where
  rules : R.i.Rules Ω
  headroom : R.i.Headroom K.b Ω
  reflects : R.i.Reflects (X.plant S hs).system
  merlin (I live) : (R.c I live).Rules
  calibrated (I live) :
    Thermo.Fits _ R.s _ R.i (R.e I live)
  agree (I live J also) : Thermo.Agree K R.s (R.e I live) (R.e J also)
  bandwise : R.i.Bandwise R.s
  seasoned (I live) : (R.e I live).Seasoned
  kinetic (U) : Kinetic X.D ((X.plant S hs).system.obj U)
  sectors : Nonempty (Sectors X.D (X.plant S hs).system)
  model : (X.plant S hs).Exact
  extraction : (X.plant S hs).Extraction
  sepia : Plant.Sepia X.C Ω (X.plant S hs)
  berths : (X.plant S hs).Berths

/-- Certification of the determinant recipe from arithmetic sections
via archived Laurent systems. -/
structure Core (X : Machine) (H : Archive X)
    (A : SAC.Stock H.K.w) : Prop where
  solution : SAC.Solution A
  laurent : Result A
  compatible : H.K.Compatible A
  reference : H.Ω.Interprets H.K.reference
  archive (S hs) : (H.recd S hs).Valid hs H.Ω
  across : H.Across
  woven : Woven H A
  menu : X.M.Unramified
  kinetic : Kinetic.Uniqueness X.D
  intertwining : Kinetic.Intertwining X.D
  stable : X.D.Stable

namespace Core

/-- Read off the shield, for use with the rigidity theorem (`Rigid`). -/
def shield (c : Core X H A) (S : Finset Nat.Primes) (hs : Guard S) :
    Shield X.D H.K (H.recd S hs).s where
  guarded := hs
  Ω := H.Ω
  reference := c.reference
  i := (H.recd S hs).i
  c := (H.recd S hs).c
  e := (H.recd S hs).e
  rules := (c.archive S hs).rules
  overflow := (c.archive S hs).headroom.overflow
  merlin := (c.archive S hs).merlin
  calibrated := (c.archive S hs).calibrated
  agree := (c.archive S hs).agree

lemma strong (c : Core X H A) (S : Finset Nat.Primes) (hs : Guard S) :
    (c.shield S hs).Strong :=
  ⟨(c.archive S hs).bandwise, (c.archive S hs).seasoned⟩

end Core

/-- Type of conditions on machine, archive and stock together. -/
abbrev Word :=
  ∀ (X : Machine) (H : Archive X), SAC.Stock H.K.w → Prop

def Existence (w : Word) : Prop :=
  ∃ X H A, w X H A

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
