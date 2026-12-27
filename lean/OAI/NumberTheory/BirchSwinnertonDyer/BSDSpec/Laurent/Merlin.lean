module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Spell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Rig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACSections

/-!
# Specifying scalar sections

Here we specify **using only rectangles** the meromorphic and
Laurent sections, their wiring taps, moves, and colour-label actions.

* `Chronicle`: data with **actual** unions and completions in Δ.
* `Chronicle.Rules`: characterization.
* `Chronicle.Represents`: relation giving the desired **formal**
  sections from these.
* `Merlin`: the result.

Characterization means requirements specifying the values/maps
up to iso (canonical relative to representations). For a precise
assertion, also proved, see Canonical.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent
set_option autoImplicit false
open CategoryTheory Limits
open SAC

variable {P : Plaza} {w : Weights} {I : Finset ℝ} {S : Finset Nat.Primes}

/-- Family of actual section spaces, globally meromorphic or Laurent
at each place. All stars allowed (but for act only admissible stars). -/
structure Chronicle (R : Rig P w I) (W : World S) where
  V (m : Mode W) (d : Chart w I) (a : Shape I) (B : FiniteAb) : P.Δ
  move {m n : Mode W} {d e : Chart w I} {a b : Shape I}
      (mode : m ≤ n) (inc : d ≤ e) (star : a ≤ b) (B : FiniteAb) :
    V m d a B ⟶ V n e b B
  map (m d a) (B C : FiniteAb) (f : B.obj ⟶ C.obj) :
    V m d a B ⟶ V m d a C
  act (m : Mode W) (d) (a : Windmill m I)
      (B C : FiniteAb) (f : Paint → (B.obj ⟶ C.obj)) :
    V m d a.val B ⟶ V m d a.val C
  tap (m d a) (B : FiniteAb) :
    (R.W d).obj B.obj ⟶ V m d a B
  depth (v : W.V) (d a B) (k : ℝ) :
    Subobject (V (.laur v) d a B)

variable {W : World S} {R : Rig P w I}

namespace Chronicle

variable (A : Chronicle R W)

abbrev M := A.V .glob
abbrev L (v : W.V) := A.V (.laur v)

abbrev expand (v : W.V) (d a B) : A.M d a B ⟶ A.L v d a B :=
  A.move (Mode.toLaur v) le_rfl le_rfl B

abbrev rise (m : Mode W) {d e : Chart w I} (h : d ≤ e) (a B) :
    A.V m d a B ⟶ A.V m e a B :=
  A.move le_rfl h le_rfl B

abbrev pre {Δ : Type 1} [Category.{0} Δ] [Abelian Δ]
    {X Y : Δ} (f : X ⟶ Y) (Z : Subobject Y) : Subobject X :=
  (Subobject.pullback f).obj Z

/-! ## Functoriality -/

structure Functorial : Prop where
  move_refl (m d a B) : A.move (le_refl m) (le_refl d) (le_refl a) B = 𝟙 _
  move_trans {m n o} {d e g} {a b c}
      (i : m ≤ n) (h : d ≤ e) (u : a ≤ b)
      (i' : n ≤ o) (h' : e ≤ g) (u' : b ≤ c) (B) :
    A.move i h u B ≫ A.move i' h' u' B =
      A.move (i.trans i') (h.trans h') (u.trans u') B
  map_id (m d a B) : A.map m d a B B (𝟙 _) = 𝟙 _
  map_add (m d a B C f g) :
    A.map m d a B C (f + g) = A.map m d a B C f + A.map m d a B C g
  map_comp (m d a B C D f g) :
    A.map m d a B C f ≫ A.map m d a C D g = A.map m d a B D (f ≫ g)
  map_move {m n d e a b} (i : m ≤ n) (h : d ≤ e) (u : a ≤ b) (B C f) :
    A.map m d a B C f ≫ A.move i h u C =
      A.move i h u B ≫ A.map n e b B C f
  tap_move {m n d e a b} (i : m ≤ n) (h : d ≤ e) (u : a ≤ b) (B) :
    A.tap m d a B ≫ A.move i h u B = (R.inc h).app B.obj ≫ A.tap n e b B
  tap_map (m d a B C f) :
    A.tap m d a B ≫ A.map m d a B C f = (R.W d).map f ≫ A.tap m d a C

/-! ## Laurent as completion -/

/-- Exhaustive descending filtration, recovering X as limit of
quotients. It suffices to test the latter on natural-number depths. -/
structure Complete {Δ : Type 1} [Category.{0} Δ] [Abelian Δ]
    {X : Δ} (F : ℝ → Subobject X) : Prop where
  anti : Antitone F
  exhaust (U : Subobject X) : (∀ k, F k ≤ U) → U = ⊤
  unique_lift {Z} (f : ∀ n : ℕ, Z ⟶ cokernel (F n).arrow)
      (h : ∀ i j : ℕ, i ≤ j → ∀ p,
        cokernel.π (F j).arrow ≫ p = cokernel.π (F i).arrow →
        f j ≫ p = f i) :
    ∃! g : Z ⟶ X, ∀ n : ℕ, g ≫ cokernel.π (F n).arrow = f n

structure Completion : Prop where
  complete (v d a B) : Complete (A.depth v d a B)
  dense (v d a B k) : Epi (A.expand v d a B ≫ cokernel.π (A.depth v d a B k).arrow)
  mono (v d a B) : Mono (A.expand v d a B)
  continuous_move (v) {d e a b} (h : d ≤ e) (u : a ≤ b) (B l) :
    ∃ k, A.depth v d a B k ≤
      pre (A.move le_rfl h u B) (A.depth v e b B l)
  continuous_map (v d a B C f k) :
    A.depth v d a B k ≤
      pre (A.map (.laur v) d a B C f) (A.depth v d a C k)

/-- Expansion all places, read up to depth k at each. -/
def read (d a B) (k : W.V → ℝ) :
    A.M d a B ⟶ ∏ᶜ (fun v => cokernel (A.depth v d a B (k v)).arrow) :=
  Pi.lift fun v => A.expand v d a B ≫ cokernel.π (A.depth v d a B (k v)).arrow

/-- Approximation and detection in terms of total depth. -/
def Window : Prop :=
  ∀ d a, ∃ H : ℝ, ∀ B k,
    ((∑ᶠ v, k v) ≤ -H → Epi (A.read d a B k)) ∧
    (H ≤ (∑ᶠ v, k v) → Mono (A.read d a B k))

/-! ## Recovering meromorphic from rectangles -/

/-- Shift at axis i by δ. -/
def Shift (d e : Chart w I) (i : ℝ) (δ : Pole) : Prop :=
  ∀ j : I, (j.val = i → e.val j = d.val j + δ) ∧ (j.val ≠ i → e.val j = d.val j)

/-- Pin rise in one axis of the star at one place. Section spaces
go by isomorphism. Away from that place, depth stages too. At that
place, preserves filtration and inverse has stage control and is
continuous; in the root case stages are shifted. -/
def Inversion : Prop :=
  ∀ (a : Shape I) (i : ℝ), i ∈ a.face →
  ∀ (v : W.V) (t : ℝ), 0 ≤ t →
  ∀ (d e : Chart w I), Shift d e i (t • W.pin v ⊤) →
  ∀ (h : d ≤ e) B,
    (∀ m, IsIso (A.rise m h a B)) ∧
    (∀ u, u ≠ v → ∀ k,
      pre (A.rise (.laur u) h a B) (A.depth u e a B k) =
        A.depth u d a B k) ∧
    (∀ k, A.depth v d a B k ≤
      pre (A.rise (.laur v) h a B) (A.depth v e a B k)) ∧
    (∀ x, ∃ l k,
      pre (A.rise (.laur v) h a B) (A.depth v e a B x) ≤ A.depth v d a B l ∧
      pre (A.rise (.laur v) h a B) (A.depth v e a B k) ≤ A.depth v d a B x) ∧
    (i = a.root → ∀ k,
      pre (A.rise (.laur v) h a B) (A.depth v e a B (k + t)) =
        A.depth v d a B k)

/-- V is in the pairwise margin vanishing for the spoke at i
(i.e., contained in it).
Test only when each individual subtraction remains a chart. -/
def Van (R : Rig P w I) (d : Chart w I) (B : FiniteAb) (a : Shape I)
    (i : ℝ) (V : Subobject ((R.W d).obj B.obj)) : Prop :=
  ∀ x y, margin (a.seam i) x y →
    ∀ e g : Chart w I, Shift e d i x.drop.pole → Shift g d a.root y.drop.pole →
    ∀ (h : e ≤ d) (h' : g ≤ d),
      V ≤ imageSubobject ((R.inc h).app B.obj) ⊔
          imageSubobject ((R.inc h').app B.obj)

/-- Wiring presents the regular part at this chart. -/
structure Presents (d a B) : Prop where
  /-- Image = those with regular expansions. -/
  image (U) : U ≤ imageSubobject (A.tap .glob d a B) ↔
    ∀ v, U ≤ pre (A.expand v d a B) (A.depth v d a B 0)
  /-- Kernel = sum of pairwise vanishings. -/
  kernel (U) : kernelSubobject (A.tap .glob d a B) ≤ U ↔
    ∀ i, a.Leaf i → ∀ V, Van R d B a i V → V ≤ U

/-- Wiring presents when widths on the face are high enough. -/
def Presentation : Prop :=
  ∀ a : Shape I, ∃ r : ℝ, ∀ d : Chart w I, (∀ i : I, i.val ∈ a.face → r ≤ w.width (d.val i)) →
    ∀ B, A.Presents d a B

/-! ## The label actions -/

/-- Additive, functorial, and compatible with moves and constants.
Only the restriction of the label to the good locus matters. -/
structure Actions : Prop where
  add (m d a B C f g) :
    m.Label a.val.face f → m.Label a.val.face g →
    A.act m d a B C (f + g) = A.act m d a B C f + A.act m d a B C g
  comp (m d a B C D f g) :
    m.Label a.val.face f → m.Label a.val.face g →
    A.act m d a B C f ≫ A.act m d a C D g =
      A.act m d a B D (fun x => f x ≫ g x)
  commute {m n d e} (a : Windmill m I) (b : Windmill n I)
      (i : m ≤ n) (h : d ≤ e) (u : a.val ≤ b.val) (B C f) :
    m.Label a.val.face f →
    A.act m d a B C f ≫ A.move i h u C =
      A.move i h u B ≫ A.act n e b B C f
  const (m d a B C f) :
    A.act m d a B C (fun _ => f) = A.map m d a.val B C f
  congr (m d a B C f g) :
    m.Label a.val.face f → m.Label a.val.face g →
    (∀ x, a.val.Good x → f x = g x) →
    A.act m d a B C f = A.act m d a B C g

/-- Can split according to any leaf colour clopen, on Laurent. -/
def Splitting : Prop :=
  ∀ (a : Shape I) (i : ℝ), a.Leaf i →
  ∀ p : G → Prop, IsLocallyConstant p →
  ∀ v d B, ∃ (b c : Shape I) (l : a ≤ b) (r : a ≤ c),
    (∀ x, b.Good x → p (x i * (x a.root)⁻¹)) ∧
    (∀ x, c.Good x → ¬ p (x i * (x a.root)⁻¹)) ∧
    IsIso (prod.lift
      (A.move (le_refl (.laur v)) (le_refl d) l B)
      (A.move le_rfl le_rfl r B))

open Classical in
def spot (v : W.V) (d) (a : Shape I) (B : FiniteAb)
    (U : Zone (W.ref v)) : A.L v d a B ⟶ A.L v d a B :=
  A.act (.laur v) d ⟨a, trivial⟩ B B
    (fun x => if U.test (x a.root) then 𝟙 _ else 0)

/-- Response of the root-zone projector to increasing a root pin
on the zone. -/
structure Darkness (v d) (a : Shape I) (B k) (U : Zone (W.ref v)) : Prop where
  preserves :
    A.depth v d a B k ≤ pre (A.spot v d a B U) (A.depth v d a B k)
  /-- After projection, such an increase gives added depth. -/
  dark (t : ℝ) (e) (h : d ≤ e) :
    0 ≤ t → Shift d e a.root (t • W.pin v U) →
    A.depth v d a B k ≤
      pre (A.spot v d a B U ≫ A.rise (.laur v) h a B) (A.depth v e a B (k+t))
  /-- Joint detection by the two complementary increases. -/
  joint (t : ℝ) (e g) (h : d ≤ e) (j : d ≤ g) :
    0 ≤ t → Shift d e a.root (t • W.pin v U) → Shift d g a.root (t • W.pin v Uᶜ) →
    A.depth v d a B k ⊓
      pre (A.rise (.laur v) h a B) (A.depth v e a B (k+t)) ⊓
      pre (A.rise (.laur v) j a B) (A.depth v g a B (k+t)) ≤
        A.depth v d a B (k+t)

/-- Conditions on the actual data. -/
structure Rules : Prop where
  two : ∃ v u : W.V, v ≠ u
  pin_width (v) : w.width (W.pin v ⊤) = 1
  pin_nonnegative (v U) : 0 ≤ w.width (W.pin v U)
  functorial : A.Functorial
  completion : A.Completion
  window : A.Window
  inversion : A.Inversion
  presentation : A.Presentation
  actions : A.Actions
  splitting : A.Splitting
  darkness (v d a B k U) : A.Darkness v d a B k U

/-! ## Formal interiors

The formal spaces, and their arrows, as subquotients in IP of
the actual spaces (included in IP). This says that formal
meromorphic is the union of the finite-pole stages; and that
formal Laurent is the union of the formal depth stages, each
the Pro-system of its depth quotients.
-/

/-- Subquotient. -/
structure Span (X Y : P.IP) where
  part : P.IP
  inc : part ⟶ X
  proj : part ⟶ Y
  mono : Mono inc
  epi : Epi proj

/-- Arrow induced between subquotients. -/
def Span.induces {X Y X' Y' : P.IP}
    (s : Span X Y) (s' : Span X' Y') (f : X ⟶ X') (g : Y ⟶ Y') : Prop :=
  ∃ h, s.inc ≫ f = h ≫ s'.inc ∧ s.proj ≫ g = h ≫ s'.proj

/-- Does x lift along f? -/
def lifts {X Y Z : P.IP} (f : X ⟶ Y) (x : Z ⟶ Y) : Prop :=
  ∃ g, g ≫ f = x

/-- At Laurent: formal union of bounded pieces, modulo the
infinitely deep. -/
def FormalLaurent (v d a B) {Y}
    (s : Span (P.inside.obj (A.L v d a B)) Y) : Prop :=
  (∀ {Z} (x : Ind.yoneda.obj Z ⟶ P.inside.obj (A.L v d a B)),
    lifts s.inc x ↔ ∃ k, lifts (P.inside.map (A.depth v d a B k).arrow) x) ∧
  (∀ {Z} (x : Z ⟶ s.part),
    x ≫ s.proj = 0 ↔ ∀ k,
      lifts (P.inside.map (A.depth v d a B k).arrow) (x ≫ s.inc))

/-- At meromorphic: just formal union with finite pole allowances. -/
def FormalMeromorphic (d a B) {Y}
    (s : Span (P.inside.obj (A.M d a B)) Y) : Prop :=
  IsIso s.proj ∧ ∀ {Z} (x : Ind.yoneda.obj Z ⟶ P.inside.obj (A.M d a B)),
    lifts s.inc x ↔ ∀ v, ∃ k,
      lifts (P.inside.map (A.depth v d a B k).arrow)
        (x ≫ P.inside.map (A.expand v d a B))

structure Represents (d : Chart w I) (H : Spell P W I (R.W d)) where
  span (m) (a : Windmill m I) (B) :
    Span (P.inside.obj (A.V m d a.val B)) (H.V m a B)
  laurent (v a B) : A.FormalLaurent v d a.val B (span (.laur v) a B)
  meromorphic (a B) : A.FormalMeromorphic d a.val B (span .glob a B)
  move {m n} (a : Windmill m I) (b : Windmill n I)
      (i : m ≤ n) (u : a.val ≤ b.val) (B) :
    (span m a B).induces (span n b B)
      (P.inside.map (A.move i le_rfl u B)) (H.move i u B)
  act (m) (a : Windmill m I) (B C f) : m.Label a.val.face f →
    (span m a B).induces (span m a C)
      (P.inside.map (A.act m d a B C f)) (H.act m a B C f)
  tap (m) (a : Windmill m I) (B) :
    ∃ u, u ≫ (span m a B).inc = P.inside.map (A.tap m d a.val B) ∧
      u ≫ (span m a B).proj = H.tap m a B

end Chronicle

/-- The formal sections for each positive rectangle, specified via
the simultaneous actual sections. -/
structure Merlin (R : Rig P w I) (W : World S) where
  spell (d : Chart w I) : Spell P W I (R.W d)
  valid : ∃ A : Chronicle R W, A.Rules ∧ ∀ d, Nonempty (A.Represents d (spell d))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent
