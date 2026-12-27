module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Deck
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Criterion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.View
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Drama.Support
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Pay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Post
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Framem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Coherence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot

/-! Passive links and codes. -/

/-!
### Pod

Measured frame packaged with a passive coordinate.
Operator question: which endomorphisms of W extend naturally?
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P3.Timepiece.Escapement
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat Log

variable {R : Realization} {c : Nat.Primes} {n : ℕ}
  {I : Type} [Fintype I] [LinearOrder I]
  {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]

structure Pod (R : Realization) (c : Nat.Primes) (n : ℕ) (I : Type) [Fintype I] [LinearOrder I]
    (r : P) where
  X : Sh I (Twist I P Seam) R.sat.RAb
  deck : Grid.Deck X
  ticket : R.Wmod (c.val ^ n) ≅ (Γ X).obj (.base r)
  pos : 0 < mass r

namespace Pod

variable {r : P} (a : Pod R c n I r)

local notation "d₀" => (Twist.base r : Twist I P Seam)

/-- The passive-coordinate ring map. -/
def code : End (Γ a.X) →+* End (W R c n) where
  toFun u := ObjectProperty.homMk (a.ticket.hom ≫ u.app d₀ ≫ a.ticket.inv)
  map_one' := ObjectProperty.hom_ext _ (by
    change _ ≫ 𝟙 _ ≫ _ = 𝟙 _
    simp)
  map_zero' := ObjectProperty.hom_ext _ (by
    change _ ≫ 0 ≫ _ = 0
    simp)
  map_mul' _ _ := ObjectProperty.hom_ext _ (by
    change _ ≫ (_ ≫ _) ≫ _ = (_ ≫ _ ≫ _) ≫ (_ ≫ _ ≫ _)
    simp)
  map_add' _ _ := ObjectProperty.hom_ext _ (by
    change _ ≫ (_ + _) ≫ _ = (_ ≫ _ ≫ _) + (_ ≫ _ ≫ _)
    simp [Preadditive.add_comp, Preadditive.comp_add])

section
omit [Controls P] [RefinesPole P] [PoleSite P]

theorem decode {θ : End (W R c n)} {u : End (Γ a.X)} :
    θ.hom ≫ a.ticket.hom = a.ticket.hom ≫ u.app d₀ ↔ a.code u = θ := by
  rw [← cancel_mono a.ticket.inv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Category.assoc, eq_comm]
  exact ⟨ObjectProperty.hom_ext _, by rintro rfl; rfl⟩

lemma onto (u : End (Γ a.X)) : ∃ η : End a.X, Γmap η = u :=
  have h := a.deck.2.choose_spec
  ⟨_, h.Γmap_lift h u⟩

def Shows (θ : End (W R c n)) : Prop :=
  ∃ η : End a.X, θ.hom ≫ a.ticket.hom = a.ticket.hom ≫ (Γmap η).app d₀

lemma shows_code (u : End (Γ a.X)) : a.Shows (a.code u) := by
  obtain ⟨η, rfl⟩ := a.onto u
  exact ⟨_, (a.decode).mpr (rfl : a.code (Γmap η) = _)⟩

lemma shows_iff (θ) : a.Shows θ ↔ ∃ u, a.code u = θ := by
  refine ⟨fun ⟨η, h⟩ => ⟨Γmap η, (a.decode).mp h⟩, ?_⟩
  rintro ⟨u, rfl⟩
  exact a.shows_code u

end

theorem injective : Function.Injective a.code := by
  rw [injective_iff_map_eq_zero]
  intro u h
  obtain ⟨η, rfl⟩ := a.onto u
  have key : η = 0 := single_detect a.deck _ r a.pos (by
    erw [← cancel_epi a.ticket.hom, ← (a.decode).mpr h, comp_zero]
    exact zero_comp)
  subst η
  exact Γmap_zero

theorem unique {η η' : End a.X} (h : a.code (Γmap η) = a.code (Γmap η')) : η = η' :=
  have k := a.deck.2.choose_spec
  k.ext k (a.injective h)

end Pod

def Drama.pod [R.World] {z : ℝ} {p : Nat.Primes} (A : Drama R z c p n) (B : Block z I) :
    Pod R c n I (ordinary (RefinedPole p) R.ref) where
  X := A.X B
  ticket := A.ticket B
  deck := ⟨(A.eco B).price.frame, _, (A.eco B).sheaf⟩
  pos := by rw [RefinesPole.mass_ordinary]; exact R.width_ref.symm ▸ R.b_pos

variable (R c n) [R.World]

def hall (B : AxBlock ℝ I) : Pod R c n I R.ref where
  X := (Sh.push (R.apply _ _)).obj ((R.framem (c.val ^ n)).mat B)
  ticket :=
    let i := asIso (meter ((R.framem (c.val ^ n)).unitPt B))
    i
  deck := ⟨((R.framem (c.val ^ n)).frame B).push _, _, ((R.framem (c.val ^ n)).isSheaf B).push _⟩
  pos := R.b_pos.trans_eq R.width_ref.symm

end BSD.P3.Timepiece.Escapement

end

/-!
### Link

Extendibility across comparison isomorphisms. -/

@[expose] public noncomputable section

namespace BSD.P3.Timepiece.Escapement
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat Log

open Track
variable {R : Realization} {c : Nat.Primes} {n : ℕ}
  {I J : Type} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
  {P Q : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [HasOrdinary P]
    [AddCommGroup Q] [Lattice Q] [IsOrderedAddMonoid Q]
    [Mass Q ℝ] [Apart Q] [HasOrdinary Q]

namespace Pod

variable {r : P} {s : Q} (a : Pod R c n I r) (b : Pod R c n J s)

lemma mono {D D' : Twist I P Seam} (f : D ⟶ D') : Mono ((Γ a.X).map f) :=
  a.deck.1.mono_Γ a.deck.2.choose_spec f

structure Link (τ : Twist I P Seam → Twist J Q Seam) where
  mono : Monotone τ
  base : τ (.base r) = .base s
  atEq {D D'} : τ D = D' → ((Γ a.X).obj D ≅ (Γ b.X).obj D')
  nat {D E D' E'} (h : τ D = D') (k : τ E = E') (f : D ⟶ E) (g : D' ⟶ E') :
    (Γ a.X).map f ≫ (atEq k).hom = (atEq h).hom ≫ (Γ b.X).map g
  tick : a.ticket.hom ≫ (atEq base).hom = b.ticket.hom

attribute [reassoc] Link.tick

variable {a b} {τ} (e : Link a b τ)

namespace Link

def curve : Γ a.X ≅ (e.mono.functor ⋙ Γ b.X) :=
  NatIso.ofComponents (fun _ => e.atEq rfl) (fun f => e.nat rfl rfl f _)

def back (v : End (Γ b.X)) : End (Γ a.X) :=
  e.curve.hom ≫ Functor.whiskerLeft _ v ≫ e.curve.inv

lemma fits (v : End (Γ b.X)) {D D'} (l : τ D = D') :
    (e.back v).app D ≫ (e.atEq l).hom = (e.atEq l).hom ≫ v.app D' := by
  subst D'
  change (_ ≫ _ ≫ (e.atEq rfl).inv) ≫ _ = _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

lemma back_code (v : End (Γ b.X)) : a.code (e.back v) = b.code v :=
  (a.decode).mp (by
    rw [← cancel_mono (e.atEq e.base).hom, Category.assoc, e.tick, Category.assoc,
      fits, e.tick_assoc]
    exact b.decode.mpr rfl)

include e in
lemma shows {θ : End (W R c n)} (h : b.Shows θ) : a.Shows θ := by
  obtain ⟨v, rfl⟩ := (b.shows_iff θ).mp h
  exact (a.shows_iff _).mpr ⟨_, e.back_code v⟩

lemma match_code [Controls P] [RefinesPole P] [PoleSite P]
    {u : End (Γ a.X)} {v : End (Γ b.X)} (eq : a.code u = b.code v)
    {D D'} (l : τ D = D') :
    u.app D ≫ (e.atEq l).hom = (e.atEq l).hom ≫ v.app D' := by
  rw [a.injective (eq.trans (e.back_code v).symm), e.fits]

/-- A comparison is determined by increases and passive coordinate. -/
instance [Controls P] [RefinesPole P] [PoleSite P] : Subsingleton (Link a b τ) := by
  constructor
  intro e d
  let u : End (Γ a.X) := e.curve.hom ≫ d.curve.inv
  have hu {D D'} (l : τ D = D') :
      u.app D ≫ (d.atEq l).hom = (e.atEq l).hom := by
    subst D'
    change (_ ≫ (d.atEq rfl).inv) ≫ _ = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  have eq : u = 1 := a.injective (by
    rw [map_one, ← decode, ← cancel_mono (d.atEq d.base).hom, Category.assoc, tick,
      Category.assoc, hu, tick]
    exact Category.id_comp _)
  have eq' : @e.atEq = @d.atEq := by
    funext D D' l
    apply Iso.ext
    rw [← hu l, eq]
    exact Category.id_comp _
  cases e; cases d; cases eq'; rfl

end Link

variable {p : Nat.Primes} {r : Pole}
  {a : Pod R c n I r} {b : Pod R c n I (ordinary (RefinedPole p) r)}
  (e : Link a b (zoom p))

def Link.view : View (Γ b.X) (Γ a.X) where
  leg l := (Γ b.X).map (homOfLE l) ≫ (e.atEq rfl).inv
  pre _ _ := (Functor.map_comp_assoc ..).symm
  post l h := by
    rw [← cancel_mono (e.atEq rfl).hom, Category.assoc, Category.assoc, Category.assoc,
      e.nat rfl rfl _ (homOfLE (e.mono h)), Iso.inv_hom_id_assoc, ← Functor.map_comp,
      Iso.inv_hom_id, Category.comp_id]
    rfl
  monic l := by have := b.mono (homOfLE l); infer_instance
  full _ := by
    change IsIso ((Γ b.X).map (𝟙 _) ≫ _)
    infer_instance

lemma Link.leg_base :
    b.ticket.hom ≫ e.view.leg e.base.ge = a.ticket.hom := by
  have eq {U D} (l : zoom p U = D) :
      e.view.leg l.ge = (e.atEq l).inv := by
    subst D
    change (Γ b.X).map (𝟙 _) ≫ _ = _
    rw [(Γ b.X).map_id, Category.id_comp]
  rw [eq e.base, ← e.tick, Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma Link.induce (u : End (Γ a.X)) (h : e.view.Sends e.view u) :
    b.Shows (a.code u) := by
  obtain ⟨v, hv⟩ := h.exists_tracks
  refine (b.shows_iff _).mpr ⟨v, b.decode.mp ?_⟩
  rw [← cancel_mono (e.view.leg e.base.ge), Category.assoc, e.leg_base, Category.assoc,
    hv, ← Category.assoc, e.leg_base]
  exact a.decode.mpr rfl

lemma Link.tracks {u : End (Γ a.X)} {v : End (Γ b.X)}
    (eq : a.code u = b.code v) : e.view.Tracks e.view u v := by
  intro D U l
  rw [← cancel_mono (e.atEq rfl).hom]
  change (_ ≫ _ ≫ _) ≫ _ = ((_ ≫ _) ≫ _) ≫ _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, e.match_code eq rfl, Category.assoc, Iso.inv_hom_id_assoc]
  exact (v.naturality _).symm

lemma Link.induce_iff (u : End (Γ a.X)) : b.Shows (a.code u) ↔ e.view.Sends e.view u :=
  ⟨fun h => by
    obtain ⟨_, eq⟩ := (b.shows_iff _).mp h
    exact (e.tracks eq.symm).sends, e.induce u⟩

end Pod

end BSD.P3.Timepiece.Escapement

end

/-! Growth comparisons for pods. -/

@[expose] public noncomputable section

namespace BSD.P3.Timepiece.Escapement
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat Log

variable {R : Realization} [R.World] {z : ℝ} {p c : Nat.Primes} {n : ℕ}
variable {I J : Type} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
variable (A : Drama R z c p n) {a : I ↪ J}

def hallLink (R : Realization) [R.World] (c) (n) {B : AxBlock ℝ I} {C : AxBlock ℝ J}
    (h : B.Sub a C) :
    (hall R c n B).Link (hall R c n C) (Twist.inflateMap R.ref a) where
  mono := TMap.monotone _
  base := by simp
  atEq := pay ((R.framem (c.val ^ n)).grow a h)
  nat e e' f g := pay_naturality _ _ _ f.le g.le
  tick := meter_pay _ ((R.framem (c.val ^ n)).grow_unit h) _

namespace Drama

variable {B : Block z I} {C : Block z J}

def growLink (h : B.Sub a C) :
    (A.pod B).Link (A.pod C) (Twist.inflateMap (ordinary _ R.ref) a) where
  mono := TMap.monotone _
  base := by simp
  atEq := pay (A.program.grow a h)
  nat e e' f g := pay_naturality _ _ _ f.le g.le
  tick := meter_pay _ (A.program.grow_unit h) _

variable {A}

theorem Shows.back {θ} (h : B.Sub a C) (x : A.Shows C θ) : A.Shows B θ :=
  (A.growLink h).shows x

end BSD.P3.Timepiece.Escapement.Drama
end
end OAI.NumberTheory.BirchSwinnertonDyer
