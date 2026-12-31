module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Voyage
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.PaidWin
public import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Like

/-! Ordinary era season at width e. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Voyage

open CategoryTheory.Langlands

open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} {d : Place.Actual B p} {t : Timbral d}
open Filter _root_.Topology
open scoped Ac
open Capsule
open Ordinary
variable {I : Type} {U : UFrame I} (v : t.Voyage l y U)

abbrev fleet (w : v.venues) := fun j => ground d (v.floors w j)
abbrev fcap (w : v.venues) := Shed.cap B.gears (v.fleet w) v.up v.A
abbrev ftier (w : v.venues) := Shed.tier (v.fleet w) v.up v.A
abbrev dtier := Shed.tier (t.stock v.x) v.z v.A

abbrev plain (e : I → ℝ) : t.Season l y U where
  base i := {
    v := v.env i
    Z := v.A.slots
    w := v.word i
    n := 0
    moor := False
    H := e i
    R := e i
    spot := fun _ => e i
    fee := fun _ _ => e i
  }
  P i := e i * v.cap.mass i
  D i := e i * v.cap.unit i

lemma plain_fair {e} (he : ∀ i, 0 < e i) : (v.plain e).Fair := by
  intro n δ hd
  refine ⟨δ,hd,?_⟩
  filter_upwards [v.glitters n hd] with i g
  exact {
    glitter := g
    h := v.valid
    pos := he i
    cap := he i
    nonneg := hd.le
    bound _ := ⟨(he i).le,le_min le_rfl le_rfl⟩
    due _ _ := tendsto_const_nhds
    slack := hd
    mass := mul_pos (he i) (v.cap.mass_pos i)
    unit := mul_pos (he i) (v.cap.unit_pos i)
    cost := by
      change e i * _ ≤ δ * (e i * v.cap.mass i)
      rw [mul_left_comm,Shed.cap_mass]
  }

abbrev fx (m : I → Cabin) := fun i => (v.env i,m i)
abbrev mcap (m : I → Cabin) := t.cap (v.fx m) v.z v.A
abbrev mtier (m : I → Cabin) := Shed.tier (t.stock (v.fx m)) v.z v.A

variable (e : I → ℝ)

lemma plain_lineup (m : I → Cabin) :
    (v.plain e).lineup m = (v.mcap m).pages (v.mtier m) e := by
  funext i n
  ext q
  constructor
  · rintro ⟨x,⟨hx,_⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,(genTail_of_ge le_rfl _).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,⟨hx,False.elim⟩,genTail_of_ge le_rfl _⟩

abbrev width := fun j : v.Ix => e j.1

variable {e}

private lemma raw_pages (he : ∀ i, 0 < e i)
    {J : Type} {V : UFrame J} (u : V.Reindex U)
    (z : ∀ j, (v.env (u j)).a.End) (w : J → Venue l y)
    (hw : ∀ᶠ j in V.f, (v.env (u j)).Guest (z j).val v.f.slots (w j)) :
    let F := fun j => ground d ((v.env (u j)).atVenue (w j))
    let c := Shed.cap B.gears F (fun j => v.z (u j)) v.A
    let tier := Shed.tier F (fun j => v.z (u j)) v.A
    Like V
      (fun j n => show Set (c.Offers (e ∘ u) j) from
        ((v.plain e).year (u j) n).raw ((v.env (u j)).inc (z j)))
      (c.pages tier (e ∘ u)) := by
  intro F c tier n
  obtain ⟨ε,_,fair⟩ := v.plain_fair he n 1 one_pos
  filter_upwards [hw,u.tendsto.eventually fair] with j hj g
  rw [g.toOK.raw_eq (z := (v.env (u j)).inc (z j)) (w := w j) (u := fun _ => e (u j))
    (fun s hs => hj s (v.live.slots hs)) (fun _ _ _ => rfl)]
  ext
  constructor
  · rintro ⟨x,⟨hx,_⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,(genTail_of_ge le_rfl _).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,⟨hx,False.elim⟩,genTail_of_ge le_rfl _⟩

lemma plain_raw (he : ∀ i, 0 < e i) {z w g} (h : v.Hosts z w g) :
    Like v.era ((v.plain e).raw v.core z)
      ((v.fcap w).pages (v.ftier w) (v.width e)) :=
  v.raw_pages he v.fst z w h.welcome.stays

lemma plain_air (he : ∀ i, 0 < e i) {w} (h : Host.LoftStays U v.f v.x w) :
    let F := fun j => ground d (Host.loftFloors v.x w j)
    let c := Shed.cap B.gears F (fun j => v.z j.1) v.A
    let tier := Shed.tier F (fun j => v.z j.1) v.A
    Like (Host.loft U v.x) ((v.plain e).air v.core)
      (c.pages tier (fun j => e j.1)) := by
  apply v.raw_pages he (Host.loftFst U v.x)
    (fun j => (v.env j.1).a.trim j.2.2) w
  filter_upwards [Host.loft_ae U v.x,h] with j hj g
  rw [Band.trim,dite_eq_left (by exact hj)]
  exact g

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Voyage
