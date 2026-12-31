module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Oxygen
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bay

/-!
# Altitudes

Given a stationary island in a temperate mist regime,
height choices are flexible. And at the final `Rush` frame,
we can use the prescribed height (max of width and pawn)
at the standard button D station.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory DG
open scoped Ac


open _root_.Filter LatticeModifications Supply Rush Place Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {f : Face}

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}

set_option backward.isDefEq.lazyProjDelta false

namespace Alps

open Rise Tyrol

abbrev stop (z : Island l y) (c : Cabin) := steady z c Index

def Calm (μ : Mist l y t) (f : Face) (z : Island l y) : Prop :=
  ∀ {I : Type} {U : UFrame I} {d : Deck U} {c r e n},
  (steady z c I).Port t f d r → (steady z c I).PageOK m e d n →
    Temperate U ((steady z c I).mist μ f r e n)

variable {z : Island l y} {μ : Mist l y t} {d : Deck U}

namespace Calm

variable (o : Oxygen t hp s l y f) (q : Calm μ f z)
include o q

open scoped Classical in
lemma below {c r H} (hr : (steady z c I).Port t f d r)
    (hi : (steady z c I).base.High U d H) :
    ∃ H', (steady z c I).TallPort μ f d r H' ∧ H' ≤ H := by
  let x := steady z c I
  choose n hn using hr.snow.page_exists o
  obtain ⟨L,h₁,h₂,h₃⟩ :=
    (temperate_all (fun e => q hr (hn e))).exists_lower hr.valid hr.nonempty
      (b := x.base) (W := (Cloud.normalize z.W).val) (fun _ => rfl) hi.deep hi.tall

  exact ⟨L, ⟨hr,⟨h₁,fun e => ⟨_,hn e,gentle_all.mp h₂ e⟩⟩⟩,h₃⟩

lemma tall {c r} (hr : (steady z c I).Port t f d r) :
    ∃ H, (steady z c I).TallPort μ f d r H := by
  obtain ⟨H,h⟩ := Base.exists_high z (c.seq I) hr.valid hr.nonempty
  obtain ⟨L,l,-⟩ := q.below o hr h
  exact ⟨_,l⟩

end Calm

structure Climbs (μ : Mist l y t) (f : Face) (z : Island l y) : Prop where
  unary : ∃ j, f.slots = {j}
  islet : Islet z f
  span : z.Span
  calm : Calm μ f z

abbrev basic (U : UFrame I) (f : Face) (a : Tempo U) : Deck U :=
  {⟨a,f,0⟩}

abbrev baseCamp (f : Face) := basic frame f tempo

abbrev peak (z : Island l y) : Index → ℝ := fun i => max z.W (pawn i)

namespace Climbs

variable (h : Climbs μ f z)
include h

section
omit [QLinear B.N]

lemma climate (c : Cabin) (U : UFrame I) :
    (steady z c I).Climate U f :=
  ⟨h.unary,h.islet U,.of_forall fun _ => h.span⟩

lemma snow (c : Cabin) {a : Tempo U} (ha : a.Valid) :
    (steady z c I).Snow f (basic U f a) :=
  (h.climate c U).single rfl (band_steady h.islet c ha)


lemma high (c) (ht : tempo.Valid) :
    (stop z c).base.High frame (baseCamp f) (peak z) where
  tall i := le_trans (Cloud.normalize_pos (zero_lt_one.trans_le h.span.wide)).le (le_max_left ..)
  deep := tendsto_atTop_mono (fun i => le_max_right ..) pawn_top
  frozen :=
    (pawn_frozen ((h.snow c ht).valid)
      (a := ⟨tempo,f,0⟩) (by exact Finset.mem_singleton_self _) rfl).comp (max z.W)

end

end Climbs

abbrev spritz (μ : Mist l y t) (f : Face) (z : Island l y) (c : Cabin) (e : Bool)
    (a : Tray) : Spray :=
  let x := steady z c Unit
  x.mist μ f ((x.patch t).button (fun _ => a)) e
    (x.leafPage ((x.side m e).button (fun _ => a))) ()

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] [VelocityKit] in
lemma tray_main (i : ℕ) (j : MainIdx) :
    (baseCamp f).tray ⟨i,j⟩ = (basic mainU f mainTempo).tray j := by
  simp only [baseCamp,basic,Deck.tray,Finset.image_singleton]
  rfl

namespace Climbs
variable (o : Oxygen t hp s l y f) (h : Climbs μ f z)
    (mt : mainTempo.Valid)
include o h mt


lemma clears (c : Cabin) (e : Bool) :
    (stop z c).Clear μ f (baseCamp f) ((stop z c).button t (baseCamp f))
      (peak z) e ((stop z c).leafButton m (baseCamp f) e) where
  toPageOK := (h.snow c (tempo_valid mt)).leafButton o e
  gentle := by
    change Gentle (UFrame.omega.bindConst mainU)
      (fun i => spritz μ f z c e ((baseCamp f).tray i)) (peak z)
    apply Gentle.bind
    refine .of_forall (fun i => ?_)
    change Gentle mainU (fun j => spritz μ f z c e ((baseCamp f).tray ⟨i,j⟩))
      (fun _ => max z.W i.succ)
    simp only [tray_main]
    have b := h.snow c mt
    exact h.calm (b.button o) (b.leafButton o e) (max z.W i.succ)

lemma at_peak (c : Cabin) :
    (stop z c).TallPort μ f (baseCamp f) ((stop z c).button t (baseCamp f)) (peak z) where
  toPort := (h.snow c (tempo_valid mt)).button o
  high := h.high c (tempo_valid mt)
  pages e := ⟨_,h.clears o mt c e⟩

end Climbs
end Alps
end OAI.NumberTheory.Langlands.ArithmeticShtukas
