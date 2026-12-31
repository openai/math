module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.King
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Tincture.Probed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Easel.Prime.Plaster
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Pot.Diadem
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Cliff
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Garden
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Palette
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Easel.Prime.Certain
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Flutter

/-!
# A window on the mural
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

variable [Probe.PricingAPI]
variable {p} {b : U.Branch V} {H : Flight z w b g}
variable {ap : Aperture z F d} {ap' : Aperture w F d}
  {R : Antenna H ap ap'} {m : S.Move}

variable {T : Type}
variable {W : Wake H r.a r.o r.η}
  {t : T → z.Y F L}
  {a : Chart p F d} {u : Cider p ap r.a m}

variable {Q : Pot (castle r W R t a u)}

open Press
variable (Q)

abbrev Window := Frame ((soak (rainbow p)).probed d) (mural p ap m t)
  (Q.t.rep.post Q.γ.c.h)

variable {Q}

@[instance_reducible]
def easel (f : Window Q) (h : Snug L m) : Easel (soak (rainbow p)) Q.t.rep Q.γ.c :=
  ⟨_, muralTime p ap m t, f, shears p t h, (copse t).colorChain _⟩

variable (q : King Q)

def Masquerade (c : Q.Cycle) : Prop :=
  ∃ f : Window Q,
    (easel f q.medal.royal.snug).Prime Q.c.priceC a.onC ∧
    (easel f q.medal.royal.snug).Runs Q.c.priceC c

theorem King.starts [Probe.SubLine.PatchAPI.{0}] [PIT.Rollout.Tools] [S.Pulls] :
    ∃ f : Window Q, (easel f q.medal.royal.snug).Prime Q.c.priceC a.onC := by
  obtain ⟨_,ht⟩ := framed_mural t q.medal.ink (fragrant q.medal.ink q.medal.spark)
  have k := ht.carry q.fuel.small.path.iso.symm
  refine ⟨_, ?_, k, trims p t q.medal.royal.opens.photo_high _, Print.colorChain_clear _ _,
    a.height, q.fuel.cured, ?_⟩
  · exact Tincture.Discrete.reads d (fun X Y =>
      (rainbow p).noNeg_wires ((rainbow p).on X) ((rainbow p).on Y))
  · exact (q.fuel.basis q.fuel.helm).bright

theorem Masquerade.frostly [U.CI] {q : King Q} {c} (z : Masquerade q c) :
    Q.Frostly := by
  obtain ⟨f,b,_⟩ := z
  intro n
  refine flutter f.ofPost b.certain b.staff (fileMove p n) ?_ ?_
  · intro u v e i
    unfold mural
    rw [Print.stroke_base]
    exact pigment_file p n _
  · intro y X Y g i
    unfold mural
    rw [Print.stroke_aux,Print.stroke_aux]
    exact ((rainbow p).stored.move_wr ..).symm

theorem King.masquerade [Probe.SubLine.PatchAPI.{0}] [PIT.Rollout.Tools] [S.Pulls] [Fock.HotelLaw] :
    ∃ c, Masquerade q c := by
  obtain ⟨f,h⟩ := q.starts
  obtain ⟨_,w⟩ := h.runs
  exact ⟨_,f,h,w⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
