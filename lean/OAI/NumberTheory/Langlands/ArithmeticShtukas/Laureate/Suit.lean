module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Costume
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Chiffon

/-!
# Dress on
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp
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

open Camera Press DG.Brand
open scoped Ac

variable {G : Sweep.Grid} {s : Snapshot G r.a ap}
variable {X Y Z : x.Spool} {c : Q.Cycle} {l : Q.Pendant}

local notation "Rho" => rainbow p
local notation "star" => pearl Q s.y (tUnit _)
local notation "crown" => Q.diadem l c

namespace Showday

variable (h : Showday l c s)

abbrev jar : Tint x.Ws (Db p.Z.C).Obj where
  obj X := (Rho).wearing (h.P ⊗ₒ X)
  send f := printWire Rho ((pigment p).map (x.Ws.A.wl h.P f))
  send_aid X := by
    rw [Active.wl_aid,Stock.Fuse.map_aid]
    exact (Rho).wires.map_id ((Rho).on _)
  send_seq f g := by rw [Active.wl_seq,Stock.Fuse.map_seq,print_seq]
  send_add f g := by
    rw [Active.wl_add,Stock.Fuse.map_add]
    exact (Db.up (Rho).C).map_add

abbrev cost := max 1 (x.Ws.rank h.P)
lemma cost_high : 1 ≤ h.cost := le_max_left ..
lemma eased (X) : x.Ws.rank h.P * x.Ws.rank X ≤ h.cost * x.Ws.rank X :=
  mul_le_mul_of_nonneg_right (le_max_right ..) (x.Ws.rank_nonneg X)

abbrev pack (X) := (Rho).on (X ⊗ₒ h.P)
lemma packed (X) : len _ (h.pack X) ≤ h.cost * x.Ws.rank X := by
  change len _ ((Rho).F (X ⊗ₒ h.P)) ≤ _
  rw [Stock.len_eq,rainbow_rank]
  have e : x.Ws.rank (X ⊗ₒ h.P) = x.Ws.rank X * _ := x.Ws.port.rank_tensor ..
  rw [e,mul_comm]; exact h.eased X


omit [Probe.PricingAPI] in
private lemma priced (p : SSP.Prize Λ g base core) (Y : x.Spool)
    {Z : (Db p.Z.C).Obj} (e : (rainbow p).wearing Y ≅ Z) :
    (gold p).Icc 0 0 Z ∧ (gold p).mass Z = x.Ws.rank Y := by
  have h := (rainbow p).wearing_pure Y
  refine ⟨⟨fun _ b => (gold p).high_iso (h.1 b) e,(gold p).low_iso h.2 e⟩,?_⟩
  rw [← (gold p).mass_iso e]
  have z := (Db.price _).pure_Z h
  rw [Stock.wearing_Z,rainbow_rank,ray_zero,mul_one] at z
  exact Complex.ofReal_injective z.symm

lemma rates : h.jar.Rates (gold p) h.cost := by
  intro X
  obtain ⟨r,e⟩ := priced p (h.P ⊗ₒ X) (Iso.refl _)
  exact ⟨r,e.trans_le ((x.Ws.port.rank_tensor ..).trans_le (h.eased X))⟩

variable (i : Pixel G)
local notation "page" => s.page i
local notation "lens" => iris Q (s.pixel i)
local notation "stamp" => blot Q (s.pixel i) s.y


lemma bound [S.Pulls] [U.CI] [InkLaw] {D : r.a.D.Obj}
    {f : s.meter ⟶ D} {g : x.Ws.arr page Y}
    (d : (feeTint x).Reads (s.lettering i) g ((s.fee i).map f)) :
    (gold p).Icc 0 0 ((lens).obj (Q.c.j.ob D)) ∧
    (gold p).mass ((lens).obj (Q.c.j.ob D)) ≤ h.cost * x.Ws.rank Y := by
  obtain ⟨e⟩ := (h.q.listen (h.live i) d).out
  obtain ⟨r,e⟩ := priced p Y e
  exact ⟨r,e.trans_le (le_mul_of_one_le_left (x.Ws.rank_nonneg Y) h.cost_high)⟩


abbrev spin (i : DyeIndex) (D) :=
  vertex (h.dress.a.ob D) (l.thread h.k.l i)

abbrev move (f : x.Ws.arr X Y) :=
  (pigment p).map (x.Ws.A.wr f h.P)

variable [PrismLaw]
abbrev lace (X) := h.prism.lace h.q h.gloss s.y (X ⊗ₒ h.P)
abbrev tie (X) := h.lace X * (h.band X)⁻¹

/-- The costume to play in. -/
@[instance_reducible] def suit : Costume h.take s where
  cost := h.cost
  tandem := ground h.k' U
  pack := h.pack
  tie := h.tie
  spin := h.spin
  out := Q.c.j.ob
  right := Q.c.j.h.map
  left := h.move
  ink := h.jar
  matchbook := h.book

end Showday

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
