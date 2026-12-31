module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Air


/-!
# Printability from one salable full coupon
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac


section
variable {I : Type} {U : UFrame I} {g : I → Gear} {X : Wire g} {N : Type*}
    (p : Crate U g N X) (a : N → ℝ)

variable {p a} {L : Shelves g}

lemma basement (ha : p.Room a)
    (slice : ∀ i t, (L i).sal ((p.stall i).slice t)) :
    ∃ F, p.Thick a F ∧ (∀ i x, F i ≤ (p.stall i).slice (a x)) ∧ ∀ i, (L i).sal (F i) := by
  cases isEmpty_or_nonempty N
  · exact ⟨fun _ => ⊤, fun _ _ _ => le_top, fun _ x => isEmptyElim x, fun _ => Shelf.top ..⟩
  obtain ⟨-,u,-,h⟩ := ha
  have bdd : BddAbove (Set.range a) := ⟨u, Set.forall_mem_range.mpr h⟩
  have anti (i) : Antitone (p.stall i).slice :=
    fun _ _ le => Depths.D_anti (mul_le_mul_of_nonneg_left le (p.stall i).width_pos.le) _
  refine ⟨fun i => (p.stall i).slice (⨆ x, a x), ?_, ?_, fun i => slice i _⟩
  · exact fun _ _ hb => anti _ (ciSup_le hb)
  · exact fun _ x => anti _ (le_ciSup bdd x)

def Copies (p : Crate U g N X) (L : Shelves g) : Prop :=
  ∀ a, p.Room a → ∃ E, p.Full a E ∧ p.Thick a E ∧ ∀ i, (L i).sal (E i)

lemma copies (slice : ∀ i t, (L i).sal ((p.stall i).slice t))
    (h : ∀ a, p.Room a → ∃ E, p.Full a E ∧ ∀ i, (L i).sal (E i)) :
    Copies p L := by
  intro a ha
  obtain ⟨E,full,sal⟩ := h a ha
  obtain ⟨F,thick,small,f⟩ := basement ha slice
  have pays : p.Pays a F := by
    intro n ε pos
    refine .of_forall (fun i x _ => ?_)
    have le : F i ≤ (p.stall i).bill a x := (small i _).trans le_sup_right
    rw [gap_eq_zero.mpr le]
    exact (mul_pos pos (mul_pos (p.stall i).width_pos (p.stall i).mass_pos)).le
  exact ⟨E ⊔ F, ⟨full.pays.sup pays,
      fun _ k => (full.spans _ k).trans (.of_eventually (.of_forall (fun _ => le_sup_left)))⟩,
    fun i t u => (thick i t u).trans le_sup_right, fun i => (L i).sup (sal i) (f i)⟩

lemma special_swap {K J : Plate g X} {r}
    (h : p.Special K r) (eq : ∀ᶠ i in U.f, K i = J i) : p.Special J r where
  healthy := h.healthy
  value := h.value
  ker_pays ha := (h.ker_pays ha).mono (eq.mono (fun _ e => e.ge))
  slice_full {t} ht := by
    have u := h.slice_full ht
    have same : ∀ᶠ i in U.f, K i ⊔ p.slice t i = J i ⊔ p.slice t i :=
      eq.mono (fun i hi => by rw [hi])
    exact ⟨u.pays.mono (same.mono (fun _ e => e.ge)),
      fun _ k => (u.spans _ k).trans (.of_eventually (same.mono (fun _ e => e.le)))⟩

lemma money_earned {σ : Type} {O : Pillar.Orchard σ}
    {r : Register U g O.S X} {x}
    (c : Copies r.crate L) (gilt : r.crate.Gilt O x)
    (fiscal : r.Fiscal (O.gross x)) :
    r.Promising O L x where
  wide := gilt.wide
  fiscal := fiscal
  pay := gilt.pay
  leak a b u v _ := gilt.leak a b u v
  printable := by
    intro a ha
    obtain ⟨E,v,t,s⟩ := c a ha
    exact fiscal.sticker_of ha v t (.of_forall s)

end

open Lander Place Cabinet Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {B : Backdrop} [QLinear B.N] {m : Actual B p}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {t : Timbral m} {g : Foundry B S} {s : g.Shop} {H : Fleet B.rates p}
    (w : m.Warranty s l H)
variable {Z : Finset ℕ} {σ : Type} (L : Legend l y Z σ)
    (z : Island l y)
    {I : Type} (U : UFrame I) (c : I → Cabin) (e : I → ℝ)
    (ρ : I → Badge → ℕ) (A : Badges)

variable {P : Legend.Patch l} {ω : FrostCode S.clock.totalDim} {f : Face}
variable {w L z U ρ A}
variable (h : Episode t w L z U ρ A P ω f)
include h

namespace Episode
variable [U.CI]

lemma copies_bank :
    Copies (bank t w L z U c e ρ A) (dStack t z c e) := by
  apply copies
  · intro i d
    have q := ((station (t.back z.v.a) (c i).V).door.on_top (span_pos (e i))
      (linkWire t z c ρ A g i)).tau_push (1*d)
    rw [Mor.push_top, tau_range] at q
    exact q
  · intro a ha
    obtain ⟨E,vis,full⟩ := h.witness c ((bank_room ..).mp ha)
    exact ⟨_,full,fun i => Shows.on_stamp w h.gold.valid (vis i)⟩

open Chief

lemma special_bank
    {r} (gross : L.O.gross (hue L z A) = r)
    (sky : t.Sky U (rows z c) ρ A r)
    {K} (auth : t.Auth U (rows z c) ρ A r K) :
    (bank t w L z U c e ρ A).Special
      ((dVessel t w z c e ρ A).ker K) (L.O.gross (hue L z A)) := by
  subst r
  rw [bank_eq]
  exact (h.mineral c e).salary K (Shed.Sky.auth_peak _ sky auth)

end Episode

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
