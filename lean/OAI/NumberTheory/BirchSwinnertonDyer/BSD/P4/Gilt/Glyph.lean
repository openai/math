module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gilt.Sheet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gilt.Shear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wisp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gilt.Malleable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Hull


set_option maxHeartbeats 30000

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gilt
open _root_.CategoryTheory CategoryTheory Category SharedCat Shore Landing
open P3.Raw Fax Sound Soundings Reflex Log

variable (B : Basin) {Y : Primary}
variable (m : Marking Y) (p q : Nat.Primes)
variable {β : ℝ} (hβ : 0 ≤ β)

local notation "W" => Torch B.toContext p
local notation "Φ" => Frac.functor (some p.val)

abbrev tablet := ((B.rock_valid B.bow).shore m.E)
local notation "X" => tablet B m
local notation "D" => Sheet.base B.toContext

abbrev Stamp := Gilt.Press (m.msg q) B.toContext (B.rock B.bow) 0

abbrev LocalArrow (hβ : 0 ≤ β) :=
  (Φ).obj W ⟶ (Φ).obj (band X p q hβ)

/-- The prescribed band on p-adic jets,
i.e., at each individual precision. -/
def pattern (β) (d : ℕ) (s : Stamp B m q) (n : ℕᵒᵖ) :
    W ⟶ (sampleAt B.R p n).obj (chunk X q β) :=
  B.lucid p ≫ sampleπ p (D).lamp n ≫ s.leaf β d D p n.unop

def Prescribed (γ : LocalArrow B m p q hβ) : Prop :=
  ∀ᶠ d in clears, (m.msg q).Loaded (dur 0 β) 0 d ∧
    ∀ s : Stamp B m q, ∃ y : W ⟶ oval X p q,
      Reads X p q y (pattern B m p q β d s) ∧
      (Φ).map (y ≫ sheer X p q hβ) = d • γ

def glyph : LocalArrow B m p q hβ :=
  Classical.epsilon (Prescribed B m p q hβ)

private lemma source_unit {d : ℕ} (hd : 0 < d) :
    IsIso (d • 𝟙 ((Φ).obj W)) := by
  have c : Adic.Complete p.val W :=
    (flat_currents B.R p (D).candle).complete.transport (lk D p).symm
  exact (Frac.isLocal_none_iff _).mp (c.local_frac p.prop) d hd

lemma has_stamp : Nonempty (Stamp B m q) :=
  can_press (m.msg q) 0 ((B.rock_valid B.bow).tag _)

variable {B m p q hβ} in
lemma Prescribed.unique {γ γ' : LocalArrow B m p q hβ}
    (h : Prescribed B m p q hβ γ) (h' : Prescribed B m p q hβ γ') :
    γ = γ' := by
  unfold Prescribed at h h'
  obtain ⟨d, hd, h, h'⟩ := clears_pos (h.and h')
  obtain ⟨s⟩ := has_stamp B m q
  obtain ⟨y,r,e⟩ := h.2 s
  obtain ⟨y',r',e'⟩ := h'.2 s
  have := source_unit B p hd
  rw [← cancel_epi (d • 𝟙 ((Φ).obj W)), Preadditive.nsmul_comp, Preadditive.nsmul_comp,
      id_comp, id_comp, ← e, ← e', Reads.unique hβ r r']

private lemma same_rim {w w' : (Φ).obj W ⟶ (Φ).obj ((X).floe p 0 0)}
    (e : w ≫ (Φ).map (lip X p q β) = w' ≫ (Φ).map (lip X p q β)) :
    w ≫ (Φ).map (rim X p q hβ) = w' ≫ (Φ).map (rim X p q hβ) := by
  obtain ⟨f,h⟩ := rim_via X p q hβ
  rw [← h, Functor.map_comp, ← assoc, e, assoc]

variable {m}
variable (t : m.Contact (Sheet.base B.toContext) (B.rock_valid B.bow))

abbrev Impulse (w : (Φ).obj W ⟶ (Φ).obj ((X).floe p 0 0)) : Prop :=
  (B.flareKnot p).frac.Lash (coral p ((X).Γ 0 0)).frac t.y w

theorem impulse_exists : ∃ w, Impulse B p t w :=
  Knot.draw (B.flareKnot p) _ (coral_tie p ((X).Γ 0 0)) t.y_potent

open Proj.Hom

private lemma mist_nsmul {U V : Raw B.R.A} (f : U.rational ⟶ V.rational) (d : ℕ) :
    mist (d • f) = d • mist f :=
  (Raw.baseChange B.R.W.aqΛ ⋙ cabin B.R).map_nsmul

private lemma impulse_read (ht : t.Matches q β)
    {w} (hw : Impulse B p t w)
    (d : ℕ) (g : (D).lamp ⟶ chunk X q β)
    (hg : g.rational = d • brush m D (B.rock_valid B.bow) 0 β q) :
    (d • w) ≫ (Φ).map (lip X p q β) =
      (Φ).map ((B.lucid p ≫ (power B.R p).map g) ≫ (opening B.R p).hom.app _) := by
  rw [assoc, (opening B.R p).hom.naturality, ← assoc, B.lucid_opening]
  apply ((hw.nsmul d).comp ((coral_map p (rawTop X q β)).post Φ)).settle
    ((B.lash_send p ((heart B.R).map g)).post Φ)
  erw [← mist_rational g, hg, mist_nsmul, Preadditive.nsmul_comp, ht β le_rfl]

theorem prescribed_impulse (ht : t.Matches q β) {w} (hw : Impulse B p t w) :
    Prescribed B m p q hβ (w ≫ (Φ).map (rim X p q hβ)) := by
  filter_upwards [clear_band m D (B.rock_valid B.bow) 0 β q] with d hd
  refine ⟨hd.1, fun s => ?_⟩
  obtain ⟨g,hg,col⟩ := hd.2 s
  obtain ⟨a,ha,r⟩ := lift_band X p q hβ (B.lucid p ≫ (power B.R p).map g)
  refine ⟨a ≫ brim X p q, ?_, ?_⟩
  · have e : pattern B m p q β d s =
        fun n => (B.lucid p ≫ (power B.R p).map g) ≫ sampleπ p _ n := by
      funext n
      erw [pattern, assoc, sample_natural, ← col]
      rfl
    exact e.symm ▸ r
  · rw [assoc, Functor.map_comp, ← Preadditive.nsmul_comp]
    apply same_rim
    rw [impulse_read B p q t ht hw d g hg, ← Functor.map_comp, ha]

variable (m) in
theorem prescribed_glyph : Prescribed B m p q hβ (glyph B m p q hβ) := by
  apply Classical.epsilon_spec
  obtain ⟨u,hu⟩ := m.exists_contact D (B.rock_valid B.bow) rfl {q} (fun _ => β)
  obtain ⟨w,hw⟩ := impulse_exists B p u
  exact ⟨_, prescribed_impulse B p q hβ u (hu q (by simp)) hw⟩

theorem impulse_glyph (ht : t.Matches q β) {w} (hw : Impulse B p t w) :
    w ≫ (Φ).map (rim X p q hβ) = glyph B m p q hβ :=
  (prescribed_impulse B p q hβ t ht hw).unique (prescribed_glyph ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gilt
