module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Near
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Probe
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.TautCap

/-!
# The license linking peek and decoder

P and Q are the local matrix tools for patching F into G.
They act on cap windows of F. A licensed probe has the relation

    P peek z = ↑ Q dec z

as read through the cap.

This module gives criteria and basic API. In particular it suffices
to prove the relation on the uncut slot at minimal fee.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Function DC Local

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G H : Fabric R D} {e : ℝ →+o D} {K L : Set D} {a b : ℝ}
  {r s d t : D}

/-- Admissible patch factor: injective with a bound on cokernel. -/
structure Taut.Lever (P : Taut F F e) (b : ℝ) : Prop where
  nonneg : 0 ≤ b
  inj (d : D) : Injective (P.cap ∅ d).f
  cover (d : D) (x : F.cap [e] ∅ d) :
    ∃ y, (P.cap ∅ (d + e b)).f y =
      (F.capUp [e] ∅ (le_add_of_nonneg_right (map_nonneg e nonneg))).f x

theorem Taut.Lever.lift {P : Taut F F e} (h : P.Lever b) (k : d + e b ≤ t)
    (v : d ≤ t) (x : F.cap [e] ∅ d) :
    ∃ y, (P.cap ∅ t).f y = (F.capUp [e] ∅ v).f x := by
  obtain ⟨y, hy⟩ := h.cover d x
  exact ⟨(F.capUp [e] ∅ k).f y, by rw [← P.cap_up, hy, capUp_up]⟩

theorem slotCap_res_step (G : Fabric R D) (S) (h : K ⊆ L) (d) (z : G.slot K d) :
    (G.slotCap S L d).f ((G.res h d).f z) =
      (G.capRes S h d).f ((G.slotCap S K d).f z) :=
  ((G.capResTo S h d).map_slot (G.to_res h d) z).symm

namespace Probe

/-- Decode in F cap straight from G slot. -/
abbrev read (p : Probe F G e b) (K : Set D) (d : D) :=
  (p.dec.cap K d).comp (G.slotCap [e] K d)

structure Licensed (p : Probe F G e b) (P Q : Taut F F e) : Prop extends p.OK where
  law {K : Set D} {d t} (k : d + e b ≤ t) (z : G.slot K d) :
    (P.cap K t).f ((F.slotCap [e] K t).f (((p.peekAt K).map k).f z)) =
      (F.capUp [e] K (((le_add_of_nonneg_right (map_nonneg e nonneg))).trans k)).f
        ((Q.cap K d).f ((p.read K d).f z))

variable (p : Probe F G e b)

theorem read_up (v : d ≤ t) (z : G.slot K d) :
    (p.read K t).f ((G.up K v).f z) = (F.capUp [e] K v).f ((p.read K d).f z) := by
  simp only [read, Hom.comp_f, LinearMap.comp_apply, p.dec.cap_up, slotCap_up_step]

theorem read_res (h : K ⊆ L) (z : G.slot K d) :
    (p.read L d).f ((G.res h d).f z) = (F.capRes [e] h d).f ((p.read K d).f z) := by
  simp only [read, Hom.comp_f, LinearMap.comp_apply, p.dec.cap_res, slotCap_res_step]

variable {p} {P Q : Taut F F e}

theorem licensed_of (s : p.OK)
    (law : ∀ (d : D) (z : G.slot ∅ d),
      (P.cap ∅ (d + e b)).f ((F.slotCap [e] ∅ _).f ((p.peek.map le_rfl).f z)) =
        (F.capUp [e] ∅ (le_add_of_nonneg_right s.nn)).f ((Q.cap ∅ d).f ((p.read ∅ d).f z))) :
    p.Licensed P Q := by
  refine ⟨s, ?_⟩
  intro K d t k z
  rw [← Op.post_apply _ le_rfl k, slotCap_up_step, ← P.cap_up,
    ← capUp_up _ _ _ (le_add_of_nonneg_right s.nn) k]
  obtain ⟨z, rfl⟩ := G.res_surj (Set.empty_subset K) _ z
  rw [peekAt, Op.cut_res_apply, slotCap_res_step, read_res, ← P.cap_res,
    ← Q.cap_res, law, capRes_up]

theorem OK.dec_extend_enc (s : p.OK) {S}
    (h : G.CapGuard e S K) (g : F.CapGuard e S K) (d : D) :
    (p.dec.extend g d).comp (p.enc.extend h d) = DC.id _ := by
  rw [← Taut.comp_extend, s.dec_enc, Taut.id_extend]

theorem OK.dec_extend_bij (s : p.OK) {S}
    (h : G.CapGuard e S K) (g : F.CapGuard e S K) (d : D) :
    Bijective (p.dec.extend g d).f := by
  have left : LeftInverse (p.enc.extend h d).f (p.dec.extend g d).f :=
    fun x ↦ congrArg (fun f ↦ Hom.f f x) (s.symm.dec_extend_enc g h d)
  exact ⟨left.injective, fun x ↦ ⟨_, congrArg (fun f ↦ Hom.f f x) (s.dec_extend_enc h g d)⟩⟩

theorem OK.dec_cap_bij (s : p.OK) (K : Set D) (d : D) :
    Bijective (p.dec.cap K d).f :=
  s.dec_extend_bij (G.capGuard_one e K) (F.capGuard_one e K) d

/-- Near-pin square also with verticals read, i.e. decoder after capping. -/
theorem OK.read_lace (s : p.OK) (v : d ≤ t) (g : G.NearPin e K (t - d)) :
    Lace (G.up K v) (F.capUp [e] K v) (p.read K d) (p.read K t) :=
  (g.lace v).trans (Lace.of_bij (g.lace v).bot
    (s.dec_cap_bij K d) (s.dec_cap_bij K t) (fun x ↦ (p.dec.cap_up K v x).symm))

/-- Solving the license equation suffices. The price above the slot only
has to be near-pin on G (as well as paying the peek fee). -/
theorem Licensed.solve (l : p.Licensed P Q) (hF : F.RadReg e K) (hG : G.RadReg e K)
    (inj : ∀ d, Injective (Q.cap K d).f)
    (k : d + e b ≤ t) (g : G.NearPin e K (t - d))
    (x : F.slot K t) (y : F.cap [e] K d)
    (eqn : (P.cap K t).f ((F.slotCap [e] K t).f x) =
      (F.capUp [e] K (l.toOK.earn k)).f ((Q.cap K d).f y)) :
    ∃ z : G.slot K d, ((p.peekAt K).map k).f z = x ∧ (p.read K d).f z = y := by
  let u : d ≤ t + e b := (l.toOK.earn k).trans (le_add_of_nonneg_right l.toOK.nn)
  have n := g.trans (hG.nearPin_of (le_add_of_nonneg_right l.toOK.nn) l.nonneg le_rfl)
  have sq := l.toOK.read_lace u n
  have sqeq : (p.read K _).f (((p.veilAt K).map le_rfl).f x) =
      (F.capUp [e] K u).f y := by
    apply inj
    apply hF.capUp_injective _ l.nonneg
    rw [← l.law le_rfl, l.toOK.pv_apply, slotCap_up_step, ← P.cap_up,
      ← Q.cap_up, eqn, capUp_up, capUp_up]
  obtain ⟨z, hz, hzy⟩ := sq.pull sqeq
  refine ⟨z, ?_, hzy⟩
  exact l.toOK.symm.peekAt_inj (hF.monic l.nonneg) t ((l.toOK.vp_apply k le_rfl z).trans hz)

theorem OK.peekAt_injective_of_near (s : p.OK)
    (hG : G.RadReg e K) (k : d + e b ≤ t) (g : G.NearPin e K (t - d)) :
    Injective ((p.peekAt K).map k).f := by
  intro x y eqn
  let u : d ≤ t + e b := (s.earn k).trans (le_add_of_nonneg_right s.nn)
  have n := g.trans (hG.nearPin_of (le_add_of_nonneg_right s.nn) s.nonneg le_rfl)
  apply (n.lace u).top
  rw [← s.vp_apply k le_rfl, ← s.vp_apply k le_rfl, eqn]

end Probe

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
