module

public import OAI.NumberTheory.BSD.C07.Local.Assembly.Beacon
public import OAI.NumberTheory.BSD.C07.Local.RotationAPI
public import OAI.NumberTheory.BSD.C07.Local.Align.API
public import OAI.NumberTheory.BSD.C07.Local.Cube.Coefficient
public import OAI.NumberTheory.BSD.C07.Local.Cube.Link
public import OAI.NumberTheory.BSD.C12.Test.Point

/-!
# From matches to common forced rotations
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

open RankCircuits EC
open scoped Quaternion

variable {S : ArithSys} {E : Geo} {p : goodPrimes E}
variable {ω : ((S.goodEnv E).place p).Eval}

variable [RFClosed] [SlotAPI]
variable {P : Probes E S.A.N}
variable {κ : Type} [Finite κ]
variable {D : Kit S E ⊤ κ} {K : ℝ}

namespace Beacon

def c (b : Beacon S E p ω) (P : Probes E S.A.N) : ℍ :=
  b.twin.coeff (P.point b.pt)

abbrev Test (b : Beacon S E p ω) (h : Ready D K P)
    {a : κ → ℚ} (ha : ∀ i, 0 < a i) (B : Box) (w : ℝ) :=
  Matches
    ((D.mask (.diag a)).lower b.pt B w)
    ((D.mask (.diag a)).upper b.r (h.special ha).pre B w)
    (b.c P) p.val.val

structure Correct (b : Beacon S E p ω) (P : Probes E S.A.N) : Prop where
  test {η : Type} [Finite η] [Nonempty η] {D : Kit S E ⊤ η} {K : ℝ}
    (h : Ready D K P) {a : η → ℚ} (ha : ∀ i, 0 < a i) (B : Box) (w : ℝ) : b.Test h ha B w

variable [Nonempty κ]
variable {b : Beacon S E p ω}

omit [RFClosed] [SlotAPI] in
private theorem ones (κ : Type) : ∀ i, 0 < (fun _ : κ => (1 : ℚ)) i :=
  fun _ => zero_lt_one

omit [SlotAPI] [Nonempty κ] in
private theorem rho (h : Ready D K P) {a : κ → ℚ} (ha : ∀ i, 0 < a i) :
    0 < (D.pkt.R (.diag a)).rho :=
  (h.rho_diag ha).symm ▸ widthProd_pos ha

omit [RFClosed] [SlotAPI] in
private theorem pos (p : goodPrimes E) : 0 < (p.val.val : ℝ) :=
  Nat.cast_pos.mpr p.val.property.pos

/-- Obtain a unit rotation, using a witness kit. -/
theorem Correct.spin (hb : b.Correct P) (h : Ready D K P) :
    ∃ g : Spin, (Z.mk (logp p) g).mark = b.c P := by
  apply exists_spin (pos p)
  let B : Box := default
  apply (hb.test h (ones κ) B 0).norm
  change 0 < (b.pt.obj ((D.pkt.R _).slot B 0)).vol
  rw [b.pt.vol_obj, (h.special (ones κ)).pre.slot_rank]
  exact mul_pos (rho h (ones κ)) B.m_pos

theorem Correct.exit (hb : b.Correct P) {g : Spin}
    (hg : (Z.mk (logp p) g).mark = b.c P)
    (h : Ready D K P) {a : κ → ℚ} (ha : ∀ i, 0 < a i) :
    (D.mask (.diag a)).Exit b.r (h.special ha).pre g :=
  fun B w => (hb.test h ha B w).map _ hg

variable [Probes.API] [Probes.PointAPI] [EP.EulerAPI]

omit [RFClosed] [SlotAPI] in
private theorem trace (hp : P.Good S.k.N) {g : Spin}
    (hg : (Z.mk (logp p) g).mark = b.c P) :
    2 * Real.sqrt p.val.val * (g : ℍ).re = frobTrace E p := by
  have he : 2 * (b.c P).re = frobTrace E p :=
    b.twin.coeff_re (hp.point b.pt).api rfl rfl rfl rfl
  rw [← hg, logp, mark_log (pos p), Quaternion.re_smul, smul_eq_mul] at he
  rwa [mul_assoc]

variable [AC.BarePlace.EvalGap] [AC.Place.ResidueGap] [Frob.TwinAPI]

theorem force (hp : P.Good S.k.N)
    (hb : ∀ {p ω} (b : Beacon S E p ω), b.Correct P)
    (h : Ready D K P) :
    ∃ R, Forced (S := S) P R := by
  let b : ∀ p ω, Beacon S E p ω := fun _ _ => Beacon.nonempty.some
  choose g hg using fun p ω => (hb (b p ω)).spin h
  have cont (p) : Continuous (g p) :=
    (h.special (ones κ)).continuous_of_exit (h.cross (ones κ)) (rho h (ones κ)) p (g p)
      (fun ω => ⟨_, (hb _).exit (hg p ω) h (ones κ)⟩)
  let R : Rot (S.goodEnv E) ⊤ := ⟨g, fun p => (cont p).measurable⟩
  refine ⟨R, fun p ω => trace hp (hg p ω), ?_⟩
  intro η _ _ D K h a ha
  exact (h.special ha).raw_of_exit (h.cross ha) R (fun p ω => ⟨_, (hb _).exit (hg p ω) h ha⟩)

end Beacon
end OAI.NumberTheory.BSD.C07.Local
