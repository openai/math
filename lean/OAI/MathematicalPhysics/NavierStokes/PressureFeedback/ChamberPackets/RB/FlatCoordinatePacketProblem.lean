module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Propel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.PacketAlgebra
public import OAI.Analysis.VectorCalculus.Adjugate


open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set Function
open scoped ContDiff Topology
open scoped Analysis.NormEstimates.FastNormed FastVector PressureFeedback.ChamberPackets.FastPacket

namespace PressureFeedback.ChamberPackets.RB

open Cargo

variable {p : CostBounds}

/-- Parameters of a packet problem. Size `p` fixed throughout. -/
structure Desk (p : CostBounds) where
  c : Camera p
  f : Staff
  h : f.Propels c
  r : Axes
  hr : Active c f r
  /-- Working Hölder order will be `n+1`. -/
  n : ℕ
  hk : n + 1 ∈ Icc 2 350
  tier : Fin 6
  /-- Time for starting the integral in `Dynamic`.
  Setting it to the end time gives a static projection solve. -/
  a : ℝ
  ha : a ∈ f.period
  /-- Level for support. -/
  l : ℝ
  hl : l ∈ Icc (100 : ℝ) 110

namespace Desk

variable (d : Desk p)

abbrev k := d.n + 1
abbrev w := d.c.w d.tier
abbrev ok := d.h.ok

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Working section norm: spatial `Sharp`. -/
abbrev E (f : R3 → F) (b : ℝ) := Sharp p d.k f b

/-- Working packet, degree ≤ `m`. Sharp price `b`, QC price `q`. -/
abbrev Pack (m : ℕ) (f : ℝ → World → F) (b q : ℝ) :=
  Packet d.c d.k d.w m f b q

end

/-- Support and angular rule for momenta. -/
structure Tight (K : Field) : Prop where
  lives (t) : Lives (K t) (cabins d.c d.l)
  zoned (t) : Zoned (K t) (d.c.A d.l)

/-- Angular rule for velocity. -/
def Wide (Z : Field) : Prop :=
  ∀ t, Zoned (Z t) (d.c.A (d.l + 1))

/-! ### Coefficients

`O` inverse probe-free; `B` change from probe-free to true.
`J` scalar matrix, Jacobian determinant of change.
-/

def B (t : ℝ) (z : World) : Mat 3 3 :=
  1 + d.r.Δ t z

def J (t : ℝ) (z : World) : Mat 3 3 :=
  (d.B t z).det • 1

def D (t : ℝ) (z : World) : Mat 3 3 :=
  transp (d.B t z) * d.B t z - d.J t z

/-! ### Equations -/

/-- Probe-free physical momentum. -/
def mom (K : Field) : Field := fun t z => transp (d.r.O t z) (K t z)

/-- Effective momentum to use for projection. -/
def N (K Z : Field) : Field :=
  d.mom K - fun t z => d.D t z (Z t z)

/-- Effective output velocity. -/
def U (Z : Field) : Field := fun t z => d.J t z (Z t z)

/-- Projection, in one section of fixed time and offset `b`.
Always in probe-free geometry. -/
def P (t : ℝ) (b : Ang) : (R3 → R3) → R3 → R3 :=
  d.c.vent (slice (d.f.o.Y t) b)

/-- Velocity equation. -/
def Fits (K Z : Field) (ε : ℝ) : Prop :=
  ∀ t b, d.E
    (slice (d.U Z t) b - d.P t b (slice (d.N K Z t) b))
    ε

/-- Slope for momentum. -/
def kick (Z : Field) : Field := fun t z => cross (d.r.O t z (Z t z)) (d.f.η z)

/-- Primitive equation for momentum. `g` free term. -/
def Dynamic (g K Z : Field) : Prop :=
  K = g + prim d.a d.f.b (d.kick Z)

/-! ### Problem -/

/-- Data for the packet problem. The QC input budget can be
much larger than the weighted one. -/
structure Request (g : Field) (n : ℕ) (b q : ℝ) : Prop where
  size : n ≤ 4 * p.M
  term : d.Pack n g b q
  tight : d.Tight g
  floor : b ≤ q
  ceiling : q ≤ p.x 28 * b

/-- Solution, with prices and tolerance. -/
structure Reply (g K Z : Field) (m : ℕ) (b q ε : ℝ) : Prop where
  momentum : d.Pack m K b q
  velocity : d.Pack m Z b q
  tight : d.Tight K
  wide : d.Wide Z
  fits : d.Fits K Z ε
  dynamic : d.Dynamic g K Z

/-- The rough Euler packet solve. Degree grows additively;
QC price permitted a large extra factor.

Static case: just an approximate projection. Dynamic case:
use coercivity credentials and assume slightly lower input QC ratio.
-/
def Returns : Prop :=
  ∀ ⦃g n b q⦄, d.Request g n b q →
    (d.a = d.f.b ∨ (d.l = 100 ∧ n ≤ 2 * p.M ∧ q ≤ p.x 18 * b ∧ Coerces d.c d.f)) →
    ∃ K Z, d.Reply g K Z (n + p.M) (p.a 905 * b) (p.x 5 * q) (b / p.x 1.17)

/-! ### Localization -/

theorem law : Subrate d.w := d.ok.weights.law _

theorem bound : d.k ≤ 390 := d.hk.2.trans (by decide)

theorem short : d.f.b - d.a ≤ 2 :=
  (sub_le_self _ (d.h.woven.start.trans d.ha.1)).trans d.h.woven.stop

theorem level : d.l ∈ Icc (50 : ℝ) 150 :=
  ⟨le_trans (by norm_num) d.hl.1, d.hl.2.trans (by norm_num)⟩

theorem inner : d.c.A 0 ⊆ d.c.A d.l :=
  d.ok.A.mono (le_trans (by norm_num) d.hl.1)

theorem wider : d.c.A d.l ⊆ d.c.A (d.l + 1) :=
  d.ok.A.mono (le_add_of_nonneg_right zero_le_one)

theorem outer : d.c.A (d.l + 1) ⊆ d.c.A 150 :=
  d.ok.A.mono ((add_le_add_left d.hl.2 1).trans (by norm_num))

theorem inner_cabins : cabins d.c 0 ⊆ cabins d.c d.l :=
  d.ok.cabins_mono (le_trans (by norm_num) d.hl.1)

theorem outer_cabins : cabins d.c d.l ⊆ cabins d.c 200 :=
  d.ok.cabins_mono (d.hl.2.trans (by norm_num))

theorem core : cabins d.c d.l ⊆ d.c.C 500 :=
  d.ok.cabins_inside (d.hl.2.trans (by norm_num)) (by norm_num)

theorem AW {i} (hi : i ≤ 1000) : d.c.A i ⊆ d.c.W 1000 :=
  (d.ok.A.mono hi).trans (d.ok.AW.trans (d.ok.W.mono (by norm_num)))

/-- Zoning automatically tightens on momentum supports. -/
theorem narrow {K : Field}
    (hl : ∀ t, Lives (K t) (cabins d.c d.l))
    (hz : ∀ t, Zoned (K t) (d.c.W 1000)) :
    d.Tight K := by
  refine ⟨hl, ?_⟩
  intro t x hx
  by_cases hx' : x ∈ d.c.B d.l
  · exact hz t x (disjoint_left.mp d.ok.BW
      (d.ok.B.mono (d.hl.2.trans (by norm_num)) hx'))
  · exact (hl t).zoned x (not_or.mpr ⟨hx, hx'⟩)

theorem localize {K : Field}
    (hl : ∀ t, Lives (K t) (d.c.A 0)) : d.Tight K :=
  ⟨fun t => (hl t).mono (d.inner.trans subset_union_left), fun t => (hl t).zoned.mono d.inner⟩

variable {d} {K Z : Field}

namespace Tight

theorem wide (h : d.Tight K) : d.Wide K :=
  fun t => (h.zoned t).mono d.wider

theorem core (h : d.Tight K) (t) : Lives (K t) (d.c.C 500) :=
  (h.lives t).mono d.core

theorem zero : d.Tight 0 :=
  d.localize (fun _ _ _ _ => rfl)

theorem add (h : d.Tight K) (j : d.Tight Z) : d.Tight (K + Z) :=
  ⟨fun t => (h.lives t).add (j.lives t), fun t => (h.zoned t).add (j.zoned t)⟩

theorem sub (h : d.Tight K) (j : d.Tight Z) : d.Tight (K - Z) :=
  ⟨fun t => (h.lives t).sub (j.lives t), fun t => (h.zoned t).sub (j.zoned t)⟩

theorem smul (h : d.Tight K) (s : ℝ) : d.Tight (s • K) :=
  ⟨fun t => (h.lives t).smul' _, fun t => (h.zoned t).mask (fun _ => s)⟩

theorem prim (h : d.Tight K) : d.Tight (prim d.a d.f.b K) :=
  ⟨lives_prim h.lives _ _, zoned_prim h.zoned _ _⟩

theorem mom (h : d.Tight K) : d.Tight (d.mom K) := by
  constructor
  · intro t x hx b
    rw [Desk.mom, h.lives _ x hx, map_zero]
  · intro t x hx b b'
    rw [Desk.mom, Desk.mom, h.zoned _ x hx b b', (d.hr.zone t).mono d.inner _ hx b b']

end Tight

namespace Wide

theorem outer (h : d.Wide Z) (t) : Zoned (Z t) (d.c.A 150) :=
  (h t).mono d.outer

theorem zero : d.Wide 0 :=
  Tight.zero.wide

theorem add (h : d.Wide K) (j : d.Wide Z) : d.Wide (K + Z) :=
  fun t => (h t).add (j t)

theorem smul (h : d.Wide Z) (s : ℝ) : d.Wide (s • Z) :=
  fun t => (h t).mask (fun _ => s)

end Wide

theorem momentum_tight (h : ∀ t, Zoned (Z t) (d.c.W 1000)) :
    d.Tight (fun t z => cross (Z t z) (d.f.η z)) := by
  apply d.narrow
  · intro t x hx b
    dsimp only
    rw [d.hr.eta_lives.mono d.inner_cabins x hx, cross_zero_right]
  · intro t x hx b b'
    dsimp only
    rw [h t x hx b b', d.hr.eta_zoned.mono (d.AW (by norm_num)) _ hx b b']

theorem Wide.kick (h : d.Wide Z) : d.Tight (d.kick Z) := by
  apply momentum_tight
  intro t x hx b b'
  dsimp only
  rw [(h.outer t).mono (d.AW (by norm_num)) x hx b b',
      (d.hr.zone t).mono (d.AW (by norm_num)) x hx b b']

variable (d)

theorem B_out (t) {z} (h : z.1 ∉ d.c.A 0) : d.B t z = 1 := by
  cases z
  rw [B, d.hr.lives t _ h, add_zero]

theorem J_out (t) {z} (h : z.1 ∉ d.c.A 0) : d.J t z = 1 := by
  rw [J, d.B_out t h]
  simp

theorem D_out (t) {z} (h : z.1 ∉ d.c.A 0) : d.D t z = 0 := by
  simp only [D, d.B_out t h, d.J_out t h, transp_one, one_mul, sub_self]

def drag (Z : Field) : Field := fun t z => d.D t z (Z t z)

def slip (Z : Field) : Field := fun t z => (1 - d.J t z) (Z t z)

theorem N_eq (K Z) : d.N K Z = d.mom K - d.drag Z := rfl

theorem U_eq (Z) : d.U Z = Z - d.slip Z := by
  funext t z
  simp [U, slip]

theorem tight_drag (Z) : d.Tight (d.drag Z) := by
  refine d.localize ?_
  intro t x hx b
  rw [drag, d.D_out _ hx]
  rfl

theorem tight_slip (Z) : d.Tight (d.slip Z) := by
  refine d.localize ?_
  intro t x hx b
  rw [slip, d.J_out _ hx, sub_self]
  rfl

variable {d}

theorem Tight.N (h : d.Tight K) (Z) : d.Tight (d.N K Z) :=
  h.mom.sub (d.tight_drag Z)

theorem Wide.U (h : d.Wide Z) : d.Wide (d.U Z) := by
  rw [d.U_eq]
  exact fun t => (h t).sub ((d.tight_slip Z).wide t)

/-! ### Elementary linearity -/

section
variable (d)

theorem kick_add (X Y) : d.kick (X + Y) = d.kick X + d.kick Y := by
  funext t z
  simp [kick, cross_add_left]

theorem kick_smul (r : ℝ) (X) : d.kick (r • X) = r • d.kick X := by
  funext t z
  simp [kick, cross_smul_left]

theorem U_add (X Y) : d.U (X + Y) = d.U X + d.U Y := by
  funext t z
  simp [U]

theorem U_smul (r : ℝ) (X) : d.U (r • X) = r • d.U X := by
  funext t z
  exact map_smul (d.J t z) r (X t z)

theorem N_add (M K X Y) : d.N (M + K) (X + Y) = d.N M X + d.N K Y := by
  funext t z
  simp only [N, mom, Pi.add_apply, Pi.sub_apply, map_add]
  exact add_sub_add_comm ..

theorem N_smul (r : ℝ) (K X) : d.N (r • K) (r • X) = r • d.N K X := by
  funext t z
  simp [N, mom, smul_sub]

end

theorem Dynamic.smul {g} (h : d.Dynamic g K Z) (r : ℝ) :
    d.Dynamic (r • g) (r • K) (r • Z) := by
  rw [Dynamic, d.kick_smul, prim_smul, h, smul_add]

/-! ### Elementary budget management -/

theorem Fits.weaken {ε ε'} (h : d.Fits K Z ε) (hε : ε ≤ ε') : d.Fits K Z ε' :=
  fun t b => (h t b).weaken hε

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → World → F} {m : ℕ} {b q b' q' : ℝ}

theorem Pack.relax (h : d.Pack m f b q) (hb : b ≤ b') (hq : q ≤ q') :
    d.Pack m f b' q' :=
  h.weaken d.law hb hq

theorem Pack.reprice (h : d.Pack m f b q) (h₀ : 0 ≤ b')
    (hb : ∀ t, Priced p d.k (d.w t) (f t) b') :
    d.Pack m f b' q :=
  ⟨h₀, h.good, h.cyclic, h.through, hb, h.ultra⟩

variable [CompleteSpace F]

theorem Pack.scale (h : d.Pack m f b q) (r : ℝ) :
    d.Pack m (r • f) (|r| * b) (|r| * q) :=
  h.const_smul d.law r

theorem Pack.grow {m'} (h : d.Pack m f b q)
    (hm : m ≤ m') (hb : b ≤ b') (hq : q ≤ q') : d.Pack m' f b' q' :=
  (h.relax hb hq).raise hm

theorem Pack.section_cost [p.Ready] (h : d.Pack m f b q)
    (hm : m ≤ 1000 * p.M) (t i) : d.E (slice (f t) i) (p.a 701 * b) := by
  have : (m : ℝ) ≤ 1000 * p.M := by exact_mod_cast hm
  exact ((h.strong p.V_pos d.law i).sharp t).weaken (by spend [this, h.nonneg])

end

end Desk

/-!
## Packet coefficients of the projected solve

Costs in `Pack`. Lose small additive probe degree `toe` per
coefficient, none per probe-free coefficient. The degree estimate
is crucial for Picard: we can afford a large number of iterations
without any intermediate truncation.
-/

namespace Desk

variable (d : Desk p)

section

variable (p) [p.Ready]

/-- Total degree growth permitted through Picard. -/
theorem toes : (p.N + 10) * (20 * toe p) ≤ p.M := by
  have ht : (toe p : ℝ) ≤ p.S ^ (0.005 : ℝ) + 1 := (Nat.ceil_lt_add_one (by spend [])).le
  have : ((p.N : ℝ) + 10) * (20 * toe p) ≤ p.M := by spend [ht]
  exact_mod_cast this

theorem toe_le : toe p ≤ p.M := by
  refine le_trans ?_ (toes p)
  exact le_trans (by omega : toe p ≤ 20 * toe p) (Nat.le_mul_of_pos_left _ (by omega))

end

/-! ### Geometry packets at solver order -/

theorem downgrade {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m} {g : ℝ → World → F} {b q}
    (h : Packet d.c 380 (d.c.w 0) m g b q) : d.Pack m g b q :=
  (h.order (d.hk.2.trans (by decide))).lower_rate d.law
    (d.ok.weights.weaken (Fin.zero_le _))

theorem O_pack : d.Pack 0 d.r.O (p.a 885) (p.a 885) :=
  d.downgrade d.hr.fixed

theorem ηo_pack : d.Pack 0 (fun _ => d.f.o.η) (p.a 885) (p.a 885) :=
  d.downgrade d.hr.eta_muted

theorem Δ_pack : d.Pack (toe p) d.r.Δ (p.G ^ (-0.005 : ℝ)) (p.a 885) :=
  d.downgrade d.hr.bit

theorem δη_pack :
    d.Pack (toe p) (fun _ => d.f.η - d.f.o.η) (p.G ^ (-0.005 : ℝ)) (p.a 885) :=
  d.downgrade d.hr.eta

theorem one_pack {m} : d.Pack m (fun _ _ => (1 : Mat 3 3)) 1 1 := by
  simpa only [norm_one] using
    (Packet.const (c := d.c) (k := d.k) (N := m) d.law (1 : Mat 3 3))

section
variable {d} {m} {b q} {g : ℝ → World → Mat 3 3}

theorem Pack.transpose (h : d.Pack m g b q) :
    d.Pack m (fun t z => transp (g t z)) b q := by
  simpa only [one_mul] using! h.map_le _ d.law norm_transpCLM_le

end

section
variable [p.Ready]

theorem η_pack : d.Pack (toe p) (fun _ => d.f.η) (2 * p.a 885) (2 * p.a 885) := by
  have h := d.δη_pack.add (d.ηo_pack.raise (Nat.zero_le _))
  apply Pack.relax (h.congr fun t z => (sub_add_cancel _ _).symm) <;> spend []

theorem B_pack : d.Pack (toe p) d.B (2 * p.a 885) (2 * p.a 885) := by
  apply Pack.relax (d.one_pack.add d.Δ_pack) <;> spend []

end

/-! ### Polynomial Jacobian expansion -/

variable [p.Ready]

theorem J_pack :
    d.Pack (3 * toe p) (fun t z => 1 - d.J t z) (p.G ^ (-0.00498 : ℝ)) (p.a 885.02) := by
  have := toe_le p
  have hd : toe p ≤ 1000 * p.M := by omega
  have adj := (d.one_pack.bilin_le _ d.Δ_pack d.law hd hd norm_adjug₃CLM_le).add
    (d.Δ_pack.bilin_le _ d.B_pack d.law hd hd norm_adjug₃CLM_le)
  have h := (adj.bilin_one _ d.B_pack d.law (by omega) hd
    (ContinuousLinearMap.norm_compL_le ..)).add (d.Δ_pack.raise (by omega))
  refine Pack.grow ((h.neg d.law).congr ?_) (by omega) (by spend []) (by spend [])
  intro t z
  have he := adjug_sub_adjug (d.B t z) 1
  rw [show d.B t z - 1 = d.r.Δ t z from add_sub_cancel_left .., adjug_one] at he
  simp only [Pi.neg_apply, Pi.add_apply, ← he]
  change 1 - _ = -((adjug (d.B t z) - 1) * d.B t z + _)
  rw [sub_mul, adjug_mul_self, one_mul, B, J, B, sub_add, add_sub_cancel_right, neg_sub]

private theorem D_poly (A : Mat 3 3) (j : Mat 3 3) :
    transp (1 + A) * (1 + A) - j =
      A + transp A * (1 + A) + (1 - j) := by
  rw [transp_add, transp_one, add_mul, one_mul]
  abel

theorem D_pack : d.Pack (3 * toe p) d.D (p.G ^ (-0.00496 : ℝ)) (p.a 885.03) := by
  have := toe_le p
  have hd : toe p ≤ 1000 * p.M := by omega
  have h := d.Δ_pack.transpose.bilin_one _ d.B_pack d.law hd hd
    (ContinuousLinearMap.norm_compL_le ..)
  have g := ((d.Δ_pack.raise (show toe p ≤ 3 * toe p by omega)).add
    (h.raise (by omega))).add d.J_pack
  exact Pack.relax (g.congr fun t z => D_poly (d.r.Δ t z) (d.J t z))
    (by spend []) (by spend [])

/-! ### Operator fees on packets -/

variable {d} {m : ℕ} {K Z : Field} {b q : ℝ}

theorem Pack.mom (h : d.Pack m K b q) (hm : m ≤ 1000 * p.M) :
    d.Pack m (d.mom K) (p.a 886 * b) (p.a 886 * q) :=
  Pack.grow (d.O_pack.transpose.clm h d.law (Nat.zero_le _) hm)
    (by omega) (by spend [h.nonneg]) (by spend [h.qc_nonneg])

theorem Pack.drag (h : d.Pack m Z b q) (hm : m ≤ 1000 * p.M) :
    d.Pack (m + 3 * toe p) (d.drag Z) (p.G ^ (-0.00495 : ℝ) * b) (p.a 886 * q) := by
  have := toe_le p
  exact Pack.grow (d.D_pack.clm h d.law (by omega) hm)
    (by omega) (by spend [h.nonneg]) (by spend [h.qc_nonneg])

theorem Pack.slip (h : d.Pack m Z b q) (hm : m ≤ 1000 * p.M) :
    d.Pack (m + 3 * toe p) (d.slip Z) (p.G ^ (-0.00495 : ℝ) * b) (p.a 886 * q) := by
  have := toe_le p
  exact Pack.grow (d.J_pack.clm h d.law (by omega) hm)
    (by omega) (by spend [h.nonneg]) (by spend [h.qc_nonneg])

theorem Pack.N (h : d.Pack m K b q) (j : d.Pack m Z b q) (hm : m ≤ 1000 * p.M) :
    d.Pack (m + 3 * toe p) (d.N K Z) (p.a 887 * b) (p.a 887 * q) :=
  Pack.relax (((h.mom hm).raise (Nat.le_add_right ..)).sub (j.drag hm) d.law)
    (by spend [h.nonneg]) (by spend [h.qc_nonneg])

theorem Pack.U (h : d.Pack m Z b q) (hm : m ≤ 1000 * p.M) :
    d.Pack (m + 3 * toe p) (d.U Z) (2 * b) (p.a 887 * q) := by
  rw [d.U_eq]
  exact Pack.relax ((h.raise (Nat.le_add_right ..)).sub (h.slip hm) d.law)
    (by spend [h.nonneg]) (by spend [h.qc_nonneg])

theorem Pack.momentum (h : d.Pack m Z b q) (hm : m ≤ 1000 * p.M) :
    d.Pack (m + toe p) (fun t z => cross (Z t z) (d.f.η z))
      (p.a 885.1 * b) (p.a 885.1 * q) := by
  have := toe_le p
  exact Pack.relax (h.bilin_one _ d.η_pack d.law hm (by omega) norm_crossCLM_le)
    (by spend [h.nonneg]) (by spend [h.qc_nonneg])

theorem Pack.labels (h : d.Pack m Z b q) (hm : m ≤ 1000 * p.M) :
    d.Pack m (fun t z => d.r.O t z (Z t z)) (p.a 885.1 * b) (p.a 885.1 * q) :=
  Pack.grow (d.O_pack.clm h d.law (Nat.zero_le _) hm)
    (by omega) (by spend [h.nonneg]) (by spend [h.qc_nonneg])

theorem Pack.kick (h : d.Pack m Z b q) (hm : m ≤ 1000 * p.M) :
    d.Pack (m + toe p) (d.kick Z) (p.a 886 * b) (p.a 886 * q) :=
  ((h.labels hm).momentum hm).relax (by spend [h.nonneg]) (by spend [h.qc_nonneg])

/-! ### Coefficients on sections -/

section
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : ℕ} {f g : R3 → F}

theorem lift_E (hd : Sharp p n (fderiv ℝ f) q)
    (hv : ∀ x, ‖f x‖ ≤ b) (hs : ContDiff ℝ ∞ f) :
    Sharp p (n + 1) f (2 * b + 3 * p.V⁻¹ * q) :=
  hd.of_fderiv_value (fun x _ => hv x) hs (convex_univ) (by constructor <;> norm_num)
    (by spend [])

omit [p.Ready]

theorem nn (h : Sharp p n f b) : 0 ≤ b := h.nonneg univ_nonempty

theorem value (h : Sharp p n f b) (x) : ‖f x‖ ≤ b := h.norm_le trivial

theorem via (h : Sharp p n f b) (hb : b ≤ q) (e : ∀ x, g x = f x) :
    Sharp p n g q := by
  rw [funext e]
  exact h.weaken hb

theorem map_E (L : F →L[ℝ] G) (hL : ‖L‖ ≤ 1) (h : Sharp p n f b) :
    Sharp p n (fun x => L (f x)) b :=
  (h.map L).weaken (mul_le_of_le_one_left (nn h) hL)

theorem transpose_E {g : R3 → Mat 3 3} (h : Sharp p n g b) :
    Sharp p n (fun x => transp (g x)) b :=
  map_E _ norm_transpCLM_le h

theorem cross_E {f g : R3 → R3} (h : Sharp p n f b) (j : Sharp p n g q) :
    Sharp p n (fun x => cross (f x) (g x)) (2 * (b * q)) :=
  h.bilin_one _ norm_crossCLM_le j

theorem dot_E {f g : R3 → R3} (h : Sharp p n f b) (j : Sharp p n g q) :
    Sharp p n (fun x => dot (f x) (g x)) (2 * (b * q)) :=
  h.bilin_one _ norm_dotCLM_le j

end

variable (d)

theorem O_E (t i) : d.E (slice (d.r.O t) i) (p.a 886) :=
  (d.O_pack.section_cost (Nat.zero_le _) t i).weaken (by spend [])

theorem ηo_E (i) : d.E (slice d.f.o.η i) (p.a 886) :=
  (d.ηo_pack.section_cost (Nat.zero_le _) 0 i).weaken (by spend [])

theorem η_E (i) : d.E (slice d.f.η i) (p.a 886) :=
  (d.η_pack.section_cost (by have := toe_le p; omega) 0 i).weaken (by spend [])

theorem δη_E (i) : d.E (slice (d.f.η - d.f.o.η) i) (p.G ^ (-0.00495 : ℝ)) :=
  (d.δη_pack.section_cost (by have := toe_le p; omega) 0 i).weaken (by spend [])

theorem J_E (t i) : d.E (slice (fun z => 1 - d.J t z) i) (p.G ^ (-0.00495 : ℝ)) :=
  (d.J_pack.section_cost (by have := toe_le p; omega) t i).weaken (by spend [])

theorem D_E (t i) : d.E (slice (d.D t) i) (p.G ^ (-0.00495 : ℝ)) :=
  (d.D_pack.section_cost (by have := toe_le p; omega) t i).weaken (by spend [])

/-! ### Regularity and dynamics -/

omit [p.Ready] in
theorem good_mom (h : Good K) : Good (d.mom K) :=
  d.O_pack.transpose.good.clm h

theorem good_N (h : Good K) (g : Good Z) : Good (d.N K Z) :=
  (d.good_mom h).sub (d.D_pack.good.clm g)

theorem good_kick (h : Good Z) : Good (d.kick Z) :=
  (d.O_pack.good.clm h).bilin d.η_pack.good (crossCLM ℝ)

variable {d}

theorem Dynamic.add {g g' K' Z'} (h : d.Dynamic g K Z) (h' : d.Dynamic g' K' Z')
    (hz : Good Z) (hz' : Good Z') :
    d.Dynamic (g + g') (K + K') (Z + Z') := by
  rw [Dynamic, d.kick_add, (d.good_kick hz).prim_add (d.good_kick hz'), h, h']
  exact add_add_add_comm ..

/-! ### Projection inputs -/

variable (d)

omit [p.Ready]
variable [KernelLaw p]

theorem P_sharp {f : R3 → R3} (hf : ContDiff ℝ ∞ f)
    (hs : support f ⊆ d.c.C 500) (h : d.E f b) (t i) :
    ContDiff ℝ ∞ (d.P t i f) ∧ d.E (d.P t i f) (p.a 882 * b) :=
  KernelLaw.vent_sharp d.ok (d.h.woven.muted.moves i) (d.h.sustains.space t i)
    d.bound hf hs h

theorem P_sup {f : R3 → R3} (hf : ContDiff ℝ ∞ f)
    (hs : support f ⊆ d.c.C 500) (h : d.E f b)
    (hq : ∀ x, ‖f x‖ ≤ q) (hle : b ≤ p.V * q) (t i x) :
    ‖d.P t i f x‖ ≤ p.L ^ 2 * q :=
  KernelLaw.vent_sup d.ok (d.h.woven.muted.moves i) (d.h.sustains.space t i)
    d.bound hf hs h hq hle x

theorem vent : VentBound d.c d.f.o.Y :=
  KernelLaw.vent d.ok d.h.sustains.toLook

variable {d}

theorem Pack.mimic (h : d.Pack m K b q) (ht : d.Tight K) (hm : m ≤ 1000 * p.M) :
    ∃ v, Mimic d.c d.f.o.Y d.k d.w m d.l K v b q :=
  d.vent.mimic d.bound hm d.level (.inr ⟨_, rfl⟩) h ht.core ht.zoned

end Desk

end PressureFeedback.ChamberPackets.RB

end

end OAI.MathematicalPhysics.NavierStokes
