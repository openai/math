module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.Beat

/-! Shape of a connected system. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song

open Common Filter Function Topology
open scoped Nat LocalNorm

variable [Palette] {p : Nat.Primes}
    {K : Type} [NontriviallyNormedField K] [LocalFld K]
    {e : AlgebraicClosure ℚ →+* AlgebraicClosure K}

local notation "Ka" => AlgebraicClosure K
local notation "O" => Gauss ℤ_[p]
local notation "G" => GalAbs K
local notation "rest" => GalAbs.ratRest e
local notation "β" g:max => Units.val (beta p (rest g))
local notation "drop" => gRed p
local notation "gal" g:max => AlgEquiv.restrictScalars ℚ (g : G)

local notation "Pts" => refE.pts Ka

variable (p K) in
/-- A p-divisible subgroup for taking fibers. -/
structure Hall where
  H : AddSubgroup (Pts)
  gal_mem {x} (h : x ∈ H) (g : G) : gal g • x ∈ H
  div_mem {x} (h : x ∈ H) (k : ℕ) : ∃ y ∈ H, (p.val ^ k) • y = x

def Rod.hall (B : Rod p e) : Hall p K where
  H := B.H
  gal_mem := B.gal_mem
  div_mem hx _ := B.div_mem hx (NeZero.pos _)

namespace Hall
variable (M : Hall p K) {x y : refE.pts (AlgebraicClosure K)}

/-- A fiber. -/
def Row (k : ℕ) (x : Pts) := {y // y ∈ M.H ∧ (p.val ^ k) • y = x}

lemma nonempty_row (k : ℕ) (hx : x ∈ M.H) : Nonempty (M.Row k x) := by
  obtain ⟨y,h,e⟩ := M.div_mem hx k
  exact ⟨⟨y,h,e⟩⟩

instance (k : ℕ) (x : Pts) : Finite (M.Row k x) :=
  ((finite_nsmul (NeZero.ne (p.val ^ k)) x).subset (show
    {y | y ∈ M.H ∧ (p.val ^ k) • y = x} ⊆ _ from fun _ h => h.2)).to_subtype

def slide (k : ℕ) (x : Pts) {s : Pts} (hs : s ∈ M.H) :
    M.Row k x ≃ M.Row k (x + (p.val ^ k) • s) where
  toFun r := ⟨r.val + s, M.H.add_mem r.property.1 hs, by rw [smul_add, r.property.2]⟩
  invFun r := ⟨r.val - s, M.H.sub_mem r.property.1 hs, by rw [smul_sub, r.property.2, add_sub_cancel_right]⟩
  left_inv _ := Subtype.ext (add_sub_cancel_right ..)
  right_inv _ := Subtype.ext (sub_add_cancel ..)

def echo (k : ℕ) (g : G) (h : gal g • y = x) :
    M.Row k x ≃ M.Row k y where
  toFun r := ⟨(gal g)⁻¹ • r.val, M.gal_mem r.property.1 g⁻¹,
    by rw [smul_comm, r.property.2, ← h, inv_smul_smul]⟩
  invFun r := ⟨gal g • r.val, M.gal_mem r.property.1 g,
    by rw [smul_comm, r.property.2, h]⟩
  left_inv _ := Subtype.ext (smul_inv_smul ..)
  right_inv _ := Subtype.ext (inv_smul_smul ..)

lemma gal_echo {k} {g : G} (h : gal g • y = x) (r : M.Row k x) :
    gal g • (M.echo k g h r).val = r.val := smul_inv_smul ..

end Hall

/-- Coherent system of units on the connected group, with base point there. -/
structure Voice (B : Rod p e) where
  s : Pts
  mem : s ∈ B.H
  fixed (g : G) : gal g • s = s
  val : ℕ → Pts → Ka
  gal_eq (g : G) (k : ℕ) {x} (hx : x ∈ B.H) : g (val k x) = val k (gal g • x)
  unit (k : ℕ) {x} (hx : x ∈ B.H) : ‖val k x‖ = 1
  dist (k n : ℕ) {x} (hx : x ∈ B.H) :
    (∏ᶠ r : B.hall.Row n x, val (k+n) r.val) = val k x

def Beat.move {B : Rod p e} (a : Beat B) (j : ℕ) : Pts := (p.val ^ j) • a.x

lemma Beat.move_mem {B : Rod p e} (a : Beat B) (j : ℕ) : a.move j ∈ B.H :=
  B.H.nsmul_mem a.mem _

lemma Beat.fixed_move {B : Rod p e} (a : Beat B) (j : ℕ) (g : G) :
    gal g • a.move j = a.move j := by rw [move, smul_comm, a.fixed]

lemma Beat.move_zero {B : Rod p e} (j : ℕ) : (0 : Beat B).move j = 0 := smul_zero ..

section Lower
omit [Palette]

def lower (x : Ka) : K := Function.invFun (algebraMap K Ka) x

lemma lower_eq {x : Ka} (hx : ∀ g : G, g x = x) : algebraMap K Ka (lower x) = x :=
  Function.invFun_eq (IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed (k := K) x).mpr hx))

end Lower

namespace Voice

variable {B : Rod p e} (V : Voice B)

def telegram (a : Beat B) (j : ℕ) : K := lower (V.val 0 (V.s + a.move j))

lemma telegram_up (a : Beat B) (j : ℕ) :
    algebraMap K Ka (V.telegram a j) = V.val 0 (V.s + a.move j) :=
  lower_eq fun g => by
    rw [V.gal_eq g 0 (B.H.add_mem V.mem (a.move_mem j)), smul_add, V.fixed, a.fixed_move]

lemma norm_telegram (a : Beat B) (j : ℕ) : ‖V.telegram a j‖ = 1 := by
  rw [← norm_algebraMap' Ka, telegram_up]
  exact V.unit 0 (B.H.add_mem V.mem (a.move_mem j))

abbrev S (k : ℕ) := B.hall.Row k V.s

abbrev τ (k : ℕ) (g : G) : Equiv.Perm (V.S k) := B.hall.echo k g (V.fixed g)

/-- Uniform shift continuity. -/
def Quiet (a : Beat B) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, ∀ x ∈ B.H,
    ‖V.val k (x + a.move j) / V.val k x - 1‖ < ε

lemma ne (k : ℕ) {x} (hx : x ∈ B.H) : V.val k x ≠ 0 :=
  norm_ne_zero_iff.mp (ne_zero_of_eq_one (V.unit _ hx))

lemma quiet_zero : V.Quiet 0 :=
  fun ε he => Eventually.of_forall fun j k x hx => by simpa [Beat.move_zero, V.ne k hx]

/-- Unit lifts matching the connected coordinates. -/
def Notes (k n t : ℕ) (v : V.S k → Oˣ) : Prop :=
  ∀ i : V.S k, t • i.val = note p e n (B.idm * (v i).val)

lemma Notes.act {k n t : ℕ} {v : V.S k → Oˣ} (h : V.Notes k n t v)
    (g : G) (i : V.S k) :
    drop n (B.idm * (β g * (v (V.τ k g i)).val)) = drop n (B.idm * (v i).val) := by
  apply (note_inj p e n).mp
  rw [mul_left_comm, ← gal_note p e (B.fixes g), ← h, ← h, smul_comm,
      B.hall.gal_echo (V.fixed g)]

lemma prod_shift (a : Beat B) (k j : ℕ) :
    (∏ᶠ i : V.S k, V.val k (i.val + a.move j)) =
      algebraMap K Ka (V.telegram a (k+j)) := by
  rw [telegram_up, show a.move (k+j) = (p.val ^ k) • a.move j by rw [Beat.move, pow_add, mul_smul]; rfl]
  rw [← V.dist 0 k (B.H.add_mem V.mem (B.H.nsmul_mem (a.move_mem j) (p.val ^ k))), zero_add]
  exact finprod_comp_equiv (B.hall.slide k V.s (a.move_mem j)) (f := fun r => V.val k r.val)

end Voice
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song
