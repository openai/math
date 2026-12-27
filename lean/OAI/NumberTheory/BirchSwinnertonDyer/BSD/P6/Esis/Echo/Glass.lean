module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Echo.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Bridge

/-!
## Echo calculation on smooth forms

Each factor has complex cocycle A with imaginary part dF.
Thus the imaginary part of the external product has primitive

$$
  F\boxtimes\Re B + (-1)^{|A|}\Re A\boxtimes G.
$$

Pulling along slant multiplies the corresponding expression by
the square of the mass. Now apply the cone calculation of
`Couplet`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open CategoryTheory Plate
open scoped Common.Analytic

variable {D t : ℕ} [NeZero D]
variable {X : QP ℚ} {b : Book D t (X.scene here)} {l : Lantern X}

open ProdCat Polar
open Complex (I)

namespace Echo

variable {Y : QP ℚ}

/-- The real and imaginary parts of a global form (still smooth). -/
def re (A : tones X) : tones X :=
  (2:ℂ)⁻¹ • (A + (hall X).dRBar A)

def im (A : tones X) : tones X :=
  (2*I)⁻¹ • (A - (hall X).dRBar A)

lemma re_val (A : tones X) : (re A).val = rePart (hall X) A.val := rfl

lemma im_val (A : tones X) : (im A).val = imPart (hall X) A.val := rfl

lemma row_re (f : X ⟶ Y) (A) : row f (re A) = re (row f A) :=
  Subtype.ext (pull_rePart ..)

lemma row_im (f : X ⟶ Y) (A) : row f (im A) = im (row f A) :=
  Subtype.ext (pull_imPart ..)

lemma im_mul (A B : tones X) : im (A * B) = im A * re B + re A * im B := by
  simp only [im, re, Stage.dRBar_mul, smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, add_mul,
    mul_sub]
  module

lemma cycle_re {A : tones X} (h : (tones X).Cycle A) :
    (tones X).Cycle (re A) :=
  (h.add ((hall X).dRBar.cycle h)).smul _

lemma deg_re {A : tones X} {n} (h : (tones X).Deg n A) :
    (tones X).Deg n (re A) :=
  (h.add ((hall X).dRBar.deg₀ h)).smul _

/-- Primitive for the imaginary part of a product. -/
def fill (A F B G : tones X) : tones X :=
  F * re B + (tones X).odd (re A) * G

lemma d_fill {A F B G : tones X} (ha : (tones X).Cycle A)
    (hf : (tones X).d F = im A) (hb : (tones X).Cycle B)
    (hg : (tones X).d G = im B) :
    (tones X).d (fill A F B G) = im (A * B) := by
  rw [fill, map_add, Stage.dR_d_mul, Stage.dR_d_mul, hf, hg, DG.odd_odd,
    (cycle_re ha).odd.eq, (cycle_re hb).eq, zero_mul, mul_zero, add_zero, zero_add, im_mul]

lemma deg_fill {A F B G : tones X} {n}
    (ha : (tones X).Deg (n+1) A)
    (hf : (tones X).Deg n F)
    (hb : (tones X).Deg (n+1) B)
    (hg : (tones X).Deg n G) :
    (tones X).Deg (2*(n+1)-1) (fill A F B G) := by
  rw [show 2*(n+1)-1 = n+(n+1) by ring]
  refine (Stage.dR_deg_mul _ hf (deg_re hb)).add ?_
  rw [add_comm]
  exact Stage.dR_deg_mul _ (DG.deg_odd.mpr (deg_re ha)) hg

/-- Smooth input to the echo algebra. -/
structure Ringing (l : Lantern X) (A F : tones X) : Prop where
  cycle : (tones X).Cycle A
  d : (tones X).d F = im A
  real : beat l (re A) = (l.mass:ℂ) • re A
  pulse : beat l F = (l.mass:ℂ) • F

lemma Ringing.d_row {A F : tones X} (h : Ringing l A F) (f : Y ⟶ X) :
    (tones Y).d (row f F) = im (row f A) := by
  rw [DG.Hom.d_apply₀, h.d, row_im]

def fillBox (A F B G : tones X) : tones (X ×ᶜ X) :=
  fill (row (fst X X) A) (row (fst X X) F)
    (row (snd X X) B) (row (snd X X) G)

lemma d_fillBox {A F B G : tones X} (ha : Ringing l A F) (hb : Ringing l B G) :
    (tones (X ×ᶜ X)).d (fillBox A F B G) =
      im (row (fst X X) A * row (snd X X) B) :=
  d_fill ((row _).cycle ha.cycle) (ha.d_row _) ((row _).cycle hb.cycle) (hb.d_row _)

lemma hear_fillBox {A F B G : tones X} (ha : Ringing l A F) (hb : Ringing l B G) :
    hear l.slant (fillBox A F B G) = (l.mass:ℂ)^2 • fill A F B G := by
  rw [fillBox, fill, ← row_re, ← row_re, DG.Hom.odd_apply₀, map_add,
    slant_mul, slant_mul, ← DG.Hom.odd_apply₀,
    ha.pulse, ha.real, hb.pulse, hb.real, DG.odd_smul]
  simp only [fill, sq, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul]

variable {Ad : Submodule ℚ (hall X).Form}

lemma ringing (h : Flash b l) (r : Rime b Ad) (A F : tones X)
    (ha : A.val = r.α) (hf : F.val = r.g)
    (rc : (hall X).d r.α = 0) :
    Ringing l A F where
  cycle := (hall X).dR_cycle.mpr (by rw [ha]; exact rc)
  d := by
    refine (hall X).dR_ext ?_
    rw [Stage.dR_d_val, hf, r.primitive, im_val, ha]
  real := by
    apply resound h
    · rw [re_val, rePart_def, ha]
      exact (r.accent_α.add r.accent_α.bar).smul _
    · intro e
      rw [re_val, rePart_def, ha]
      exact ((r.fresh_α e).add (r.fresh_α e).bar).smul _
  pulse := resound h _ (hf.symm ▸ r.accent_g) fun e => hf.symm ▸ r.fresh_g e

lemma fill_val (r q : Rime b Ad) (A F B G : tones X)
    (ha : A.val = r.α) (hf : F.val = r.g)
    (hb : B.val = q.α) (hg : G.val = q.g)
    (rd : (hall X).Deg ((t:ℤ)+1) r.α) :
    (fill A F B G).val = pair r q := by
  rw [fill, Stage.dR_add_val, Stage.dR_mul_val, Stage.dR_mul_val,
    Stage.dR_odd_val, re_val, re_val, ha, hf, hb, hg,
    Stage.odd_of_deg _ (deg_rePart rd), smul_mul_assoc, pair,
    ← Nat.cast_add_one, zpow_natCast]

lemma echo_impl (h : Flash b l)
    (r q : Rime b Ad)
    (rs : ∀ x, (hall X).Good r.α x)
    (rc : (hall X).d r.α = 0)
    (rd : (hall X).Deg ((t:ℤ)+1) r.α)
    (qs : ∀ x, (hall X).Good q.α x)
    (qc : (hall X).d q.α = 0)
    (qd : (hall X).Deg ((t:ℤ)+1) q.α)
    (a : l.slant.cone.eval music) (ha : (l.slant.cone.eval music).Cycle a)
    (hz : (l.slant.toFiber music a).1.val =
      ear (fst X X) r.α * ear (snd X X) q.α)
    (ht : (l.slant.toFiber music a).2 = 0) :
    ∃ (c : tones X) (hc : (tones X).Cycle c),
      (tones X).Deg (2*((t:ℤ)+1)-1) c ∧ c.val = pair r q ∧
      (2*Complex.I)⁻¹ • ((l.slant.cone.eval music).cl a ha -
        hush.ev l.slant.cone ((l.slant.cone.eval music).cl a ha)) =
        (-(l.mass:ℂ)^2) • l.slant.π.ev music ((tones X).cl c hc) := by
  let A : tones X := ⟨r.α, rs⟩
  let B : tones X := ⟨q.α, qs⟩
  let F : tones X := ⟨r.g, r.smooth⟩
  let G : tones X := ⟨q.g, q.smooth⟩
  have ha' := ringing h r A F rfl rfl rc
  have hb' := ringing h q B G rfl rfl qc
  have he : (l.slant.toFiber music a).1 = row (fst X X) A * row (snd X X) B :=
    Subtype.ext hz
  obtain ⟨hc, eq⟩ := echo_algebra l.slant hush a ha
    (row (fst X X) A * row (snd X X) B) he ht (2*I)⁻¹ ((l.mass:ℂ)^2) (pow_ne_zero _ (by exact_mod_cast l.pos.ne'))
    (fillBox A F B G) (d_fillBox ha' hb')
    (fill A F B G) (hear_fillBox ha' hb')
  refine ⟨fill A F B G, hc, deg_fill ?_ ?_ ?_ ?_, fill_val r q _ _ _ _ rfl rfl rfl rfl rd,
    eq⟩
  · exact (hall X).dR_deg.mpr rd
  · exact (hall X).dR_deg.mpr r.degree
  · exact (hall X).dR_deg.mpr qd
  · exact (hall X).dR_deg.mpr q.degree

end Echo

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
