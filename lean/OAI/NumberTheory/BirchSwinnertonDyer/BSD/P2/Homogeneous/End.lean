module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous.Packing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Display

/-!
# Reading the rates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous

open Filter
open scoped NNReal

variable {ι : Type} {P : ι → Pencil}

structure Batch (P : ι → Pencil) where
  a : ι → ℚ
  pos : ∀ i, 0 < a i
  p : Pole
  pin : p.IsPin
  e : Term (Marker P)
  t : ℝ

namespace Batch

variable (B : Batch P)

def recipe (F : Level) : Recipe P :=
  ⟨F,fun i ↦ (B.a i : ℝ)/(P i).deg, B.p, B.e, B.t⟩

variable [Fintype ι]

structure Ready (F : Level) : Prop where
  high : ∀ i, (P i).AtLevel F
  valid : B.p.Valid F
  markers : ∀ m ∈ B.e.vars, m.AtLevel F
  pack : Boost P F

lemma eventually_ready [∀ i, (P i).IsArith] : ∀ᶠ F in atTop, B.Ready F := by
  have step (m : Marker P) : ∀ᶠ F in atTop, m.AtLevel F := by
    cases m with
    | pin d => exact d.eventually_atLevel.mono fun _ h _ ↦ h
    | jet => exact Pencil.eventually_goodPoint ..
  filter_upwards [eventually_all.mpr (fun i ↦ (P i).eventually_atLevel),B.p.eventually_atLevel,
    (eventually_all_finset B.e.vars).mpr (fun m _ ↦ step m),boost (P:=P)] with F h v m p
  exact ⟨h,⟨B.pin,v⟩,m,p⟩

namespace Ready

variable {B} {F : Level} {q : ℚ} (h : B.Ready F) (u : Factorial)

def lab (hq : 0 < q) : Lab P :=
  ⟨⟨u,F,1,zero_lt_one⟩,q • B.a,(q : ℝ) • B.p,q,by positivity,h.high,h.valid.smul _⟩

lemma fits (hq : 0 < q) : (h.lab u hq).Matches (B.recipe F) where
  F := rfl
  pole := rfl
  ready := h.markers
  deg n := by
    funext i
    change ⌊(n.factorial*(q : ℝ)) * ((B.a i : ℝ)/(P i).deg)⌋₊ =
      ⌊(q * B.a i)*n.factorial/(P i).deg⌋₊
    have eq : (n.factorial*(q : ℝ)) * ((B.a i : ℝ)/(P i).deg) =
        (( (q * B.a i)*n.factorial/(P i).deg : ℚ) : ℝ) := by push_cast; ring
    rw [eq]
    exact congrArg Int.toNat (Rat.floor_cast _)

include h
lemma full {r : ℝ} (hr : (B.recipe F).Thick r) : (B.recipe F).Full r :=
  Recipe.full h.pack (fun i ↦ div_pos (by exact_mod_cast B.pos i) (by exact_mod_cast (P i).deg_pos)) hr

variable [∀ i, (P i).IsArith]

private lemma compare [DecidableEq ι] (hq : 0 < q) {e : Term (Marker P)}
    (he : ∀ m ∈ e.vars, m.AtLevel F)
    (eq : e.eval ((h.lab u hq).C.mark P (h.lab u hq).a (h.lab u hq).p) =
      B.e.eval (h.lab u hq).sensor) (r : ℝ) :
    (B.recipe F).Thick ((Canvas.volume B.a * F.degree) * r) ↔
      r ≤ reference u P (q • B.a) (q*B.p.width) e B.t / q := by
  let L := h.lab u hq
  have charac (r : ℝ) : (B.recipe F).Thick r ↔ r ≤ L.rate (B.recipe F) :=
    ⟨fun hr ↦ Lab.of_full (h.fits u hq) (h.full hr), Lab.thick (h.fits u hq)⟩
  rw [charac,Lab.rate]
  change _ ≤ SharedCat.size ((B.e.eval L.sensor).level B.t) * _ ↔ _
  rw [← eq,Canvas.size_eval _ L.valid he]
  change _ ≤ Canvas.volume (q • B.a)/1 * reference u P (q • B.a) ((q : ℝ) • B.p).width e B.t *
    ((F.degree * 1) / (q : ℝ)^power ι) ↔ _
  have vol : Canvas.volume (q • B.a) = (q : ℝ)^Nat.card ι * Canvas.volume B.a := by
    simp [Canvas.volume_eq_prod,Finset.prod_mul_distrib,Nat.card_eq_fintype_card]
  rw [vol,Pole.width_smul]
  rw [← mul_le_mul_iff_right₀ (mul_pos (Canvas.volume_pos B.pos)
    (by exact_mod_cast F.degree_pos : (0 : ℝ) < F.degree)) (b:=r)]
  have qp : (0 : ℝ) < q := by positivity
  apply eq_iff_iff.mp
  congr 1
  rw [power,pow_succ]
  field_simp

/-- Characterization by samples on a cofinal set of scales
(not just factorial scales). Full samples equivalent by `full`. -/
theorem criterion (r : ℝ) :
    (B.recipe F).Thick ((Canvas.volume B.a * F.degree) * r) ↔
      r ≤ reference u P B.a B.p.width B.e B.t := by
  classical
  have eq := h.compare u (q:=1) zero_lt_one h.markers
    (by apply Term.eval_congr; intro m _; simp [Lab.sensor,lab]) r
  simpa using eq

theorem criterion_rescale (hq : 0 < q) (r : ℝ) :
    (B.recipe F).Thick ((Canvas.volume B.a * F.degree) * r) ↔
      r ≤ reference u P (q • B.a) (q*B.p.width)
        (B.e.bind fun m ↦ .scale (.atom m) (q : ℝ)⁻¹) B.t / q := by
  classical
  refine h.compare u hq (fun m hm ↦ h.markers m ?_) (by rw [Term.eval_bind]; rfl) _
  simpa [Term.mem_vars_bind] using hm

end Ready

end Batch

variable [Finite ι] [∀ i, (P i).IsArith]

theorem rescale (u v : Factorial) {a : ι → ℚ} (ha : ∀ i, 0 < a i) (w : ℝ)
    (e : Term (Marker P)) (t : ℝ) (q : ℚ) (hq : 0 < q) :
    reference u P (q • a) (q * w)
      (e.bind fun m ↦ .scale (.atom m) (q : ℝ)⁻¹) t =
      q * reference v P a w e t := by
  let := Fintype.ofFinite ι
  let B : Batch P := ⟨a,ha,w • Pole.H,Pole.isPin_H.smul w,e,t⟩
  obtain ⟨F,h⟩ := B.eventually_ready.exists
  have qp : (0 : ℝ) < q := by positivity
  rw [mul_comm _ (reference v ..), ← div_eq_iff qp.ne']
  have eq r := (h.criterion_rescale u hq r).symm.trans (h.criterion v r)
  have bw : B.p.width = w := by simp [B]
  simp only [bw] at eq
  exact le_antisymm ((eq _).mp le_rfl) ((eq _).mpr le_rfl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous
