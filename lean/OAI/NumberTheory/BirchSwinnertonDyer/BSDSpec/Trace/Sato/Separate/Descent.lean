module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Fan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Sato
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Glows.Scalars
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complex

/-!
# Using the descended group

Finish the group claims after coset descent (`Envelope`). Then, given
a maximal compact of the similitude kernel, identify the commutants.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
namespace Separate

open Matrix

open Abelian BSD BSD.Common Filter

variable {K : Type} [Field K] [NumberField K] [Places K]
  {n : Type} [Fintype n] [DecidableEq n]
  {V : Stack (Galois K) n} {ok : FPlace K → Prop} {P : Matrix n n ℂ}

lemma view_away (p : Nat.Primes) : ∃ c : View, c.ℓ ≠ p := by
  obtain ⟨ℓ, h⟩ := exists_ne p
  exact ⟨⟨ℓ, padicComplex ℓ⟩, h⟩

lemma viewExists : Nonempty View := by
  obtain ⟨c, -⟩ := view_away default
  exact ⟨c⟩

abbrev jewels (V : Stack (Galois K) n) (ok : FPlace K → Prop) (d : ℕ) :=
  {t | Jewel (standard K) (fun c => tpow d (V c)) ok t}

lemma powers_glow (hf : Fan (standard K) V ok P) (d : ℕ) :
    Glows (standard K) (fun c => tpow d (V c)) ok d :=
  by simpa only [one_mul] using hf.toGlows.powers d

private lemma dense_comm {M : Subgroup (GL n ℂ)} {S : Type} (r : S → M)
    (hd : ZDense M (Set.range r))
    {d : ℕ} (t : Matrix (Fin d → n) (Fin d → n) ℂ)
    (h : ∀ s, Commute (mpow d (r s).val.val) t) (x : M) :
    Commute (mpow d x.val.val) t := by
  have hm (i j) : (fun g => mpow d g.val.val i j) ∈ reg M :=
    RegFn.prod (u := Finset.univ) fun k _ => reg_entry M (i k) (j k)
  have ht (i j) : (fun _ => t i j) ∈ reg M := RegFn.const _
  apply Matrix.ext
  intro i j
  exact congrFun (hd.ext_range
    (RegFn.matrix_mul hm ht i j) (RegFn.matrix_mul ht hm i j)
    (fun s => congrFun (congrFun (h s).eq i) j)) x

private lemma span_comm {m : Type} [Fintype m]
    {s : Set (Matrix m m ℂ)} {t a : Matrix m m ℂ}
    (ht : t ∈ Submodule.span ℂ s) (h : ∀ t ∈ s, Commute a t) :
    Commute a t := by
  induction ht using Submodule.span_induction with
  | mem _ ht => exact h _ ht
  | zero => exact .zero_right _
  | add _ _ _ _ h k => exact h.add_right k
  | smul _ _ _ h => exact h.smul_right _

section
variable [Nonempty n]

lemma pairing_ne (hf : Fan (standard K) V ok P) : P ≠ 0 :=
  fun h => hf.det_ne (by rw [h, det_zero])

private lemma simil (hf : Fan (standard K) V ok P) (c₀ : View)
    (M : Subgroup (GL n ℂ)) (j : View → Galois K →* M)
    (hj : ∀ c g, (j c g).val = V c g)
    (hd : ZDense M (Set.range (j c₀))) :
    ∃ χ : M →* ℂ, (∀ x : M, x.val.valᵀ * P * x.val.val = χ x • P) ∧
      (⇑χ) ∈ reg M ∧ ∀ c, χ.comp (j c) = cyclo K c.ℓ := by
  obtain ⟨i,b,h⟩ : ∃ i b, P i b ≠ 0 := by
    by_contra! h; exact pairing_ne hf (Matrix.ext h)
  let L (x : M) := x.val.valᵀ * P * x.val.val
  let r (x : M) := L x i b / P i b
  have regL (i b) : (fun x => L x i b) ∈ reg M :=
    RegFn.matrix_mul (RegFn.matrix_mul
      (fun i b => reg_entry M b i) (fun i b => RegFn.const (P i b))) (reg_entry M) i b
  have regr : r ∈ reg M := RegFn.mul (regL i b) (RegFn.const _)
  have he c g : L (j c g) = cyclo K c.ℓ g • P := by
    unfold L; rw [hj, hf.scale]
  have hc c g : r (j c g) = cyclo K c.ℓ g := by
    unfold r; rw [he]; exact mul_div_cancel_right₀ _ h
  have hL (x : M) : x.val.valᵀ * P * x.val.val = r x • P := by
    ext i b
    exact congrFun (hd.ext_range (regL i b) (RegFn.mul regr (RegFn.const (P i b)))
      (fun g => by rw [he, hc]; rfl)) x
  refine ⟨⟨⟨r, ?_⟩, fun x y => ?_⟩, hL, regr, fun c => MonoidHom.ext (hc c)⟩
  · simpa using hc c₀ 1
  · change r (x * y) = r x * r y
    refine smul_left_injective ℂ (pairing_ne hf) ?_
    dsimp only
    rw [← hL, Subgroup.coe_mul, Units.val_mul, transpose_mul, mul_assoc _ _ P,
      mul_assoc, ← mul_assoc _ _ y.val.val, hL,
      smul_mul_assoc, mul_smul_comm, ← mul_assoc, hL, mul_smul]

lemma exists_envelope (hf : Fan (standard K) V ok P) (hb : Box (standard K) V ok) :
    ∃ M χ j, Envelope V P M χ j := by
  obtain ⟨c₀⟩ := viewExists
  obtain ⟨M, hq, hm⟩ := hb.group
  have hm' (c g) : V c g ∈ M := by rw [hm c]; exact le_zcl ⟨g, rfl⟩
  let j (c) := (V c).codRestrict M (hm' c)
  have hd (c) : ZDense M (Set.range (j c)) :=
    zdense_range_iff.mpr fun g hg =>
      mem_zcl.mp (show g ∈ zcl (V c).range by rw [← hm]; exact hg)
  obtain ⟨χ, hL, hreg, he⟩ := simil hf c₀ M j (fun _ _ => rfl) (hd c₀)
  exact ⟨M, χ, j, hq, (hm c₀).symm ▸ isReductive_zcl_range (hf.ss c₀),
    (hm c₀).symm ▸ hf.toGlows.scalars c₀, hL, hreg, he, fun _ => rfl, hd⟩

end

/-! ### Fix a maximal compact -/

structure Setup (V : Stack (Galois K) n) (ok : FPlace K → Prop) (P : Matrix n n ℂ)
    (M : Subgroup (GL n ℂ)) (χ : M →* ℂ) (j : View → Galois K →* M)
    (U : Subgroup (GL n ℂ)) : Prop where
  hn : Nonempty n
  fan : Fan (standard K) V ok P
  box : Box (standard K) V ok
  env : Envelope V P M χ j
  maxcp : IsMaxCompact (charKer χ) U

namespace Setup

variable {M U : Subgroup (GL n ℂ)} {χ : M →* ℂ} {j : View → Galois K →* M}
  (h : Setup V ok P M χ j U)

include h

lemma incl : U ≤ M := h.maxcp.le.trans (charKer_le _)

lemma val_j (c g) : (j c g).val = V c g := DFunLike.congr_fun (h.env.extends_rep c) g

lemma reductiveKer : IsReductive (charKer χ) := h.env.reductive.charKer h.env.regular

lemma square (z : ℂ) (a : M) (ha : a.val.val = z • 1) : χ a = z^2 := by
  have := h.hn
  apply smul_left_injective ℂ (pairing_ne h.fan)
  dsimp only
  rw [← h.env.simil, ha]
  simp [sq, mul_smul]

lemma normalize (x : M) (z : ℂ) (hz : χ x = z^2) :
    ∃ y : charKer χ, z • y.val.val = x.val.val := by
  have ne : χ x ≠ 0 := (Group.isUnit x).map χ |>.ne_zero
  obtain ⟨a, ha⟩ := h.env.scalar z (by intro e; rw [e, sq, mul_zero] at hz; exact ne hz)
  have hm : (a⁻¹ * x).val ∈ charKer χ :=
    val_mem_charKer.mpr (by rw [map_mul, hz, ← h.square z a ha, ← map_mul,
      inv_mul_cancel, map_one])
  have e := congrArg (fun y : M => y.val.val) (mul_inv_cancel_left a x)
  rw [Subgroup.coe_mul, Units.val_mul, ha, smul_mul_assoc, one_mul] at e
  exact ⟨⟨_, hm⟩, e⟩

variable {d : ℕ}

lemma widen (t : Matrix (Fin d → n) (Fin d → n) ℂ)
    (hc : ∀ u : U, Commute (mpow d u.val.val) t)
    (x : M) : Commute (mpow d x.val.val) t := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (χ x) (n := 2) (by decide)
  obtain ⟨y, hy⟩ := h.normalize x z hz.symm
  rw [← hy, mpow_smul]
  exact (dense_comm _ (h.reductiveKer.zdense h.maxcp) t hc y).smul_left _

lemma comm_M {t} (ht : t ∈ Submodule.span ℂ (jewels V ok d)) (x : M) :
    Commute (mpow d x.val.val) t := by
  obtain ⟨c⟩ := viewExists
  refine span_comm ht (fun t ht => dense_comm _ (h.env.dense c) t (fun g => ?_) x)
  rw [h.val_j]
  exact Jewel.comm ht c g

lemma comm_U (t : Matrix (Fin d → n) (Fin d → n) ℂ) :
    (∀ u : U, Commute (mpow d u.val.val) t) ↔
      t ∈ Submodule.span ℂ (jewels V ok d) := by
  constructor
  · intro ht
    obtain ⟨c⟩ := viewExists
    refine h.box.power d c t fun g => ?_
    have := h.widen t ht (j c g)
    rw [h.val_j] at this
    exact this
  · exact fun ht u => h.comm_M ht (Subgroup.inclusion h.incl u)

end Setup
end Separate
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
