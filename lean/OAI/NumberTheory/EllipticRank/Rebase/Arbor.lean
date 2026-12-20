module
public import OAI.NumberTheory.RankCircuits.Rectangle.Standard
public import OAI.NumberTheory.EllipticRank.Rebase.Contract
public import OAI.NumberTheory.RankCircuits.Rectangle.Permit
public import OAI.NumberTheory.RankCircuits.Rectangle.Tariff

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

namespace Arbor

open Classical

abbrev Card (l r : ℕ) := Σ d : Fin (l+1), Fin (r^d.val)

/-- Decision tree: recursive interpolation between even and odd entries,
using a fresh base-`r` digit (think `r ≥ 2`) of node address per level. At depth `d`
the output index `i` addresses a block of `2^d` input entries. -/
def table {X : Type} [AddCommGroup X] (r : ℕ) (a : ℕ → X) :
    ℕ → ℕ → ℕ → X
  | 0, _, i => a i
  | d+1, c, i =>
    let x := table r a d (c / r) (2*i)
    x + (c % r) • (table r a d (c / r) (2*i+1) - x)

variable {X : Type} [AddCommGroup X]
variable {W : Type} [Finite W] [Nonempty W]

theorem grow (ok : X → Prop) (minus : ∀ x y, ok x → ok y → ok (x-y))
    (plus : ∀ x y, ok x → ok y → ∀ n : ℕ, ok (x + n • y))
    (l r : ℕ) (h : Nat.card W ≤ 2^l) (g : W → X) (a : ∀ w, ok (g w)) :
    ∃ f : Card l r → W → X, (∃ i, f i = g) ∧ ∀ i,
      (∃ x, ok x ∧ ∀ w, f i w = x) ∨
      ∃ b m : W → X, (∀ w, ok (b w)) ∧ (∀ w, ok (m w)) ∧
        (∀ w, f i w = b w ∨ f i w = b w + m w) ∧
        ∃ j : Fin r → Card l r, ∀ t, (j t).1.val = i.1.val + 1 ∧
          ∀ w, f (j t) w = b w + t.val • m w := by
  let lab := Finite.equivFin W
  let ix w := (lab w).val
  let root i := g (Function.invFun ix i)
  let T := table r root
  have good (d c i : ℕ) : ok (T d c i) := by
    induction d generalizing c i with
    | zero => exact a _
    | succ d ih =>
      unfold T; rw [table]
      exact plus _ _ (ih ..) (minus _ _ (ih ..) (ih ..)) _
  refine ⟨fun i w => T i.1.val i.2.val (ix w / 2^i.1.val), ⟨⟨0,⟨0,by simp⟩⟩,?_⟩, ?_⟩
  · have inj : Function.Injective ix := Fin.val_injective.comp lab.injective
    funext w; simp [T, table, root, Function.leftInverse_invFun inj w]
  rintro ⟨⟨d,hd⟩,⟨c,hc⟩⟩
  change c < r^d at hc
  rcases Nat.lt_or_eq_of_le (show d ≤ l by omega) with step | last
  · let k w := ix w / 2^(d+1)
    right
    refine ⟨fun w => T d c (2*k w),
      fun w => T d c (2*k w+1) - T d c (2*k w),
      fun _ => good .., fun _ => minus _ _ (good ..) (good ..), ?_,
      (fun t => ⟨⟨d+1, by omega⟩, ⟨t.val + r*c, ?_⟩⟩), ?_⟩
    · intro w
      have num : ix w / 2^d = 2*k w ∨ ix w / 2^d = 2*k w+1 := by
        unfold k; rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega
      rcases num with e|e <;> simp [e]
    · change _ < r^(d+1)
      rw [pow_succ']
      nlinarith [t.isLt]
    · intro t
      refine ⟨rfl, fun w => ?_⟩
      change table r root (d+1) (t.val+r*c) (k w) = _
      rw [table, Nat.add_mul_div_left _ _ ((Nat.zero_le _).trans_lt t.isLt),
        Nat.div_eq_of_lt t.isLt,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt t.isLt]
  · subst d
    left
    refine ⟨_,good l c 0,fun w => ?_⟩
    change T l c (ix w / 2^l) = _
    rw [Nat.div_eq_of_lt ((lab w).isLt.trans_le h)]

/-- Node (any level, root included). -/
@[internal] def Leaf (l r : ℕˢ) : NSA.Obj := ★(Card l r)

@[internal] def level {l r : ℕˢ} (i : Leaf l r) : ℝˢ := ★((i.1.val : ℝ))

instance finite_leaf (l r) : HFinite (Leaf l r) := by standardize; infer_instance

theorem size_leaf (l : ℕˢ) {r : ℕˢ} (hr : 0 < r) :
    (hcard (Leaf l r) : ℝˢ) ≤ (l+1 : ℝˢ) * ((r^l : ℕˢ) : ℝˢ) := by
  standardize with hr
  norm_cast
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma,show (l+1)*r^l = ∑ _i : Fin (l+1), r^l by simp]
  exact Finset.sum_le_sum fun d _ => by
    rw [Fintype.card_fin]
    exact pow_le_pow_right₀ hr (Nat.le_of_lt_succ d.isLt)

end Arbor

namespace Params
open Arbor Classical
variable (z : Params)

@[internal] def OKs {p} (a : z.localMat p) := ∀ v, z.OkB (a v)

theorem OKs.okLocal {z : Params} {p} {a : z.localMat p} (h : z.OKs a) : z.OkLocal a := by
  standardize with h
  intro v σ i j
  exact finEmb_norm_le_one (v.comp σ.toRingEquiv.toRingHom) ⟨_, h v σ i j⟩

theorem grow {p} (l r : ℕˢ) (h : hcard (z.k.fin p) ≤ 2^l)
    {g : z.localMat p} (a : z.OKs g) :
    ∃ f : Leaf l r ⟶ᵢ z.localMat p, (∃ i, f i = g) ∧ ∀ i,
      (∃ x, z.OkB x ∧ f i = z.atPrime p x) ∨
      ∃ (b m : z.localMat p) (s : IPred (z.k.fin p)), z.OKs b ∧ z.OKs m ∧
        f i = b + z.mask s * m ∧
        ∃ j : HFin r ⟶ᵢ Leaf l r, ∀ t, level (j t) = level i + 1 ∧
          f (j t) = b + z.vertical p (z.natMat (hval t)) * m := by
  zstd z with a h
  let ok (b : (fld.K ≃ₐ[ℚ] fld.K) → Matrix L L fld.K) :=
    ∀ σ i j, IsIntegral ℤ (b σ i j)
  obtain ⟨f,e,k⟩ := Arbor.grow ok
    (fun x y xx yy σ i j => (xx σ i j).sub (yy σ i j))
    (fun x y xx yy m σ i j => (xx σ i j).add (by
      change IsIntegral ℤ (m • y σ i j)
      rw [nsmul_eq_mul]
      exact (isIntegral_natCast _).mul (yy σ i j))) l r h g a
  refine ⟨f,e,fun i => ?_⟩
  rcases k i with ⟨x,hx,h⟩ | ⟨b,m,bm,mm,t,j,J⟩
  · exact .inl ⟨x,hx,funext h⟩
  right
  refine ⟨b, m, (fun w => f i w ≠ b w), bm, mm, ?_, j, fun t => ⟨by rw [(J t).1]; simp,?_⟩⟩
  · funext w
    rw [Pi.add_apply,Pi.mul_apply]
    split
    · rw [one_mul]; exact (t w).resolve_left ‹_›
    · rw [zero_mul, add_zero]; exact not_not.mp ‹_›
  · funext w σ
    simp only [(J t).2 w,Pi.add_apply,Pi.mul_apply,Pi.smul_apply]
    rw [smul_mul_assoc,one_mul,Nat.cast_smul_eq_nsmul]

end Params

end OAI.NumberTheory.RankCircuits.Square
