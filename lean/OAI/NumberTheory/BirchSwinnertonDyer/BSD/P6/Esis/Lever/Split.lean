module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever.Motor

/-!
# Split the lifts on the torus
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever

open CategoryTheory Plate Common Garden Spray Polar Edge
open scoped Common.Analytic

open _root_.Matrix Matrix

variable {D L ℓ : ℕ}

def pinch (r s : ℕ) : Tor →+ Tor where
  toFun := squash r s
  map_zero' := by ext i; fin_cases i <;> simp [squash]
  map_add' x y := by ext i; fin_cases i <;> simp [squash]

lemma pinch₀ (r s) (x : Tor) : pinch r s x 0 = r • x 0 := rfl
lemma pinch₁ (r s) (x : Tor) : pinch r s x 1 = s • x 1 := rfl

lemma pinch_diag (r) (x : Tor) : pinch r r x = r • x := by
  ext i; fin_cases i <;> rfl

variable [NeZero D] [NeZero L]

section

variable (h : L = D * ℓ) (d : D ∣ L) (e : ℓ ∣ L)

private lemma term (M : Label D) (P : Tile D) : D • spot M P = 0 :=
  (exists_spot M _).mp ⟨P,rfl⟩

include h

lemma split_all (M : Label L) (P : Tile D) (x : Tor) :
    (∃ Q ∈ lifts d P, spot M Q = x) ↔ pinch ℓ ℓ x = spot (redLabel d M) P := by
  rw [pinch_diag]
  constructor
  · rintro ⟨Q,hQ,rfl⟩
    rw [nsmul_spot h, (mem_lifts ..).mp hQ]
  · intro hx
    have hz : L • x = 0 := by rw [h,mul_smul,hx,term]
    obtain ⟨Q,rfl⟩ := (exists_spot M x).mpr hz
    rw [nsmul_spot h] at hx
    exact ⟨Q,(mem_lifts ..).mpr (spot_injective _ hx),rfl⟩

variable [Fact ℓ.Prime]

private lemma split (c : ℓ.Coprime D) (j : Rung ℓ) (M : Label L) (N : Label D)
    (T S : Tor →+ Tor)
    (ts : ∀ x, T (S x) = ℓ • x) (st : ∀ x, S (T x) = ℓ • x)
    (zero : ∀ q, admits j q ↔ T (spot (redLabel e M) q) = 0)
    (P : Tile D) (w : S (spot N P) = spot (redLabel d M) P) (x : Tor) :
    (∃ Q ∈ batch d e j P, spot M Q = x) ↔ T x = spot N P := by
  have az (Q : Tile L) : admits j (redTile e Q) ↔ D • T (spot M Q) = 0 := by
    rw [← map_nsmul,nsmul_spot (h.trans (mul_comm ..)),zero]
  constructor
  · rintro ⟨Q,hQ,rfl⟩
    obtain ⟨a,b⟩ := (mem_batch ..).mp hQ
    rw [az] at b
    have p : ℓ • T (spot M Q) = ℓ • spot N P := by
      rw [← map_nsmul,nsmul_spot h,a,← w,ts]
    have eq (y : Tor) :
        y = ℓ.gcdA D • ℓ • y + ℓ.gcdB D • D • y := by
      convert congrArg (fun n : ℤ ↦ n • y) (Nat.gcd_eq_gcd_ab ℓ D) using 1
      · simp [c.gcd_eq_one]
      · simp [add_smul, mul_comm (ℓ : ℤ), mul_comm (D : ℤ), mul_smul]
    exact (eq _).trans (by rw [p,b,← term N P,← eq])
  · intro hx
    obtain ⟨Q,hQ,rfl⟩ := (split_all h d M P x).mpr (by rw [pinch_diag, ← st,hx,w])
    exact ⟨Q,(mem_batch ..).mpr ⟨(mem_lifts ..).mp hQ,(az Q).mpr (by rw [hx,term])⟩,rfl⟩

lemma split_zero (c : ℓ.Coprime D) (M : Label L) (N : Label D)
    (s : (redLabel d M).val = (ℓ : ZMod D) • N.val) (P : Tile D) (x : Tor) :
    (∃ Q ∈ batch d e (some none) P, spot M Q = x) ↔ pinch 1 1 x = spot N P := by
  apply split h d e c _ M N _ (pinch ℓ ℓ)
  · simp [pinch_diag]
  · simp [pinch_diag]
  · intro q
    rw [admits,pinch_diag,one_smul, map_eq_zero_iff _ (spot_injective _)]
  · rw [pinch_diag,spot_apply,spot_apply,s,vecMul_smul,Nat.cast_smul_eq_nsmul,map_nsmul]

lemma split_link (c : ℓ.Coprime D) (j : Link ℓ) (M : Label L)
    (ready : Ready j (redLabel e M)) (P : Tile D) (x : Tor) :
    (∃ Q ∈ batch d e (some (some j)) P, spot M Q = x) ↔
      pinch 1 ℓ x = spot (rim d ℓ M) P := by
  apply split h d e c _ M _ _ (pinch ℓ 1)
  · intro y; ext i; fin_cases i <;> simp [pinch₀,pinch₁]
  · intro y; ext i; fin_cases i <;> simp [pinch₀,pinch₁]
  · intro q
    have s : ℓ • spot (redLabel e M) q 1 = 0 := congrFun (term _ _) 1
    rw [admits, Ready.eq _ _ ready, funext_iff, Fin.forall_fin_two,
      pinch₀,one_smul,pinch₁,s, spot_apply, mark_apply]
    simp [display_def,map_eq_zero_iff _ (ZMod.toAddCircle_injective _)]
  · set N := rim d ℓ M
    rw [show redLabel d M = N * blade D ℓ from (div_mul_cancel _ _).symm,
      spot_apply,spot_apply, Units.val_mul, ← vecMul_vecMul, val_blade c]
    generalize P ᵥ* N.val = v
    ext i
    fin_cases i <;> simp [pinch₀,pinch₁,mark_apply,vecHead,vecTail]
    rw [← map_nsmul,nsmul_eq_mul,mul_comm]

end

/-! ### Degree on the fibre -/

private lemma single (x : UnitAddCircle) :
    Nat.card {y // D • y = x} = D := by
  obtain ⟨y,rfl⟩ : ∃ y, D • y = x := by
    obtain ⟨z,e⟩ := tor_div D (fun _ ↦ x)
    exact ⟨_,congrFun e 0⟩
  refine (Nat.card_congr ((nsmulAddMonoidHom D).fiberEquivKer y)).trans ?_
  have p (i : ZMod D) : D • ZMod.toAddCircle i = 0 := by
    rw [← map_nsmul,nsmul_eq_mul,CharP.cast_eq_zero,zero_mul,map_zero]
  let f : ZMod D → (nsmulAddMonoidHom (α := UnitAddCircle) D).ker :=
    fun i ↦ ⟨ZMod.toAddCircle i,p i⟩
  refine (Nat.card_congr (Equiv.ofBijective f ?_).symm).trans (Nat.card_zmod _)
  refine ⟨fun _ _ h ↦ ZMod.toAddCircle_injective _ (congrArg Subtype.val h), fun w ↦ ?_⟩
  obtain ⟨v,e⟩ := (exists_mark (D:=D) (fun _ ↦ w.val)).mpr (funext (fun _ ↦ w.prop))
  exact ⟨v 0,Subtype.ext (congrFun e 0)⟩

lemma degree {t : ℕ} (x : Fin t → Tor) :
    Nat.card {y // pinch D L ∘ y = x} = (D*L)^t := by
  let e : {y // pinch D L ∘ y = x} ≃
      ((i : Fin t) → {z // D • z = x i 0} × {w // L • w = x i 1}) :=
    { toFun := fun y i ↦ (⟨_,congrFun (congrFun y.prop i) 0⟩,⟨_,congrFun (congrFun y.prop i) 1⟩)
      invFun := fun y ↦ ⟨fun i ↦ ![(y i).1.val, (y i).2.val], by
        ext i j
        fin_cases j
        · exact (y i).1.prop
        · exact (y i).2.prop⟩
      left_inv := by intro; ext i j; fin_cases j <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e,Nat.card_pi]
  simp [Nat.card_prod,single]

lemma pinch_proj (a b) (x : Row ℝ) : pinch a b (Edge.proj x) = Edge.proj (squash a b x) := by
  rw [funext_iff,Fin.forall_fin_two]; constructor
  · rw [pinch₀,proj_apply,proj_apply]; exact (AddCircle.coe_nsmul ..).symm
  · rw [pinch₁,proj_apply,proj_apply]; exact (AddCircle.coe_nsmul ..).symm

lemma pinch_pos (a b) {t} (w : Fiber t) :
    pinch a b ∘ positions w = positions (a • w.1, b • w.2) := by
  funext i
  rw [Function.comp_apply, positions_apply, pinch_proj]; rfl

lemma pinch_pair (z w : ℂ) :
    pinch 1 D (Edge.proj (Edge.pair z w)) = Edge.proj (Edge.pair (D*z) (D*w)) := by
  rw [pinch_proj]
  congr 1
  ext i
  fin_cases i <;> simp [squash,pair_apply,mul_div_mul_left _ _ (NeZero.ne (D:ℝ))]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever
