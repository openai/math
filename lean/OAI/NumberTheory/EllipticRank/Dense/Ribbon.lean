module
public import OAI.NumberTheory.EllipticRank.Dense.Dial

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
set_option synthInstance.maxSize 4096

namespace Params
open Classical

variable (z : Params)

/-- Integral, height bounded. -/
@[internal] def Calm (x : ℝˢ) (A : z.mat) := z.OK A ∧ z.ht A ≤ x

/-- Labels the branches. -/
abbrev Ribbon := (z.k.Gal ⟶ᵢ ℕˢ).El
/-- Matrix array to read at branch labels. -/
abbrev Reel := Arr ℕˢ z.mat

namespace Ribbon
variable {z : Params} (f : z.Ribbon) {x y : ℝˢ}

@[internal] def read (a : z.Reel) : z.branch := ★(fun σ => a (f σ))

/-- Bit mask branch matrix. -/
@[internal] def gate (j : ℕˢ) : z.branch :=
  ★(fun σ => if f σ % 2^(j+1) < 2^j then 0 else 1)

lemma gate_comm (j) (A : z.branch) : f.gate j * A = A * f.gate j := by
  zstd z
  funext σ
  simp only [Pi.mul_apply]
  split <;> simp

def Fit (k : ℕˢ) := Function.Injective f ∧ ∀ σ, f σ < 2 ^ k

end Ribbon

@[internal] def CalmReel (x) (a : z.Reel) := ∀ i, z.Calm x (a i)
/-- Depends only on low `j` bits. -/
@[internal] def Beat (j : ℕˢ) (a : z.Reel) := ∀ i, a (i % (2 ^ j)) = a i

@[internal] def half₀ (j : ℕˢ) (a : z.Reel) : z.Reel :=
  ★(fun i => a (i % 2^j))

@[internal] def half₁ (j : ℕˢ) (a : z.Reel) : z.Reel :=
  ★(fun i => a (i % 2^j + 2^j) + -(a (i % 2^j)))

@[internal] def wind (j : ℕˢ) (a : z.Reel) (i : ℕˢ) : z.Reel :=
  let fin := z.finite
  ★[L := z.L, A := z.half₀ j a, B := z.half₁ j a, C := z.natMat i]
    (letI := fin; letI := Fintype.ofFinite L; fun r => A r + C * B r)

namespace Ribbon
variable {z : Params} (f : z.Ribbon) {x y : ℝˢ}

lemma wind (j a i) :
    f.read (z.wind j a i) =
      f.read (z.half₀ j a) + z.vert (z.natMat i) * f.read (z.half₁ j a) := by
  zstd z; rfl

lemma beat_wind (j a i) : z.Beat j (z.wind j a i) := by
  zstd z; simp

/-- Gate interpolation (samples made by `wind`). -/
lemma split (j a) (h : z.Beat (j+1) a) :
    f.read a = f.read (z.half₀ j a) + f.gate j * f.read (z.half₁ j a) := by
  zstd z with h
  funext σ
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [← h]
  set p := f σ % 2^(j+1)
  rw [← Nat.mod_mod_of_dvd _ (show 2^j ∣ 2^(j+1) by simp [pow_succ])]
  have hp : p < 2^j*2 := by rw [← pow_succ]; exact Nat.mod_lt _ (by positivity)
  split
  · next t => rw [zero_mul,add_zero,Nat.mod_eq_of_lt t]; rfl
  · next t =>
    have e := Nat.mod_eq_sub_mod (le_of_not_gt t)
    rw [Nat.mod_eq_of_lt (show p - 2^j < 2^j by omega)] at e
    rw [e,Nat.sub_add_cancel (by omega),one_mul]; abel

lemma flat (a) (h : z.Beat 0 a) : f.read a = z.vert (a 0) := by
  standardize with h
  funext σ; simpa [Nat.mod_one] using (h (f σ)).symm

end Ribbon

variable {z : Params} {x y : ℝˢ}

lemma calm_iff (a : z.branch) :
    (∀ σ, z.Calm x (a σ)) ↔ z.OkB a ∧ z.htB a ≤ x := by
  zstd z
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  simp only [forall_and,div_le_iff₀ hp]
  refine and_congr_right fun _ => ⟨ciSup_le,fun h σ => le_trans ?_ h⟩
  exact le_ciSup (Set.finite_range (fun i => rowHt (a i))).bddAbove σ

lemma Ribbon.gate_calm (f : z.Ribbon) (j) :
    z.OkB (f.gate j) ∧ z.htB (f.gate j) ≤ 0 := by
  rw [← calm_iff]
  intro σ
  rcases (show f.gate j σ = 0 ∨ f.gate j σ = 1 by standardize; dsimp only; split <;> simp) with h|h
  · rw [h]; exact ⟨z.ok_zero,by simp⟩
  · rw [h]; exact ⟨z.ok_one,by simp⟩

lemma Ribbon.gate_cheap (f : z.Ribbon) (j) : z.CheapB (f.gate j) := by
  obtain ⟨o,h⟩ := f.gate_calm j
  trop [z.priceB_le o]

lemma Ribbon.unpack {f : z.Ribbon} {k} (h : f.Fit k) (A) (o : z.OkB A) :
    ∃ a, z.CalmReel (z.htB A) a ∧ z.Beat k a ∧ f.read a = A := by
  have c := (calm_iff A).mpr ⟨o,le_refl (z.htB A)⟩
  rcases h with ⟨inj,r⟩
  change ∀ ⦃i j⦄, f i = f j → i = j at inj
  standardize with inj r c
  push_cast at *
  refine ⟨fun i => A (Function.invFun f (i % 2^k)),fun i => c _,fun i => ?_,?_⟩
  · simp only [Nat.mod_mod]
  funext σ
  dsimp only; rw [Nat.mod_eq_of_lt (r _),Function.leftInverse_invFun inj σ]

lemma CalmReel.cheap (f : z.Ribbon) {a} (h : z.CalmReel x a) (m : z.d.Mod x) :
    z.CheapB (f.read a) := by
  obtain ⟨o,r⟩ := (calm_iff (f.read a) (x:=x)).mp (by standardize with h; exact fun _ => h _)
  trop [z.priceB_le o]

lemma CalmReel.fst {a} (h : z.CalmReel x a) (j) : z.CalmReel x (z.half₀ j a) := by
  standardize with h; exact fun _ => h _

lemma CalmReel.diff {a} (h : z.CalmReel x a) (j) :
    z.CalmReel (x + 1 / z.n) (z.half₁ j a) := by
  intro i
  obtain ⟨l,r,e⟩ : ∃ l r, z.half₁ j a i = a l + -(a r) := by standardize; exact ⟨_,_,rfl⟩

  rw [e]
  exact ⟨(h l).1.add (h r).1.neg, by trop [(h l).2,(h r).2]⟩

lemma CalmReel.wind {a} (h : z.CalmReel x a) (j i)
    (l : x + z.logSize i + 1/z.n + 1/z.n ≤ y) :
    z.CalmReel y (z.wind j a i) := by
  intro r
  rw [show z.wind j a i r = z.half₀ j a r + z.natMat i * z.half₁ j a r by zstd z; rfl]
  refine ⟨(h.fst j r).1.add ((z.ok_natMat i).mul (h.diff j r).1), ?_⟩
  trop [(h.fst j r).2,(h.diff j r).2]

end Params
end OAI.NumberTheory.RankCircuits.Square
