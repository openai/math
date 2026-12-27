module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport.Shear


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport.Move
open Arch NumberField

variable {p : Plan} {n : ℕ} (i : Fin p.u)

local notation "B" => p.B n
local notation "I" => Fin p.u
local notation "P" => p.main n
local notation "𝕌" => p.W (p.b n)
local notation "O" => 𝓞 p.E
local notation "H" => p.speed n
local notation "𝕍" => p.V n
local notation "Ω" => p.Strings n
local notation "s" => p.s n
local notation "b" => p.e n i
local notation "𝕃" => p.W (s + b)

def long (d : Ω) : 𝕃 :=
  ((H).split rfl).symm (d.2, d.1.2.1.2 i)

def put (d : Ω) (w : 𝕃) : Ω :=
  ((d.1.1,
    (d.1.2.1.1, Function.update d.1.2.1.2 i ((H).high b w)),
    d.1.2.2),
   p.red (Nat.le_add_right ..) w)

lemma long_put (d : Ω) (w : 𝕃) : long i (put i d w) = w := by
  rw [long, put]
  simp only [Function.update_self]
  exact ((H).split rfl).symm_apply_apply w

lemma put_long (d : Ω) : put i d (long i d) = d := by
  have h := ((H).split rfl).apply_symm_apply (d.2, d.1.2.1.2 i)
  have h₁ : (H).high b (long i d) = d.1.2.1.2 i := (Prod.ext_iff.mp h).2
  have h₂ : p.red (Nat.le_add_right ..) (long i d) = d.2 := (Prod.ext_iff.mp h).1
  simp [put,h₁,h₂]

lemma put_put (d : Ω) (w w' : 𝕃) : put i (put i d w) w' = put i d w' := by
  simp [put]

lemma put_v (d : Ω) (w : 𝕃) : (put i d w).1.1 = d.1.1 := rfl

/-- Translation controlled by v. -/
def translate (f : 𝕍 → 𝕃) : Equiv.Perm Ω where
  toFun d := put i d (long i d + f d.1.1)
  invFun d := put i d (long i d - f d.1.1)
  left_inv d := by dsimp only; rw [put_put, long_put, put_v, add_sub_cancel_right, put_long]
  right_inv d := by dsimp only; rw [put_put, long_put, put_v, sub_add_cancel, put_long]

lemma translate_apply (f : 𝕍 → 𝕃) (d : Ω) :
    translate i f d = put i d (long i d + f d.1.1) := rfl

lemma translate_add (f g : 𝕍 → 𝕃) (d : Ω) :
    translate i f (translate i g d) = translate i (g + f) d := by
  simp only [translate_apply, put_put, long_put, put_v, add_assoc, Pi.add_apply]

lemma length_le : s + b ≤ p.M n := by
  rw [Plan.M, add_comm s]
  exact Nat.add_le_add_right (p.e_le n i) _

variable {Y : Type} (S : Source p n Y) (y : Fin p.N × Y)
    (t : Fin p.u → Arch p.E) (L : p.V n) (J : 𝓞 p.E)

def row (v : 𝕍) : 𝕃 := p.red (length_le i) (L ⬝ᵥ v)

def offset (v : 𝕍) : 𝕃 :=
  row i L (S.o y v) - p.wd _ (J * (P).rep (S.m y v))

def moved : Obs Ω :=
  (S.stage y t).fst.comap (translate i (offset i S y L J))

/-- Changing phase by period data amounts to a permutation depending only on
the sink row. -/
lemma moved_period (R : 𝕍) (c : O) (h : R ⬝ᵥ S.col y = p.wd _ c) :
    moved i S y t (L - R) (J + c) =
      (moved i S y t L J).comap (translate i (-row i R)) := by
  have ho : offset i S y (L - R) (J + c) = -row i R + offset i S y L J := by
    funext v
    simp only [offset, Pi.add_apply, Pi.neg_apply, row, Source.o, sub_dotProduct, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, h, map_sub, map_mul, Radix.red_wd, map_add]
    ring
  ext d d'
  simp only [moved, ho, Obs.comap_rel, translate_add]

private lemma grid_error (τ : Arch p.E) (good : p.Good n)
    (h : ‖embed J / p.unit n - τ * (P).arch‖ ≤ 4*B)
    (low : p.W s) (m : 𝕌) :
    let v := (P).rep m
    let k := cut (τ * embed v)
    let e := (H).rep low - J * v + (H).val * k
    ‖embed e / (H).arch‖ ≤ B + 4*B*B + B := by
  intro v k e
  have eq : embed e / (H).arch = embed ((H).rep low) / (H).arch -
      (embed J / p.unit n - τ * (P).arch) * (embed v / (P).arch) +
      (embed k - τ * embed v) := by
    unfold e
    rw [map_add, map_mul, ← Radix.Gen.arch, map_sub, map_mul,
      Plan.unit]
    funext j
    simp only [Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    field_simp [(P).arch_ne j, (H).arch_ne j]
    ring
  rw [eq]
  apply (norm_add_le ..).trans (add_le_add ?_ (cut_B good _))
  exact (norm_sub_le ..).trans (add_le_add (((H).norm_rep low).trans good.apron)
    ((norm_mul_le ..).trans (mul_le_mul h (rep_B good m) (norm_nonneg _)
      (by have := p.B_pos n; positivity))))

private lemma high_close (τ : Arch p.E) (good : p.Good n)
    (h : ‖embed J / p.unit n - τ * (P).arch‖ ≤ 4*B)
    (low : p.W s) (x : p.W b) (m : 𝕌) (z : 𝕃) :
    let v := (P).rep m
    let k := cut (τ * embed v)
    let u := ((H).split rfl).symm (low,x)
    ∃ j : Carry p n,
      (H).high b (u + (z - p.wd _ (J * v))) =
        (x - p.wd _ k) + (H).high b z + p.wd _ j := by
  intro v k u
  let e := (H).rep low - J * v + (H).val * k
  obtain ⟨y,hy⟩ := p.red_surj (Nat.le_add_left _ s) x
  have hun : u = p.wd _ ((H).rep low) + p.wd _ (H).val * y := by
    rw [← ((H).split («b» := b) rfl).injective.eq_iff, (H).split_join, hy]
    exact Equiv.apply_symm_apply _ _
  have eq : u + (z - p.wd _ (J * v)) =
      z + p.wd _ e + p.wd _ (H).val * (y - p.wd _ k) := by
    unfold e; rw [hun, map_add, map_sub, map_mul _ (H).val]; ring
  obtain ⟨j,hj,hj'⟩ := (H).high_add_small («b» := b) le_rfl z e
  refine ⟨⟨j, mem_box.mpr ?_⟩, ?_⟩
  · apply (norm_le_norm_sub_add ..).trans ((add_le_add hj' (grid_error J τ good h low m)).trans ?_)
    exact le_trans (by nlinarith only [good.apron, good.B]) (fits good)
  · rw [eq, (H).high_add_mul le_rfl, map_sub, hy, Radix.red_wd, hj]
    rw [add_comm _ (_ - _), ← add_assoc]

/-- Subtract transverse relabeling. -/
def relabel (d : p.Active n) : p.Active n :=
  (d.1, (d.2.1.1, d.2.1.2 - Pi.single i ((H).high b (row i L d.1))), d.2.2)

lemma relabel_inj : Function.Injective (relabel i L) := by
  rintro ⟨_,⟨_,_⟩,_⟩ ⟨_,⟨_,_⟩,_⟩
  simp [relabel]
  rintro rfl
  simp
  exact fun a b' c => ⟨⟨a,b'⟩,c⟩

def adjusted (d : Ω) := relabel i L
  (S.report y (S.slide y t) 0 (translate i (offset i S y L J) d).1)

/-- Endpoint comparison to stage `w` (differing only at the high word in
row i). -/
lemma close (good : p.Good n) (ht : t i = 0) (w : I → Arch p.E)
    (hw : ∀ j, j ≠ i → t j = w j)
    (h : ‖embed J / p.unit n - w i * (P).arch‖ ≤ 4*B) :
    Close p n (moved i S y t L J) (S.stage y w).fst := by
  apply close_pair (adjusted i S y t L J) (fun d => S.report y (S.slide y w) 0 d.1)
    (fun _ _ => (relabel_inj i L).eq_iff.symm) (fun _ _ => Iff.rfl)
    (fun j : Carry p n => (0,(0,Pi.single i (p.wd _ j)),0)) card_carry
  intro d
  obtain ⟨j,hj⟩ := high_close i J (w i) good h d.2 (d.1.2.1.2 i) (S.m y d.1.1)
    (row i L (S.o y d.1.1))
  refine ⟨j, ?_⟩
  simp [adjusted,translate_apply,put,relabel,Source.report,Source.slide,Source.delta]
  apply Prod.ext
  · simp
  funext l
  by_cases hl : l = i
  · subst l
    simp only [Prod.snd_sub, Pi.sub_apply, Pi.single_eq_same, Function.update_self, long,
      offset, hj, Source.boost, ht, zero_mul, cut_zero, map_zero, sub_zero]
    abel
  · simp [hl, Source.boost, hw l hl]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport.Move
