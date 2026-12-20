module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Bench
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Shear
public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Fabric
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Fees

/-!
# The shear schedule

Take fabric to a high power. Symbols are tuples of fabric tags
(one per wire slot). Split into slices by symbol histogram; any
slice, repeated for all masks, can be supplied by a twist: route
each symbol to the prescribed mask and its corresponding occurrence.

Therefore the price of fabric is controlled by the rate certificate
for wire bundles.
-/

noncomputable section

open OAI.NumberTheory.RankCircuits Filter Topology
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

namespace OAI.NumberTheory.BSD.RADCOM.TPM.Shear

variable {S K C D : Type} [Field K]

section Prices

variable {X : Type} [Finite X] (P : Ice S K)
variable (I : Type) [Fintype I]

abbrev stack (L : Layout S X) := Layout.pi (fun _ : I => L)
abbrev copies (T : X → K) := tpi (fun _ : I => T)

lemma real_copies (L : Layout S X) (T) :
    P.real (stack I L) (copies I T) = Nat.card I * P.real L T := by
  rw [QPrice.real,stack,copies,P.val_tpi,QPrice.real,Nat.card_eq_fintype_card,
    Finset.sum_const,Finset.card_univ]
  cases P.val L T with
  | bot =>
    cases Fintype.card I <;> simp [succ_nsmul]
  | coe r =>
    rw [← WithBot.coe_nsmul]; simp

lemma split_bound [Nonempty I]
    {s : Finset S} (hs : s.Nonempty) {L : Layout S X} (hL : L.supp ⊆ s)
    (T : I → X → K) {b : ℝ} (h : ∀ i, P.real L (T i) ≤ b) :
    P.real L (∑ i, T i) ≤ b + P.width s * logsize I := by
  by_cases z : ∑ i, T i = 0
  · rw [z,P.real_zero]
    exact add_nonneg ((P.nonneg ..).trans (h (Classical.arbitrary I)))
      (mul_nonneg (P.width_nonneg s) (logsize_nn I))
  rw [← WithBot.coe_le_coe, ← P.val_eq_real _ z,WithBot.coe_add,
    logsize,Nat.card_eq_fintype_card]
  exact P.val_sum_le hs hL fun i => (P.val_le_real ..).trans (WithBot.coe_le_coe.mpr (h i))

end Prices

variable {k : ℕ}

abbrev Word (k : ℕ) (C : Type) := Fin k → Symbol C

namespace Match

def counts (w : Word k C) (t : Symbol C) : Fin (k+1) :=
  ⟨Nat.card {i // w i = t}, Nat.lt_succ_of_le (by
    simpa using Nat.card_le_card_of_injective (Subtype.val : {i // w i = t} → _) Subtype.val_injective)⟩

abbrev Hist (k : ℕ) (C : Type) := Set.range (counts (k := k) (C := C))

abbrev hist (w : Word k C) : Hist k C := ⟨counts w,w,rfl⟩

def base (h : Hist k C) : Word k C := h.2.choose

lemma hist_size (k : ℕ) (C : Type) [Fintype C] [Nonempty C] :
    logsize (Hist k C) ≤ Nat.card (Symbol C) * overhead k := by
  refine (logsize_mono (Nat.card_le_card_of_injective _ Subtype.val_injective)).trans ?_
  rw [logsize_fun]
  exact mul_le_mul_of_nonneg_left (by simpa [logsize] using overhead_log k) (Nat.cast_nonneg _)

lemma exists_perm (h : Hist k C) (w : Word k C) :
    ∃ p : Equiv.Perm (Fin k), hist w = h → ∀ i, w (p i) = base h i := by
  by_cases hw : hist w = h
  · have hh : counts (base h) = counts w := h.2.choose_spec.trans (congrArg Subtype.val hw.symm)
    have he (t) : Nonempty ({i // base h i = t} ≃ {i // w i = t}) :=
      Finite.card_eq.mp (congrArg Fin.val (congrFun hh t))
    exact ⟨_,fun _ => Equiv.ofFiberEquiv_map (fun t => (he t).some)⟩
  · exact ⟨1,fun hw' => (hw hw').elim⟩

abbrev Letter (k : ℕ) (C : Type) := Mask C → Word k C
abbrev Box (k : ℕ) (C : Type) := Mask C × Fin k

variable (h : Hist k C)

def turn (r : Ray) : Equiv.Perm (Box k C) where
  toFun b := (flip r (base h b.2) b.1,b.2)
  invFun b := (flip r (base h b.2) b.1,b.2)
  left_inv _ := Prod.ext (flip_flip ..) rfl
  right_inv _ := Prod.ext (flip_flip ..) rfl

def align (a : Letter k C) : Equiv.Perm (Box k C) where
  toFun b := (b.1,(exists_perm h (a b.1)).choose b.2)
  invFun b := (b.1,(exists_perm h (a b.1)).choose.symm b.2)
  left_inv _ := Prod.ext rfl (Equiv.symm_apply_apply ..)
  right_inv _ := Prod.ext rfl (Equiv.apply_symm_apply ..)

def perm (a : Letter k C) (r : Ray) : Equiv.Perm (Box k C) :=
  (turn h r).trans (align h a)

lemma perm_symbol {a : Letter k C} (ha : ∀ M, hist (a M) = h) (r : Ray) (b) :
    a (perm h a r b).1 (perm h a r b).2 = base h b.2 :=
  (exists_perm _ _).choose_spec (ha _) _

end Match

open Match

-- Nested finite types
set_option synthInstance.maxSize 512

variable [MetricSpace S] [Zero S] [SMul ℝ S]
variable (P : Parent S K) (v : P.J → C → D → K)

abbrev Index (k : ℕ) := Fin k × Slot

abbrev Page (k : ℕ) (C D : Type) := Index k → C × (P.J → D)

local notation "F" => Tile.fabric v
local notation "L" => Tile.loom 0 (leaf P) C D
local notation "H" => P.H.ice

def title (x : Page P k C D) : Word k C :=
  fun i s => (x (i,s)).1

def stamp (h : Hist k C) (w : Word k C) : K :=
  if hist w = h then 1 else 0

def slice (h : Hist k C) (x : Page P k C D) : K :=
  stamp h (title P x) * copies (Index k) F x

variable [Fintype C] [Nonempty C] [Fintype D]

omit [Nonempty C] [Fintype D] in
lemma slices (k : ℕ) :
    ∑ h : Hist k C, slice P v h = copies (Index k) F := by
  ext; simp [slice,stamp]

lemma make [NeZero k] {d} (hd : Nat.card D = 2 ^ d) (h : Hist k C) :
    Nat.card (Mask C) * (H).real (stack (Index k) L) (slice P v h) ≤
      (tray P (perm h)).ω (fun _ => target K S ^ (d+1)) := by
  rw [← real_copies]
  let X := Mask C → Page P k C D
  let a (x : X) : Letter k C := fun M => title P (x M)
  let g (x : X) : K := ∏ M, stamp h (a x M)
  let w (x : X) (b : Box k C) := a x b.1 b.2
  let z (x : X) j (b : Box k C) s := (x b.1 (b.2,s)).2 j
  have ha : (stack (Mask C) (stack (Index k) L)).At 0 a := by
    intro x y p; funext M i s; exact (p M (i,s)).1 rfl
  refine route P hd v Prod.fst (fun b => base h b.2) _ _ g a w z ha ?_ ?_
    (fun _ _ _ => rfl) ?_ ?_
  · intro j b x y p; funext s; exact (p b.1 (b.2,s)).2 j rfl
  · refine Layout.At.pure (s := 0) ?_
    intro x y p; unfold g; rw [ha x y p]
  · intro x hx
    refine perm_symbol h (a := a x) ?_
    simpa [g,stamp,Finset.prod_ne_zero_iff] using hx
  · intro x
    simp only [copies,tpi,slice,Tile.fabric,Finset.prod_mul_distrib]
    congr 1
    conv_lhs => arg 2; ext M; rw [Finset.prod_comm]
    rw [Finset.prod_comm]
    simp only [Fintype.prod_prod_type]; rfl

local notation "N" => (Nat.card P.J : ℝ)
local notation "R" => (Nat.card Slot : ℝ)

variable {b c : ℝ}

def bill (b c n : ℝ) (d : ℕ) (A : ℝ) : ℝ :=
  n * (d+1) * b + c * (R * A + n ^ 2 * overhead (d+1))

lemma slice_bound [NeZero k] {d} (hd : Nat.card D = 2 ^ d)
    (hc : ∀ (t : Bench P) (l : t.D → ℕ),
      t.ω (fun j => target K S ^ l j) ≤ t.copies l * b + c * t.fee l)
    (h : Hist k C) :
    (H).real (stack (Index k) L) (slice P v h) ≤ k * bill b c N d (logsize C) := by
  let t := tray P (perm h)
  have count : t.sum (fun _ => 1) = N * (Nat.card (Mask C) * k) := by
    simp [Bench.sum,t,tray,Box,Nat.card_eq_fintype_card]
  have size : logsize t.A = Nat.card (Mask C) * (k * (R * logsize C)) := by
    change logsize (Letter k C) = _
    rw [Letter,Word,Symbol,logsize_fun,logsize_pow,logsize_fun]
  refine le_of_mul_le_mul_left ?_ (size_pos (Mask C))
  refine (make P v hd h).trans ((hc t (fun _ => d+1)).trans ?_)
  rw [Bench.copies_const,Bench.fee_const,count,size,bill,Nat.cast_add,Nat.cast_one]
  exact le_of_eq (by ring)

lemma strip (x y c : ℝ) (h : ∀ k : ℕ, 0 < k → k * x ≤ k * y + c * overhead k) :
    x ≤ y := by
  have t := (overhead_small.const_mul c).const_add y
  rw [mul_zero,add_zero] at t
  refine ge_of_tendsto t ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  field_simp
  simpa only [mul_comm] using h k hk

lemma bound {d} (hd : Nat.card D = 2 ^ d)
    (hc : ∀ (t : Bench P) (l : t.D → ℕ),
      t.ω (fun j => target K S ^ l j) ≤ t.copies l * b + c * t.fee l) :
    R * (H).real L F ≤ bill b c N d (logsize C) := by
  let s := insert (0 : P.Y) (L).finite_supp.toFinset
  refine strip _ _ ((H).width s * Nat.card (Symbol C)) ?_
  intro k hk
  have : NeZero k := ⟨hk.ne'⟩
  have hs : (stack (Index k) L).supp ⊆ s :=
    (Layout.supp_pi _).trans (Set.iUnion_subset fun _ _ h =>
      Finset.mem_insert_of_mem ((L).finite_supp.mem_toFinset.mpr h))
  have h := split_bound H _ (Finset.insert_nonempty ..) hs _ (slice_bound P v hd hc)
  rw [slices,real_copies,Index,Nat.card_prod,Nat.card_fin,Nat.cast_mul,mul_assoc] at h
  rw [mul_assoc ((H).width s)]
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hist_size k C) ((H).width_nonneg _)))

/-! ## Combining with capacity -/

lemma bill_limit (b c n : ℝ) {m : ℕ} (hm : 0 < m) :
    Tendsto (fun l : ℕ => bill b c n (l*m) (l*n*Real.log 2) / l) atTop
      (𝓝 (n * (m*b + c*R*Real.log 2))) := by
  have e : Tendsto (fun l : ℕ => (l*m+1 : ℕ)) atTop atTop :=
    tendsto_atTop_mono (fun l => (Nat.le_mul_of_pos_right _ hm).trans (Nat.le_succ _)) tendsto_id
  have f : Tendsto (fun l : ℕ => (l*m+1 : ℝ) / l) atTop (𝓝 (m : ℝ)) := by
    have t := (tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop
    simpa using (t.const_add (m:ℝ)).congr' (show
      (fun l : ℕ => (m:ℝ) + 1/l) =ᶠ[atTop] fun l => (l*m+1 : ℝ) / l from by
        filter_upwards [eventually_gt_atTop 0] with l hl
        field_simp)
  have g := (f.mul_const b).const_mul n
  have h := (overhead_small.comp e).mul f
  have t := g.add (((h.const_mul (n^2)).const_add (R*n*Real.log 2)).const_mul c)
  rw [zero_mul,mul_zero,add_zero] at t
  rw [show n * (m*b + c*R*Real.log 2) = n*(m*b) + c*(R*n*Real.log 2) by ring]
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  simp only [Function.comp_apply,bill]
  push_cast
  field_simp

lemma coarse (cap : Tile.Capacity) [CharZero K] (r : Rich S K)
    (hc : ∀ {Q : Parent S K} (t : Bench Q) (l : t.D → ℕ),
      t.ω (fun j => target K S ^ l j) ≤ t.copies l * b + c * t.fee l)
    {m : ℕ} (hm : 0 < m) :
    m * (R * Real.log 2) ≤ m*b + c*R*Real.log 2 := by
  obtain ⟨p,hp⟩ := r (Tile.Box m)
  let Q := Parent.flat p hp Tile.dir (Tile.norm_dir hm)
  let f (x : Tile.Box m) : Duet S _ := WithLp.toLp _ (0,x)
  have fd (x y) : p.ice.dist (f x) (f y) = dist x y := by
    rw [p.exact_dist,← sq_eq_sq₀ dist_nonneg dist_nonneg,Duet.dist_sq]
    simp [f]
  have leaf_eq : f ∘ Tile.dir = leaf Q := by
    funext i
    change f _ = f ((1:ℝ) • _)
    rw [one_smul]
  let n := (Nat.card (Tile.Sign m) : ℝ)
  have rn : 0 < R := by
    have : Nonempty Edge := ⟨⟨(0,1), zero_ne_one⟩⟩
    exact size_pos _
  refine le_of_mul_le_mul_left ?_ (show 0 < n from size_pos _)
  refine le_of_forall_gt_imp_ge_of_dense fun x hx => ?_
  obtain ⟨low,h⟩ := eventually_atTop.mp
    (((bill_limit b c n hm).eventually (gt_mem_nhds hx)).and (eventually_gt_atTop 0))
  rw [show n * (m * (R * Real.log 2)) = m*n*Real.log 2 * R by ring, ← le_div_iff₀ rn]
  refine cap _ _ m hm p.ice f fd _ low ?_
  intro l hl
  rw [leaf_eq]
  intro C D _ _ _ _ hC hD v
  rw [← mul_div_assoc,le_div_iff₀' rn]
  have size : logsize C = l*n*Real.log 2 := by
    rw [logsize,hC,Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
  refine (bound Q v hD hc).trans ?_
  rw [size]
  obtain ⟨cost,pos⟩ := h l hl
  exact ((div_lt_iff₀' (by positivity : 0 < (l:ℝ))).mp cost).le

public theorem bonus (cap : Tile.Capacity) : Bonus := by
  intro K S _ _ _ _ _ _ r b hb
  obtain ⟨c, -, hc⟩ := hb
  have target : R * Real.log 2 ≤ b := by
    by_contra! h
    obtain ⟨m,hm⟩ := exists_nat_gt (max 0 (c * R * Real.log 2 / (R * Real.log 2 - b)))
    obtain ⟨pos,g⟩ := max_lt_iff.mp hm
    rw [div_lt_iff₀ (sub_pos.mpr h),mul_sub, lt_sub_iff_add_lt'] at g
    exact (coarse cap r @hc (m := m) (by exact_mod_cast pos)).not_gt g
  rw [Slot,Nat.card_prod,Nat.cast_mul,mul_assoc] at target
  simpa [Side] using target

end OAI.NumberTheory.BSD.RADCOM.TPM.Shear
