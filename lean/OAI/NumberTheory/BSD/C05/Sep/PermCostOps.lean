module

public import OAI.NumberTheory.BSD.C05.Sep.PermCost
public import OAI.NumberTheory.BSD.C05.Sep.Sectors

/-!
# Bit-cost operations

* Constant permutations and sectors with the same permutation.
* Reindexing, grouping, biproducts.
* Grading (or coarser grading) only decreases cost.

Transfer through additive functors elsewhere.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj
variable {C : Stage} [C.Full]
variable {S T ι : Type} [Finite ι]

section
variable [Finite S] {X : S → C.Obj}
variable (π : S → Equiv.Perm ι)

lemma bitPerm_const_mapF (σ : Equiv.Perm ι) (x : (C.pi X).Flt) :
    (bitPerm X (fun _ => σ)).mapF (x.copies (Bits ι)) =
      x.copies (Bits ι) :=
  copiesEquiv_mapF_pi (Bits.reindex σ) (fun _ => x)

lemma permCost_const (σ : Equiv.Perm ι) (x : (C.pi X).Flt) :
    permCost (fun _ => σ) x = 0 := by
  simp [permCost, bitPerm_const_mapF]

lemma permCost_mul_const (σ : Equiv.Perm ι) (x : (C.pi X).Flt) :
    permCost (fun s => π s * σ) x = permCost π x := by
  rw [show (fun s => π s * σ) = π * (fun _ : S => σ) from rfl,
    permCost, bitPerm_mul, Iso.mapF_trans, bitPerm_const_mapF]
  rfl

lemma permCost_const_mul (σ : Equiv.Perm ι) (x : (C.pi X).Flt) :
    permCost (fun s => σ * π s) x = permCost π x := by
  rw [← permCost_inv, show (fun s => σ * π s)⁻¹ = (fun s => π⁻¹ s * σ⁻¹) from
      funext fun s => mul_inv_rev σ (π s),
    permCost_mul_const, permCost_inv]

variable [Finite T] {Y : T → C.Obj}

lemma permCost_of_intertwines (τ : T → Equiv.Perm ι) (e : C.pi X ≅ₒ C.pi Y)
    (h : ∀ v : C.copies (Bits ι) (C.pi X), ∀ b,
      bitPerm Y τ (fun a => e (v a)) b = e (bitPerm X π v b))
    (x : (C.pi X).Flt) :
    permCost τ (e.mapF x) = permCost π x := by
  let d : C.copies (Bits ι) (C.pi X) ≅ₒ C.copies (Bits ι) (C.pi Y) := Iso.pi (fun _ => e)
  have hd : d.trans (bitPerm Y τ) = (bitPerm X π).trans d := by
    apply Iso.ext; intro v; exact funext (h v)
  have hcx : d.mapF (x.copies (Bits ι)) = (e.mapF x).copies (Bits ι) :=
    Iso.pi_mapF_pi (fun _ => e) (fun _ => x)
  rw [permCost, ← hcx, ← Iso.mapF_trans, hd, Iso.mapF_trans, Iso.dist_mapF]
  rfl

lemma permCost_piEquiv (p : S ≃ T) (τ : T → Equiv.Perm ι)
    (x : (C.pi (fun s => Y (p s))).Flt) :
    permCost τ ((piEquiv p Y).mapF x) = permCost (fun s => τ (p s)) x := by
  apply permCost_of_intertwines
  intro v b
  funext t
  obtain ⟨s,rfl⟩ := p.surjective t
  simp

lemma permCost_iso_piEquiv (p : S ≃ T) (e : ∀ s, X s ≅ₒ Y (p s))
    (τ : T → Equiv.Perm ι) (x : (C.pi X).Flt) :
    permCost τ ((Iso.piEquiv p e).mapF x) = permCost (fun s => τ (p s)) x := by
  apply permCost_of_intertwines
  intro v b
  funext t
  obtain ⟨s,rfl⟩ := p.surjective t
  simp

lemma permCost_piFiber (p : S → T) (τ : T → Equiv.Perm ι)
    (x : (C.pi X).Flt) :
    permCost τ ((piFiber p X).mapF x) = permCost (fun s => τ (p s)) x := by
  apply permCost_of_intertwines
  intro v b; funext t s
  rw [bitPerm_apply, piFiber_apply, piFiber_apply, bitPerm_apply, s.property]

lemma permCost_piProd {Y : S × T → C.Obj} (x : (C.pi Y).Flt) :
    permCost π ((piProd Y).mapF x) = permCost (fun i => π i.1) x :=
  permCost_of_intertwines _ π _ (fun _ _ => rfl) _

lemma permCost_piSigma {J : S → Type} [∀ s, Finite (J s)]
    {Y : Sigma J → C.Obj} (x : (C.pi Y).Flt) :
    permCost π ((piSigma Y).mapF x) = permCost (fun i => π i.1) x :=
  permCost_of_intertwines _ π _ (fun _ _ => rfl) _

end

section
variable [Finite S] {X : S → C.Obj}

/-- Disassemble into independent permuted sector spaces. -/
lemma permCost_direct [Fintype T] {J : T → Type} [∀ t, Finite (J t)]
    {Y : ∀ t, J t → C.Obj}
    (π : S → Equiv.Perm ι) (τ : ∀ t, J t → Equiv.Perm ι)
    (e : C.pi X ≅ₒ C.pi (fun t => C.pi (Y t)))
    (h : ∀ v : C.copies (Bits ι) (C.pi X), ∀ t b,
      bitPerm (Y t) (τ t) (fun a => e (v a) t) b = e (bitPerm X π v b) t)
    (y : ∀ t, (C.pi (Y t)).Flt) :
    permCost π (e.symm.mapF (Flt.pi y)) = ∑ t, permCost (τ t) (y t) := by
  let d : C.copies (Bits ι) (C.pi X) ≅ₒ
      C.pi (fun t => C.copies (Bits ι) (C.pi (Y t))) :=
    (Iso.pi (fun _ => e)).trans (piSwap _)
  have hd : d.trans (Iso.pi (fun t => bitPerm (Y t) (τ t))) = (bitPerm X π).trans d := by
    apply Iso.ext; intro v; exact funext fun t => funext (h v t)
  have hy : d.mapF ((e.symm.mapF (Flt.pi y)).copies (Bits ι)) =
      Flt.pi (fun t => (y t).copies (Bits ι)) := by
    rw [Iso.mapF_trans, Flt.copies, Iso.pi_mapF_pi, Iso.mapF_symm_mapF, piSwap_mapF_pi]
    rfl
  rw [permCost, ← d.dist_mapF, ← Iso.mapF_trans, ← hd,
    Iso.mapF_trans d, hy, Iso.pi_mapF_pi, Flt.dist_sq_pi, Finset.sum_div]
  rfl

lemma permCost_piSwap [Fintype T] {Y : T → S → C.Obj} (π : S → Equiv.Perm ι)
    (y : ∀ t, (C.pi (Y t)).Flt) :
    permCost π ((piSwap Y).mapF (Flt.pi y)) = ∑ t, permCost π (y t) := by
  simpa only [Iso.symm_symm] using
    permCost_direct π (fun _ => π) (piSwap Y).symm (by intro v t b; funext s; simp) y

lemma permCost_sigma [Fintype T] {J : T → Type} [∀ t, Finite (J t)]
    {Y : Sigma J → C.Obj} (π : Sigma J → Equiv.Perm ι)
    (y : ∀ t, (C.pi (fun j => Y ⟨t,j⟩)).Flt) :
    permCost π ((piSigma Y).symm.mapF (Flt.pi y)) =
      ∑ t, permCost (fun j => π ⟨t,j⟩) (y t) :=
  permCost_direct π _ _ (fun _ _ _ => rfl) y

lemma permCost_prod [Fintype T] {Y : T × S → C.Obj} (π : T × S → Equiv.Perm ι)
    (y : ∀ t, (C.pi (fun s => Y (t,s))).Flt) :
    permCost π ((piProd Y).symm.mapF (Flt.pi y)) =
      ∑ t, permCost (fun s => π (t,s)) (y t) :=
  permCost_direct π _ _ (fun _ _ _ => rfl) y

lemma permCost_fiber [Fintype T] (p : S → T) (π : S → Equiv.Perm ι)
    (y : ∀ t, (C.pi (fun s : {s // p s = t} => X s)).Flt) :
    permCost π ((piFiber p X).symm.mapF (Flt.pi y)) =
      ∑ t, permCost (fun s : {s // p s = t} => π s) (y t) :=
  permCost_direct π _ _ (fun _ _ _ => rfl) y

end

lemma permCost_of_fits {K : Type} [Fintype K] [Fintype S] {X : S → C.Obj}
    (p : S → K) (τ : K → Equiv.Perm ι) {x : (C.pi X).Flt}
    (h : ((sectors X).coarsen p).Fits x) :
    permCost (fun s => τ (p s)) x = 0 := by
  rw [sectors_coarsen_fits_iff, sectors_fits_iff_pi] at h
  rw [← (piFiber p X).symm_mapF_mapF x, h, permCost_fiber]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [show (fun s : {s // p s = k} => τ (p s)) = (fun _ => τ k) from
    funext fun s => congrArg τ s.property, permCost_const]

private lemma copies_embed (J : Type) [Finite J] (V : C.Obj) :
    Embed (Nat.card J : ℝ) (fun U : V.Cut => Cut.pi (fun _ : J => U)) where
  nonneg := by positivity
  top := Cut.pi_top
  mono _ _ h := (Cut.pi_le_pi).mpr fun _ => h
  len_eq U := by
    cases nonempty_fintype J
    simp [Cut.len_pi, Nat.card_eq_fintype_card]
  inf U V := Cut.pi_inf _ _

variable [Fintype S] {X : S → C.Obj}

private lemma bitPerm_blocks (π : S → Equiv.Perm ι) {K : Type} [Fintype K]
    (b : Blocks (C.pi X).Cut K) (h : ∀ k, (sectors X).Split (b.block k)) :
    let d := b.viaEmbed (copies_embed (Bits ι) (C.pi X))
    d.Transfers (bitPerm X π).hom.map d := by
  intro d k
  apply eq_of_len_eq _ (Hom.len_map_of_injective (bitPerm X π).injective _)
  change (bitPerm X π).hom.map (Cut.pi (fun _ => b.block k)) ≤ Cut.pi (fun _ => b.block k)
  rw [(sectors_split_iff_pi ..).mp (h k)]
  apply Hom.map_le.mpr
  intro v hv a s
  exact hv (a ∘ π s) s

lemma permCost_grade_le (π : S → Equiv.Perm ι) {K : Type} [Fintype K] [LinearOrder K]
    (b : Blocks (C.pi X).Cut K) (h : ∀ k, (sectors X).Split (b.block k))
    (x : (C.pi X).Flt) :
    permCost π (b.grF x) ≤ permCost π x := by
  let he := copies_embed (Bits ι) (C.pi X)
  let d := b.viaEmbed he
  have htr : Flt.copies (Bits ι) (b.grF x) = d.grF (x.copies (Bits ι)) := by
    apply cut_ext; intro t
    rw [Flt.cut_copies, Blocks.cut_grF, Blocks.cut_grF, Flt.cut_copies]
    exact (b.transfers_viaEmbed he).grade he _
  rw [permCost, htr, (bitPerm X π).mapF_grF (bitPerm_blocks π b h)]
  exact div_le_div_of_nonneg_right (Blocks.dist_sq_grF d _ _) (by positivity)

lemma permCost_grF_le (π : S → Equiv.Perm ι) {K : Type} [Fintype K] [LinearOrder K]
    (p : S → K) (x : (C.pi X).Flt) :
    permCost π (((sectors X).coarsen p).grF x) ≤ permCost π x :=
  permCost_grade_le π ((sectors X).coarsen p) (fun _ => (sectors X).split_mask _) x

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
