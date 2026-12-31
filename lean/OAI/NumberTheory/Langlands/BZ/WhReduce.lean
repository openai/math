module

public import OAI.NumberTheory.Langlands.BZ.WhInduction
public import OAI.NumberTheory.Langlands.BZ.Geo.GeoBase
public import OAI.NumberTheory.Langlands.BZ.MackeyFinite
public import OAI.NumberTheory.Langlands.BZ.WhittakerBasic
import OAI.NumberTheory.Langlands.ProductAdjunction
import OAI.NumberTheory.Langlands.Blocks.DoubleCoset
import OAI.NumberTheory.Langlands.BinaryLower
import OAI.NumberTheory.Langlands.ParabolicLemmas
import OAI.NumberTheory.Langlands.Blocks.LU
import OAI.NumberTheory.Langlands.Contract
import OAI.NumberTheory.Langlands.MGL.Bruhat
import OAI.NumberTheory.Langlands.SmRep.Mackey
import OAI.NumberTheory.Langlands.SmRep.AvgBasic
import OAI.NumberTheory.Langlands.SmRep.Twist

/-!
# Reduction to open cell for Whittaker coinvariants

Compact induction, character `χ` of an ind-compact subgroup. Double cosets
with bad stabilizer can be discarded one by one using twisted averaging,
leaving the open cell. Gives the open-cell reduction for lower induction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open SmRep Set

section General

variable {G H L : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group L] [TopologicalSpace L] {f : H →ₜ* G} {j : L →ₜ* G}
  [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SigmaCompactSpace H] [SigmaCompactSpace L]
  [IsTopologicalGroup H] [IsTopologicalGroup L]
  [LocallyCompactSpace H] [LocallyCompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]

theorem span_of_bad_cosets {I : Type*} [Fintype I] {w : I → G}
    (hc : ∀ S : Set L, IsCompact S → ∃ K : Subgroup L, S ⊆ K ∧ IsCompact (K : Set L))
    (hall : ∀ g, ∃ i, g ∈ doubleCoset f (w i) j) {π : SmRep H} (χ : L →ₜ* ℂˣ)
    {U : Set G} (p : MackeyPatch f j U)
    (bad : ∀ i, w i ∉ U → ∃ h l, w i * j l = f h * w i ∧ (∀ x, π.ρ h x = x) ∧ χ l ≠ 1)
    (s : Submodule ℂ (π.cind f))
    (base : ∀ v, v ∈ p.sub π → v ∈ s)
    (diff : ∀ v l, (π.cind f).ρ (j l) v - (χ l : ℂ) • v ∈ s)
    (v₀ : π.cind f) : v₀ ∈ s := by
  let P (V : Set G) (q : MackeyPatch f j V) : Prop :=
    U ⊆ V ∧ ∀ v, v ∈ q.sub π → v ∈ s
  suffices P univ (.univ ..) from this.2 _ (fun _ h => (h trivial).elim)
  refine patch_induction hall P ?_ p ⟨Subset.rfl, base⟩
  rintro V q ⟨hq, ih⟩ i hi r
  refine ⟨hq.trans subset_union_left, fun v hv => ?_⟩
  obtain ⟨h, l, hw, htriv, hl⟩ := bad i (mt (@hq _) hi)
  -- Capture support outside V by bounded translates.
  have ho : IsLocallyClosed (doubleCoset f (w i) j) := by
    apply r.orbit_locallyClosed (Or.inr (mem_doubleCoset_self ..))
    have hd : V = (V ∪ doubleCoset f (w i) j) \ doubleCoset f (w i) j := by
      ext g
      exact ⟨fun hg ↦ ⟨Or.inl hg, disjoint_left.mp (coset_disjoint q hi) hg⟩,
        fun hg ↦ hg.1.resolve_right hg.2⟩
    rw [← hd]
    exact q.isOpen
  obtain ⟨C, hsC, hC, hcover⟩ := π.compact_cind_subset f v
  have hcV : C \ V ⊆ doubleCoset f (w i) j := by
    rintro x ⟨hx, hx'⟩
    by_contra h
    exact hsC hx (hv x (not_or.mpr ⟨hx', h⟩))
  obtain ⟨D, hD, hparam⟩ := doubleCoset_compact ho (hC.diff q.isOpen) hcV
  obtain ⟨K, hsK, hK⟩ := hc _ (hD.insert l)
  let T := ((π.cind f).pull j).twist χ⁻¹
  have act (k : L) (x : π.cind f) :
      T.ρ k x = (χ k : ℂ)⁻¹ • (π.cind f).ρ (j k) x := by rw [← Units.val_inv_eq_inv_val]; rfl
  let a : π.cind f := T.avg K v
  suffices ha : a ∈ q.sub π by
    rw [← Submodule.Quotient.mk_eq_zero]
    change s.mkQ v = 0
    have : s.mkQ a = s.mkQ v := by
      apply T.test_avg hK
      intro k _
      have he : s.mkQ ((π.cind f).ρ (j k) v) = s.mkQ ((χ k : ℂ) • v) :=
        (Submodule.Quotient.eq _).mpr (diff v k)
      rw [act]
      rw [map_smul, he, map_smul, inv_smul_smul₀ (Units.ne_zero _)]
    rw [← this]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (ih _ ha)
  have right (x : G) (k : L) (hk : k ∈ K) :
      π.evalCind f (x * j k) a = (χ k : ℂ) • π.evalCind f x a := by
    have e : (χ k : ℂ)⁻¹ • (π.cind f).ρ (j k) a = a := by rw [← act]; exact T.ρ_avg hK hk v
    rw [← evalCind_ρ, (inv_smul_eq_iff₀ (Units.ne_zero _)).mp e, map_smul]
  have vanish : π.evalCind f (w i) a = 0 := by
    have e := right (w i) l (hsK (mem_insert ..))
    rw [hw, evalCind_mul, htriv] at e
    exact (smul_eq_zero.mp (show ((χ l : ℂ)-1) • π.evalCind f (w i) a = 0 by
      rw [sub_smul, one_smul, ← e, sub_self])).resolve_left
        (sub_ne_zero.mpr fun h => hl (Units.ext h))
  intro g hg
  by_cases he : ∀ k ∈ K, π.evalCind f (g * j k) v = 0
  · have he' : π.evalCind f g v = 0 := by simpa using he 1 K.one_mem
    rw [← he']
    apply T.test_avg hK
    intro k hk
    rw [act]
    rw [map_smul, evalCind_ρ, he k hk, he', smul_zero]
  push Not at he
  obtain ⟨k, hk, hne⟩ := he
  suffices π.evalCind f (g * j k) a = 0 by
    rw [right g k hk] at this
    exact (smul_eq_zero.mp this).resolve_left (Units.ne_zero _)
  obtain ⟨b, x, hx, hxg⟩ := hcover _ hne
  have hx' : x ∉ V := by
    intro he
    have := q.left b x he
    rw [← hxg] at this
    exact hg (by simpa using q.right k⁻¹ _ this)
  obtain ⟨b', l', hl', he⟩ := hparam x ⟨hx, hx'⟩
  rw [hxg, evalCind_mul, he, right _ _ (hsK (Or.inr hl')), evalCind_mul, vanish,
    map_zero, smul_zero, map_zero]

end General

namespace WhCalc

open Langlands

open Langlands.MGL Geo

variable {K : Type} [NontriviallyNormedField K] {a b n : ℕ}
variable (h : a + b = n)

include h in
lemma flip : b + a = n := (Nat.add_comm b a).trans h

abbrev rect : Multiplicative (Mat K a b) →ₜ* MGL n K :=
  (U K h).subtypeₜ.comp (radHom h)

local notation "s" => Blocks.bin a b h
local notation "w₀" => (swap₂ a b h : MGL n K)
local notation "j" => Subgroup.subtypeₜ (unip n K)
local notation "H" => P K (flip h)

lemma swap_lower {g : MGL n K} (hg : g ∈ (s).lower K) : w₀ * g * w₀⁻¹ ∈ H := by
  let m := lowerProj₂ a b h ⟨g,hg⟩
  have h₁ : w₀ * (g * (block₂ a b h m)⁻¹) * w₀⁻¹ ∈ H :=
    (Blocks.bin b a (flip h)).unipotent_le_parabolic
      (swap₂_conj_mem_unipotent h (mul_block₂_inv_lowerProj₂_mem h ⟨g,hg⟩))
  have h₂ : w₀ * block₂ a b h m * w₀⁻¹ ∈ H := by
    rw [swap₂_mul_block₂, mul_inv_cancel_right]
    exact block₂_mem_parabolic ..
  simpa only [mul_assoc, inv_mul_cancel_left] using (H).mul_mem h₁ h₂

lemma unswap (p : H) : w₀⁻¹ * p.val * w₀ ∈ (s).lower K := by
  obtain ⟨z,hz⟩ := bl_up (flip h) p
  let m := proj (flip h) p
  rw [show w₀⁻¹ = _ from inv_swap₂ K h]
  rw [show w₀ = (swap₂ b a (flip h) : MGL n K)⁻¹ from (inv_swap₂ K (flip h)).symm]
  rw [hz]
  change (_ * (block₂ b a (flip h) m * (rad (flip h) z).val)) * _ ∈ _
  rw [← mul_assoc, swap₂_mul_block₂, mul_assoc, mul_assoc, ← mul_assoc _ (rad (flip h) z).val]
  exact ((s).lower K).mul_mem (block₂_mem_lower ..) ((s).lowerUnipotent_le_lower
    (swap₂_conj_mem_lowerUnipotent (flip h) (rad (flip h) z).property))

lemma rad_mem (X : Mat K a b) : rad₂ a b h X ∈ unip n K :=
  (s).unipotent_le_unip (rad h X).property

lemma split (u : MGL n K) (hu : u ∈ unip n K) :
    ∃ A ∈ unip a K, ∃ B ∈ unip b K, ∃ X, u = block₂ a b h (A,B) * rad₂ a b h X := by
  let p : P K h := ⟨u,(s).borel_le_parabolic (unip_le_borel hu)⟩
  obtain ⟨X,e⟩ := bl_up h p
  have hm := ((s).mem_unip_iff_proj p).mp hu
  exact ⟨(proj h p).1, hm false, (proj h p).2, hm true, X, congrArg Subtype.val e⟩

variable (K) in
abbrev cell : Set (MGL n K) := doubleCoset (inc (flip h)) w₀ j

lemma mem_cell (g : MGL n K) : w₀ * g ∈ cell K h ↔
    ∃ p ∈ (s).lower K, ∃ X, g = p * rad₂ a b h X := by
  constructor
  · rintro ⟨p,u,e⟩
    change w₀ * g = p.val * w₀ * u.val at e
    obtain ⟨A,-,B,-,X,hX⟩ := split h _ u.property
    refine ⟨_, ((s).lower K).mul_mem (unswap h p) (block₂_mem_lower h (A,B)), X, ?_⟩
    rw [← inv_mul_cancel_left w₀ g, e, hX]
    simp only [mul_assoc]
  · rintro ⟨p,hp,X,rfl⟩
    refine ⟨⟨_,swap_lower h hp⟩, ⟨_,rad_mem h X⟩, ?_⟩
    change _ = w₀ * p * w₀⁻¹ * w₀ * _
    rw [inv_mul_cancel_right, mul_assoc]
    rfl

lemma cell_open [LocalFld K] : IsOpen (cell K h) := by
  suffices cell K h = (fun g => w₀⁻¹ * g) ⁻¹' range (s).lu by
    rw [this]
    exact (s).lu_isOpenEmbedding.isOpen_range.preimage (continuous_const.mul continuous_id)
  ext g
  obtain ⟨x,rfl⟩ : ∃ x, g = w₀ * x := ⟨_,(mul_inv_cancel_left w₀ g).symm⟩
  rw [mem_cell, mem_preimage, inv_mul_cancel_left]
  constructor
  · rintro ⟨p,hp,X,rfl⟩
    exact ⟨(⟨p,hp⟩,rad h X),rfl⟩
  · rintro ⟨⟨p,v⟩,rfl⟩
    obtain ⟨X,rfl⟩ := rad_surj h v
    exact ⟨_,p.property,X,rfl⟩

private lemma agree {ι α : Type} [LinearOrder ι] [Fintype ι] [LinearOrder α]
    (σ : Equiv.Perm ι) {f : ι → α} (hf : Monotone f) (hg : Monotone (fun i => f (σ i)))
    (i : ι) : f (σ i) = f i := by
  have cut (x : α) : f (σ i) ≤ x ↔ f i ≤ x := by
    let S := Finset.univ.filter (fun j' => f j' ≤ x)
    let T := Finset.univ.filter (fun j' => f (σ j') ≤ x)
    have hc : T.card = S.card := Finset.card_equiv σ fun _ => by simp [S,T]
    have he : T = S := by
      by_cases h : T ⊆ S
      · exact Finset.eq_of_subset_of_card_le h hc.ge
      apply Eq.symm
      apply Finset.eq_of_subset_of_card_le _ hc.le
      obtain ⟨k,hk,hk'⟩ := Finset.not_subset.mp h
      simp only [T,S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk hk'
      intro r hr
      simp only [T,S, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact (hg (hf.reflect_lt (hr.trans_lt hk')).le).trans hk
    simpa [T,S] using Finset.ext_iff.mp he i
  exact le_antisymm ((cut _).mpr le_rfl) ((cut _).mp le_rfl)

local notation "t" => Blocks.bin b a (flip h)

private lemma mem_cell_anti (σ : Equiv.Perm (Fin n))
    (ha : Antitone (fun i => (t).idx (σ i))) : weyl K σ ∈ cell K h := by
  let l := σ * Fin.revPerm
  have hl : weyl K l ∈ H :=
    Blocks.weyl_mem_parabolic_of_preserves (agree l (t).monotone_idx
      (fun _ _ h => ha (Fin.rev_le_rev.mpr h)))
  let m := (long b K, long a K)
  refine ⟨⟨_,(H).mul_mem hl (block₂_mem_parabolic (flip h) m)⟩, 1, ?_⟩
  rw [map_one,mul_one, ← mul_inv_eq_iff_eq_mul, inv_swap₂]
  change weyl K σ * (long n K * _) = weyl K (σ * Fin.revPerm) * _
  rw [map_mul, ← mul_assoc]
  rfl

private lemma exists_bad {ψ : AddCharacter K} (hne : ψ ≠ 1)
    (σ : Equiv.Perm (Fin n)) (ha : weyl K σ ∉ cell K h) :
    ∃ v : U K (flip h), ∃ u : unip n K, weyl K σ * u.val = v.val * weyl K σ ∧ whChar n ψ u ≠ 1 := by
  have hex : ∃ i k : Fin n, i.val + 1 = k.val ∧ (t).idx (σ i) < (t).idx (σ k) := by
    by_contra! he
    apply ha
    apply mem_cell_anti
    rintro i ⟨k,hk⟩ h
    change i.val ≤ k at h
    induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      exact (he ⟨k, by omega⟩ _ rfl).trans (ih (by omega))
  obtain ⟨i,k,e,hik⟩ := hex
  have hlt : i < k := by omega
  have hex' : ∃ x, ψ x ≠ 1 := by
    by_contra! he
    exact hne (by ext; simp [he])
  obtain ⟨x,hx⟩ := hex'
  refine ⟨⟨_,(t).root_mem_unipotent hik x⟩, ⟨_,root_mem_unip hlt x⟩, weyl_mul_root σ hlt.ne x, ?_⟩
  intro hu
  apply hx
  have : ψ (simpleSum (root hlt.ne x)) = 1 := Subtype.ext (congrArg Units.val hu)
  simpa [simpleSum_root,e] using this

variable [LocalFld K] [IsUltrametricDist K] {ψ : AddCharacter K}
  {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)}

variable (π τ) in
abbrev datum := inflate (flip h) (τ.outer π)

variable (π τ) in
@[no_expose] def cmp : ((datum h π τ).cind (inc (flip h))).Iso (lowerProdAt h π τ) :=
  (datum h π τ).cindIsoInd (isCocompact_parabolic (flip h))

lemma cmp_eval (v : (datum h π τ).cind (inc (flip h))) (g : MGL n K) :
    lowerEval h π τ g (cmp h π τ v) =
    TensorProduct.comm ℂ τ.V π.V ((datum h π τ).evalCind _ (w₀ * g) v) := by rfl

lemma cmp_onOpen (v : (datum h π τ).cind (inc (flip h))) :
    OnOpen h (cmp h π τ v) ↔
    ∀ g ∉ cell K h, (datum h π τ).evalCind _ g v = 0 := by
  unfold OnOpen
  simp only [cmp_eval, ne_eq, EmbeddingLike.map_eq_zero_iff, ← mem_cell]
  constructor
  · intro hv g
    obtain ⟨x,rfl⟩ : ∃ x, g = w₀ * x := ⟨_,(mul_inv_cancel_left w₀ g).symm⟩
    exact not_imp_comm.mp (hv x)
  · exact fun hv g => not_imp_comm.mp (hv _)

lemma exhaust (S : Set (unip n K)) (hc : IsCompact S) :
    ∃ H' : Subgroup (unip n K), S ⊆ H' ∧ IsCompact (H' : Set (unip n K)) := by
  obtain ⟨H',hsub,hc',-⟩ := (Blocks.ones n).exists_compact_open hc
  exact ⟨_,hsub,hc'⟩

theorem reduce (hne : ψ ≠ 1) (z : Submodule ℂ (lowerProdAt h π τ))
    (base : ∀ v, OnOpen h v → v ∈ z)
    (diff : ∀ v (u : unip n K), (lowerProdAt h π τ).ρ u.val v - (whChar n ψ u : ℂ) • v ∈ z)
    (v) : v ∈ z := by
  obtain ⟨x,rfl⟩ := (cmp h π τ).surjective v
  let p : MackeyPatch (inc (flip h)) j (cell K h) :=
    ⟨cell_open h, fun a _ hx => doubleCoset_left a hx, fun b _ hx => doubleCoset_right hx b⟩
  have : SigmaCompactSpace (unip n K) := isClosed_unip.sigmaCompactSpace
  refine span_of_bad_cosets (w := fun i => weyl K i) exhaust ?_ (whChar n ψ) p ?_
    (z.comap (cmp h π τ).toLinearEquiv.toLinearMap) (fun v hv => base _ ((cmp_onOpen h v).mpr hv)) ?_ x
  · intro g
    obtain ⟨p',hp,i,u,hu,e⟩ := bruhat_borel_unip g
    exact ⟨i,⟨p',(t).borel_le_parabolic hp⟩,⟨u,hu⟩,e⟩
  · intro i hi
    obtain ⟨v,u,e,hne'⟩ := exists_bad h hne i hi
    refine ⟨up (flip h) v,u,e,fun y => ?_,hne'⟩
    change ((τ.outer π).twist deltaHalf).ρ (proj (flip h) (up (flip h) v)) y = y
    rw [proj_up, ρ_one]
  · intro y u
    change cmp h π τ (_ - _) ∈ z
    rw [map_sub, map_smul, Iso.comm]
    exact diff _ u

theorem wh_ext (hne : ψ ≠ 1) {L N : wh ψ (lowerProdAt h π τ)}
    (he : ∀ v, OnOpen h v → L.val v = N.val v) : L = N := by
  refine Subtype.ext (LinearMap.ext fun v => ?_)
  apply reduce h hne (L.val.eqLocus N.val) he _ v
  intro x u
  change L.val (_ - _) = N.val _
  rw [map_sub, map_sub, map_smul, map_smul, (mem_wh' _).mp L.property,
    (mem_wh' _).mp N.property, whChar_apply, smul_eq_mul, smul_eq_mul, sub_self, sub_self]

local notation "R" => Multiplicative (Mat K a b)

omit [LocalFld K] [IsUltrametricDist K] in
private lemma rect_square :
    MackeySquare (inc (flip h)) (rect h) w₀ (1 : R →ₜ* H) 1 where
  comm := by simp
  onto p X he := by
    have e : rect h X = w₀⁻¹ * p.val * w₀ := by
      change p.val * w₀ = _ at he
      rw [mul_assoc, he, inv_mul_cancel_left]
    have he' := (s).eq_one_of_lower_unipotent (show rect h X ∈ (s).lower K by rw [e]; exact unswap h p)
      (rad h X.toAdd).property
    change rect h X = 1 at he'
    rw [he', mul_one] at he
    refine ⟨1, Subtype.ext (mul_right_cancel (by simpa using he.symm : 1 * w₀ = p.val * w₀)), ?_⟩
    exact rad₂_injective h (show rad₂ a b h 0 = rect h X by rw [he',rad₂_zero])

omit [LocalFld K] [IsUltrametricDist K] in
private lemma cell_rect :
    cell K h = doubleCoset (inc (flip h)) w₀ (rect h) := by
  ext g
  constructor
  · intro he
    obtain ⟨x,rfl⟩ : ∃ x, g = w₀ * x := ⟨_,(mul_inv_cancel_left w₀ g).symm⟩
    obtain ⟨p,hp,X,rfl⟩ := (mem_cell h x).mp he
    refine ⟨⟨_,swap_lower h hp⟩,.ofAdd X,?_⟩
    change _ = w₀ * p * w₀⁻¹ * w₀ * _
    rw [inv_mul_cancel_right,mul_assoc]
    rfl
  · rintro ⟨p,X,rfl⟩
    exact ⟨p,⟨_,rad_mem h X.toAdd⟩,rfl⟩

omit [IsUltrametricDist K] in
private lemma rect_patch : MackeyPatch (inc (flip h)) (rect h)
    (doubleCoset (inc (flip h)) w₀ (rect h)) :=
  ⟨by rw [← cell_rect]; exact cell_open h, fun a _ hx => doubleCoset_left a hx, fun b _ hx => doubleCoset_right hx b⟩

omit [IsUltrametricDist K] in
local instance : SigmaCompactSpace R := inferInstanceAs (SigmaCompactSpace (Fin a → Fin b → K))

lemma compact (v : lowerProdAt h π τ) (hv : OnOpen h v) :
    HasCompactSupport (fun X => lowerEval h π τ (rad₂ a b h X) v) := by
  obtain ⟨x,rfl⟩ := (cmp h π τ).surjective v
  rw [cmp_onOpen,cell_rect] at hv
  obtain ⟨C,hc,he⟩ := (rect_patch h).restrict_compact (rect_square h)
    (mem_doubleCoset_self ..) (by simp) ⟨x,hv⟩ (π := datum h π τ)
  refine HasCompactSupport.of_support_subset_isCompact (show IsCompact (C : Set (Mat K a b)) from hc) ?_
  intro X hX
  simp only [Function.mem_support, cmp_eval, ne_eq, EmbeddingLike.map_eq_zero_iff] at hX
  obtain ⟨_,Y,hY,e⟩ := he (.ofAdd X) hX
  change Multiplicative.ofAdd X ∈ C
  rw [e]; simpa using hY

open Filter _root_.Topology
open scoped TensorProduct

private lemma lc_smooth {G T : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Zero T] {f : G → T} (hf : IsLocallyConstant f)
    (hc : HasCompactSupport f) : ∀ᶠ k in 𝓝 (1:G), ∀ x, f (x*k) = f x := by
  have he : ∀ᶠ k in 𝓝 (1:G), ∀ x ∈ tsupport f, f (x*k) = f x := by
    apply IsCompact.eventually_forall_of_forall_eventually hc
    intro x _
    have ha := (IsLocallyConstant.iff_eventually_eq _).mp hf x
    have hm : Tendsto (fun z : G × G => z.2 * z.1) (𝓝 (1,x)) (𝓝 x) := by
      simpa using! (continuous_snd.mul continuous_fst).tendsto ((1:G),x)
    filter_upwards [hm.eventually ha, (continuous_snd.tendsto ((1:G),x)).eventually ha]
      with z hz hz' using hz.trans hz'.symm
  have hi : Tendsto (fun z : G => z⁻¹) (𝓝 1) (𝓝 1) := by simpa using continuous_inv.tendsto (1:G)
  filter_upwards [he, hi.eventually he] with k hk hk' x
  by_cases hx : x ∈ tsupport f
  · exact hk x hx
  by_cases hy : x*k ∈ tsupport f
  · simpa using (hk' _ hy).symm
  rw [image_eq_zero_of_notMem_tsupport hy,image_eq_zero_of_notMem_tsupport hx]

lemma exists_section (f : Mat K a b → π.V ⊗[ℂ] τ.V)
    (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    ∃ v : lowerProdAt h π τ, OnOpen h v ∧
      ∀ X, lowerEval h π τ (rad₂ a b h X) v = f X := by
  let d := datum h π τ
  let r := d.pull (1 : R →ₜ* H)
  let e := TensorProduct.comm ℂ τ.V π.V
  let k (x : R) : r := e.symm (f x.toAdd)
  have hk : HasCompactSupport k := hc.comp_left (map_zero e.symm)
  let w := r.mkCind (1 : R →ₜ* R) k
    (by
      intro z x
      change k (1*x) = d.ρ 1 (k x)
      rw [one_mul,ρ_one])
    (lc_smooth (hf.comp e.symm) hk)
    ⟨tsupport k,hk,fun x hx => ⟨1,x,subset_tsupport k hx,by simp⟩⟩
  obtain ⟨v,hv⟩ := (rect_patch h).exists_restrict (rect_square h)
    (mem_doubleCoset_self ..) (rect_patch h).isOpen.isLocallyClosed w
  refine ⟨cmp h π τ v.val, ?_, fun X => ?_⟩
  · rw [cmp_onOpen,cell_rect]; exact v.property
  · rw [cmp_eval]
    exact (congrArg e (hv (.ofAdd X))).trans (e.apply_symm_apply _)

end WhCalc

end OAI.NumberTheory.Langlands.BZ
