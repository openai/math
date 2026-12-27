module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR.Labels.Labels

/-! # Postal

Realize the shifted-center transport matrix `link` by the same modes.
Multiplying an arbitrary meromorphic letter by each label section
puts it in our bundle. Stamps at source centers now correspond to
the matrix input; stamps elsewhere just cost finite dimension,
uniformly even as exceptional poles might coincide with centers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
open Set Filter Topology Metric RS
open scoped Classical

variable {X : Type} [MetricSpace X] [Surface X]

open Laurent Note
open Real (exp)
open Sum (inl inr)

variable {p : Gauge X} {x y : X} {f g : X → ℂ} {z w : ℂ}
variable {S : Type} {H : Config X (S ⊕ S)} {L M : ℕ}


namespace Gauge
variable (p : Gauge X)
open Submodule

lemma stamp_finite (x : X) (n : ℤ) :
    ∃ V : Submodule ℂ (X → ℂ), V.FG ∧ ∀ f, Depth x n f → p.stamp x f ∈ V := by
  suffices ∀ k : ℕ, ∀ n, p.d x ≤ n+k →
      ∃ V : Submodule ℂ (X → ℂ), V.FG ∧ ∀ f, Depth x n f → p.stamp x f ∈ V from
    this (p.d x - n).toNat n (by omega)
  intro k
  induction k with
  | zero =>
    intro n h
    exact ⟨⊥,fg_bot,fun f hf => by rw [p.stamp_zero (hf.weaken (by omega))]; exact zero_mem _⟩
  | succ k ih =>
    intro n h
    obtain ⟨V,hv,h⟩ := ih (n+1) (by omega)
    obtain ⟨g,hg⟩ := exists_frame x n
    refine ⟨V ⊔ ℂ ∙ p.stamp x g, hv.sup (fg_span_singleton _), fun f hf => ?_⟩
    obtain ⟨a,ha⟩ := hf.peel hg
    have hm := h _ ha
    rw [map_sub,map_smul] at hm
    rw [← sub_add_cancel (p.stamp x f) (a • p.stamp x g)]
    exact add_mem_sup hm (smul_mem _ _ (mem_span_singleton_self _))

lemma spill [CompactSpace X] (v : X → ℂ) (hv : ∀ x, Mer x v)
    {d : X → ℕ} (hd : (Function.support d).Finite) :
    ∃ V : Submodule ℂ (X → ℂ), V.FG ∧ ∀ {ι : Type} [Fintype ι] {b : ι → X},
      Function.Injective b → ∀ f, (∀ x, (∀ i, b i ≠ x) → Depth x (-(d x:ℤ)) f) →
        fill (f*v) - ∑ i, p.stamp (b i) (f*v) ∈ V := by
  let E := (Function.support d ∪ Function.support p.d) ∪ {x ∈ univ | ¬HolAt v x}
  have he : E.Finite :=
    (hd.union p.a.finite).union (finite_not_hol isCompact_univ (fun x _ => hv x))
  have := he.to_subtype
  choose n hn using hv
  choose V hV h using fun x : E => p.stamp_finite x (-(d x:ℤ)+n x)
  refine ⟨_,fg_iSup V hV, fun {ι} _ {b} hb f hf => ?_⟩
  let F := E \ range b
  let _ : Fintype F := (he.subset (sdiff_subset (t:=range b))).fintype
  have inj := hb.sumElim (Subtype.val_injective (p:=fun x => x ∈ F)) (fun i x e => x.2.2 ⟨i,e⟩)
  rw [← p.stamp_sum inj (f:=f*v), Fintype.sum_sum_type]
  · simp only [Sum.elim_inl,Sum.elim_inr,add_sub_cancel_left]
    refine Submodule.sum_mem _ fun x _ => ?_
    have he := hf x fun i hi => x.2.2 ⟨i,hi⟩
    exact (le_iSup V ⟨x,x.2.1⟩) (h _ _ (he.mul (hn x)))
  · intro x hx
    have hnr : x ∉ range b := by rintro ⟨i,rfl⟩; exact hx (inl i) rfl
    have hne : x ∉ E := fun he => hx (.inr ⟨x,he,hnr⟩) rfl
    simp [E] at hne
    have hf' := hf x fun i e => hnr ⟨i,e⟩
    simpa [hne] using hf'.mul_reg hne.2.depth

end Gauge

/-- Multiplication on a contiguous mode window, with regular multiplier. -/
def bandExp (l : ℤ) : Fin M → ℤ := fun i => i+l

lemma window_product {l : ℤ} {u v : ℂ → ℂ} {b : Fin M → ℂ}
    (hu : Starts (M+l) (u - poly (bandExp l) b)) (hv : Starts 0 v) :
    Starts (M+l) (u*v - poly (bandExp l) (fun n : Fin M => ∑ k : Fin M, coeff ((n:ℤ)-k) v * b k)) := by
  let e := bandExp (M:=M) l
  have hu' : Starts l u := by
    simpa using (hu.weaken (by omega)).add (starts_poly (bandExp l) b
      (fun _ => by unfold bandExp; omega))
  have inj : Function.Injective e := by
    intro i j h; unfold e bandExp at h; omega
  have hp : Starts l (u*v) := by simpa using hu'.mul hv
  have eq (n : Fin M) : coeff (e n) (u*v) = ∑ k : Fin M, coeff ((n:ℤ)-k) v * b k := by
    have hs := hv.mul hu
    rw [mul_sub,zero_add] at hs
    rw [mul_comm,hs.coeff_ext (by unfold e bandExp; omega : e n < _), coeff_mul_poly]
    simp [e,bandExp]
  have h := hp.tail (m:=M+l) inj (fun k h1 h2 =>
    ⟨⟨(k-l).toNat,by omega⟩, by simp [e,bandExp]; omega⟩)
  simp only [eq] at h
  exact h

namespace Rig
variable (a : Rig p H)

def link (δ : S ⊕ S → ℂ) (L M : ℕ) : Link S L M :=
  fun i n j k => (a.v (inr i)).tap (δ (inr i)) n
    ((a.v (inl j)).mode (δ (inl j)) ((k:ℤ)-L))

def taps (δ : S ⊕ S → ℂ) (M : ℕ) : (X → ℂ) →ₗ[ℂ] (S × Fin M → ℂ) :=
  LinearMap.pi fun k => (a.v (inr k.1)).tap (δ (inr k.1)) k.2

variable [Fintype S] {δ : S ⊕ S → ℂ} {v : S → X → ℂ}

lemma send {d : X → ℕ} (hv : Labels.Good a v δ) (u : S)
    (V : Submodule ℂ (X → ℂ))
    (hspill : ∀ b : S ⊕ S → X, Function.Injective b →
      ∀ f, (∀ x, (∀ i, b i ≠ x) → Depth x (-(d x:ℤ)) f) →
        fill (f*v u) - ∑ i, p.stamp (b i) (f*v u) ∈ V)
    {x : S → Fin L → ℂ} {y : S → Fin M → ℂ} (h : Letter H d δ x y) :
    sorted (Labels.sorter a v δ inr M) u y -
      delivered (a.link δ L M) (sorted (Labels.sorter a v δ inl L) u x) ∈
      V.map (a.taps δ M) := by
  let x' := sorted (Labels.sorter a v δ inl L) u x
  let y' := sorted (Labels.sorter a v δ inr M) u y
  obtain ⟨f,hf,hx,hy⟩ := h
  let g := f * v u
  let b i := (a.v i).c (δ i)
  have inj : Function.Injective b := by
    intro i j e
    by_contra h
    have hb i : b i ∈ (a.v i).disk := (a.v i).mem (hv.small i)
    exact Set.disjoint_left.mp (a.sep h) (hb i) (e.symm ▸ hb j)
  refine ⟨_,hspill b inj f hf,?_⟩
  have hs i : Starts 0 ((a.v (inl i)).look (δ (inl i)) g -
      poly (bandExp (-L)) (fun k => x' (i,k))) := by
    let j : S ⊕ S := inl i
    have h : Starts (L+-(L:ℤ))
        (offset (δ j) (f ∘ (a.v j).c) - poly (bandExp (-L)) (x i)) := by
      rw [add_neg_cancel]; exact hx i
    have h := window_product h (hv.regular j u)
    rw [add_neg_cancel,← Vessel.look_mul] at h
    exact h
  have ht i : Starts M ((a.v (inr i)).look (δ (inr i)) g -
      poly posExp (fun k => y' (i,k))) := by
    let j : S ⊕ S := inr i
    have e : bandExp (M:=M) 0 = posExp := by ext; exact add_zero _
    have eq : poly (bandExp 0) (y i) = fun z => ∑ k : Fin M, z^k.val * y i k := by
      ext; simp [poly,bandExp]
    have h : Starts (M+(0:ℤ))
        (offset (δ j) (f ∘ (a.v j).c) - poly (bandExp 0) (y i)) := by
      rw [eq,add_zero]; exact hy i
    have h := window_product h (hv.regular j u)
    rw [add_zero,e,← Vessel.look_mul] at h
    exact h
  have reg i : Depth (b (inr i)) (p.d (b (inr i))) g := by
    refine ((a.v _).look_regular (hv.small (inr i))).mp ?_
    simpa using ((ht i).weaken (Int.natCast_nonneg M)).add
      (starts_poly posExp (fun k => y' (i,k)) (fun _ => Int.natCast_nonneg _))
  rw [map_sub]
  refine congrArg₂ (· - ·) ?_ ?_
  · funext ⟨i,n⟩
    change (a.v (inr i)).tap _ n (fill g) = y' (i,n)
    rw [Vessel.tap_fill _ (hv.small _) (reg i).mer,Vessel.tap_coeff,
      (ht i).coeff_ext (by omega : (n:ℤ) < M)]
    exact coeff_poly_apply posExp_inj _ n
  · change a.taps δ M (∑ i, p.stamp (b i) g) = delivered _ x'
    have e i : p.stamp (b (inr i)) g = 0 := p.stamp_zero (reg i)
    have e' i : p.stamp (b (inl i)) g = _ :=
      (a.v (inl i)).stamp_poly (hv.small _) (hs i)
    rw [Fintype.sum_sum_type]
    simp only [e,e',Finset.sum_const_zero,add_zero]
    funext ⟨i,n⟩
    change (a.v (inr i)).tap _ n _ = _
    simp [delivered,link,bandExp,sub_eq_add_neg,mul_comm]

lemma postal [CompactSpace X] {d : X → ℕ} (hd : (Function.support d).Finite) :
    ∀ᶠ C in atTop, ∀ᶠ δ in 𝓝 0, ∀ L M, Postal H d δ (a.link δ L M) C := by
  obtain ⟨v,hv,h⟩ := Labels.exists_good a
  choose V hV hs using fun u => p.spill (v u) (hv u) hd
  let U := ⨆ u, V u
  have : Module.Finite ℂ U := Module.Finite.iff_fg.mpr (Submodule.fg_iSup V hV)
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (Module.finrank ℂ U : ℝ)]
    with C hC hC'
  filter_upwards [h] with δ h L M
  refine ⟨_,_,fun i u m n => (h.bound inl L i u m n).trans hC,
    fun i u m n => (h.bound inr M i u m n).trans hC, h.separates M C hC,
    U.map (a.taps δ M), le_trans ?_ hC', fun x y hl u => ?_⟩
  · exact_mod_cast U.finrank_map_le (a.taps δ M)
  · exact Submodule.map_mono (le_iSup V u) (a.send h u (V u) (fun _ => hs u) hl)

end Rig
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
