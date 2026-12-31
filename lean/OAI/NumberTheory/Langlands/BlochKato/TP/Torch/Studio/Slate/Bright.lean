module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Slate.Product
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Project
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Glow
import OAI.NumberTheory.Langlands.PlacesCenter

/-!
# Bright multiplication gives Tall
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis First OrdFrame
open Filter _root_.Topology OrderDual MPoly _root_.NumberField

variable {g : ℕ} {μ : Type} [Finite μ]

namespace Slate

variable (R S : Slate g μ) (F : GField) (V W : (frame g).Width)

variable {F} {τ : Raw μ U.ultra}

lemma above (F : GField) (p : Nat.Primes) : Nonempty (AbovePrime F p) := by
  obtain ⟨v,hv,_⟩ := FinPlace.exists_of_hom (algebraMap ℚ ℚ_[p.val]) p Padic.norm_p
  obtain ⟨w,rfl⟩ := FinPlace.restrict_surjective (algebraMap ℚ F) v
  exact ⟨w,(w.p_restrict _).symm.trans hv⟩

lemma distant (F : GField) (s : Finset (Place ℚ)) :
    ∃ p : Nat.Primes, ∀ (v : AbovePrime F p) (x : PinPoint),
      x.place F = v.val.toPlace → x.rational ∉ s := by
  let d : Place ℚ → ℕ
    | .finite v => v.p.val
    | .infinite _ => 0
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes (s.sup d + 1)
  refine ⟨⟨p,h⟩, fun v x he hi => ?_⟩
  have e : d x.rational = p := by
    rw [← x.rational_place F, he, FinPlace.toPlace, Place.restrict_finite]
    exact congrArg Subtype.val ((v.val.p_restrict _).trans v.property)
  exact (not_le.mpr (Nat.lt_of_succ_le hp)) (e ▸ Finset.le_sup hi)

variable {v : FinPlace F} {x : PinPoint} (hx : x.place F = v.toPlace)
include hx

lemma bright_here (n) (b : sheet F R.m n) :
    Bright x (R.loadSheet F n b) ↔ fleckMap v ∘ b ≠ 0 := by
  have ht (z : 𝓞 F) : x.abv (hue F z) < 1 ↔ fleckMap v z = 0 := by
    change x.abv (F.emb z) < 1 ↔ _
    rw [← x.abv_place,hx,v.abv_int_lt_one_iff]
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  have hi (j) : x.abv (hue F (b j)) ≤ 1 := sealed _ (far_of_fin _ hx)
  constructor
  · rintro ⟨-,z,hz⟩ h
    apply (not_lt.mpr hz.ge)
    exact R.coeff_pack (P := fun t => x.abv t < 1) (by simp)
      (fun j => (ht _).mpr (congrFun h j)) z
  · intro h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    refine ⟨R.coeff_pack (P := fun t => x.abv t ≤ 1) (by simp) hi,R.ix n j,?_⟩
    change x.abv ((scroll (R.ix n) (hue F ∘ b)).coeff (R.ix n j)) = _
    rw [scroll_coeff (R.inj n)]
    exact le_antisymm (hi j) (not_lt.mp (fun h => hj ((ht _).mp h)))

lemma dense_here (n) (A : Mat F S.m R.m) (f : Poly μ)
    (e : ∀ b, f * R.loadSheet F n b = S.loadSheet F n (matrix A n b))
    (hf : Bright x f) :
    Function.Injective ((A n).map (fleckMap v)).mulVec := by
  refine (injective_iff_map_eq_zero ((A n).map (fleckMap v)).mulVecLin).mpr ?_
  intro y hy
  choose b hb using fun j => Ideal.Quotient.mk_surjective (y j)
  obtain rfl : fleckMap v ∘ b = y := funext hb
  by_contra hn
  have hs := bright_mul (far_of_fin _ hx) hf ((R.bright_here hx n b).mpr hn)
  rw [e, S.bright_here hx] at hs
  exact hs (Eq.trans (funext fun _ => (fleckMap v).map_mulVec ..) hy)

omit hx

variable {R S} {A : Mat F S.m R.m}

lemma Plays.dense (h : R.Plays S A (mask τ)) (ht : Regular τ) :
    ∃ p, DenseAt p A := by
  obtain ⟨s,hs⟩ := ht.bright
  obtain ⟨p,hp⟩ := distant F s
  refine ⟨p,?_⟩
  filter_upwards [hs,h.sheet] with n hn he v
  obtain ⟨x,hx⟩ := PinPoint.place_surjective F v.val.toPlace
  exact R.dense_here S hx n A _ he (hn _ (hp v x hx))

variable [PUnits] {Λ : PlaceTower} {M : Machine (frame g) Λ} {V W}

lemma Runs.push_slot (h : R.Runs S V W A (mask τ)) (ht : Regular τ)
    (hw : V.w ≤ W.w) (full : M.Full) {f : Profile F.G} (hf : f.Step) :
    (M.gen.map (First.row W V A)).push (M.slot F S.m W f) = M.slot F R.m V f := by
  obtain ⟨p,hp⟩ := h.play.dense ht
  obtain ⟨n,hn⟩ := Λ.cofinal F
  obtain ⟨v⟩ := above (Λ.K n) p
  exact hp.tall.push hn v full h.bd hw hf


end Slate

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
