module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Tile
public import OAI.NumberTheory.Langlands.Etch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Accent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor

/-! Two criteria to carry the marker share through reduction. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Shutter
open scoped Ac
variable {B : Base} [Venue B]
  {p : Nat.Primes} {θ : ℝ} {A N X : B.R.Bundle}

lemma SplitWith.push (g : Adaptor A X) {u m}
    (h : SplitWith p θ A m u) : SplitWith p θ X (g.hom.push m) (g.hom.push u) where
  size := by rw [← g.hom_monic.push_inf,Cable.kept g.hom_monic,Cable.kept g.hom_monic,h.size]
  exact_meet s hs := by
    rw [← g.hom_monic.push_inf]
    unfold Span.sp
    rw [g.sp,g.sp _ _ _ u,g.sp _ _ _ m]
    rw [show s.place.canSpec.sp _ _ _ _ = _ from h.exact_meet s hs]
    exact (s.red.iso g.lift).hom_monic.push_inf ..

lemma Socket.split (i : Socket A N X) {m} (h : Tile.Part N m θ) (x) :
    SplitWith p θ X (i.Rr m) (i.L x) := by
  refine SplitWith.push (u:=ambL A N x) (m:=ambR A N m) i.toAdaptor ⟨?_, fun s _ => ?_⟩
  · rw [amb_rk,h,show rk (ambL A N x) = _ from ext_rk A N x]
    ring
  · rw [amb_inf,ambL_eq,ambR_eq]
    exact s.place.canSpec.sp_rect ..

variable {σ : Type} (r : Facets X.gen σ)

def Painted (p : Nat.Primes) := ∀ s : Span B, s.r=p →
  r.Persists (s.place.canSpec.spMono s.a s.b X)

lemma Painted.split [Fintype σ] (k : Painted r p)
    {x} (h : r.Holds x) {g : σ → X.Cut}
    (a : ∀ i, SplitWith p θ X (g i) (x ⊓ r.part i)) :
    SplitWith p θ X (⨆ i, r.part i ⊓ g i) x where
  size := by
    conv_rhs => rw [← r.pieces h,r.rk_iSup (fun _ => inf_le_left)]
    rw [r.through (fun _ => inf_le_left) h,r.rk_iSup (fun _ => inf_le_right.trans inf_le_left),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [←inf_assoc,(a i).size,inf_comm]
  exact_meet s e := by
    let f := s.place.canSpec.spMono s.a s.b X
    apply le_antisymm (le_inf (s.mono _ inf_le_left) (s.mono _ inf_le_right))
    change f x ⊓ f _ ≤ f _
    have K : r.Persists f := k s e
    rw [K.map_sum (fun _ => inf_le_left),K.after.through (fun _ => f.monotone inf_le_left) (K.holds h)]
    refine iSup_le fun i => ?_
    calc
      _ ≤ (f (r.part i) ⊓ f x) ⊓ f (g i) :=
        le_inf (le_inf (inf_le_right.trans (f.monotone inf_le_left)) inf_le_left)
          (inf_le_right.trans (f.monotone inf_le_right))
      _ = f ((x ⊓ r.part i) ⊓ g i) := by
        erw [←(K i).map_inf (h i),inf_comm (r.tab i).lit]
        exact ((a i).exact_meet s e).symm
      _ ≤ _ := f.monotone (by rw [inf_assoc]; exact inf_le_inf le_rfl (le_iSup (fun i => _ ⊓ g i) i))

namespace Socket
variable (i : Socket A N X) (f : Facets N.gen σ)
abbrev liftFac := f.extend i.Rr

lemma raises (k : Painted f p) : Painted (i.liftFac f) p := by
  intro s e j
  apply persists_of_sup
  change s.place.canSpec.sp _ _ _ (i.Rr (f.tab j).lit) ⊔
    s.place.canSpec.sp _ _ _ (i.Rr (f.tab j).dim) = _
  erw [R_eq,R_eq,rect,rect,i.sp,i.sp,s.place.canSpec.sp_rgt,s.place.canSpec.sp_rgt,
    ← Mor.push_sup,← Place.rgt_sup]
  have l : s.place.canSpec.sp _ _ _ _ ⊔ s.place.canSpec.sp _ _ _ _ = ⊤ := (k s e j).codisjoint.eq_top
  rw [l,s.place.rgt_top,Mor.push_top]
  exact (s.red.iso i.lift).hom_epic.range

def Aside (x : X.Cut) := ∃ y, x = i.L y

lemma Aside.holds {x} (h : i.Aside x) : (i.liftFac f).Holds x := by
  obtain ⟨y,rfl⟩ := h
  intro j
  apply keeps_of_split
  change i.L y ≤ i.Rr (f.tab j).lit ⊓ _ ⊔ i.Rr (f.tab j).dim ⊓ _
  rw [inf_comm,i.inf_L,inf_comm,i.inf_L,rect,rect,← Mor.push_sup,← Sb.tensor_sup,
    lit_sup_dim,L_eq]
  exact le_rfl

lemma pref_R (A' : B.R.Bundle) (x) :
    (i.pref A').Rr x = ambR A' X (i.Rr x) := by
  rw [R_eq,R_eq,ambR_eq,←pref_rect,←amb_inf A' A,map_top,map_top,top_inf_eq]

variable {i} {x y : X.Cut}

lemma Aside.inf : i.Aside x → i.Aside y → i.Aside (x ⊓ y) := by
  rintro ⟨_,rfl⟩ ⟨_,rfl⟩
  exact ⟨_,(map_inf ..).symm⟩

lemma Aside.sup : i.Aside x → i.Aside y → i.Aside (x ⊔ y) := by
  rintro ⟨_,rfl⟩ ⟨_,rfl⟩
  exact ⟨_,(map_sup ..).symm⟩

lemma Aside.pref (A' : B.R.Bundle) (a) : i.Aside x → (i.pref A').Aside (Sb.tensor a x) := by
  rintro ⟨_,rfl⟩
  exact ⟨_,(pref_L ..).symm⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Socket
