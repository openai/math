module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Lens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Exchange

/-!
# Critical readiness
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
open Common Plate M

open Dia Cord Mesh Rig Hang
open scoped Common.Analytic

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth)
variable {r : ℕ} {m d : ℤ} {T : Dia (Bfun R r)} (p : Tip T) (y : T.Intro (-d))
variable (b : Beat m)
variable {D : Dia (VI R)} {c : footD R d ⟶ᵈ T.map (VI.gl R r)}
variable (f : c.cone ⟶ᵈ D) (t : Tip D) (q : ℤ)
variable (rank : ∀ i, (D.X i).rank ≤ r)
variable (slope : ∀ i, 2 * (r : ℤ) ≤ D.deg i + 2 * (D.X i).rank)
variable (fetch : t.coda.fetch (c.ι ≫ᵈ f) = q • (p.coda.tag (VI.gl R r)))
variable (nq : q ≠ 0) (lens : Lens k a ha r b f t q)

local notation "C" => cabin k a ha T
local notation "N" => (2*(r:ℤ))
local notation "j" => (2*(r:ℤ)-1)
local notation "F" => space k a ha c.cone

include rank slope fetch nq lens

/-- The integral certificate plus Lens deliver algebra-specific
critical coordinates and performance readiness. The input `g`
is the evaluation map from our target extension into the Thom sequence. -/
lemma bravo [Nontrivial R] (pc : Corner (y.tag (VI.gl R r)) c)
    (eqn : d+2*k+1 = j)
    {W U : Cord meshQ} (ι : W.space →ₗ[ℚ] U.space)
    (π : U.space →ₗ[ℚ] ℚ)
    (test : W.space →ₗ[ℚ] (QP.spec a ha).BQ.slice 1)
    (w : ℚ)
    {g : U.space →ₗ[ℚ] (air k a ha y).BQ.slice N}
    (vh : U.HomQ (((air k a ha y).cordNQ N).twist r) g)
    (proj : ∀ z, π z = 1 → ((gate k a ha y).restrict a ha).BQ (g z).val =
      (torch k a ha p).eval)
    (reads : ∀ z, g (ι z) = slot k a ha y (w • test z)) :
    ReadyQ a ha b (-w) W U ι π test := by
  obtain ⟨d₀,u,h,cup,gen,ink,lift⟩ := exchange k a ha p y c pc eqn (-(q:ℚ))
    (neg_ne_zero.mpr (by exact_mod_cast nq)) π vh proj
  have th := space_threaded k a ha
  refine ⟨r,j,N,by omega,_,_,_,_,across k a ha f.view,d₀,u,th _,th _,th _,h,
    fun z => by rw [cup _ _ (reads z),neg_smul]; rfl, fun x => ?_⟩
  have rk : (D.X t.cell).rank = r := by
    have := rank t.cell; have := slope t.cell; have := t.deg; omega
  obtain ⟨e,he⟩ : ∃ e : FSec (viewBand k a ha x r D),
      ∀ v, visit k a ha (spot x v) (c.ι ≫ᵈ f) (e v).val = q • gleam k a ha (spot x v) p := by
    choose z dz hz using fun v => gleam_lift k a ha (spot x v) p t.coda rank slope _ q fetch
    exact ⟨fun v => ⟨z v,dz v⟩,hz⟩
  obtain ⟨S,eS,steps,star⟩ := lens x e (fun v => by
    have w := root_read k a ha (spot x v) p t rk _ _ nq fetch (e v).2 1
      (by rw [one_smul]; exact he v)
    rwa [one_smul] at w) (fun v z => by
      have w := root_read k a ha (spot x v) p t rk _ _ nq fetch
        (look k a ha x r f.ι v z).2 0 (by
          have v0 : visit k a ha (spot x v) f (look k a ha x r f.ι v z).val = 0 :=
            ((visit_cone k a ha _ f.view).left _).mpr ⟨z.val,rfl⟩
          rw [visit_post,v0,map_zero,zero_smul,smul_zero])
      rwa [zero_smul] at w)
  refine ⟨⟨S,steps,fun v => ?_,fun v => gen (spot x v),fun v => ?_,fun v z h => ?_⟩⟩
  · have w := space_ge k a ha (spot x v) D slope (show j < N by omega)
    exact ⟨fun z t => Subtype.ext ((w z.2).trans (w t.2).symm)⟩
  · apply Subtype.ext
    change (S.V v b.star).val = visit k a ha (spot x v) f.π (lower a ha (spot x v) F (d₀ 1).val)
    rw [star,visit_seq,ink _ _ (nook_ori k a ha _ ⟨0⟩ (Nat.zero_le k)),map_rat_smul]
  · apply Subtype.ext
    change lower a ha (spot x v) F (u z).val + visit k a ha (spot x v) f (S.e v).val = 0
    rw [eS]
    refine lift (spot x v) z h _ ((visit k a ha (spot x v) f).deg₀ (e v).2) ?_
    have l := he v
    rw [visit_post] at l
    rw [neg_neg, Int.cast_smul_eq_zsmul ℚ]
    exact l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
