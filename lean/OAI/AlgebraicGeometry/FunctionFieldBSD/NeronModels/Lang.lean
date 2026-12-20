module
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
import OAI.NumberTheory.Transcendence.MixedTate.AV.Rational
import OAI.NumberTheory.Transcendence.MixedTate.AV.HomSmooth
import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Group
import Mathlib.FieldTheory.Finite.Basic

/-! # Lang surjectivity -/

noncomputable section
open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp

open DualNumber


private lemma lang_dzero {S : Scheme.{0}} {G H : AGp S}
    {p : ℕ} [Fact p.Prime] {h : (p : Γ(S, ⊤)) = 0} {n : ℕ} (hn : n ≠ 0)
    (c : Cart (S.iterateFrobenius p h n) H G)
    {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R) :
    c.fr.d s = 0 := by
  refine LinearMap.ext fun v => ?_
  suffices c.fr.d s v = c.fr.d s ((0 : R) • v) by simpa using this
  apply dualPt_injective
  rw [dualPt_d, dualPt_d, dualPt_smul]
  apply (c.pt rfl).injective
  rw [c.fr_pt, c.fr_pt, map_map]
  refine DFunLike.congr_fun (map_congr (RingHom.ext fun x => ?_)) _
  rw [RingHom.comp_apply, Scheme.powMapChar_apply, Scheme.powMapChar_apply]
  ext
  · rw [TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_pow]
    rfl
  · rw [TrivSqZeroExt.snd_pow, TrivSqZeroExt.snd_pow]
    simp [nsmul_eq_mul, s.natCast_zero p h, hn]

/-- Lang surjectivity, on points valued in any algebraically closed field. -/
public theorem Good.lang_surjective {k : Type} [Field k] [Finite k] {G : AGp (Sp k)}
    (hg : G.Good) {L : Type} [Field L] [IsAlgClosed L] (s : (Sp k).pt L)
    (F : L →+* L) (hF : ∀ x, F x = x ^ Nat.card k) (e : s.map F = s) :
    Function.Surjective (fun x : G.pt s => x - G.map F e x) := by
  let := Fintype.ofFinite k
  let p := ringChar k
  obtain ⟨n,hp,hn⟩ := FiniteField.card k p
  have : Fact p.Prime := ⟨hp⟩
  have h := Scheme.natCast_zero_Sp p (CharP.cast_eq_zero k p)
  have w : 𝟙 (Sp k) = (Sp k).iterateFrobenius p h n := by
    rw [Scheme.iterateFrobenius_Sp' p (CharP.cast_eq_zero k p) n, ← Sp.map_id]
    exact congrArg Sp.map <| RingHom.ext fun x => by
      rw [Scheme.powMapChar_apply, ← hn, FiniteField.pow_card]
      rfl
  let c := (Cart.id G).cast w
  let f := 𝟙 G - c.fr
  obtain ⟨_,_⟩ := hg
  have : Etale f.alg.hom := by
    rw [f.etale_iff s]
    simp only [f, d_sub, d_id, lang_dzero n.pos.ne', sub_zero]
    exact Function.bijective_id
  have := f.surjective_of_open
  suffices (fun x => x - G.map F e x) = f.pt s by
    rw [this]
    exact f.ac_surjective s
  funext x
  change x - G.map F e x = x - c.fr.pt s x
  have a : ((Sp k).iterateFrobenius p h n).pt s = s := by rw [← w, Scheme.pt.pt_id]
  have b := c.fr_pt a x
  rw [Cart.cast_pt, Cart.id_pt] at b
  rw [b]
  refine congrArg (x - ·) (DFunLike.congr_fun (map_congr (RingHom.ext fun y => ?_)) x)
  rw [Scheme.powMapChar_apply, hF, Nat.card_eq_fintype_card, hn]

end OAI.NumberTheory.Transcendence.AGp
