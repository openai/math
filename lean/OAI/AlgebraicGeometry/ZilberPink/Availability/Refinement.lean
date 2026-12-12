module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Input
import OAI.AlgebraicGeometry.ZilberPink.Availability.CountableRestriction
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# Refining the call to a stage

Raise exponents slightly, trim leaf with bounded loss.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability
open Period Nonstandard Transport

open Cardinal in
private lemma count {K : Type} [Field K] [CharZero K] (_ : IsAlgClosed K)
    (t : Algebra.trdeg ℚ K < aleph0) : Countable K := by
  obtain ⟨s,h⟩ := exists_isTranscendenceBasis ℚ K
  apply mk_le_aleph0_iff.mp
  rw [← h.cardinalMk_eq_trdeg] at t
  exact (IsAlgClosed.cardinal_le_max_transcendence_basis' _ h).trans
    (max_le (max_le (by simp) t.le) le_rfl)

section
variable [M : World] [Arith M]

private lemma has_i (K : Subfield (★ℂ)) (_ : IsAlgClosed K) : cI ∈ K := by
  obtain ⟨z,h⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (show 0 < 2 from by decide)
  have c : (z : ★ℂ)^2 = -1 := by exact_mod_cast h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ComplexAPI.cI_sq.trans c.symm) with a|a
  · exact a.symm ▸ z.property
  · exact a.symm ▸ K.neg_mem z.property

open Trim

private lemma save {k α γ : ★ℝ} (hk : Huge k)
    (a : Limited α) (g : Limited γ) (e : st α < st γ) {δ : ★ℝ} (d : 0 < δ)
    (m : ℕ) :
    δ * k ^ α ≤ k ^ γ * (δ / 2 ^ m) := by
  have h := hk.rpow_of_st ((g.st_sub a).symm ▸ sub_pos.mpr e)
  have p : Limited ((2 : ★ℝ)^m) := (Limited.ofNat 2).pow _
  have t : (2 : ★ℝ)^m ≤ k ^ (γ-α) := le_of_not_ge (fun e => (h.of_le e).not_limited p)
  rw [RealAPI.rpow_sub hk.pos, le_div_iff₀ (RealAPI.rpow_pos_of_pos hk.pos _)] at t
  calc
    _ = 2^m * k ^ α * (δ / 2^m) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right t (by positivity)

abbrev staging {I : Ix} (L : PacketBook I) (k a γ b₀ b₁ c : ★ℝ)
    (K : Subfield (★ℂ)) : Scale := ⟨I,L,k,a,γ,b₀,b₁,c,K⟩

end

open Trim

lemma stage : ∀ᵂ M, ∀ {X : InternalSystem} {I L k α b₀ b₁ K x j} {c},
    Call X I L k α b₀ b₁ K x j →
    Limited c → 1 ≤ c →
    ∃ (T : PacketBook I) (a γ : ★ℝ),
      let S := staging T k a γ b₀ b₁ c K
      ∃ r : (p : S.Pick) → CardAt L p.1,
        (∀ p, cardAut (r p) = p.aut) ∧ Stage S X x (fun p => j _ (r p)) := by

  eventually M =>
  intro X I L k α b₀ b₁ K x j c w lc hc
  have d := w.interval
  have pos : 0 < margin L := by transfer; exact L.pos
  have := count w.closed w.trdeg
  obtain ⟨a,ba,ha⟩ := exists_rat_btwn (show st α < 2 * st b₀ - 1 by linarith [d.gap])
  obtain ⟨g,bg,hg⟩ := exists_rat_btwn (show (a : ℝ) < st b₀ by
    linarith [d.interval,d.upper])
  rw [← st_ratCast (M:=M) a] at ba ha bg
  rw [← st_ratCast (M:=M) g] at bg hg
  obtain ⟨T,t,h⟩ := ‡trim_all L (k ^ (g:★ℝ)) (RealAPI.rpow_pos_of_pos d.k.pos _) K K.subtype
    (fun z => ⟨(w.book.height z.property).1,fun m =>
      (w.book.height z.property).2.trans (save d.k d.α_lim (Limited.ratCast g) (ba.trans bg) pos m)⟩)

  refine ⟨T,a,g,?_⟩
  intro S
  have u (p : S.Pick) : ∃ q : CardAt L p.1, cardAut q = p.aut := by
    transfer +zeta [t.1]
    rename_i i p z
    exact ⟨⟨p.aut,z.picks p.has⟩,rfl⟩
  choose r e using u
  refine ⟨r,e,?_,w.closed,w.trdeg,w.place,?_,fun p => e p ▸ w.jump _ (r p)⟩
  case refine_2 =>
    unfold Scale.Over
    transfer +zeta [t.1,w.overE]
    rename_i l h
    exact ⟨le_trans h.1 l.field,fun i p => h.2 _ ⟨p.aut,l.picks p.has⟩⟩
  have gain : margin L * k ^ α ≤ S.X := by
    refine (save d.k d.α_lim (Limited.ratCast a) ba pos 1).trans ?_
    change _ ≤ margin T * _
    rw [pow_one,mul_comm _ (_/2)]
    exact mul_le_mul_of_nonneg_right t.2 (RealAPI.rpow_pos_of_pos d.k.pos _).le
  have h' (z) (m : z ∈ K) : ☆(Kept T z ⬡(k ^ (g:★ℝ))) := by
    apply h ⟨z,m⟩
  refine ⟨d.k,lc,hc, Limited.ratCast a, Limited.ratCast g,d.b₀_lim,d.b₁_lim,
    d.α_pos.trans ba,bg,hg,
    show (1 + st (a:★ℝ))/2 < st b₀ by linarith only [ha], d.floor,d.interval,d.upper,
    w.book.packet,w.book.finite,w.book.log.trans gain,has_i K w.closed, ?_,?_,
    fun m => (w.book.height m).2.trans gain,?_⟩
  · intro p
    transfer +zeta [w.book.fix_i,e p]
    rename_i h e
    rw [← e]; exact h _ _
  · intro z m; transfer +zeta [h' _ m]; exact Kept.mem ‹_›
  · intro z m p; transfer +zeta [h' _ m]; rename_i p h; exact h.cost p.has

end OAI.AlgebraicGeometry.ZilberPink.Availability
