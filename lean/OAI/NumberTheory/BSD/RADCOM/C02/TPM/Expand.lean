module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Twist
public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Ledger
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Fees

/-!
# Expansion and refinement

Given expansions of inputs at every band, we group the terms in the
expansion of the twist by colorings of bundles (choice of term)
before and after permutation. To bound such a group we refine
bands into monochromatic ones. Indeed the permutation from a fixed
relevant letter can be globally undone, leaving all relevant letters
preserving colors. Thus a refined bench supplies the group.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.TPM

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits
open scoped Classical

variable {K S : Type} [Field K] [MetricSpace S] [Zero S] [SMul ℝ S]
variable {P : Parent S K}

namespace Bench
namespace Paint

variable {t : Bench P} {I : t.D → Type}
    (c : t.Zone I) (a₀ : t.A)

def after (a : t.A) : Ray → t.Zone I :=
  fun r d b => c d ((t.perm a d r).symm b)

def matchPerm (a : t.A) (d : t.D) (r : Ray) : Equiv.Perm (t.B d) :=
  if after c a = after c a₀ then
    (t.perm a d r).trans (t.perm a₀ d r).symm else Equiv.refl _

lemma match_color (a d r b) : c d (matchPerm c a₀ a d r b) = c d b := by
  unfold matchPerm
  split
  · rename_i e
    simpa [after] using
      congrArg (fun f => f r d (t.perm a d r b)) e.symm
  · rfl

abbrev dye (d : t.D) (b : t.B d) : Set.range (c d) := ⟨c d b, b,rfl⟩

/-- Bands refined to be monochromatic. -/
abbrev finer : Bench P where
  D := Σ d, Set.range (c d)
  B := fun e => {b // dye c e.1 b = e.2}
  nB e := by
    obtain ⟨b,h⟩ := e.2.property
    exact ⟨b,Subtype.ext h⟩
  A := t.A
  j e := t.j e.1
  perm a e r := (matchPerm c a₀ a e.1 r).subtypeEquiv fun b => by
    rw [show dye c _ (matchPerm c a₀ a _ r b) = dye c _ b from
      Subtype.ext (match_color ..)]

local notation "u" => finer c a₀

-- Summing/product over refined bundles equals over original bundles.

lemma finer_sum (f : ∀ d, t.B d → ℝ) :
    (∑ e : (u).D, ∑ b : (u).B e, f e.1 b.1) = ∑ d, ∑ b, f d b := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun d _ => Fintype.sum_fiberwise (dye c d) (f d)

lemma finer_prod (f : ∀ d, t.B d → K) :
    (∏ e : (u).D, ∏ b : (u).B e, f e.1 b.1) = ∏ d, ∏ b, f d b := by
  rw [Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun d _ => Fintype.prod_fiberwise (dye c d) (f d)

variable {X : t.D → Type} (L : ∀ d, Layout (Pages S) (X d))

def rip (x : t.A × t.Zone X) : (u).A × (u).Zone (fun e => X e.1) :=
  (x.1,fun e b => shuffle (L e.1) (t.perm a₀ e.1) (x.2 e.1) b.1)

lemma rip_local : (t.lay L).Local ((u).lay (fun e => L e.1)) (rip c a₀ L) := by
  intro _ x y h
  refine ⟨h.1,fun e b s g => ?_⟩
  exact (L e.1).trans (shuffle_rel ..)
    ((L e.1).trans (h.2 _ _ s g) ((L e.1).symm (shuffle_rel ..)))

lemma rip_slot (x : t.A × t.Zone X) (h : after c x.1 = after c a₀)
    (e : (u).D) (b : (u).B e) :
    shuffle (L e.1) ((u).perm x.1 e) ((rip c a₀ L x).2 e) b =
      shuffle (L e.1) (t.perm x.1 e.1) (x.2 e.1) b.1 := by
  refine (L e.1).separate fun s => ?_
  refine (L e.1).trans (shuffle_rel ..) ?_
  change (L e.1).rel s (shuffle (L e.1) (t.perm a₀ e.1) (x.2 e.1)
    (matchPerm c a₀ x.1 e.1 s.1 b.1)) _
  refine (L e.1).trans (shuffle_rel ..) ?_
  rw [matchPerm, ite_eq_left h, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact (L e.1).symm (shuffle_rel ..)

variable (F : ∀ d, I d → X d → K)

def ink (x : t.A × t.Zone X) :=
  ∏ d, ∏ b, F d (c d b) (shuffle (L d) (t.perm x.1 d) (x.2 d) b)

def sample (g : Ray → t.Zone I) (x : t.A × t.Zone X) :=
  if after c x.1 = g then ink c L F x else 0

lemma rip_ink (x : t.A × t.Zone X) (h : after c x.1 = after c a₀) :
    (u).twist (fun e => L e.1) (fun e => F e.1 e.2.1) (rip c a₀ L x) =
      ink c L F x := by
  unfold ink
  rw [← finer_prod c a₀]
  refine Finset.prod_congr rfl fun e _ => Finset.prod_congr rfl fun b _ => ?_
  have eq : c e.1 b.1 = e.2.1 := congrArg Subtype.val b.2
  rw [eq, ← rip_slot c a₀ L x h e b]
  rfl

lemma sample_nz {g} (h : sample c L F g ≠ 0) :
    (∃ a, after c a = g) ∧ ∀ d b, F d (c d b) ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  simp only [sample,Pi.zero_apply,ite_ne_right_iff,ink, Finset.prod_ne_zero_iff] at hx
  refine ⟨⟨_,hx.1⟩,fun d b => Function.ne_iff.mpr ⟨_,
    hx.2 d (Finset.mem_univ _) b (Finset.mem_univ _)⟩⟩

def weave : Equiv.Perm (t.A × t.Zone X) :=
  Equiv.prodShear (Equiv.refl _) fun a =>
    Equiv.piCongrRight (fun d => shuffleEquiv (L d) (t.perm a d))

variable [∀ d, Finite (X d)]

lemma ink_mass (h : ∀ d b, F d (c d b) ≠ 0) (q : Till K) :
    q.ν (ink c L F) ≤ logsize t.A + ∑ d, ∑ b, q.ν (F d (c d b)) := by
  have g (d) := OAI.NumberTheory.ExtendedRiemannHypothesis.tpi_ne_zero (h d)
  have e : ink c L F =
      tmul (1 : t.A → K) (tpi (fun d => tpi (fun b => F d (c d b)))) ∘ weave L :=
    funext fun x => (one_mul _).symm
  simp only [e,q.equiv,q.ν_tmul one_ne_zero (OAI.NumberTheory.ExtendedRiemannHypothesis.tpi_ne_zero g), q.ν_tpi g,
    q.ν_tpi (h _)]
  exact add_le_add q.ones le_rfl

lemma sample_mass (h : sample c L F (after c a₀) ≠ 0) (q : Till K) :
    q.ν (sample c L F (after c a₀)) ≤
      logsize t.A + (u).sum (fun e => q.ν (F e.1 e.2.1)) := by
  have cut (x) (hx : sample c L F (after c a₀) x ≠ 0) :
      sample c L F (after c a₀) x = ink c L F x := by
    by_cases e : after c x.1 = after c a₀
    · exact ite_eq_left e
    · exact (hx (ite_eq_right e)).elim
  refine ((q.cut h cut).trans (ink_mass c L F (sample_nz c L F h).2 q)).trans_eq ?_
  rw [← finer_sum c a₀]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun b _ => ?_)
  rw [show c e.1 b.1 = e.2.1 from congrArg Subtype.val b.2]

lemma price :
    P.H.ice.real (t.lay L) (sample c L F (after c a₀)) ≤
      (u).ω (fun e => entry (L e.1) (F e.1 e.2.1)) := by
  let mask (x : t.A × t.Zone X) : K := if after c x.1 = after c a₀ then 1 else 0
  have m : (t.lay L).At 0 mask := by
    intro x y h
    unfold mask; rw [h.1 rfl]
  rw [ω_entry,play]
  apply P.H.ice.mono_res
  have e (x) : sample c L F (after c a₀) x =
      (u).twist (fun e => L e.1) (fun e => F e.1 e.2.1) (rip c a₀ L x) * mask x := by
    unfold sample mask
    split
    · rename_i h; rw [mul_one,rip_ink c a₀ L F x h]
    · rw [mul_zero]
  rw [funext e]
  exact Layout.res_pull_mul _ (rip_local c a₀ L) m.pure

end Paint

open Paint

variable (t : Bench P) {X : t.D → Type}
    (L : ∀ d, Layout (Pages S) (X d))
    {T : ∀ d, X d → K} (s : ∀ d, Split (T d))

abbrev Shade := t.Zone (fun d => (s d).I)

def spread : Split (t.twist L T) where
  I := t.Shade s × (Ray → t.Shade s)
  piece p := sample p.1 L (fun d => (s d).piece) p.2
  total := by
    ext x
    simp only [Fintype.sum_prod_type, Finset.sum_apply, sample, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, ink, twist]
    have h (d y) : T d y = ∑ i, (s d).piece i y :=
      (congrFun (s d).total.symm y).trans (Finset.sum_apply ..)
    simp only [h,Fintype.prod_sum]

lemma shade_size :
    logsize (t.Shade s) = t.sum (fun d => logsize (s d).I) := by
  simp only [Shade,Zone,logsize_pi,sum]

public theorem expand [∀ d, Finite (X d)] :
    ∃ z : Split (t.twist L T),
      logsize z.I = (1 + (Nat.card Ray : ℝ)) * t.sum (fun d => logsize (s d).I) ∧
      ∀ p, z.piece p ≠ 0 →
        ∃ (u : Bench P) (k : u.D → t.D) (i : ∀ e, (s (k e)).I),
          logsize u.A = logsize t.A ∧
          (∀ f, u.sum (fun e => f (k e)) = t.sum f) ∧
          (∀ e, (s (k e)).piece (i e) ≠ 0) ∧
          P.H.ice.real (t.lay L) (z.piece p) ≤
            u.ω (fun e => entry (L (k e)) ((s (k e)).piece (i e))) ∧
          ∀ q : Till K, q.ν (z.piece p) ≤
            logsize t.A + u.sum (fun e => q.ν ((s (k e)).piece (i e))) := by
  refine ⟨t.spread L s, ?_, ?_⟩
  · change logsize (t.Shade s × (Ray → t.Shade s)) = _
    rw [logsize_prod, logsize_fun, t.shade_size, add_mul, one_mul]
  · rintro ⟨c,g⟩ hn
    let F d := (s d).piece
    obtain ⟨⟨a,rfl⟩,nz⟩ := sample_nz c L F (g := g) hn
    refine ⟨finer c a, fun e => e.1, fun e => e.2.1, rfl,
      fun f => finer_sum c a (fun d _ => f d), ?_,
      price c a L F, sample_mass c a L F hn⟩
    rintro ⟨d,⟨i,b,rfl⟩⟩
    exact nz d b

end Bench
end OAI.NumberTheory.BSD.RADCOM.TPM
