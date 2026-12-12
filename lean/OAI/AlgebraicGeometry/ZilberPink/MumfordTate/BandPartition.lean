module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.TemperatureBound

/-!
# Band partition
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid ValuedLattice Band

variable [M : World] [Arith M] [BandRules M]
variable {I : Type} [DecidableEq I] [Fintype I] [FrameIx I]
variable {k : ★ℝ} {b : ValuedLattice (sLog k)} {J K L : Band} {r : ★ℕ}

open Filter

omit [DecidableEq I] [Fintype I] in
lemma chain {T : Type*} (f : Filter T) {b' : T → ValuedLattice (sLog k)}
    (R : ∀ t, (b' t).Obj (J.line I))
    (step : ∀ L : Band, 0 ≤ L.lo → L ≤ J → L.len = r →
      ∀ᶠ t in f, restrict L (R t) = ⊤)
    {n : ℕ} (p : 1 ≤ n)
    (a : 0 ≤ L.lo) (l : L ≤ J) (d : L.hi = L.lo + n * (r : ★ℤ)) :
    ∀ᶠ t in f, restrict L (R t) = ⊤ := by
  have pos : 0 ≤ (r : ★ℤ) := by
    simpa only [coeNZ,_root_.map_zero] using NumFacts.monoNZ.monotone (show 0 ≤ r from zero_le)
  have one (K : Band) (e : K.hi = K.lo + (r : ★ℤ)) : K.len = r :=
    NumFacts.monoNZ.injective (show (K.len : ★ℤ) = (r : ★ℤ) by rw [K.len_int,e]; abel)
  induction n,p using Nat.le_induction generalizing L with
  | base => exact step L a l (one L (by simpa using d))
  | succ n _ ih =>
    obtain ⟨U,u,v⟩ := Band.exists_mk (le_add_of_nonneg_right (a:=L.lo) pos)
    obtain ⟨V,w,z⟩ := Band.exists_mk (le_add_of_nonneg_right (a:=U.hi)
      (mul_nonneg (Nat.cast_nonneg n) pos))
    have s : L.Split U V := ⟨u.symm,w.symm, by rw [z,v,d,Nat.cast_succ];ring⟩
    filter_upwards [step U (by rwa [u]) (s.left.trans l) (one U (by rw [u,v])),
      ih (a.trans (lo_anti s.right)) (s.right.trans l) (by rw [w,z])] with t h g
    apply eq_of_size_le le_top
    rw [← size_split s, ← size_split s (restrict L _), restrict_trans l s.left,
        restrict_trans l s.right,h,g,restrict_top s.left,restrict_top s.right]

structure BandPartition (k : ★ℝ) (r : ★ℕ) (N : ℕ) where
  J : Band
  wide : Wide k N J
  A : Band
  B : Band
  split : J.Split A B
  zero : B.lo = 0
  reach : ∃ n : ℕ, 1 ≤ n ∧ B.hi = B.lo + n * (r : ★ℤ)
  center : Band
  K : Band
  L : Band
  cores : center.Split K L
  neg : K ≤ A
  pos : L ≤ B
  lenK : K.len = r
  lenL : L.len = r
  big : K.left (sLog k) < K.right (sLog k)

lemma shell_shape {D} (p : DyadicStep D r k) (N) : Nonempty (BandPartition k r N) := by
  have := p.pos
  let n := (N+1)*D
  let x := (r : ★ℤ)
  let y := n * x
  have nn : 1 ≤ n := show 0 < _ from Nat.mul_pos (by omega) this
  have px : 0 ≤ x := by
    simpa only [x,coeNZ,_root_.map_zero] using NumFacts.monoNZ.monotone (show 0 ≤ r from zero_le)
  have xy : x ≤ y := le_mul_of_one_le_left px (by exact_mod_cast nn)
  obtain ⟨J,a,b⟩ := Band.exists_mk (neg_le_self (px.trans xy))
  obtain ⟨A,g,h⟩ := Band.exists_mk (neg_nonpos.mpr (px.trans xy))
  obtain ⟨B,u,v⟩ := Band.exists_mk (px.trans xy)
  obtain ⟨C,c,d⟩ := Band.exists_mk (neg_le_self px)
  obtain ⟨K,w,z⟩ := Band.exists_mk (neg_nonpos.mpr px)
  obtain ⟨L,f,e⟩ := Band.exists_mk px
  refine ⟨J,?_,A,B,⟨a.trans g.symm,h.trans u.symm,v.trans b.symm⟩,u,
    ⟨n,nn,by rw [v,u,zero_add]⟩,C,K,L,⟨c.trans w.symm,z.trans f.symm,e.trans d.symm⟩,
    Band.le_iff.mpr (by rw [w,z,g,h]; exact ⟨neg_le_neg xy,le_rfl⟩),
    Band.le_iff.mpr (by rw [f,e,u,v]; exact ⟨le_rfl,xy⟩), ?_,?_,?_⟩
  · have ly : level (sLog k) y = (N : ★ℝ) + 1 := by
      unfold y n
      rw [Nat.cast_mul,mul_assoc,←nsmul_eq_mul,map_nsmul,p.beat,nsmul_eq_mul,mul_one]
      simp
    unfold Availability.Wide Valid Band.Bounded Band.Holds Band.left Band.right
    rw [a,b,_root_.map_neg,ly]
    have l := (Limited.natCast N).add Limited.one
    exact ⟨⟨l.neg,l⟩,by linarith, by linarith⟩
  · exact NumFacts.monoNZ.injective (show (K.len : ★ℤ) = x by rw [K.len_int,w,z,zero_sub,neg_neg])
  · exact NumFacts.monoNZ.injective (show (L.len : ★ℤ) = x by rw [L.len_int,e,f,sub_zero])
  rw [Band.left,Band.right,w,z,_root_.map_zero,_root_.map_neg]
  exact neg_neg_of_pos p.tick_pos

def room (k : ★ℝ) (I : Type) [Fintype I] (J : Band) :=
  2 * ((Fintype.card I : ★ℝ) * J.right (sLog k))

omit [DecidableEq I] in
lemma BandPartition.cold {N} (s : BandPartition k r N) {R : b.Obj (s.J.line I)}
    (h : size R ≤ room k I s.J) (hot : restrict s.B R = ⊤) :
    restrict s.K R = ⊥ := by
  rw [←size_split s.split,hot,size_top,mass_line,Nat.card_eq_fintype_card,
    Band.left,s.zero,_root_.map_zero,sub_zero,Band.right,s.split.2.2,mul_assoc] at h
  have bound : size (restrict s.A R) + room k I s.J ≤ room k I s.J := h
  have a : ⊥ = restrict s.A R := eq_of_size_le bot_le (by rw [size_bot];linarith)
  rw [←restrict_trans s.split.left s.neg, ←a,restrict_bot s.neg]

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
