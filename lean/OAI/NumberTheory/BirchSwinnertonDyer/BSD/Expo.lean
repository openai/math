module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Lace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Perf.Harmony
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AssocDay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack.StackHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Weft.WeftLaws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.OpRight

/-!
# Exterior compatibility

1. Associativity of the joins at high sections. Integrally this is the
pointed Weft coherence and representability. Then change coefficients.
2. Run-profile compatibility at standard pairings of coordinates.
3. Strike exterior relation via gate testing and the profile.
4. Exterior relation after phases, and clearing denominators.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open Filter
open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}


namespace Perf
open WX.Limb

set_option maxHeartbeats 30000
variable (X : Perf C T v u)

abbrev uB : Under (X.L .bal') (X.L .bal) :=
  nestUnder (X.L .bal) (X.L .ba)

abbrev uA : Under ((X.L .bal).nest (X.R .ba)) (X.L .bal) :=
  nestUnder _ _

abbrev vA : Under ((X.L .bal).nest (X.R .ba)) (X.R .bal') :=
  nestUnder (X.R .bal') (X.L .al)

abbrev vL : Under (X.R .bal) (X.R .bal') :=
  nestUnder (X.R .bal') (X.R .al)

variable {d : Duet} {σ σ' : State T (d.left.axes T)}
variable {τ τ' : State T (d.right.axes T)} {υ υ' : State T (d.out.axes T)}

abbrev inner (o : Voice) (σ) := X.stave o σ []

abbrev bond (j : d.Join σ τ υ) :
    Stack (X.tensor d).day (X.link d)
      (X.inner d.left σ) (X.inner d.right τ) (X.inner d.out υ) :=
  (X.lace j).stack (.clear _)

abbrev Holds (o) (σ) (x) :=
  (reps (X.W o).vp).essImage ((Γ (X.inner o σ)).obj x)

lemma holds_high (o σ) : ∀ᶠ x in (X.W o).rays.high, X.Holds o σ x :=
  (X.pm_stave o σ (by simp)).repr_high

variable {i a : ℝ} (hi : i ∈ T.B) (ha : a ∈ T.A) (hx : x ∈ T.L)

lemma assoc_pointed : X.assoc.Pointed := Log.VP.vec_assoc ..

lemma pt_assoc
    (m : Pt (X.inner .b (.b hi))) (n : Pt (X.inner .a (.a ha))) (o : Pt (X.inner .l (.l hx))) :
    (X.bond (.bal hi ha hx)).pt ((X.bond (.ba hi ha)).pt m n) o =
      (X.bond (.bal' hi ha hx)).pt m ((X.bond (.al ha hx)).pt n o) :=
    Weft.pt_assoc X.uB X.uA X.vA X.vL
      (X.lace (.ba hi ha) : _) (X.lace (.bal hi ha hx) : _)
      (X.lace (.al ha hx) : _) (X.lace (.bal' hi ha hx) : _)
      (fun _ _ _ _ => rfl) (.clear _) m n o

lemma assoc_bond {d g h}
    (p : X.Holds .b (.b hi) d) (q : X.Holds .a (.a ha) g) (r : X.Holds .l (.l hx) h) :
    (X.bond (.ba hi ha) : _).AssocAt (X.bond (.al ha hx) : _) (X.bond (.bal hi ha hx) : _)
      (X.bond (.bal' hi ha hx) : _) X.assoc.day d g h :=
  Stack.assocAt_pt X.assoc_pointed.day ((Obj.spanned_iff _).mpr p)
    ((Obj.spanned_iff _).mpr q) ((Obj.spanned_iff _).mpr r) fun _ _ _ =>
    X.pt_assoc hi ha hx _ _ _

namespace Orchestra
variable {X} (M : X.Orchestra)

lemma bond_square (j : d.Join σ τ υ) :
    (X.bond j).Square (M.join j)
      ((M.paint d.left).txn _ []) ((M.paint d.right).txn _ []) ((M.paint d.out).txn _ [])
      (M.cmp d).day :=
  (M.pair d).model_square (X.lace j)

lemma assoc_join {d g h}
    (p : X.Holds .b (.b hi) d) (q : X.Holds .a (.a ha) g) (r : X.Holds .l (.l hx) h) :
    (M.join (.ba hi ha)).AssocAt (M.join (.al ha hx) : _) (M.join (.bal hi ha hx) : _)
      (M.join (.bal' hi ha hx) : _) M.σ.day d g h :=
  (X.assoc_bond hi ha hx p q r).rebase_day
    (M.bond_square (.ba hi ha) : _) (M.bond_square (.al ha hx) : _)
    (M.bond_square (.bal hi ha hx) : _) (M.bond_square (.bal' hi ha hx) : _)
    M.coherent p q r

lemma assoc_join_high_impl :
    ∀ᶠ t in (X.W .b).rays.high ×ˢ ((X.W .a).rays.high ×ˢ (X.W .l).rays.high),
    (M.join (.ba hi ha)).AssocAt (M.join (.al ha hx) : _) (M.join (.bal hi ha hx) : _)
      (M.join (.bal' hi ha hx) : _) M.σ.day t.1 t.2.1 t.2.2 :=
  ((X.holds_high .b (.b hi)).prod_mk
    ((X.holds_high .a (.a ha)).prod_mk (X.holds_high .l (.l hx)))).mono
    fun _ h => M.assoc_join hi ha hx h.1 h.2.1 h.2.2

end Orchestra
end Perf

section
open _root_.Matrix Matrix
open scoped Kronecker

namespace Arity.Link
variable {a a' b b' c c' : Arity} (n : Shape) (R : Type*) [Semiring R]

lemma unique (j : Link a b c) (j' : Link a b c') : c = c' := by
  cases j <;> cases j' <;> rfl

lemma chord_same (j : Link a b c) :
    (chord n R c c).submatrix (pack n j) (pack n j) = chord n R a a ⊗ₖ chord n R b b := by
  rw [chord_self,chord_self,chord_self,one_kronecker_one]
  exact submatrix_one_equiv _

lemma chord_left (j : Link a b c) (j' : Link a' b c')
    (h : a = a' ∨ (a = .vac ∧ a' = .pair)) :
    (chord n R c c').submatrix (pack n j') (pack n j) = chord n R a a' ⊗ₖ chord n R b b := by
  rcases h with rfl|⟨rfl,rfl⟩
  · obtain rfl := j.unique j'; exact j.chord_same ..
  cases j
  cases j'
  rfl

lemma chord_right (j : Link a b c) (j' : Link a b' c')
    (h : b = b' ∨ (b = .pair ∧ b' = .vac)) :
    (chord n R c c').submatrix (pack n j') (pack n j) = chord n R a a ⊗ₖ chord n R b b' := by
  rcases h with rfl|⟨rfl,rfl⟩
  · obtain rfl := j.unique j'; exact j.chord_same ..
  cases j
  cases j'
  rfl

end Arity.Link

namespace Instruments

variable {d : Duet} {σ σ' : State T (d.left.axes T)}
variable {τ τ' : State T (d.right.axes T)} {υ υ' : State T (d.out.axes T)}

variable (c : Instruments) (p : Nat.Primes) (g : ↥(d.out.axes T) → GQ)

lemma gauge_join (j : d.Join σ τ υ) :
    (c.gauge p g υ).submatrix (j.pair c.ι) (j.pair c.ι) =
      c.gauge p (g ∘ incZone (d.left_out T)) σ ⊗ₖ
        c.gauge p (g ∘ incZone (d.right_out T)) τ := by
  cases j with
  | ba | al | bal' => rfl
  | bal =>
    ext i k
    exact (mul_assoc _ _ _).symm
  | l =>
    ext i k
    exact (one_mul _).symm
  | b =>
    ext i k
    exact (mul_one _).symm

lemma profile_join (j : d.Join σ τ υ) (j' : d.Join σ' τ' υ')
    (h : (chord c.ι ℤ_[p] υ.arity υ'.arity).submatrix (j'.pair c.ι) (j.pair c.ι) =
      chord c.ι ℤ_[p] σ.arity σ'.arity ⊗ₖ chord c.ι ℤ_[p] τ.arity τ'.arity) :
    (c.profile p g υ υ').submatrix (j'.pair c.ι) (j.pair c.ι) =
      c.profile p (g ∘ incZone (d.left_out T)) σ σ' ⊗ₖ
        c.profile p (g ∘ incZone (d.right_out T)) τ τ' := by
  rw [profile,← submatrix_mul_equiv _ _ _ (j.pair c.ι),
    ← submatrix_mul_equiv _ _ _ (j'.pair c.ι), gauge_join,gauge_join,h,
    ← mul_kronecker_mul, ← mul_kronecker_mul]; rfl

lemma profile_left (j : d.Join σ τ υ) (j' : d.Join σ' τ υ') (r : Run e σ σ') :
    (c.profile p g υ υ').submatrix (j'.pair c.ι) (j.pair c.ι) =
      c.profile p (g ∘ incZone (d.left_out T)) σ σ' ⊗ₖ 1 := by
  rw [profile_join,profile_self]
  exact j.link.chord_left _ _ j'.link (j.left_change r ⟨_,j'⟩)

lemma profile_right (j : d.Join σ τ υ) (j' : d.Join σ τ' υ') (r : Run e τ τ') :
    (c.profile p g υ υ').submatrix (j'.pair c.ι) (j.pair c.ι) =
      1 ⊗ₖ c.profile p (g ∘ incZone (d.right_out T)) τ τ' := by
  rw [profile_join,profile_self]
  exact j.link.chord_right _ _ j'.link (j.right_change r ⟨_,j'⟩)

end Instruments
end

end BSD.P4.Snake

namespace BSD.P2.Stack

variable {I : Type*} [Finite I] [LinearOrder I]
  {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {J : Type*} [Finite J] [LinearOrder J]
  {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {K : Type*} [Finite K] [LinearOrder K]
  {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Abelian C]
  [Category* D] [Abelian D] [Category* E] [Abelian E]
variable {X X₁ : Sh I T C} {Y : Sh J U D} {Z Z₁ : Sh K V E}

variable {μ : BiAdd C D E} {τ σ : TMap₂ T U V}
variable {S : Stack μ τ X Y Z} {R : Stack μ σ X₁ Y Z₁}
variable {d d' : T} {c c' : V}
variable {f : Sat X X₁ d} {k : Sat Z Z₁ c} {f' : Sat X X₁ d'} {k' : Sat Z Z₁ c'}


lemma Rel.agree_right (h : S.Rel R f (Sat.id _) k)
    (hf : f'.Agrees f) (hk : k'.Agrees k)
    (fee : Fee τ σ d' 0 c') (p : Cut T) (le : d ≤ d' + p)
    (reg : QSlot.Reg Z₁ ((σ.right 0).cut p)) :
    S.Rel R f' (Sat.id _) k' := by
  have hf : f'.Γ.Agrees f.Γ := hf.map _
  have hk : k'.Γ.Agrees k.Γ := hk.map _
  refine ⟨fee, fun x x' y y' a b => ?_⟩
  have t : x' ≤ x' + p := le_add_of_nonneg_right p.2
  have old : x + d ≤ x' + p :=
    (add_le_add_right le _).trans (by rw [← add_assoc]; exact add_le_add_left a _)
  have m := reg.sections.mono_map (homOfLE (σ.monotone t (le_refl y'))) (σ.add₁ ..).le
  rw [← cancel_mono ((Γ Z₁).map (homOfLE (σ.monotone t (le_refl y')))),
    Category.assoc, ← R.naturality t (le_refl y'), μ.comp_map_assoc,
    Sat.post, Sat.post, hf _ _ _ old, h.comm, Category.assoc, Sat.post, hk]

end BSD.P2.Stack
namespace BSD.P4.Snake
open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}


variable {d : Duet} {σ σ' : State T (d.left.axes T)}
variable {τ τ' : State T (d.right.axes T)} {υ υ' : State T (d.out.axes T)}

namespace Perf
variable (X : Perf C T v u)
set_option maxHeartbeats 30000

open WX.Limb

abbrev nativeL (j : d.Join σ τ υ) (l : Live (d.left.axes T) e) :
    Stack (X.tensor d).day (X.link d)
      (X.stave d.left σ [e]) (X.stave d.right τ []) (X.stave d.out υ [e]) :=
  (X.edgeL (X.lace j) l).stack

lemma strikeL
    (j : d.Join σ τ υ) (j' : d.Join σ' τ υ')
    (r : Run e σ σ') (t : Run e υ υ') :
    (X.nativeL j r.live).Rel (X.nativeL j' r.live)
      (X.strike d.left r) (Sat.id _) (X.strike d.out t) := by
  have x := X.stroke_rod d.left r
  have y := X.stroke_rod d.out t
  have m := Weft.Matches.of_works
    ((X.lace j) : _) ((X.lace j') : _) x.works y.works
    (fun _ => rfl) (fun _ _ g _ => by
      erw [y.mat,x.mat]
      exact X.coeff.profile_left _ g j j' r)
  erw [X.gate_cuts,X.gate_cuts] at m
  exact QWeft.rel (X.edgeL (X.lace j) r.live : _) (X.edgeL (X.lace j') r.live : _)
    m x.has y.has (X.solid_tray d.right τ (F := []) (by simp))
    (X.link_price_L d r.live).ge

abbrev nativeR (j : d.Join σ τ υ) (l : Live (d.right.axes T) e) :
    Stack (X.tensor d).day (X.link d)
      (X.stave d.left σ []) (X.stave d.right τ [e]) (X.stave d.out υ [e]) :=
  (X.edgeR (X.lace j) l).stack

lemma strikeR
    (j : d.Join σ τ υ) (j' : d.Join σ τ' υ')
    (r : Run e τ τ') (t : Run e υ υ') :
    (X.nativeR j r.live).Rel (X.nativeR j' r.live)
      (Sat.id _) (X.strike d.right r) (X.strike d.out t) := by
  have x := X.stroke_rod d.right r
  have y := X.stroke_rod d.out t
  have m := Weft.Matches.of_works
    ((X.lace j).swap : _) ((X.lace j').swap : _) x.works y.works
    (fun _ => rfl) (fun _ _ g _ => by
      apply Weft.swap_mat
      erw [y.mat,x.mat]
      exact X.coeff.profile_right _ g j j' r)
  erw [X.gate_cuts,X.gate_cuts] at m
  exact QWeft.rel_right (X.edgeR (X.lace j) r.live : _) (X.edgeR (X.lace j') r.live : _)
    m x.has y.has (X.solid_tray d.left σ (F := []) (by simp))
    (X.link_price_R d r.live).ge


namespace Orchestra
variable {X} (M : X.Orchestra)

lemma nativeL_square (j : d.Join σ τ υ) (l : Live (d.left.axes T) e) :
    (X.nativeL j l).Square (M.edgeL j l)
      ((M.paint d.left).txn _ _) ((M.paint d.right).txn _ _) ((M.paint d.out).txn _ _)
      (M.cmp d).day :=
  (M.pair d).square (X.edgeL (X.lace j) l)

lemma push_strikeL
    (j : d.Join σ τ υ) (j' : d.Join σ' τ υ')
    (r : Run e σ σ') (t : Run e υ υ') :
    (M.edgeL j r.live).Rel (M.edgeL j' r.live)
      ((M.player d.left).push (X.strike d.left r)) (Sat.id _)
      ((M.player d.out).push (X.strike d.out t)) :=
  (M.nativeL_square j r.live).rel (M.nativeL_square j' r.live) (X.strikeL j j' r t)
    ((M.paint d.left).rel _) (.id _) ((M.paint d.out).rel _)

lemma lead_edgeL
    (j : d.Join σ τ υ) (j' : d.Join σ' τ υ')
    (r : Run e σ σ') (t : Run e υ υ') :
    (M.edgeL j r.live).Rel (M.edgeL j' r.live)
      ((M.player d.left).lead r) (Sat.id _) ((M.player d.out).lead t) :=
  (M.push_strikeL j j' r t).comp_right ((M.exterior d).left (X.lace j') r.live)

lemma play_edgeL_impl
    (j : d.Join σ τ υ) (j' : d.Join σ' τ υ')
    (r : Run e σ σ') (t : Run e υ υ') :
    (M.edgeL j r.live).Rel (M.edgeL j' r.live)
      ((M.player d.left).play r) (Sat.id _) ((M.player d.out).play t) := by
  obtain ⟨p,hp,le⟩ := (Clears.charge (X := X) (o := d.left) r.live).add (.neg_step r.live)
  rw [← sub_eq_add_neg,sub_le_iff_le_add'] at le
  refine ((M.lead_edgeL j j' r t).agree_right
    ((M.player _).play_agrees r) ((M.player _).play_agrees t) ?_ p le ?_)
  · rw [Stack.fee_iff,map_zero,add_zero,X.link_step_L]
  · exact ((M.player d.out).floor υ').reg X d.out (by simp) (hp.step (X.L d).step)

lemma nativeR_square (j : d.Join σ τ υ) (l : Live (d.right.axes T) e) :
    (X.nativeR j l).Square (M.edgeR j l)
      ((M.paint d.left).txn _ _) ((M.paint d.right).txn _ _) ((M.paint d.out).txn _ _)
      (M.cmp d).day :=
  (M.pair d).square (X.edgeR (X.lace j) l)

lemma push_strikeR
    (j : d.Join σ τ υ) (j' : d.Join σ τ' υ')
    (r : Run e τ τ') (t : Run e υ υ') :
    (M.edgeR j r.live).Rel (M.edgeR j' r.live)
      (Sat.id _) ((M.player d.right).push (X.strike d.right r))
      ((M.player d.out).push (X.strike d.out t)) :=
  (M.nativeR_square j r.live).rel (M.nativeR_square j' r.live) (X.strikeR j j' r t)
    (.id _) ((M.paint d.right).rel _) ((M.paint d.out).rel _)

lemma lead_edgeR
    (j : d.Join σ τ υ) (j' : d.Join σ τ' υ')
    (r : Run e τ τ') (t : Run e υ υ') :
    (M.edgeR j r.live).Rel (M.edgeR j' r.live)
      (Sat.id _) ((M.player d.right).lead r) ((M.player d.out).lead t) :=
  (M.push_strikeR j j' r t).comp_left ((M.exterior d).right (X.lace j') r.live)

lemma play_edgeR_impl
    (j : d.Join σ τ υ) (j' : d.Join σ τ' υ')
    (r : Run e τ τ') (t : Run e υ υ') :
    (M.edgeR j r.live).Rel (M.edgeR j' r.live)
      (Sat.id _) ((M.player d.right).play r) ((M.player d.out).play t) := by
  obtain ⟨p,hp,le⟩ := (Clears.charge (X := X) (o := d.right) r.live).add (.neg_step r.live)
  rw [← sub_eq_add_neg,sub_le_iff_le_add'] at le
  refine ((M.lead_edgeR j j' r t).flip.agree_right
    ((M.player _).play_agrees r) ((M.player _).play_agrees t) ?_ p le ?_).flip
  · rw [Stack.fee_iff,map_zero,add_zero,TMap₂.flip_lin₁,X.link_step_R]
  · exact ((M.player d.out).floor υ').reg X d.out (by simp) (hp.step (X.R d).step)


end Orchestra
end Perf
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
