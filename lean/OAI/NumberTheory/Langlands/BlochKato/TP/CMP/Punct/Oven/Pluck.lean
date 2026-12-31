module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Score
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Key

/-!
# The keys from a score
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Oven

open Studio Filter Function
open scoped _root_.Topology Classical

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] (F : Oven K)
  {A B : Finset ℕ} {i j : ℕ} {d e : ℕ → Paint K} {a b : ℝ}

def OpenAxis (i : ℕ) := i ∈ F.I ∧ i ≠ F.z

variable {F} (m : F.Flag A d i)

omit [Stabilizers K] in
theorem Flag.axis (h : F.Flag A d i) : F.OpenAxis i := ⟨h.sub h.here,h.ne⟩

omit [Stabilizers K] in
theorem OpenAxis.flag (h : F.OpenAxis i) (g : F.Good F.I d) :
    F.Flag F.I d i := ⟨g,F.perm,h.1,h.2⟩

namespace Score

variable {C : Type} [Fintype C] (S : F.Score C) {x y y' : F.Y} {c r : C}

structure Pluck (A d i c x y) : Prop where
  mem : y ∈ F.box A d
  rem : x - y ∈ F.hole A d i (S.play c)
  quiet : ∀ r, r ≠ c → y ∈ F.hole A d i (S.play r)

include m in
theorem pluck (c) (hx : x ∈ F.box A d) : ∃ y, S.Pluck A d i c x y := by
  obtain ⟨p,hp,y,⟨my,hy⟩,e⟩ := Submodule.mem_sup.mp (S.wide S.oil m c hx)
  change y ∈ ⨅ r, ⨅ (_ : r ≠ c), F.hole A d i (S.play r) at hy
  simp only [Submodule.mem_iInf] at hy
  exact ⟨y,my, by rwa [← e, add_sub_cancel_right], hy⟩

variable {S}

theorem Pluck.mono (h : S.Pluck A d i c x y)
    (p : A ⊆ B) (q : F.Below d e) : S.Pluck B e i c x y :=
  ⟨F.box_mono p q h.mem, F.hole_mono p q h.rem, fun _ t => F.hole_mono p q (h.quiet _ t)⟩

include m in
theorem Pluck.unique (h : S.Pluck A d i c x y) (k : S.Pluck A d i c x y') : y = y' := by
  refine sub_eq_zero.mp (S.silent S.oil m ((F.box _ _).sub_mem h.mem k.mem) fun r => ?_)
  by_cases e : r = c
  · subst r; rw [show y - y' = (x-y')-(x-y) by abel]
    exact Submodule.sub_mem _ k.rem h.rem
  exact Submodule.sub_mem _ (h.quiet r e) (k.quiet r e)

include m in
theorem Pluck.eq (h : S.Pluck A d i c x y) (n : F.Flag B e i)
    (k : S.Pluck B e i c x y') : y = y' := by
  obtain ⟨_,g,p,q,-⟩ := m.toGood.both n.toGood
  exact (h.mono m.sub p).unique (m.axis.flag g) (k.mono n.sub q)

variable (S)

private theorem KeyWitness (i) (c : C) :
    ∃ k : F.Key, ∀ ⦃A d⦄, F.Flag A d i → ∀ x ∈ F.box A d, S.Pluck A d i c x (k.op x) := by
  by_cases ax : F.OpenAxis i
  swap
  · exact ⟨1,fun _ _ m => (ax m.axis).elim⟩
  choose u hu using (show ∀ x, ∃ y, ∃ d, F.Flag F.I d i ∧ S.Pluck F.I d i c x y from
    fun x => by
      obtain ⟨d,g,h⟩ := F.cover x
      obtain ⟨y,hy⟩ := S.pluck (ax.flag g) c h
      exact ⟨y,d,ax.flag g,hy⟩)
  have eq {A d x y} (m : F.Flag A d i) (p : S.Pluck A d i c x y) : u x = y := by
    obtain ⟨_,n,k⟩ := hu x
    exact k.eq n m p
  have pick {A d} (m : F.Flag A d i) (x) (hx : x ∈ F.box A d) :
      S.Pluck A d i c x (u x) := by
    obtain ⟨y,p⟩ := S.pluck m c hx
    rwa [eq m p]
  have add (x y) : u (x+y) = u x + u y := by
    obtain ⟨_,n₁,p₁⟩ := hu x
    obtain ⟨_,n₂,p₂⟩ := hu y
    obtain ⟨_,g,l,r,-⟩ := n₁.toGood.both n₂.toGood
    replace p₁ := p₁.mono le_rfl l
    replace p₂ := p₂.mono le_rfl r
    exact eq (ax.flag g) ⟨Submodule.add_mem _ p₁.mem p₂.mem,
      by rw [add_sub_add_comm]; exact Submodule.add_mem _ p₁.rem p₂.rem,
      fun _ t => Submodule.add_mem _ (p₁.quiet _ t) (p₂.quiet _ t)⟩
  have smul (r : F.target.R) (x) : u (r • x) = r • u x := by
    obtain ⟨_,m,h⟩ := hu x
    exact eq m ⟨Submodule.smul_mem _ _ h.mem,
      by rw [← smul_sub]; exact Submodule.smul_mem _ _ h.rem,
      fun _ t => Submodule.smul_mem _ _ (h.quiet _ t)⟩
  let op : F.Op := { toFun := u, map_add' := add, map_smul' := smul }
  refine ⟨⟨op,fun _ g _ hx => (pick (ax.flag g) _ hx).mem, ?_, ?_⟩, @pick⟩
  · intro x
    obtain ⟨_,m,h⟩ := hu x
    exact eq m ⟨h.mem, by simp, h.quiet⟩
  · intro f hf x
    obtain ⟨d,m,h⟩ := hu x
    have k {b y} (t : y ∈ F.hole F.I d i (S.play b)) :
        f y ∈ F.hole F.I d i (S.play b) := by
      rw [hole, Submodule.mem_iInf] at t ⊢
      exact fun s => hf (m.less S.oil ((S.tight b).smul s)).toGood (t s)
    change u (f x) = f (u x)
    exact eq m ⟨hf m.toGood h.mem, by rw [← map_sub]; exact k h.rem,
      fun _ t => k (h.quiet _ t)⟩

/-- Key for label c on axis i. -/
@[no_expose] def key (i : ℕ) (c : C) : F.Key := (S.KeyWitness i c).choose

include m in
theorem pick (c) (hx : x ∈ F.box A d) :
    S.Pluck A d i c x ((S.key i c).op x) :=
  (S.KeyWitness i c).choose_spec m x hx

theorem tuned (ax : F.OpenAxis i) (hi : i ∈ A) (c) : (S.key i c).Tuned A :=
  fun _ p z _ g _ h => (S.pick ⟨g,z,p hi,ax.2⟩ c h).mem

include m

theorem keeps (c) : (S.key i c).Keeps (F.box A d) :=
  fun _ h => (S.pick m c h).mem

theorem null_iff (c) (hx : x ∈ F.box A d) :
    (S.key i c).op x = 0 ↔ x ∈ F.hole A d i (S.play c) := by
  have h := S.pick m c hx
  exact ⟨fun e => by simpa only [e,sub_zero] using h.rem, fun e =>
    h.unique m ⟨Submodule.zero_mem _, by simpa using e, fun _ _ => Submodule.zero_mem _⟩⟩

/-- A schedule off a key's phase: the key's image lies in the ideal. -/
theorem off {w : Track K} (hw : w.Tight) (apart : F.Skew (S.play c) w) :
    (S.key i c).part (F.box A d) ≤ F.muff A d i w := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (m.displace S.oil (S.tight c) hw apart hx)
  rw [map_add,(S.null_iff m c (F.hole_box ha)).mpr ha,zero_add]
  exact S.keeps (m.less S.oil hw) c hb

/-- On a key, schedule ideal of duration s lies in the s pin ideal. -/
theorem cover {s : NNReal} (hs : 0 < s) (c) :
    (S.key i c).part (F.damp A d i (S.play c) s) ≤ F.box A (d - F.nail i s) := by
  rintro _ ⟨x,hx,rfl⟩
  have p := S.pick m c (F.muff_box hx)
  refine S.detect S.oil m s hs ⟨p.mem,(Submodule.mem_iInf _).mpr fun r => ?_⟩
  by_cases e : r = c
  · subst r
    exact S.keeps (m.less S.oil ((S.tight c).smul s)) c hx
  exact F.hole_le s (p.quiet _ e)

omit m

theorem orthogonal {C' : Type} [Fintype C'] (S' : F.Score C') {c' : C'}
    (ax : F.OpenAxis i) (h : F.Skew (S.play c) (S'.play c')) :
    S'.key i c' * S.key i c = 0 := by
  apply Key.ext_op
  intro x
  obtain ⟨_,g,hx⟩ := F.cover x
  let m := ax.flag g
  refine (S'.null_iff m c' (S.keeps m c hx)).mpr ((Submodule.mem_iInf _).mpr fun s => ?_)
  exact S.off m ((S'.tight c').smul s) (h.mono fun _ k z e _ _ b p q =>
    k z e _ _ b p (pos_of_mul_pos_right q s.coe_nonneg)) (Key.mem_part _ hx)

theorem ortho (ax : F.OpenAxis i) (h : c ≠ r) : S.key i c * S.key i r = 0 :=
  S.orthogonal S ax (S.skew (Ne.symm h))

theorem separates (ax : F.OpenAxis i) (h : ∀ c, (S.key i c).op x = (S.key i c).op y) :
    x = y := by
  obtain ⟨_,g,t⟩ := F.cover (x-y)
  exact sub_eq_zero.mp (S.silent S.oil (ax.flag g) t fun c =>
    (S.null_iff (ax.flag g) c t).mp (by rw [map_sub,h,sub_self]))

theorem sum (ax : F.OpenAxis i) (x : F.Y) : ∑ c, (S.key i c).op x = x := by
  apply S.separates ax
  intro c
  rw [map_sum, Finset.sum_eq_single c]
  · exact Key.idem ..
  · intro r _ e
    rw [← Key.mul_apply,S.ortho ax (Ne.symm e)]; rfl
  simp

theorem under (ax : F.OpenAxis i) (k : F.Key) (c)
    (h : ∀ r, r ≠ c → S.key i r * k = 0) : k ≤ S.key i c := by
  rw [Key.le,mul_comm]
  refine Key.ext_op (fun x => S.separates ax fun r => ?_)
  by_cases e : r = c
  · subst r; exact Key.idem ..
  rw [← Key.mul_apply,← Key.mul_apply,← mul_assoc,S.ortho ax e,zero_mul,h r e]

end Score

end Oven
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
