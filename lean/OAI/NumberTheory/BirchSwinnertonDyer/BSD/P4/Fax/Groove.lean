module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Reel

/-!
# Groove tiles and their stripes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat Msg Node Tile

variable {C : Context} {W : WX C} {m : Msg} {ℓ : Nat.Primes}
  {b : m.Bind ℓ} {R : Reel W b} {n : ℕ}


namespace Tile

abbrev Lit (x : Tile W) := x.sh.Lit x.t

variable {x y : Tile W} {w : Wrd W.I}

lemma Up.refl (x : Tile W) : x.Up x := .up _ le_rfl

lemma Up.see (h : x.Up y) : (x.node R n).Up (y.node R n) := h.view ..

structure Stripe (x y z : Tile W) : Prop where
  eq : z.t = y.t
  shape : QSlot.Stripe x.t y.t x.sh.ps y.sh.ps z.sh.ps

namespace Stripe

variable {z : Tile W} (s : Stripe x y z) (a : x.Up y) (d : y.Up z)
include s

lemma monoInk (w) : Mono (a.turn.ink w) :=
  a.turn.stripe_mono _ s.shape _

lemma mono (w) : Mono ((a.view R n).turn.hom w) :=
  a.turn.sensor_mono (s.monoInk a _) _

lemma inj : Function.Injective ((a.view R n).go (w := w)) := a.see.inj (s.mono a w)


lemma pair (w) :
    ExactPair ((a.view R n).turn.hom w) ((d.view R n).turn.hom w) := by
  obtain ⟨sh,t⟩ := z
  obtain rfl : t = y.t := s.eq
  exact a.turn.stripe_sense d.turn s.shape w _

lemma kernel (p : (y.node R n).Val w) (h : d.see.go p = 0) :
    ∃ q, a.see.go q = p :=
  a.see.ker _ (s.mono a _) (s.pair a d _) _ h

lemma zero (p : (x.node R n).Val w) : (a.via d).see.go p = 0 := by
  rw [← Node.Up.chain a.see d.see]
  exact (Category.assoc ..).trans ((congrArg _ (s.pair a d (R := R) (n := n) w).zero).trans
    Limits.comp_zero)


include a in
lemma back (l : x.Lit w) (k : z.Lit w) {p : z.col R w} (h : Wrote p) :
    ∃ q, Wrote q ∧ d.go q = p := by
  obtain ⟨sh,t⟩ := z
  obtain rfl : t = y.t := s.eq
  exact d.back (a.turn.lse_lit d.turn s.shape l k) h

lemma mend {p : y.col R w} (h : Wrote p) (e : d.go p = 0) :
    ∃ q, Wrote q ∧ a.go q = p := by
  obtain ⟨sh,t⟩ := z
  obtain rfl : t = y.t := s.eq
  exact a.turn.mend d.turn s.shape R.repr h e

lemma retract (l : x.Lit w) {p : y.col R w} (h : Wrote p)
    (e : ∀ n, d.see.go (here n p) = 0) :
    ∃ q, Wrote q ∧ ∀ n, a.see.go (here n q) = here n p := by
  obtain ⟨g,lg,f⟩ := (a.turn.lsm_lit (s.monoInk a _) l).exists_ret
  refine ⟨_,h.comp lg,fun n => ?_⟩
  obtain ⟨v,hv⟩ := s.kernel a d _ (e n)
  have ef : (a.view R n).turn.hom w ≫ g (R.v n) = 𝟙 _ := congrFun f (R.v n)
  change (here n p ≫ g (R.v n)) ≫ _ = here n p
  rw [← hv]
  change ((v ≫ (a.view R n).turn.hom w) ≫ _) ≫ _ = v ≫ _
  exact congrArg (· ≫ (a.view R n).turn.hom w) ((Category.assoc ..).trans
    ((congrArg (v ≫ ·) ef).trans (Category.comp_id _)))

end Stripe
end Tile


lemma clk_zero : (0 : Cut ℝ).val = 0 := rfl

lemma clk_add (a b : Cut ℝ) : (a+b).val = a.val + b.val := rfl

abbrev time (a : ℝ) : Cut ℝ := ⟨max a 0,le_max_right ..⟩

lemma time_eq {a} (h : 0 ≤ a) : (time a).val = a := max_eq_left h

lemma time_zero {a} (h : a ≤ 0) : time a = 0 :=
  Subtype.ext (max_eq_right h)

lemma time_mono : Monotone time :=
  fun _ _ h => max_le_max h le_rfl

def bump (i : W.I) (p : Place ℚ) (a : ℝ) : W.T :=
  LegTwist.unary i (Ctrl.const _ (a • Pole.atBase p))

@[simp]
lemma bump_zero (i : W.I) (p) : bump i p 0 = 0 := by simp [bump]

lemma bump_add (i : W.I) (p) (a b) : bump i p (a+b) = bump i p a + bump i p b := by
  simp [bump,add_smul]

lemma bump_mono (i : W.I) (p) : Monotone (bump i p) :=
  fun _ _ h => (LegTwist.unary_le_unary ..).mpr (fun _ =>
    smul_le_smul_of_nonneg_right h (Pole.atBase_nonneg _))

lemma bump_pos (i : W.I) (p) {a} (h : 0 ≤ a) : 0 ≤ bump i p a :=
  (bump_zero i p) ▸ bump_mono i p h

variable {i j : W.I} {t u : W.T}

lemma Border.bump {d} (h : Border t j d) (ne : i ≠ j) (p a) :
    Border (t + bump i p a) j d := by
  constructor
  · simp [Fax.bump,h.leg]
  · simp [Fax.bump,h.seam]
  · simp [Fax.bump,ne.symm,h.width]


namespace Msg

variable (m)
abbrev drift (i : W.I) := bump i (.finite m.p)

variable [Subsingleton W.α]

def groove (i : W.I) (t : W.T) (s : Cut ℝ) : Tile W :=
  ⟨m.line i s,t⟩

lemma hears {s} : ((m.groove i t s).node R n).Hears i :=
  ⟨b.ne, _,m.dials_line i s _⟩

variable {s h v : Cut ℝ}

lemma lit [Nonempty W.α] (P : Pair i j) {d}
    (e : Border t j d) (hd : 0 ≤ d) {x} (g : Centered i x) :
    (m.groove i t s).Lit x :=
  m.sunny P e hd g s


lemma grow (v : Cut ℝ) (fee : t + m.drift i v.val = u)
    (l : h.val ≤ s.val + v.val) :
    (m.groove i t s).Up (m.groove i u h) := by
  apply Sheet.Turn.of_stamp
  subst u
  refine ⟨le_add_of_nonneg_right (bump_pos i _ v.2),fun p hp => ?_⟩
  cases List.mem_singleton.mp hp
  refine ⟨_,List.mem_singleton_self _,?_⟩
  change bump i _ _ ≤ bump i _ _ + (t + bump i _ _ - t)
  rw [add_sub_cancel_left, ← bump_add]
  exact bump_mono _ _ l

lemma short (l : h ≤ s) :
    (m.groove i t s).Up (m.groove i t h) :=
  (m.shorten i l).turn t

lemma boost (l : t ≤ u) :
    (m.groove i t s).Up (m.groove i u s) := .up _ l

lemma stripe (fee : t + m.drift i v.val = u) (len : s.val + v.val = h.val) :
    (m.groove i t s).Stripe (m.groove i u h) (m.groove i u v) := by
  obtain rfl : h = s + v := Subtype.ext len.symm
  exact ⟨rfl,.tail fee (m.q_add i s v).symm⟩

lemma muted {w} (p : ((m.groove i t 0).node R n).Val w) : p = 0 := by
  have s : (m.groove i t 0).Stripe (m.groove i t 0) (m.groove i t 0) :=
    m.stripe (by rw [drift,clk_zero,bump_zero,add_zero]) (add_zero 0)
  simpa using s.zero (.refl _) (.refl _) p

end Msg
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
