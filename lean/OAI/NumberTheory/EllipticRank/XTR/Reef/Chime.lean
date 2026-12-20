module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Span
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Ex

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

variable {A : NSA.Obj.{0}} [locTier.Small A] {X : Board A V}
variable {f : Menu A} {m : G.R} {T : Scale}

open Pier

namespace Silent
variable {p : Pier A} (h : Silent p f X m)
include h

/-- Mark for reading a form (in particular any XOR) via first singleton. -/
def note (w : Form) (t : ℝˢ) : Pool V (Sea A) m :=
  mark m (fun u => X {fst p} (castForm p w u)) t (by have l : Legal X := h.lx; legal)

variable {w : Form} {q : HPerm (Sea A)} {i : A}

theorem tone (k : At p w q i) (t) :
    h.traceCut {i} q t ≤ h.note w (t-strip) ∧ h.note w t ≤ h.traceCut {i} q (t-strip) := by
  obtain ⟨g,e⟩ : ∃ g : HPerm A, g i = fst p := by
    standardize; classical
    exact ⟨Equiv.swap i p.a,by simp⟩
  have l : Legal X := h.lx
  have d : Small pebble m (d2 (fun x => X {i} (q x)) (fun x => X {fst p} (castForm p w x))) := by
    have d := h.surf.perm {i} g
    rw [show himage g {i} = {fst p} from by standardize with e; simpa, ← compose _ _ q] at d
    have v : (fun x => X {fst p} (align (sew g) (q x))) =
        (fun x => X {fst p} (castForm p w x)) := by
      funext x; apply h.surf.reads
      intro r
      unfold At at k; standardize with k e
      simp [Equiv.arrowCongr_apply,← e] at k ⊢
      exact k ..
    rw [v] at d; trop only [d]
  constructor <;> apply mark_near (by linarith only)
  · exact d
  · rwa [d2_sym]

theorem hush (two : Two V) : h.note Trio.g Trio.high ≤ ⊥ := by
  have l : Legal X := h.lx
  apply Trio.stop
  · intro x y z w
    exact ⟨Shoal.fano two x.1 y.1 z.1 w.1,Shoal.dual two x.2 y.2 z.2 w.2⟩
  · exact fun _ _ _ => mark_antitone
  · intro w x y z b k t s sl ts
    obtain ⟨q,i,j,_⟩ := beam p _ _ _ b
    refine (h.tone (Pier.xor p i j k) t).2.trans ((h.first _ _ ?_).trans
      ((h.braided q _).trans ((h.over q _ (s+strip) ?_).trans ?_)))
    · unfold strip; unfold Trio.low at sl; linarith only [sl,ts]
    · unfold upcost strip; linarith only [ts]
    · simpa using sup_le_sup (h.tone i (s+strip)).1 (h.tone j (s+strip)).1
  · intro x y z b
    obtain ⟨q,j,r,i⟩ := beam p y z x (fun a c l g e => b a c e l g)
    have d : strip ≤ Trio.low - strip := by norm_num [strip,Trio.low]
    have d' : strip ≤ Trio.low - strip - upcost := by norm_num [strip,Trio.low,upcost]
    exact (inf_le_inf ((h.tone i _).2.trans (h.anti _ _ d))
      ((sup_le ((h.tone j _).2.trans (h.first q _ d))
          ((h.tone r _).2.trans (h.second q _ d))).trans
        (h.anti _ _ d'))).trans (h.q3.reindex q).disj

omit h in
theorem loud_bound (x y : V.Flag) (light : y.Within (-strip) strip)
    (r : G.R) :
    x.excess y 1 ≤ 2*r^2* ((x.cut (9/10)).leak ⊥ + (⊤ : V.Sub).leak (x.cut (-(9/10)))) +
      2*x.excess y r := by
  unfold Flag.excess; stage x y [light]
  intro u v _ _ hv
  unfold strip at hv
  have f (x y : ℝˢ) :
      max (x + -1 - y) 0 ^2 ≤ 2*r.val^2 + 2*max (x + -r.val - y) 0 ^2 := by
    rcases le_total (x + -1 - y) 0 with h|h
    · rw [max_eq_right h]; cash
    rw [max_eq_left h]
    linarith only [pow_le_pow_left₀ h
      (show x + -1 - y ≤ r.val + max (x + -r.val - y) 0 by cash) 2,
      sq_nonneg (r.val - max (x + -r.val - y) 0)]
  rw [mul_add,mul_add,add_add_add_comm]
  apply add_le_add <;> simp <;> split
  · simpa using f u v
  · cash
  · simpa using f v u
  · cash

theorem impossible (two : Two V) (loud : Loud X m) : False := by
  have l : Legal X := h.lx
  obtain ⟨q,i,_⟩ := beam p Trio.g Trio.b Trio.c (by decide)
  have v : h.traceCut {fst p} q (9/10) ≤ ⊥ :=
    (h.tone i (9/10)).1.trans
      ((show h.note Trio.g (9/10-strip) ≤ h.note Trio.g Trio.high
        from mark_antitone (by norm_num [Trio.high,strip])).trans (h.hush two))
  obtain ⟨a,b⟩ := mark_bot.mp v
  let r := G.res (Q 2)/2
  have d : ex (X {fst p}) (X ∅) 1 ≤
      2*r^2 * (ravg (fun x => ((X {fst p} (q x)).cut (9/10)).leak ⊥)
        + ravg (fun x => (⊤ : V.Sub).leak ((X {fst p} (q x)).cut (-(9/10))))) +
      2*ex (X {fst p}) (X ∅) r := by
    unfold ex
    conv_lhs => rw [← ravg_equiv q _]
    conv_rhs => rhs; rhs; rw [← ravg_equiv q _]
    focus_sum; intro; exact loud_bound _ _ (h.light _) r
  have t : Small (QS 0) m (ex (X {fst p}) (X ∅) r) :=
    h.surf.tail {fst p} 0 (by decide) (by
      rw [show HFinset.card ({fst p} : HFinset A) = 1 from by standardize; simp]
      xrtrop +cash)
  have n : 0 ≤ ex (X {fst p}) (X ∅) 1 := ex_nn _
  unfold r at *
  rtrop only [a,b,d,n,t,h.surf.pos,h.surf.coarse,loud (fst p)]
end Silent

theorem ring_pivot (h : Surf wave f X m) (k : Smooth wave X m)
    (b : Ground X) (d : Loud X m) (two : Two V) (p : Pier A) (gate : braid p ∈ f) :
    ∃ (i : A) (s : HFinset A), i ∉ s ∧ s ⊆ pair p ∧ ¬ Quiet m (X {i}) (X s) := by
  by_contra! u
  apply Silent.impossible (p:=p) (f:=f) _ two d
  exact ⟨h,k,b,gate,u _ _ (by standardize; simp [p.ab]) (by standardize; simp),
    u _ _ (by standardize; simp [p.ab.symm]) (by standardize; simp),
    u _ _ (ne3 p) (fun _ => id)⟩
