module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Roll

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

variable {A : NSA.Obj.{0}} [locTier.Small A] {X : Board A V}
variable {f : Menu A} {m : G.R} {T : Scale}

/-- Observe the sector from random shift and tape. -/
def rotor (X : Board A V) (s) (g : Bins G) (j : g.Row) (z : g.Shift ×ᵢ Sea A) :=
  g.part (ifst z) (X s (isnd z)) j

omit [locTier.Small A] in
@[legal] theorem legal_rotor {s} {g : Bins G} {j : g.Row} (l : Legal X) :
    Legal (rotor X s g j) := by unfold rotor; legal

variable (h : Surf wave f X m) {g : Bins G} {j : g.Row} {σ : Side} {s : HFinset A}
omit [locTier.Small A] in
theorem rotor_pair (q y) : rotor X s g j (ipair q y) = g.part q (X s y) j := by simp [rotor]
include h

theorem rotor_bound (a b c d) (away : Away s a b c d) :
    ravg (fun z => rock X a b c d (rotor X s g j z)) ≤
      gap (X a) (X b) (X c) (X d) + bill g X s a c + bill g X s b d := by
  obtain ⟨_,oa,ob,oc,od⟩ := away
  have l : Legal X := h.legal
  rw [ravg_pair _]
  simp only [rotor_pair]
  unfold rock
  conv_lhs =>
    arg 1; ext q
    rw [diagonal s _ (by intros; rw [h.splice_on,h.splice_off oa,h.splice_off ob,
      h.splice_off oc,h.splice_off od])]
  rw [ravg_swap _]
  unfold gap d2 bill; focus_sum; intro; exact row_bill ..

theorem rotor_tick (k : Pick σ g j) (b : Ground X) {i} (off : i ∉ s) :
    ravg (fun x => σ.hit (X {i} x) (X s x)) ≤
    10^8 * ravg (fun z => tick X i (rotor X s g j z)) := by
  have l : Legal X := h.legal
  conv_rhs => rw [ravg_pair _]
  have oi : Off s {i} := by unfold Off; standardize with off; simp [off]
  have oe : Off s ∅ := by unfold Off; standardize; simp
  apply le_trans (le_of_eq (show _ = ravg (fun _ : g.Shift =>
    ravg (fun x => σ.hit (X {i} x) (X s x))) by simp))
  focus_sum; intro q
  simp only [rotor_pair]
  unfold tick
  rw [diagonal s _ (by intros; rw [h.splice_on,h.splice_off oi,h.splice_off oe])]
  focus_sum; intro; exact k.signal _ _ _ _ (b _)

theorem rotor_mass (k : Pick σ g j) (b : Ground X) (s) (i : A) :
    ravg (fun x => σ.hit (X {i} x) (X s x)) ≤ ravg (fun z => wt (rotor X s g j z)) ∧
    ravg (fun z => wt (rotor X s g j z)) ≤ 10^10 * ex (X s) (X ∅) (1/1000000) := by
  have l : Legal X := h.legal
  rw [ravg_pair (fun z => wt (rotor X s g j z))]
  have f (x : G.R) : x = ravg (fun _ : g.Shift => x) := by simp
  simp only [rotor_pair]
  constructor
  · refine le_trans (f _).le ?_
    focus_sum; intro; focus_sum; intro; exact k.mass_low ..
  · refine le_trans ?_ (f _).ge
    focus_sum; intro; unfold ex; focus_sum; intro; exact k.mass_high _ _ _ (b _)

theorem pivot (flat : Smooth wave X m) (ground : Ground X)
    {i : A} (off : i ∉ s) (card : pebble.Mod (HFinset.card s)) (no : ¬ Quiet m (X {i}) (X s)) :
    ∃ (J : NSA.Obj.{0}) (_ : Testable J) (_ : Nonempty J) (t : J → V.Sector),
      Roll X m s i t := by
  have lx : Legal X := h.legal
  obtain ⟨d,nd⟩ : ∃ d : Side, ¬ Small pebble m (ravg fun x => d.hit (X {i} x) (X s x)) := by
    by_contra! a; exact no ⟨a .plus,a .minus⟩
  have r : Ridge wave 509999930 := ⟨by decide,by unfold locTier; trop,by trop,by trop⟩
  obtain ⟨g,n,a,q,w⟩ := arch h flat r 1 d.start (1/10000) (by push_cast; trop)
    (by cases d <;> simp only [Side.start] <;> trop) (by trop) (by norm_num) (by trop)
  have n' : d.label < g.n+1 := by cases d <;> simp [Side.label,n]
  obtain ⟨j,v⟩ : ∃ j : g.Row, hval j = d.label := by
    generalize d.label = u at n' ⊢
    standardize with n'; exact ⟨⟨u,n'⟩,rfl⟩
  have k : Pick d g j := ⟨n,a,q,v⟩
  have nn : 0 ≤ ravg (fun x => d.hit (X {i} x) (X s x)) := by
    focus_sum; intro; exact d.nn ..

  have b := rotor_mass h k ground s i
  refine ⟨_,inferInstance,inferInstance,rotor X s g j,by legal,fun _ => row_tight _ _ _ _,?_,?_,?_,?_⟩
  · rtrop only [b,nn,h.pos,h.escape s,card]
  · rtrop only [b,nn,h.pos,nd]
  · rtrop only [rotor_tick h k ground off,nn,h.pos,nd]
  intro u v y z away
  have nb : 0 ≤ ravg (fun t => rock X u v y z (rotor X s g j t)) := by
    focus_sum; intro; exact rock_nn _ _ _ _ _
  have loss := w.loss s (fun _ => k.near _ _ (ground _))
  rtrop only [nb,h.pos,rotor_bound (j:=j) h _ _ _ _ away,loss u y,loss v z,
    flat _ _ _ _ away.1]
