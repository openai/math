module
public import OAI.NumberTheory.EllipticRank.XTR.Music.Write
public import OAI.NumberTheory.EllipticRank.XTR.Sigma

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Desk.Music
open OAI.NumberTheory.RankCircuits XTR HX HX.Obj
open NSA Growth ScaleSeq
set_option synthInstance.maxSize 4096

variable {p : Concert}
variable {G : Scale} [Big G] {k : HX.Sig G} {C : HX G k} {V : C.Obj}

open Classical in
/-- All packet permutations to test: menu ∪ bit permutations on packets. -/
def queue (p : Concert) : Menu p.I :=
  ★[I := p.I, h := p.finite, L := p.menu, s := opack (sew (U:=p.I))]
    (letI : Finite I := h; letI := Fintype.ofFinite I; L ∪ Finset.univ.image s)

abbrev Queue (p : Concert) := ISub (HFinset.pred (queue p))

theorem queue_card :
    hcard (Queue p) ≤ HFinset.card p.menu + (hcard p.I)^(hcard p.I) := by
  rw [Queue,HFinset.hcard_sub]
  unfold queue
  have i := p.finite
  standardize with i
  classical
  let := @Fintype.ofFinite _ i
  refine (Finset.card_union_le ..).trans (add_le_add le_rfl
    (Finset.card_image_le.trans ?_))
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.card_fun]
  exact Nat.card_le_card_of_injective _ Equiv.coe_fn_injective

theorem menu_queue (g) (m : g ∈ p.menu) : g ∈ queue p := by
  unfold queue; standardize with m; simp [m]

theorem sew_queue (g : HPerm p.I) : sew g ∈ queue p := by
  unfold queue; standardize
  simp only [Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
  exact .inr ⟨g,rfl⟩

theorem id_queue : (1 : HPerm (Packet p.I)) ∈ queue p := by
  have e : sew (1 : HPerm p.I) = 1 := by standardize; rfl
  rw [← e]; exact sew_queue _

scoped instance : Testable (Queue p) := by
  apply test_of_exp _ (hlog (HFinset.card p.menu + 1) + hcard p.I * (hcard p.I:ℝˢ))
  · refine (show (hcard (Queue p) : ℝˢ) ≤
        ((HFinset.card p.menu + (hcard p.I)^(hcard p.I) : ℕˢ) : ℝˢ) from
        by exact_mod_cast queue_card).trans ?_
    suffices s : ∀ a n : ℕˢ, ((a+n^n : ℕˢ) : ℝˢ) ≤ hexp (hlog (a+1) + n*(n:ℝˢ)) from s _ _
    standardize
    intro a n
    rw [Real.exp_add, Real.exp_log (by positivity)]
    push_cast
    have l := Real.add_one_le_exp ((n:ℝ)*n)
    have t : (n:ℝ)^n ≤ Real.exp ((n:ℝ)*n) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) ((le_add_of_nonneg_right zero_le_one).trans
        (Real.add_one_le_exp _)) _
    rw [add_mul,one_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) (by nlinarith)) t
  · trop [p.size,p.bound]

scoped instance : Nonempty (Queue p) :=
  ⟨isub _ (HFinset.mem_pred.mpr id_queue)⟩

/-- Index for max: (kind/shift, packet perm), temperature pair. -/
abbrev Trial (p : Concert) := ((Bit ×ᵢ Key) ×ᵢ Queue p) ×ᵢ (Pad p ×ᵢ Pad p)

variable {I : NSA.Obj.{0}} [HFinite I]

/-- Tests:
* `off`: tail-square identity with no permutation.
* else: covariance under bit permutation, or either menu invariance. -/
@[internal] def permitted (menu : Menu I) (b : Bit) (g : HPerm (Packet I)) (v w : Temp I) : Prop :=
  (b = off ∧ g = 1) ∨
    b ≠ off ∧ (
      (∃ f, g = sew f ∧ v = spin f w) ∨
      (g ∈ menu ∧ v = w ∧ ∃ s,
        (v = indicator s ∧ Preserves g s) ∨
        (v = indicator s (-1) ∧ Preserves g (oppSet s))))

open Classical in
/-- Target normalized statistic (normal or zero). -/
def ideal (b : Bit) (a : Key) (v w : Pad p) : ℝˢ :=
  if b = off then Normal.htail (sigma (play v) (play w)) (note a) ^ 2 else 0

@[legal] theorem legal_ideal : Legal (@ideal p) := by unfold ideal; legal

@[scoped trop_trigger ideal] theorem ideal_mod (b a) (v w : Pad p) :
    accuracy.Mod (ideal b a v w) := by
  have h := Sigma.mild (by trop [p.size]) (play_mod v) (play_mod w)
  unfold ideal; split <;> trop

open Classical in
/-- Statistic of flag pair. -/
def hear (b : Bit) (a : G.R) (X Y : V.Flag) : G.R :=
  if b = off then X.tail Y a ^ 2 else X.d Y ^ 2

omit [Big G] in
@[legal] theorem legal_hear : Legal (@hear G k C) := by unfold hear; legal

def sound (G : Scale) (a : Key) : G.R := G.res (note a)

@[legal] theorem legal_sound : Legal (sound G) := by
  change Legal (fun a => G.res' (note a) (by trop)); legal

/-- Lane-averaged statistic. -/
def report (X : Sheet p V) (b : Bit) (a : Key)
    (g : HPerm (Packet p.I)) (v w : Pad p) :=
  ravg fun l => hear b (sound G a) (X v (relay g l)) (X w l)

@[legal] theorem legal_report : Legal (@report p G k C) := by unfold report; legal

/-- Defect, in unnormalized units like `report`. -/
def defect (X : Sheet p V) (b : Bit) (a : Key) (g : HPerm (Packet p.I)) (v w : Pad p) :=
  report X b a g v w - G.res (ideal b a v w) * V.dim

@[legal] theorem legal_defect : Legal (@defect p G k C) := by
  change Legal (fun {V} (X : Sheet p V) b a g v w =>
    report X b a g v w - G.res' (ideal b a v w) (by trop) * V.dim)
  legal

open Classical in
/-- Penalty for single trial. Penalize absolute defect on permitted tests only. -/
def charge (X : Sheet p V) (b : Bit) (a : Key) (g : HPerm (Packet p.I)) (v w : Pad p) :=
  (G.res price) *
    (if permitted p.menu b g (play v) (play w) then |defect X b a g v w| else 0) - V.dim

@[legal] theorem legal_permitted : Legal (@permitted I _) := by
  legal_intro J menu hm b hb g hg v hv w hw
  obtain ⟨menu,rfl⟩ := hm.internal
  obtain ⟨b,rfl⟩ := hb.internal
  obtain ⟨g,rfl⟩ := hg.internal
  obtain ⟨v,rfl⟩ := hv.internal
  obtain ⟨w,rfl⟩ := hw.internal
  rw [plot_prop,IsPredicate]
  unfold permitted Preserves
  standardize; exact ⟨_, fun _ => Iff.rfl⟩

@[legal] theorem legal_charge : Legal (@charge p G k C) := by unfold charge; legal

def test (X : Sheet p V) (t : Trial p) :=
  charge X (ifst (ifst (ifst t))) (isnd (ifst (ifst t))) (ival (isnd (ifst t)))
    (ifst (isnd t)) (isnd (isnd t))

@[legal] theorem legal_test : Legal (@test p G k C) := by unfold test; legal

scoped instance : Nonempty (Trial p) :=
  ⟨ipair (ipair (ipair off Classical.ofNonempty) Classical.ofNonempty)
    (ipair Classical.ofNonempty Classical.ofNonempty)⟩

theorem max_test {X : Sheet p V} (lx : Legal X) :
    ∃ t, ∀ s, test X s ≤ test X t :=
  Legal.exists_max (by legal)

-- As in Dynamo.Fixed.
open Classical in
/-- Worst charge. Legal to take maximum since legal over testable domain. -/
def fine (X : Sheet p V) :=
  if h : Legal X then test X (max_test h).choose else 0

theorem test_le {X : Sheet p V} (lx : Legal X) (t) : test X t ≤ fine X := by
  rw [fine,dite_eq_left lx]
  exact (max_test lx).choose_spec t

theorem fine_le {X : Sheet p V} (lx : Legal X) {z} (h : ∀ t, test X t ≤ z) :
    fine X ≤ z := by rw [fine,dite_eq_left lx]; exact h _

@[legal] theorem legal_fine : Legal (@fine p G _ k C) := by
  legal_intro J W hw X hx
  obtain ⟨t,lt,h⟩ := Legal.choose_max (f := fun j => test (X j)) (by legal) (by legal)
  have e (j) : fine (X j) = test (X j) (t j) :=
    le_antisymm (fine_le (hx.legal _) (h j)) (test_le (hx.legal _) _)
  rw [funext e]
  legal

theorem allowed {X : Sheet p V} (lx : Legal X) {b a g v w}
    (ok : permitted p.menu b g (play v) (play w)) :
    G.res price * |defect X b a g v w| - V.dim ≤ fine X := by
  have mem : g ∈ queue p := by
    rcases ok with ⟨_,rfl⟩ | ⟨_,⟨f,rfl,_⟩ | ⟨m,_⟩⟩
    · exact id_queue
    · exact sew_queue f
    · exact menu_queue _ m
  have t := test_le lx
    (ipair (ipair (ipair b a) (isub g (HFinset.mem_pred.mpr mem))) (ipair v w))
  simp only [test,ifst_ipair,isnd_ipair,ival_isub] at t
  simpa only [charge,ite_eq_left ok] using t
