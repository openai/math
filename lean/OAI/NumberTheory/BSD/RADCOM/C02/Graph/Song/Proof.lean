module
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.SampleGoal
public import OAI.NumberTheory.BSD.RADCOM.C02.Print.LatticeGoal
import OAI.NumberTheory.BSD.RADCOM.C02.Radio.Light
import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Song.Line

/-! # Integral matrix graph signals -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Graph.Song

open Print Printer Stamp CT C02 OAI.NumberTheory.HeckeWeil AR G
open scoped Classical OAI.NumberTheory.RankCircuits

section

variable {K L τ : Type} [Field K] [Field L] [CharZero L]
  {S : Setup L Coord} {D : Decor τ}
  {I : Slots} {n : ℕ}

namespace Format

variable (P : Format)

abbrev blankRows (n : ℕ) := input (P.blank n)
abbrev pageRows (I : Slots) (n : ℕ) := input (P.page I n)
abbrev packet (c : Code K I n) (t : ℝ) := (P.strip c t).page

lemma wt (c : Code K I n) (t : ℝ) (i j) :
    (P.packet c t).wt i j = if c.src j.1 then -t else 0 := rfl

lemma mat (c : Code K I n) (t : ℝ) (i j k) :
    (P.packet c t).mat i j k =
      (if j = k then 1 else 0) - c.mat (P.D i.toY)
        (k.1,P.wd i.toY n k.2) (j.1,P.wd i.toY n j.2) :=
  P.leaf_mat ..

/-- Identity with binary scores. -/
def bars (K : Type) [Field K] (b : I → Bool) (n : ℕ) (t : ℝ) :
    Page K (P.pageRows I n) :=
  Page.join I (fun i => Page.base K (P.blankRows n) (if b i then -t else 0))

lemma bars_mat (b : I → Bool) (n : ℕ) (t : ℝ) (i j k) :
    (P.bars K b n t).mat i j k = if j = k then 1 else 0 := by
  rw [Prod.ext_iff]
  by_cases e : j.1 = k.1 <;> simp [bars,Page.join,Page.base,Matrix.one_apply,e]

variable (F : Printer S D) [F.Works] (σ : K →+* L)

lemma shows_bars (b : I → Bool) (n : ℕ) (t : ℝ) :
    (P.bars K b n t).Shows F σ
      (stack I (W := Mark.base F.W) (A := P.blankRows n) (fun i => if b i then anchor (-t) else 0)) := by
  apply Page.shows_join
  intro i
  split
  · exact Page.shows_base ..
  · simpa using Page.shows_base F σ _ 0

lemma axes (c : Code K I n) (t : ℝ) (hc : ∀ d, c.mat d = 0) :
    P.pt F σ c t =
      stack I (W := Mark.base F.W) (A := P.blankRows n) (fun i => if c.src i then anchor (-t) else 0) := by
  have e : P.packet c t = P.bars K c.src n t := by
    apply Page.ext
    · ext; rw [mat,bars_mat,hc]; simp
    · rfl
  change (P.packet c t).point F σ = _
  rw [e]
  exact (P.shows_bars ..).2

lemma sum (J I N : Slots) (e : (J × I) ≃ N)
    (c : J → Code K I n) (u : Code K N n) (hc : Code.Sum e c u)
    (t : ℝ) (h : ∀ j, (P.packet (c j) t).Shows F σ (P.pt F σ (c j) t)) :
    P.pt F σ u t =
      (Mark.base F.W).act (inputGate (sumGate P.A J I N n e))
        (stack J (fun j => P.pt F σ (c j) t)) := by
  let g : (copies J (P.pageRows I n)).Gate (P.pageRows N n) :=
    inputGate (sumGate P.A J I N n e)
  refine ((Page.shows_join J _ h).perm g (P.packet u t) ?_ ?_).2
  · intro i j
    rw [wt]
    change (if u.src (e (j.1,j.2.1)) then -t else 0) = _
    rw [hc.src]; rfl
  · intro i j k
    rw [mat,(g i).injective.eq_iff,Prod.ext_iff]
    change _ - u.mat _ (e (k.1,k.2.1), P.wd i.toY n k.2.2)
      (e (j.1,j.2.1), P.wd i.toY n j.2.2) =
      if j.1 = k.1 then (P.packet (c k.1) t).mat i j.2 k.2 else 0
    rw [hc.mat,mat]
    by_cases hj : j.1 = k.1
    · simp [hj]
    · simp [hj,Ne.symm hj]

lemma cyl (I : Slots) (n m k : ℕ) (e : n + m = k)
    (c : Code K I n) (u : Code K I k) (hc : Code.Cyl n m k e c u)
    (t : ℝ) (h : (P.packet c t).Shows F σ (P.pt F σ c t)) :
    P.pt F σ u t =
      (Mark.base F.W).act (inputGate (cylGate P.A I n m k e))
        (P.pt F σ c t ⊗ᵍ (0 : Mark.base F.W (P.blankRows m))) := by
  let g : ((P.pageRows I n).prod (P.blankRows m)).Gate (P.pageRows I k) :=
    inputGate (cylGate P.A I n m k e)
  have hz := Page.shows_base F σ (P.blankRows m) 0
  rw [anchor_zero] at hz
  refine ((h.prod hz).perm g (P.packet u t) ?_ ?_).2
  · intro i j
    rw [wt,hc.src]
    exact (add_zero _).symm
  · intro i a b
    rw [mat,(g i).injective.eq_iff,Prod.ext_iff]
    change _ - u.mat _
      (b.1.1,P.wd i.toY k (P.glue n m k e i.toY (b.1.2,b.2)))
      (a.1.1,P.wd i.toY k (P.glue n m k e i.toY (a.1.2,a.2))) =
      (P.packet c t).mat i a.1 b.1 * (1 : Matrix _ _ K) a.2 b.2
    rw [wd_glue,wd_glue,hc.mat,(P.wd i.toY m).injective.eq_iff,mat,Matrix.one_apply]
    by_cases eq : a.2 = b.2
    · simp [eq]
    · simp [eq,Ne.symm eq]

abbrev chord (K : Type) [Field K] (n : ℕ) (t : ℝ) : Page K (P.pageRows .two n) :=
  Page.mix .two (A := P.blankRows n) dualShear
    (P.bars K (I := .two) Bool.not n t)

lemma dual_entry (i j : Slots.two) : entry .two dualShear i j =
    (if i = j then 1 else 0) - (if i = false ∧ j = true then 1 else 0) := by
  cases i <;> cases j <;> simp [entry,dualShear]

variable [CharZero K]

lemma chord_mat (t : ℝ) (i j k) :
    (P.chord K n t).mat i j k =
      (if j = k then 1 else 0) -
      (if j.1 = false ∧ k.1 = true ∧ k.2 = j.2 then 1 else 0) := by
  unfold chord
  simp only [Page.mix,Matrix.of_apply,bars_mat]
  erw [Fintype.sum_eq_single (k.1 : Slots.two)]
  · rw [dual_entry,Prod.ext_iff,Prod.ext_iff]
    by_cases e : j.2 = k.2
    · simp [e,apply_ite Rat.cast]; congr!
    · simp [e,Ne.symm e]
  · intro a h
    rw [ite_eq_right (fun e => h (congrArg Prod.fst e)),mul_zero]

lemma swap (n m k : ℕ) (e : n + m = k)
    (u : Code K .two k) (hc : Code.Swap n m k e u) (t : ℝ) :
    P.pt F σ u t =
      (Mark.base F.W).act (inputGate (swapGate P.A n m k e))
        (G.mix .two (W := Mark.base F.W) (A := P.blankRows k) dualShear
          (anchor (-t) ⊕ᵍ 0)) := by
  have bars := P.shows_bars F σ (I := .two) Bool.not k t
  rw [pairStack]
  convert (bars.mix (A := P.blankRows k) .two dualShear).perm
    (inputGate (swapGate P.A n m k e)) (P.packet u t) _ _ |>.2 using 1
  · exact congrArg _ (congrArg _ (congrArg _ (funext fun i => by cases i <;> rfl)))
  · intro i j
    rw [wt,hc.src]
    rfl
  · intro i j l
    change _ = (P.chord K k t).mat i j l
    rw [mat,chord_mat,Equiv.apply_eq_iff_eq]
    congr! 1
    by_cases e' : j.1 = false ∧ l.1 = true
    · obtain ⟨a,b⟩ := j
      obtain ⟨a',b'⟩ := l
      change a = false ∧ a' = true at e'
      obtain ⟨rfl,rfl⟩ := e'
      change u.mat _ (true,P.wd i.toY k (P.flip n m k e i.toY b')) (false,P.wd i.toY k b) = _
      rw [hc.mat,wd_flip]
      simp
    · rw [ite_eq_right (fun h => e' ⟨h.1,h.2.1⟩)]
      by_contra ne
      have g := u.support _ _ _ ne
      rw [hc.src] at g
      change (!l.1) = false ∧ (!j.1) = true at g
      simp at g
      exact e' g.symm

end Format

lemma Ready.laws [CharZero K] [DisplAPI.{1}]
    {P : Format} {F : Printer S D} [F.Works] {σ : K →+* L}
    {v ρ} {hρ : 0 < ρ} (h : Ready P F σ v hρ) {t} (ht : 0 ≤ t) :
    Laws (A := P.A) (W := Mark.base (restriction F.W)) t (fun c => P.pt F σ c t) where
  range c := h.range c ht
  shape c := h.shape c ht
  axes c := P.axes F σ c t
  sum _ _ _ _ _ _ _ hu := P.sum F σ _ _ _ _ _ _ hu t (fun _ => h.shows _ ht)
  cyl _ _ _ _ _ _ _ hu := P.cyl F σ _ _ _ _ _ _ _ hu t (h.shows _ ht)
  swap _ _ _ _ _ hu := P.swap F σ _ _ _ _ _ hu t

end

-- Unit change, as in Graph/Scale (for Laws directly).
lemma scaleLaws {K : Type} [Field K] {F : Frame} [Copies F]
    {W : Web F} [Lat W] [Blocks W] {A : F} {g : Plots K W A} {t : ℝ}
    (h : Laws t g) (c : ℝ) :
    Laws (Rescale.factor c * t) (fun a => scalePt c (g a)) where
  range a := by
    obtain ⟨l,u⟩ := h.range a
    refine ⟨?_, u⟩
    change anchor (-(_ * t) / Rescale.factor c) ≤ g a
    rwa [neg_div, mul_div_cancel_left₀ _ (Rescale.factor_pos c).ne']
  shape a := by
    rw [Scaled.size_eq, Scaled.len_eq, mul_pow, val_scalePt, h.shape]
    ring
  axes a ha := by
    apply Rescale.ext
    rw [Scaled.val_stack, val_scalePt, h.axes a ha]
    congr 1
    funext i
    split
    · rw [Scaled.val_anchor, neg_div, mul_div_cancel_left₀ _ (Rescale.factor_pos c).ne']
    · rfl
  sum _ _ _ _ _ _ _ hu := Rescale.ext (h.sum _ _ _ _ _ _ _ hu)
  cyl _ _ _ _ _ _ _ hu := Rescale.ext (h.cyl _ _ _ _ _ _ _ hu)
  swap _ _ _ _ _ hu := by
    apply Rescale.ext
    rw [Scaled.val_act, Scaled.val_mix, Scaled.val_pairStack,
      Scaled.val_anchor, neg_div, mul_div_cancel_left₀ _ (Rescale.factor_pos c).ne']
    exact h.swap _ _ _ _ _ hu


namespace Build

open Tape

variable {F : NF} {A : Finset Nat.Primes} {R : Rhythm (localWeight F A)}
    {τ : Type} {D : Decor τ} {w : ℕ → Local F A → World Coord} (B : Band R w D) (G : Grammar w)
    [∀ a, (B a).Works]
    (P : Format) {σ : ∀ i v, F →+* (w i v).K}
    (acc : Accepts R G P.M σ)

include acc in
lemma makeReady [LatticeGoal]
    (test : ∀ a, ∃ (s : Spec _) (r : Ribbon s D), (B a).Tested r)
    (a : R.Beat) :
    Ready P (B a) (σ a.i a.v) a.v.val (R.pos a.i) := by
  obtain ⟨_,_,ha⟩ := test a
  refine ⟨acc.u .., ⟨?_, LatticeGoal.rot ha⟩⟩
  intro i x hx
  rw [acc.cost _ _ _ _ hx]
  simp only [unit, ← mul_div_assoc]
  rfl

variable [DisplAPI.{1}] [StrikeAPI]
    (h : ∀ a : R.Beat, Ready P (B a) (σ a.i a.v) a.v.val (R.pos a.i))

include acc h in
lemma surf {I n} (c : Code F I n) :
    B.Surf G (A := P.page I n) (c.price P.r)
      (fun a => P.pt (B a) (σ a.i a.v) c)
      (fun i v => (P.spin c).act (σ i v)) where
  tone := {
    zero a := (h a).zero c
    ray a := (h a).ray c
    common a b := strike_ext (displ_int ..) (displ_int ..)
      fun _ => ((h a).strike c _).trans ((h b).strike c _).symm
  }
  ok := acc.paid _ _ _ (P.paid c)
  near _ _ _ _ := .centered (.of_forall fun _ => Spin.centered_lane ..)
  live _ _ _ _ := .of_forall fun _ => Spin.lane_ne ((P.valid c).dilate _) _ _
  note a _ ht := by
    rw [P.partner]
    have p := P.based c (P.cost a.v.val (R.pos a.i)) ht.le
    exact ⟨⟨_, p.aligns (h a).studio, rfl⟩, p.calibration (h a).studio⟩

def sample :
    Sample F (fun v : Local F A => fun x => ‖v.val.2 x‖)
      (fun a : R.Beat => a.v) (R.zoom (B.room G)) P.r where
  U := P.filter
  fine := P.fine
  A := P.A
  signal c := ⟨_,_,_,surf B G P acc h c⟩
  bound _ := le_rfl
  laws a t ht := by
    have ha := R.pos a.i
    have g := scaleLaws ((h a).laws (mul_pos ha ht).le) (R.rate a.i)⁻¹
    rw [Rescale.factor_eq (inv_pos.mpr ha),inv_mul_cancel_left₀ ha.ne'] at g
    exact g
  rank c c' := by
    obtain ⟨x,hx⟩ := P.overlap_exists c c'
    refine ⟨x,P.allowance c c',hx,?_⟩
    intro a t ht
    have ha := (h a).rank c c' hx ht
    change |Rescale.factor (R.rate a.i)⁻¹ * len
      (P.pt (B a) (σ a.i a.v) c (R.rate a.i * t) ⊔ P.pt (B a) (σ a.i a.v) c' (R.rate a.i * t))
      + t * x| ≤ _
    rw [Rescale.factor_eq (inv_pos.mpr (R.pos a.i))]
    exact ha
  spec a _ _ _ _ _ _ e ht hd := Rescale.ext ((h a).spec e ht hd)

end Build

public theorem sampleGoal [DisplAPI.{1}] [StrikeAPI] [LatticeGoal] :
    SampleGoal where
  get B G _ test M _ accept := by
    intro r hr
    let P : Format := ⟨M,r,hr⟩
    exact ⟨Build.sample B G P accept (Build.makeReady B G P accept test)⟩

end OAI.NumberTheory.BSD.RADCOM.Graph.Song
