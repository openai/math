module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Cue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Package
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheet.Gap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.FullSeries
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Arith
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Voice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat Filter Twist
attribute [local instance 2000] Preorder.smallCategory

variable {K : Type} [Fintype K] [DecidableEq K]
variable {P : K → Pencil} {u : Factorial} (T : TilePackage u P)
variable {X Y Z : Rectangle K} {s t : Twist P} {L : ℝ}

abbrev star (a : Bar K) (s : Twist P) := shiftX P a.left + s

public def chord (a : Bar K) (s : Twist P) : T.T.W.Patch :=
  voice T a.wide (star a s)

variable [∀ i, (P i).IsArith] (full : ∀ i, (P i).IsFull)
variable {a b : Bar K}
include full

public lemma chord_vol (a s) : (chord T a s).size = a.vol :=
  voice_size T full ..

lemma chord_zero (ha : a.Early) : chord T a 0 = Apron.patch T a := by
  rw [chord, star, add_zero, voice_apron T full ha]

public lemma chord_rect (X) : chord T (X,0) 0 = T.T.W.span X := by
  rw [chord_zero T full (show Bar.Early (X,0) from le_rfl), Apron.patch_rect]

public lemma chord_meet (ha : a.Early) (hb : b.Early) :
    chord T (a ⊓ b) 0 = chord T a 0 ⊓ chord T b 0 := by
  rw [chord_zero T full ha.inf, chord_zero T full ha, chord_zero T full hb,
    Apron.patch_inf]

/-- Append more left marker to change left endpoint. -/
lemma extend (X s) {x y : K → ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    voice T X (shiftX P (x+y) + s) =
      voice T X (shiftX P x + s + shiftX P y) := by
  rw [add_right_comm (shiftX P x)]
  exact voice_clears T full _ ((Clears.shiftX_add _ hx hy).add (.refl _))

public lemma chord_mono (hb : b.Early) (h : a ≤ b) (s) :
    chord T a s ≤ chord T b s := by
  have he : 0 ≤ a.left - b.left := sub_nonneg.mpr h.2
  simp only [chord, star]
  rw [← add_sub_cancel b.left a.left, extend T full _ _ hb he]
  refine (voice_cost T full ..).trans (voice_mono T ?_ _)
  rw [sharp_def]
  constructor
  · simpa [enlarge] using h.1.1
  · simpa [enlarge,width_shiftX _ he] using h.1.2

omit [∀ i, (P i).IsArith] full in
lemma chord_change (a b : Bar K) (e : b.left = 0) (s) :
    chord T (a+b) s = voice T (a.wide + b.1) (star a s) := by
  have k : b.wide = b.1 := Prod.ext rfl (by rw [Bar.snd_wide,e,sub_zero])
  simp [chord,Bar.wide_add,k,star,e]

omit [∀ i, (P i).IsArith] full in
lemma chord_at (a : Bar K) (t s) :
    chord T a (t+s) = voice T a.wide (star a t + s) := by
  simp [chord,star,add_assoc]

lemma chord_monomial (ha : a.Early) (t x y r) :
    chord T a (t + twist (.monomial P x y) r) =
      chord T (a + .monomial P x r) t := by
  have nn z : 0 ≤ travel P z r := by
    intro i
    change (0:ℚ) ≤ travel ..
    unfold travel; positivity
  have e : (Bar.monomial P x r).wide = 0 := Prod.ext rfl (sub_self _)
  rw [chord_at, voice_clears T full _ ((Clears.refl _).add (.monomial ..)),
    ← add_assoc, voice_add_Y T full _ _ (nn y),
    chord, Bar.wide_add, e, add_zero]
  exact (extend T full _ _ ha (nn x)).symm

public lemma chord_cue {m : ℕ} {f : Fin m → Bar K × Twist P}
    (c : Cue s f) (ha : a.Early) (t) :
    chord T a (t+s) ≤ Finset.univ.sup (fun j => chord T (a+(f j).1) (t+(f j).2)) := by
  cases c with
  | cost =>
    apply Finset.le_sup_of_le (Finset.mem_univ 0)
    rw [chord_at, add_zero, chord_change _ _ _ rfl]
    exact voice_cost T full ..
  | clears e =>
    apply Finset.le_sup_of_le (Finset.mem_univ 0)
    rw [add_zero, chord_at, chord_at]
    exact (voice_clears T full _ ((Clears.refl _).add e)).le
  | scalar =>
    apply Finset.le_sup_of_le (Finset.mem_univ 0)
    rw [chord_at, add_zero, chord_change _ _ _ rfl]
    exact voice_into T full (.scalar ..) ((Pole.isPin_growth _).smul _) _
  | monomial =>
    apply Finset.le_sup_of_le (Finset.mem_univ 0)
    rw [chord_monomial T full ha, add_zero]
  | split he _ hc =>
    rw [chord_at]
    refine (voice_split T full _ _ _ he hc).trans (Finset.sup_mono_fun fun j _ => ?_)
    rw [chord_change _ _ _ rfl]
    simp [star,add_assoc]

/-! **Sampling.** Work at the fee budget itself. -/

variable {M : Rectangle K} {p : Sampling (T.T.W.obj M)}

omit [∀ i, (P i).IsArith] full in
lemma ok_test (h : T.T.Clean p) (x : X ≤ M) (y : Y ≤ M) (z : X+Y ≤ M) (i : Test P) :
    p.OkScore (T.T.W.incl x) (T.T.W.incl y) (T.T.W.incl z)
      (i.expr.eval (T.T.mark X)) (i.expr.eval (T.T.mark Y)) (i.expr.eval (T.T.mark (X+Y))) := by
  refine Test.induct_expr (fun e => p.OkScore (T.T.W.incl x) (T.T.W.incl y) (T.T.W.incl z)
    (e.eval (T.T.mark X)) (e.eval (T.T.mark Y)) (e.eval (T.T.mark (X+Y)))) ?_ ?_ ?_ ?_ i
  · exact fun _ _ => h.mark T.diag.laws x y z _
  · exact fun _ _ _ => h.mark T.diag.laws x y z _
  · exact fun _ _ hr ih => ih.scale hr
  · exact fun e _ ih jh => ih.add jh (e.bounded_eval (T.diag.mark_bounded _))
      (e.bounded_eval (T.diag.mark_bounded _))

omit [∀ i, (P i).IsArith] full in
lemma ok_tone (h : T.T.Clean p) (x : X ≤ M) (y : Y ≤ M) (z : X+Y ≤ M) (s t L R) :
    p.Ok ((tone T X s L).push (T.T.W.incl x)) ((tone T Y t R).push (T.T.W.incl y))
      ((tone T (X+Y) (s+t) (L+R)).push (T.T.W.incl z)) := by
  unfold tone
  cases isEmpty_or_nonempty (Test P)
  · simp only [iInf_of_empty,Subobject.push_top]
    exact h.base x y z
  · simp only [Subobject.push_iInf,Test.threshold_add]
    exact .iInf fun i => ok_test T h x y z i _ _

lemma mesh_voice (b : Budget X t L Y) (y : Y ≤ M) (hx : 0 ≤ X.2) :
    T.T.W.unput M (voice T X t) = (tone T Y t L).push (T.T.W.incl y) := by
  rw [b.voice_at T full hx, ← T.T.W.put_push y, Sheet.unput_put]

abbrev lot (X : Rectangle K) (s : Twist P) := X + s.enlarge s.fee

omit [∀ i, (P i).IsArith] full in
lemma lot_budget (X : Rectangle K) (s : Twist P) :
    Budget X s s.fee (lot X s) := ⟨le_rfl,rfl⟩

lemma ok_voice (h : T.T.Clean p)
    (x : lot X s ≤ M) (y : lot Y t ≤ M) (z : lot X s + lot Y t ≤ M) :
    p.Ok (T.T.W.unput M (voice T X s)) (T.T.W.unput M (voice T Y t))
      (T.T.W.unput M (voice T (X+Y) (s+t))) := by
  by_cases hx : 0 ≤ X.2; swap
  · rw [voice_empty _ _ hx, Sheet.unput_bot]
    exact .bot_left
  by_cases hy : 0 ≤ Y.2; swap
  · rw [voice_empty _ _ hy, Sheet.unput_bot]
    exact .bot_right
  have b : Budget (X+Y) (s+t) (s.fee+t.fee) (lot X s + lot Y t) :=
    ⟨(fee_add ..).le,by rw [enlarge_add]; exact add_add_add_comm ..⟩
  rw [mesh_voice T full (lot_budget ..) x hx, mesh_voice T full (lot_budget ..) y hy,
    mesh_voice T full b z (add_nonneg hx hy)]
  exact ok_tone T h x y z ..

def venue (a : Bar K) (s : Twist P) := lot a.wide (star a s)

omit [∀ i, (P i).IsArith] full in
lemma venue_add (ha : a.Early) (hb : b.Early) (s t : Twist P) :
    venue (a+b) (s+t) = venue a s + venue b t := by
  unfold venue lot
  rw [Bar.wide_add]
  refine Eq.trans (congrArg (a.wide+b.wide+·) ?_) (add_add_add_comm ..)
  simp only [star, enlarge, Bar.left_add]
  apply Prod.ext
  · simp only [fee_add, fee_shiftX_add _ ha hb, Prod.fst_add, add_smul]
    exact add_add_add_comm ..
  · simp only [width_add, width_shiftX _ (add_nonneg ha hb), width_shiftX _ ha,
      width_shiftX _ hb, Prod.snd_add]
    exact add_add_add_comm ..

lemma chord_ok_at (ha : a.Early) (hb : b.Early) (h : T.T.Clean p)
    (x : venue a s ≤ M) (y : venue b t ≤ M) (z : venue (a+b) (s+t) ≤ M) :
    p.Ok (T.T.W.unput M (chord T a s)) (T.T.W.unput M (chord T b t))
      (T.T.W.unput M (chord T (a+b) (s+t))) := by
  have e : (star (a+b) (s+t)).Clears (star a s + star b t) := by
    unfold star
    rw [add_add_add_comm _ s, Bar.left_add]
    exact (Clears.shiftX_add _ ha hb).add (.refl _)
  rw [venue_add ha hb] at z
  unfold chord
  rw [voice_clears T full _ e, Bar.wide_add]
  exact ok_voice T full h x y z

public lemma chord_ok (ha : a.Early) (hb : b.Early) (s t : Twist P) :
    ∀ᶠ M in atTop, ∀ p : Sampling (T.T.W.obj M), T.T.Clean p →
      p.Ok (T.T.W.unput M (chord T a s)) (T.T.W.unput M (chord T b t))
        (T.T.W.unput M (chord T (a+b) (s+t))) := by
  filter_upwards [eventually_ge_atTop (venue a s), eventually_ge_atTop (venue b t),
    eventually_ge_atTop (venue (a+b) (s+t))] with M x y z p h
  exact chord_ok_at T full ha hb h x y z

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed
