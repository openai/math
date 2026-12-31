module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Twins.Double
public import OAI.NumberTheory.Langlands.BlochKato.SW.Console
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Cost of swapping

Compute swap displacement on a broadcast marker cable. On both copies
read markers shifted by the *same* hidden word; this gives common parts
for both tones, with only one pair of temperatures swapped. Then apply
the meter. Remote charge cancels on swaps by passivity.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal Probability.Langlands.Cov _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open EN Lab Assay
open scoped RealInnerProductSpace
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} [Fintype T]
  {r : Roll K} {k : ℕ}

namespace Twins

variable {G : Geo finiteKit}

abbrev Row (T : Type) := Option (Cable T × Bool)

abbrev lab (B : Movie K n 1) (k) (i : Row T) :=
  i.elim (Voice B k) fun _ => Speaker B k

def tape (x : Stack B T k) (b : Bool) : Tape B T k :=
  (x.1.1,if b then x.2 else x.1.2)

def parts (u : Head B T k) : Parts (Stack B T k) (lab B k (T:=T)) where
  get
    | none => fun x => x.1.1
    | some (c,b) => fun x => u.get (tape x b) c
  isMap _ := trivial
  bij := by
    constructor
    · rintro ⟨⟨x,v⟩,w⟩ ⟨⟨y,s⟩,t⟩ e
      obtain rfl : x = y := congrFun e none
      exact Prod.ext (Prod.ext rfl
        ((u.bij x).1 (funext fun c => congrFun e (some (c,false)))))
        ((u.bij x).1 (funext fun c => congrFun e (some (c,true))))
    · intro z
      obtain ⟨v,hv⟩ := (u.bij (z none)).2 (fun c => z (some (c,false)))
      obtain ⟨w,hw⟩ := (u.bij (z none)).2 (fun c => z (some (c,true)))
      refine ⟨((z none,v),w), funext ?_⟩
      rintro (_|⟨c,_|_⟩)
      · rfl
      · exact congrFun hv c
      · exact congrFun hw c

/-- which copy is hot -/
def flag (s : Finset (Cable T)) (c : Cable T) : Bool :=
  if c ∈ s then true else false

def weather (s : Finset (Cable T)) (d : T → ℝ) : Row T → ℝ
  | none => 0
  | some (c,b) => if b = flag s c then d c.1 else 0

lemma get (H : Hall B T) (l) (s) (x : Stack B T k) (c) :
    (H.head l).get (switch B k s x).1 c =
      (parts (H.head l)).get (some (c,flag s c)) x := by
  simp only [parts,tape,flag,switch_apply, Hall.head,Head.feed]
  by_cases e : c ∈ s <;> simp [e]

lemma pair (H : Hall B T) (l) (s) {d : T → ℝ} (hd : ∀ t, 0 ≤ d t)
    (x y : Stack B T k) :
    (H.head l).tone d (switch B k s x).1 (switch B k s y).1 =
      Tone.ofParts (parts (H.head l)) (weather s d) x y := by
  let u := H.head l
  let w := weather s d
  let p := parts u
  have hw : ∀ i, 0 ≤ w i := by
    rintro (_|⟨c,b⟩)
    · exact le_rfl
    · simp only [w,weather]
      split; exact hd _; exact le_rfl
  by_cases e : x = y
  · rw [e,Tone.ofParts_self,(u.good d).self]
  obtain ⟨i,-,hi⟩ := Tone.ofParts_eq p w e
  refine le_antisymm ((u.le d _ _ ((hw i).trans_eq hi.symm)).mpr ?_)
    ((Tone.ofParts_le p w e).mpr ?_)
  · intro c ne
    change (H.head l).get _ c ≠ (H.head l).get _ c at ne
    rw [get,get] at ne
    exact le_trans (show d c.1 = w (some _) from (ite_eq_left rfl).symm).le
      (Tone.le_ofParts p w ne)
  · rintro (_|⟨c,b⟩) ne
    · exact u.nonneg hd ..
    · simp only [w,weather]
      split
      · subst b
        exact (H.head l).at_le _ _ _ (c:=c) (by rw [get,get]; exact ne)
      · exact u.nonneg hd ..

private lemma twin (G : Geo finiteKit) (H : Hall B T) (l : T → B.C.A k) (s)
    {d} (hd : ∀ t, 0 ≤ d t) :
    push (switch B k s) (((H.head l).tone d).state G ⊗ₑ 0) =
      Tone.flat G (parts (H.head l)) (weather s d) := by
  have ht := (H.head l).good d
  have prod (x y : Stack B T k) :
      (((H.head l).tone d).product 0) x y =
        (H.head l).tone d x.1 y.1 := by
    unfold Tone.product
    split
    · rename_i e; rw [e,ht.self]; rfl
    · split
      · rfl
      · exact max_eq_left ((H.head l).nonneg hd ..)
  rw [← Tone.state_zero G,
    ← Tone.state_product G ht Tone.good_zero,
    ← switch_symm,
    ← Tone.state_pull G _ (ht.product Tone.good_zero),
    ← Tone.state_eq_flat]
  apply congrArg
  funext x y
  exact (prod _ _).trans (pair H l s hd x y)

variable [NeZero n]

lemma delta_tone (v : UnitSpeed B G k) (H : Hall B T) (l) (c)
    {d} (hd : ∀ t, 0 ≤ d t) :
    delta c (((H.head (k:=k) l).tone d).state G) = √(2 * block n) * d c.1 := by
  have empty : switch (T:=T) B k ∅ = .refl _ := Gate.ext fun x => by
    rw [switch_apply]
    exact Prod.ext (Prod.ext rfl (funext fun _ => by simp))
      (funext fun _ => by simp)
  have z := twin G H l ∅ hd
  rw [empty,push_refl] at z
  rw [delta_stack,twin _ _ _ _ hd,z]
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hd _))).mp
  rw [Tone.flat_dist_sq,mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two (block_pos n).le),
    Fintype.sum_option,Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
  · simp [weather,flag,lab,v.speaker]; ring
  · intro a _ ne; simp [weather,flag,ne]

end Twins

open Twins
variable [NeZero n] {E : Engine (B.C.surface r k)}

lemma Broadcast.swap_cost {A : Show B E T} {d : Drum T} {f}
    (m : Broadcast H d A) (h : H.Sound) (e : E.CoreLaw) (v : UnitSpeed B E.X k)
    {D : A.plan.Log} (l : D.Good) (fit : d.Fits H r f)
    (c : Cable T) (j) :
    ((arm E A.plan D j).ghost (Twin B T k)).cost (tell B k {c}) =
      d.feeCap n c j := by
  have z : (E.remote.test j).weigh (A.plan.rig j) (fun _ => delta c) = 0 := by
    obtain ⟨q,hq⟩ := m.passive
    rw [Act.plan_rig,hq]
    exact Finset.sum_eq_zero fun p _ => mul_eq_zero_of_right _ (delta_passive c (q j p))
  have δ₀ (G : Geo finiteKit) : delta c (0 : State G (Tape B T k)) = 0 := by
    rw [← zero_tens_zero G (Voice B k) (DeckTape B T k),delta_passive]
  obtain ⟨g,hg,bill⟩ := m.measure h e l j (fun _ => delta c) δ₀
  change (D.test E j).weigh (D.refs E j) (fun _ => delta c) = _
  unfold Plan.Log.refs Plan.Log.test
  rw [Test.weigh_concat,z,zero_add,bill,Drum.feeCap,← fit.mom k, ← H.total_mul]
  apply congrArg
  funext a z
  obtain ⟨G,t,r,ht,cost⟩ := hg a z
  have vg : UnitSpeed B G k := (congrFun r _).trans v
  rw [cost,Hall.sound,Head.tone_smul _ _ (inv_nonneg.mpr ht.le)]
  dsimp only
  rw [delta_tone vg H _ c]
  · rw [Pi.smul_apply,smul_eq_mul,mul_left_comm t,mul_inv_cancel_left₀ ht.ne',mul_left_comm]
    rfl
  · exact fun _ => mul_nonneg (inv_nonneg.mpr ht.le) (h.temps ..)

end OAI.NumberTheory.Langlands.BlochKato.SW
