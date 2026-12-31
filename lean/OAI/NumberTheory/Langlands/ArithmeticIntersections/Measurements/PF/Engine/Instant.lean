module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Zero
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Dress

/-!
# All labels instantaneous
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine

open Literal Filter Classical

private lemma joint_bound {s : OC.Scale} {F N L : Type} [CommRing F] [Finite L]
    {D : ProbeData.{1}} {r : Reader s F N D} {p : Budget s F} (h : r.Law p)
    {A B : Bundle s} {T : Tag N} {f : Entries F L A B T}
    (hf : Valid p A B T f) (x : Book N) (hl : T.fmt.On {x})
    (hc : r.price A B (.single x (fun i : L × T.Val => T.score i.2))
      (fun i => f i.1 i.2) ≤ 0) :
    r.read A B T f ≤ r.record x id := by
  let R : Tag N := .single x (0 : L → ℝ)
  let Z : Tag N := .single x (fun i : L × T.Val => T.score i.2)
  let j : Z.Val → Block F A B := fun i => f i.1 i.2
  have v {K : Type} : Valid p A B Z (fun _ : K => j) := ⟨hf.grade, fun _ _ => hf.runs ..⟩
  have z : r.read A B Z (fun _ : L => j) ≤ 1 := by
    rw [h.constant _ v, ← Probe.scalar_zero]
    exact Probe.scalar_mono hc
  let t : Entries F L (.one (s := s)) .one R :=
    fun l i _ _ _ => if l = i then 1 else 0
  have vt : Valid p .one .one R t :=
    .forward rfl (fun i => Empty.elim i) fun _ _ => .of_bool rfl (by
      intros; unfold t; split <;> simp)
  let ZR := R ⊗ₜₛ Z
  let g : Entries F L A B ZR :=
    fun l i k b a => t l i.1 k () () * j i.2 k b a
  obtain ⟨vg,eg⟩ := h.rewire (vt.tensor v) (.symm (.left _)) (.symm (.left _))
    (g := g) fun _ _ => .of_forall fun _ _ _ => rfl
  suffices r.read A B T f ≤ r.read A B ZR g by
    rw [eg,h.tensor vt v] at this
    exact this.trans ((mul_le_mul' le_rfl z).trans_eq (mul_one _))
  let e (u : ZR.Val) : Option T.Val := if u.1 = u.2.1 then some u.2.2 else none
  have unique i j (h : ZR.fmt.eqAt x i j) : i = j :=
    Prod.ext (h.1 (by simp)) (h.2 (by simp))
  have er : Directed.Erasure ZR.fmt T.fmt (fun _ => True) e := by
    constructor
    · exact fun i _ h => ⟨x,fun j _ hij => (unique i j hij) ▸ h⟩
    intro i j _ _ a b ha hb y hij
    by_cases h : y = x
    · have : a = b := Option.some.inj (by rw [← ha,← hb,unique i j (h ▸ hij)])
      subst b; simp
    · exact hl (by simpa) a b
  refine (h.squeeze_tag vg e _ er (by simp) ?_ ?_).2
  · intro i u _ hu
    simp [e] at hu
    change _ ≤ 0 + _
    rw [← hu.2, zero_add]
  · intro l u
    refine .of_forall fun k b a => ?_
    rw [finsum_eq_single _ (l,l,u)]
    · simp [g,e,t,j]
    · rintro ⟨l',l'',u'⟩ h
      split
      next g' =>
        simp [e] at g'
        obtain ⟨rfl,rfl⟩ := g'
        simp [g,t,show l ≠ l' from by rintro rfl; contradiction]
      rfl

theorem nullLemma : NullLemma where
  cheap c a := by
    intro A B I S L _ _ F P hp x hx h
    rw [← c.reader_record]
    refine joint_bound c.readerLaw hx _ ?_ ?_
    · intro y hy i j z hz
      have : y = 0 := by rw [← hz]; simp [hp.coord]
      exact (hy (by simpa)).elim
    rw [← EReal.coe_zero]
    refine c.readerLaw.instant 0 _ _
      (fun i => Prod.ext rfl hp.tin) (fun i => Prod.ext rfl hp.tout)
      hx.grade (fun i => (hx.runs ..).allowed) 0 ?_
    intro u hu i
    filter_upwards [hp.total] with k hk b a
    change Grade _ (-(u - P.total i.2 k b a) * c.frame.k k)
    rw [hk, Grade, sub_zero, neg_mul, neg_neg]
    exact (h ..).trans (Real.one_le_exp (by positivity))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine
