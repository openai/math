module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul.Stable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul.Zoom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Margin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingCover


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log Filter

variable {α β I : Type} {b : Budget α}

namespace Track

variable {t : Track b I} {s s' : I → α → ℝ} {a c : I → Ctrl b.u ℝ}

def On (t : Track b I) (s : I → α → ℝ) (a : I → Ctrl b.u ℝ) :=
  ∀ v ∈ t.ends, Slate (s v) (a v)

lemma On.of_le (h : t.On s a) (e : c ≤ a) : t.On s c := fun v hv => (h v hv).of_le (e v)
lemma On.mono (h : t.On s a) (e : s ≤ s') : t.On s' a := fun v hv => (h v hv).mono (e v)
lemma On.add (h : t.On s a) (k : t.On s c) : t.On s (a+c) := fun v hv => (h v hv).add (k v hv)
lemma On.sup (h : t.On s a) (k : t.On s c) : t.On s (a⊔c) := fun v hv => (h v hv).sup (k v hv)
lemma On.flip (h : t.On s a) : t.flip.On s a := fun v hv => h v (by simpa using hv)
lemma On.pull (h : t.On s a) (r : β → α) :
    (t.pull r).On (fun v => s v ∘ r) (Ctrl.reindex r (align b r) ∘ a) :=
  fun v hv => (h v hv).reindex r _


/-- A fixed window shown at variable scales. The given measuring
scales may exceed those zoom scales by a common ratio at both ends. -/
structure Stunt (t : Track b I) (s : I → α → ℝ) : Prop where
  lin v : Lin b.u (s v)
  display : ∃ (φ : Seam) (k : α → ℝ), 0 ≤ φ ∧ φ.Compact ∧ Lin b.u k ∧ 0 ≤ k ∧
    ∀ i, t.e.val i = zoom (s t.x i - k i) (s t.y i - k i) φ

lemma stunt (l : ∀ v, Lin b.u (s v)) {φ : Seam} (hp : 0 ≤ φ) (hc : φ.Compact)
    (e : ∀ i, t.e.val i = zoom (s t.x i) (s t.y i) φ) :
    t.Stunt s :=
  ⟨l, _,0,hp,hc,.const _ 0,le_rfl, by simpa⟩

namespace Stunt

variable (h : t.Stunt s)
include h

lemma flip : t.flip.Stunt s :=
  let ⟨φ,k,hp,hc,l,p,e⟩ := h.display
  ⟨h.lin, rev φ,k,map_nonneg _ hp,hc.transpose,l,p,fun i => by
    rw [flip_x,flip_y,zoom_rev,← e]; rfl⟩

lemma pull (r : β → α) : (t.pull r).Stunt (fun v => s v ∘ r) :=
  let ⟨φ,k,hp,hc,l,p,e⟩ := h.display
  ⟨fun v => (h.lin v).comp _, φ,k ∘ r,hp,hc,l.comp _,fun _ => p _, fun _ => e _⟩

lemma enlarge {q} (lq : Lin b.u q) (pq : 0 ≤ q) :
    t.Stunt (fun v => s v + q) := by
  obtain ⟨φ,k,hp,hc,l,p,e⟩ := h.display
  exact ⟨fun v => (h.lin v).add lq, φ,k+q,hp,hc,l.add lq,add_nonneg p pq,by simpa⟩


open Real

omit h in
private lemma slate_low {k : α → ℝ} (p : 0 ≤ k) {v} {w : Ctrl b.u ℝ} {m : ℝ}
    (e : ∀ i, w i = exp (v i - k i) * m) :
    Slate v w :=
  Slate.mono ⟨m,fun _ => by rw [e,mul_comm]⟩ (fun _ => sub_le_self _ (p _))

lemma width_x : Slate (s t.x) (t.cut.val.width t.x) := by
  classical
  simp [cut,Twist.width_pair t.ne]
  obtain ⟨φ,k,-,-,-,p,e⟩ := h.display
  exact slate_low p (m := mass φ) (fun i => by
    change mass (t.e.val i) = _; rw [e,mass_zoom])

lemma width : t.On s t.cut.val.width := by
  rintro v (rfl|rfl)
  · exact h.width_x
  · simpa using h.flip.width_x

lemma allowance :
    ∃ a c, Allowance t.e.val a c ∧ Slate (s t.x) a ∧ Slate (s t.y) c := by
  obtain ⟨φ,k,-,-,l,p,e⟩ := h.display
  rw [show t.e.val = zooms ((h.lin t.x).sub l) ((h.lin t.y).sub l) φ from Ctrl.ext (funext e)]
  obtain ⟨_,_,j,⟨_,ja⟩,_,jc⟩ := zooms_allowance ((h.lin t.x).sub l) ((h.lin t.y).sub l) φ
  exact ⟨_,_,j,slate_low p ja,slate_low p jc⟩


open RefinesPole
private abbrev pin (v : Place ℚ) (a : Span b) :=
  pinCutCtrl Pole (fun _ => v) (.const ..) a

private lemma budget (v : Place ℚ) {a : Span b} (ha : Slate (s t.x) a.val) :
    ∃ d : Span b, Slate (s t.y) d.val ∧
      costPin t.e.val (pin v a).val (pin v d).val := by
  obtain ⟨φ,k,hp,hc,_,p,e⟩ := h.display
  obtain ⟨T,C,hL⟩ := Lid.of_compact hp hc
  obtain ⟨K,hK,hb⟩ := ha.bound
  have L : 0 ≤ 1 + log v.size :=
    add_nonneg zero_le_one (log_nonneg (by exact_mod_cast v.size_pos))
  let M := exp T * (K + 2*C*(1+log v.size))
  have hC := hL.pos
  have hM : 0 ≤ M := by unfold M; positivity
  let d : Span b := ⟨_,map_nonneg (h.lin t.y).mult hM⟩
  refine ⟨d, Slate.mult ..,fun i => costPin_of_guards _ _ _ _ _ ?_⟩
  rw [e]
  refine (hL.zoom_guard _ _ _ (a.property i)).mono
    (smul_le_smul_of_nonneg_right ?_ (Pole.atBase_nonneg _)) ((Pole.isPin_atBase _).smul _)
  change _ ≤ M * exp (s t.y i)
  have r : M * exp (s t.y i) = exp (T + (s t.y i - s t.x i)) *
      (K* exp (s t.x i) + 2*(exp (s t.x i)*C)*(1+log v.size)) := by
    rw [exp_add,exp_sub]
    unfold M
    field_simp
  rw [r,sub_sub_sub_cancel_right]
  gcongr
  · exact hb i
  · exact sub_le_self _ (p _)


lemma tip {w : Ctrl b.u ℝ} (hw : Slate (s t.x) w) :
    ∃ d, Slate (s t.y) d ∧ t.Tip w d := by
  let a : Span b := ⟨w ⊔ 0, le_sup_right⟩
  have ha : Slate (s t.x) a.val := hw.sup .zero
  obtain ⟨_,hd,r⟩ := h.budget (.infinite ratInf) ha
  obtain ⟨_,hd',r'⟩ := h.budget (.finite (⟨2,Nat.prime_two⟩ : Nat.Primes)) ha
  refine ⟨_, hd.add hd', _,_,_,_, .costPin t.ne r,.costPin t.ne r',
    ?_,?_, apart_pinCutCtrl _ (fun _ => by simp) _ _ _ _,?_⟩ <;> simp [pin,a]

end Stunt

/-! ## Padding and widths on-budget -/

variable {D : OTb b I}

private lemma pad (t : Track b I) (p : Ctrl b.u Seam) :
    ∃ q : Cut (Ctrl b.u Seam), Separated t.e.val q.val ∧ p + q.val ∈ nulls _ := by
  obtain ⟨L,l,w⟩ := t.short
  let q : Ctrl b.u Seam :=
    ⟨_,p.controlled.weakCtrl.neg.panel l (fun _ => 0) (fun _ => false)⟩
  refine ⟨⟨q,fun _ => Seam.panel_nonneg _ _ _ _⟩,
    Seam.separated_ctrl_of_time l
     (fun _ _ h => (abs_le.mp (w _ _ h)).2)
     (fun _ _ h => (le_add_of_nonneg_right zero_le_one).trans (Seam.panel_above h)),
    fun i => (p i).cover_nulls ..⟩

lemma fresh (t : Track b I) (D : OTb b I) :
    ∃ q, Contact t.cut q ∧ (D+q.val).seam t.x t.y ∈ nulls _ := by
  obtain ⟨_,hq,e⟩ := t.pad (D.seam t.x t.y)
  exact ⟨_, .separated t.ne hq, by simpa [t.ne]⟩

open Real

private lemma cheap {r : α → ℝ} (l : Lin b.u r) (p : Ctrl b.u Seam) :
    ∃ x y, Allowance p x y ∧ Slate r x := by
  obtain ⟨_,_,j,h⟩ := p.exists_allowance_le (fun i => exp_pos (r i))
    (by simpa [exp_neg] using l.neg.exp)
  exact ⟨_,_,j,1,by simpa⟩


private lemma slate_sum {r : α → ℝ} (d : I → Ctrl b.u ℝ) (h : ∀ v, Slate r (d v))
    (F : Finset I) : Slate r (∑ v ∈ F, d v) := by
  classical
  induction F using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert v _ hv ih => rw [Finset.sum_insert hv]; exact (h v).add ih

variable [Finite I]

private lemma affordable (l : ∀ v, Lin b.u (s v))
    {x y} (h : Allowance (D.seam t.x t.y) x y)
    (hx : Slate (s t.x) x) (hy : Slate (s t.y) y) :
    ∃ a, D.seam.Fits Set.univ a ∧ t.On s a := by
  let := Fintype.ofFinite I
  obtain ⟨f,b,w⟩ := SeamTuple.choose_bill (s := D.seam) Set.finite_univ
    (fun i _ z => i ∈ t.ends → Slate (s i) z) (by
      intro i _ j _
      by_cases n : i = j
      · subst j
        exact ⟨0,0,by simp,fun _ => .zero,fun _ => .zero,fun _ => rfl⟩
      by_cases hi : i ∈ t.ends
      · by_cases hj : j ∈ t.ends
        · rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> try contradiction
          · exact ⟨_,_,h,fun _ => hx,fun _ => hy, by intro; contradiction⟩
          · exact ⟨y,x,by simpa using h.rev,fun _ => hy,fun _ => hx, by intro; contradiction⟩
        obtain ⟨_,_,e,p⟩ := cheap (l i) (D.seam i j)
        exact ⟨_,_,e,fun _ => p, by intro; contradiction, by intro; contradiction⟩
      obtain ⟨x,y,e,p⟩ := cheap (l j) (D.seam j i)
      exact ⟨y,x,by simpa using e.rev, by intro; contradiction,fun _ => p, by intro; contradiction⟩)
  refine ⟨_,b.fits, fun v hv => ?_⟩
  rw [SeamTuple.due_univ_eq_sum]
  exact slate_sum _ (fun _ => w v trivial _ trivial hv) _

lemma Stunt.wage (h : t.Stunt s) (e : D.seam t.x t.y ∈ nulls _) :
    ∃ a, t.Wage D a ∧ t.On s a := by
  obtain ⟨a,ha,oa⟩ := affordable h.lin (.of_null e) .zero .zero
  obtain ⟨_,_,j,x,y⟩ := h.allowance
  obtain ⟨c,hc,oc⟩ := affordable (D := D - t.cut.val) h.lin
    (j.neg.congr (by simpa [cut,t.ne])) x y
  exact ⟨_,⟨ha.mono (fun v _ => le_sup_left),
    hc.mono (fun v _ => le_sub_iff_add_le.mpr le_sup_right)⟩,
    oa.sup (oc.add h.width)⟩

structure Funded (t : Track b I) (m : I → Ctrl b.u ℝ) (s : I → α → ℝ)
    (price : I → Ctrl b.u ℝ) (D : OTb b I) : Prop where
  wage : t.Wage D (price - m)
  on : t.On s price
  le : price ≤ D.width

variable {m : I → Ctrl b.u ℝ}

omit [Finite I] in
lemma Funded.same (h : t.Funded m s a D) {E : OTb b I}
    (e : E.seam = D.seam) (l : a ≤ E.width) :
    t.Funded m s a E :=
  ⟨h.wage.same e, h.on,l⟩

lemma Funded.stable (h : t.Funded m s a D) : t.Stable m D :=
  h.wage.stable (sub_le_sub_right h.le _)

lemma Funded.pull (h : t.Funded m s a D) (r : β → α) :
    (t.pull r).Funded (Ctrl.reindex r (align b r) ∘ m) (fun v => s v ∘ r)
      (Ctrl.reindex r (align b r) ∘ a) (D.reindex r (align b r)) :=
  ⟨(h.wage.pull r).mono (by intro v; simp only [Function.comp_apply,Pi.sub_apply,map_sub,le_refl]),
    h.on.pull r, fun v => by rw [Twist.width_reindex]; exact fun i => h.le v (r i)⟩


lemma Stunt.funded (h : t.Stunt s) (hm : t.On s m) :
    ∀ᶠ D in (Dial.ord b I).rays.high,
      ∃ q, Contact t.cut q ∧ ∃ a, t.Funded m s a (D+q.val) := by
  change ∀ᶠ D in ((atlas (Ctrl b.u Pole)).rays I (Ctrl b.u Seam)).high, _
  rw [RayData.eventually_high]
  intro D₀ c
  obtain ⟨q,e,j⟩ := t.fresh D₀
  obtain ⟨a,w,o⟩ := h.wage j
  filter_upwards [RayData.eventually_high _ |>.mp ((atlas _).wideWith_high (a+m)) (D₀+q.val) c]
    with d hd
  refine ⟨q,e,a+m,?_⟩
  rw [add_right_comm]
  exact ⟨by rw [add_sub_cancel_right]; exact w.same (by simp),o.add hm,hd.le_width⟩

end Track
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul
