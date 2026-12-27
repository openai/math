module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BoardPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide.Transfer

/-!
# Buoy: normalized reading lifted into a chamber
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}

open MixedCat
variable {q r t : ℝ} {a b : Caps}

section
variable {I J : Type} {u v : I → ℝ} {X : I → Shore R}

structure Clear (u : I → ℝ) (p : ∀ i, (X i).QPilot) : Prop where
  fair : Fair u p
  breeze : Breeze u X
  flex : Weathercock u p

abbrev ClearDay {X : Shore R} (p : X.QPilot) :=
  Clear (fun _ : Unit => 0) (X:=fun _ => X) (fun _ => p)

variable {p : ∀ i, (X i).QPilot}

lemma Clear.tame (d : Clear u p) : Tame u X := d.breeze.tame

lemma Clear.mono (d : Clear u p) (h : Poly v u) : Clear v p :=
  ⟨d.fair.mono h,d.breeze.mono h,d.flex.mono h⟩

lemma Clear.reindex (d : Clear u p) (e : J → I) :
    Clear (u ∘ e) (X:=X ∘ e) (fun j => p (e j)) :=
  ⟨d.fair.reindex e,d.breeze.reindex e,d.flex.reindex e⟩

lemma Clear.point (d : Clear u p) (i : I) : ClearDay (p i) :=
  (d.reindex (fun _ => i)).mono (.const ..)

end

namespace Chart
variable {X : Shore R}

/-- `Buoy` means a lift reads correctly at and above height m. -/
def Buoy (A : X.Chart) (h : q ≤ r) (ha : (X.X r).High a) (m : ℤ)
    (f : X.skyB ⟶ X.skyE r a) : Prop :=
  ∀ {t b} (hb : (X.X t).High b), r ≤ t → (m:ℝ) ≤ -b arch →
    X.opn hb ≫ f ≫ A.look h ha = A.look h hb

end Chart


variable {I : Type} {u : I → ℝ}

open XTide

def fee (c r : ℝ) := c * Real.exp r

lemma moderate_fee {s} (ms : Poly u s) (c) : Moderate u fun i => fee c (s i) :=
  Moderate.mul (.const ..) ms.exp

structure Short (u s : I → ℝ) (m : I → ℤ) : Prop where
  nonneg (i) : 0 ≤ m i
  poly : Poly u fun i => (m i : ℝ) / Real.exp (s i)

lemma Short.moderate {s m} (h : Short u s m) (ms : Poly u s) : Moderate u fun i => m i :=
  (h.poly.moderate.mul ms.exp).congr fun _ => div_mul_cancel₀ _ (Real.exp_pos _).ne'

lemma Short.drop {s m} (h : Short u s m) {c} (hc : 1 ≤ c) (i) :
    (m i : ℝ) ≤ budget c (s i) * (m i / Real.exp (s i)) := by
  rw [← mul_div_assoc, le_div_iff₀ (Real.exp_pos _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Int.cast_nonneg (h.nonneg i))
  exact (le_mul_of_one_le_left (Real.exp_pos _).le hc).trans (le_max_right ..)


private theorem shift_row {C : Type*} [Category* C] [Preadditive C] [P3.Vol.CostCat C]
    {X : I → DSeq C} {Y : I → C} {s m} {c : ℝ} (hc : 1 ≤ c)
    (ms : Poly u s) (mm : Short u s m)
    {f : ∀ i, Mat (X i) (DSeq.single (m i) (Y i))}
    (h : PWt u (fun i => label c (s i)) 0 f) :
    PWt (Y:=fun i => DSeq.core (Y i)) u (fun i => label c (s i)) 0
      (fun i => Mat.of fun _ => f i ()) := by
  refine ⟨h.source,.single ..,h.regular,?_⟩
  let R := MEntry X (fun i => DSeq.core (Y i))
  let bump (e : R) : MEntry X (fun i => DSeq.single (m i) (Y i)) := ⟨e.i,e.x,()⟩
  have k := h.entries.reindex bump
  refine (k.mono (u':=Entry.param u) ?_).of_le_add ((Entry.poly u).trans (mm.poly.comp Entry.i)) ?_
  · exact ((Entry.poly u).abs.add (Entry.moderate_x u).ell).add
      ((Entry.poly u).trans ((mm.moderate ms).ell.comp Entry.i))
  · intro e
    change 0 + (label c (s e.i)).phi e.dx (m e.i) ≤
      0 + (label c (s e.i)).phi e.dx ↑(0:ℤ) + _
    simp [label]

    rw [div_le_iff₀' (budget_pos ..),mul_add,mul_div_cancel₀ _ (budget_pos ..).ne']
    refine max_le ?_ ?_
    · exact sub_le_iff_le_add'.mp ((sub_le_sub_left (mm.drop hc e.i) _).trans (le_max_left ..))
    · exact add_nonneg ((Int.cast_nonneg (mm.nonneg e.i)).trans (mm.drop hc e.i)) (le_max_right ..)

private abbrev table (X : Shore R) (r : ℝ) {x : ℝ} {m : ℤ} (e : x = m) :
    Table (.tail r x) X.spindrift (X.spindrift.B.tail m) :=
  (X.playback.bStack _).tailTable m (fun _ h => e ▸ h)

private lemma rich {X : I → Shore R} (g : Tame u X) {s} (ms : Poly u s)
    {m : I → ℤ} (mm : Moderate u fun i => m i)
    {x : I → ℝ} (e : ∀ i, x i = m i) :
    Read.Rich (weightSys _) u (fun i => (table (X i) (s i) (e i)).book Place.sizeR) :=
  (g.play.bStack ms (fun i => Scope.tail (s i) (x i))).rich_tail mm fun i => (e i).le


private lemma buoy_test {X : Shore R} (A : X.Chart) (h : q ≤ r)
    (hq : (X.X q).High a) (hr : (X.X r).High a)
    {m : ℤ} (e : -(a arch) = m)
    (f : (X.skyB.seq.tail m).mixed ⟶ X.skyE r a)
    (w : ∀ p, Read.Pairing ((table X r e).col p) (f.mat ())
      ((X.spindrift.normalized X.spindrift_regular (A.real.step h) hq hr).atE _ p.high)) :
    A.Buoy h hr m (X.skyB.tailProj m ≫ f) := by
  intro t b hb l s
  let p : Page (.tail r (-(a arch))) X.spindrift := ⟨⟨t,l⟩,b,hb,e.le.trans s⟩
  let g := X.opn hb ≫ X.skyB.tailProj m
  have val (j) : g j () = (table X r e).col p j := by
    dsimp only [g]
    rw [MatSystem.mat_comp,X.mat_opn]
    rfl
  let S := A.real.step h
  have pair : (g ≫ f) () () =
      S.read.atE t hb ≫ X.spindrift.normLift X.spindrift_regular S hq hr := by
    apply (g.hasSum f () ()).unique
    simp_rw [val]
    exact w p
  rw [Category.assoc,← Category.assoc,← Category.assoc]
  ext i j : 2
  cases i; cases j

  refine (((g ≫ f).hasSum (A.look h hr) () ()).unique (hasSum_single () ?_)).trans ?_
  · rintro ⟨⟩ k; exact (k rfl).elim
  · rw [pair]
    change (S.read.atE t hb ≫ X.spindrift.normLift X.spindrift_regular S hq hr) ≫ S.read.atE r hr = S.read.atE t hb
    rw [Category.assoc,normLift_read,Category.comp_id]


abbrev Room (X : I → Shore R) (s : I → ℝ) (b : I → Caps) :=
  ∀ i, ((X i).X (s i)).High (b i)

namespace Clear

lemma buoy {X : I → Shore R} {p : ∀ i, (X i).QPilot} (d : Clear u p)
    {q r} (mq : Poly u q) (mr : Poly u r) (h : q ≤ r)
    {a} (ma : SmallPole Place.sizeR u a) (hq : Room X q a) (hr : Room X r a)
    {m} (mm : Short u r m) (e : ∀ i, -(a i arch) = m i) :
    ∃ (c : ℝ) (b : ∀ i, (X i).skyB ⟶ (X i).skyE (r i) (a i)),
      1 ≤ c ∧ Bill u (fun i => fee c (r i)) b ∧
      ∀ i, (p i).chart.Buoy (h i) (hr i) (m i) (b i) := by
  obtain ⟨c₀,D⟩ := d.breeze.divisible
  obtain ⟨g,mg,w⟩ := lift_read D mq mr h d.flex ma hq hr e _
    (rich d.tame mr (mm.moderate mr) e)
  let c := max 1 c₀
  have hc := le_max_left 1 c₀
  have m₁ := mg.weaken (XTide.regular mr c) fun _ =>
    ⟨le_rfl,le_rfl,max_le_max le_rfl
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le)⟩
  have m₂ := (shift_row hc mr mm m₁).toMixed (fun _ _ => le_rfl)
  let f (i) : ((X i).skyB.seq.tail (m i)).mixed ⟶ (X i).skyE (r i) (a i) :=
    ⟨_,_,m₂.bound i⟩
  have mf : Bill u (fun i => fee c (r i)) f := m₂
  exact ⟨c, (fun i => (X i).skyB.tailProj (m i) ≫ f i), hc, ((Bill.tailProj d.tame.skyB m).up (moderate_fee mr c)).comp mf,
    fun i => buoy_test (X:=X i) (p i).chart (h i) (hq i) (hr i) (e i) (f i) (w i)⟩


lemma look {X : I → Shore R} {p : ∀ i, (X i).QPilot} (d : Clear u p)
    (h : q ≤ r) {b} (mb : TightPole u b) (ht : Room X (fun _ => t) b) :
    Bill u 1 fun i => (p i).chart.look h (ht i) :=
  low_bill (d.fair.service.read h mb ht).1


lemma candidate {X : I → Shore R} {p : ∀ i, (X i).QPilot} (d : Clear u p)
    (h : q ≤ r) :
    ∃ f : ∀ i, (X i).skyB ⟶ (p i).chart.skyK h,
      Flow _ _ u f ∧ ∀ i {t b} (hb : ((X i).X t).High b), r ≤ t → 0 ≤ -b arch →
        (X i).opn hb ≫ f i = (p i).chart.look h hb := by
  let a i := Finsupp.single (other arch) (max ((X i).X q).ceil ((X i).X r).ceil)
  have ma : TightPole u a :=
    .single _ ((d.fair.fleet.tight.ceil q).max (d.fair.fleet.tight.ceil r))
  have hq : Room X (fun _ => q) a := fun i => by rw [Data.High,deg_single]; exact le_max_left ..
  have hr : Room X (fun _ => r) a := fun i => by rw [Data.High,deg_single]; exact le_max_right ..
  have mm : Short u (fun _ => r) (fun _ => 0) := ⟨fun _ => le_rfl,.const ..⟩
  obtain ⟨c,b,_,mb,w⟩ := d.buoy (.const ..) (.const ..) (fun _ => h)
    (ma.small _) hq hr mm (fun i => by simp [a,other_ne arch])
  exact ⟨_,mb.flow_const.comp (d.look h ma hr).flow,
    fun i _ _ ht l s => w i ht l (by simpa using s)⟩

end Clear
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore
