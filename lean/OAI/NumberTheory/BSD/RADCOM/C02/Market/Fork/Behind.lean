module

public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.ReelProduct

@[expose] public section
noncomputable section

/-! ## Source: RC DeskTheory.Recover -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg

variable {S : Scene} {K Ω Ω' α β : Type} [Field K]
variable {x y z : XCfg S K Ω} {p : S.Site} {f : Ω → α}

/-- Appending records by chords. -/
inductive XAmend : XCfg S K Ω → XCfg S K Ω → Prop where
  | chord {x : XCfg S K Ω} {p q m : S.Site} {A : Type} {g : Ω → A} {t : ℝ}
      (ht : t ∈ Set.Icc 0 1) (hm : Scene.Mix t p q m)
      (hp : x.Holds p g) (hq : x.Holds q g) :
      XAmend x (x + record m g)
  | refl (x : XCfg S K Ω) : XAmend x x
  | trans {x y z : XCfg S K Ω} : XAmend x y → XAmend y z → XAmend x z

namespace XAmend

lemma add_right (h : XAmend x y) (z : XCfg S K Ω) : XAmend (x+z) (y+z) := by
  induction h with
  | chord ht hm hp hq =>
    rw [add_right_comm _ _ z]
    exact chord ht hm hp.add hq.add
  | refl => exact refl _
  | trans _ _ a b => exact a.trans b

lemma extra (h : XAmend x y) : ∃ z : XCfg S K Ω, z.Good ∧ y = x + z := by
  induction h with
  | chord => exact ⟨_,good_record,rfl⟩
  | refl => exact ⟨_,good_zero,(add_zero _).symm⟩
  | trans _ _ a b =>
    obtain ⟨_,h,rfl⟩ := a
    obtain ⟨_,k,rfl⟩ := b
    exact ⟨_,h.add k,add_assoc ..⟩

lemma join (h : XAmend x y) (k : XAmend x z) : ∃ w, XAmend y w ∧ XAmend z w := by
  obtain ⟨u,_,rfl⟩ := h.extra
  obtain ⟨v,_,rfl⟩ := k.extra
  exact ⟨_,k.add_right u,(add_right_comm x u v) ▸ h.add_right v⟩

lemma pull (h : XAmend x y) (a : Ω' → Ω) : XAmend (pull a x) (pull a y) := by
  induction h with
  | chord ht hm hp hq =>
    rw [map_add,pull_record]
    exact chord ht hm (hp.pull _) (hq.pull _)
  | refl => exact refl _
  | trans _ _ i j => exact i.trans j

lemma shift (h : XAmend x y) (d : ℝ) : XAmend (shift d x) (shift d y) := by
  induction h with
  | chord ht hm hp hq =>
    rw [map_add,shift_record]
    exact chord ht (by simpa [← add_mul] using mix_site_shift hm d d) (hp.shift d) (hq.shift d)
  | refl => exact refl _
  | trans _ _ i j => exact i.trans j

end XAmend

/-- Conditions sufficient to show free recovery. -/
structure XChordCompatible (P : XCfg S K Ω → Prop) (c : XCfg S K Ω → ℝ) : Prop where
  valid {x y : XCfg S K Ω} : P x → y.Good → P (x+y)
  mono {x y : XCfg S K Ω} : P x → y.Good → c x ≤ c (x+y)
  free {x : XCfg S K Ω} {p : S.Site} {A : Type} {g : Ω → A} :
    P x → x.Holds p g → c (x + record p g) = c x
  convex {x y z : XCfg S K Ω} {t : ℝ} :
    P x → P y → P z → t ∈ Set.Icc 0 1 → Mix t x y z → c z ≤ (1-t)*c x + t*c y

namespace XChordCompatible

variable {P : XCfg S K Ω → Prop} {c : XCfg S K Ω → ℝ}

lemma config [NumberField K] [Finite Ω] [Nonempty Ω] (C : Costs S K) (v : Flavor K) :
    XChordCompatible (@Valid S K Ω _) (C.cost v) :=
  ⟨.add,C.mono v,fun a h => C.free v a h,fun a b _ => C.convex v a b⟩

lemma step (a : XChordCompatible P c) (hx : P x) (h : XAmend x y) : P y := by
  obtain ⟨_,k,rfl⟩ := h.extra
  exact a.valid hx k

lemma amend (a : XChordCompatible P c) (hx : P x) (h : XAmend x y) :
    c x = c y := by
  induction h with
  | @chord x p q m A g t ht hm hp hq =>
    refine le_antisymm (a.mono hx good_record) ?_
    have k := a.convex (a.valid hx good_record) (a.valid hx good_record)
      (a.valid hx good_record) ht ((Mix.refl x).add (.record g hm))
    rwa [a.free hx hp, a.free hx hq, ← add_mul, sub_add_cancel, one_mul] at k
  | refl => rfl
  | trans h _ i j => exact (i hx).trans (j (a.step hx h))

end XChordCompatible

/-- Equivalent up to recovery. -/
def XMatch (x y : XCfg S K Ω) : Prop := ∃ z, XAmend x z ∧ XAmend y z

namespace XMatch

lemma refl (x : XCfg S K Ω) : XMatch x x := ⟨_,.refl _,.refl _⟩
lemma symm (h : XMatch x y) : XMatch y x := h.imp fun _ => And.symm

lemma trans (h : XMatch x y) (k : XMatch y z) : XMatch x z := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,c,d⟩ := k
  obtain ⟨_,i,j⟩ := b.join c
  exact ⟨_,a.trans i,d.trans j⟩

lemma add_right (h : XMatch x y) (z : XCfg S K Ω) : XMatch (x+z) (y+z) := by
  obtain ⟨_,a,b⟩ := h
  exact ⟨_,a.add_right z,b.add_right z⟩

lemma add_left (h : XMatch x y) (z : XCfg S K Ω) : XMatch (z+x) (z+y) := by
  simpa [add_comm _ z] using h.add_right z

lemma add (h : XMatch x y) {x' y' : XCfg S K Ω} (k : XMatch x' y') :
    XMatch (x+x') (y+y') :=
  (h.add_right x').trans (k.add_left y)

lemma pull (h : XMatch x y) (a : Ω' → Ω) : XMatch (pull a x) (pull a y) := by
  obtain ⟨_,i,j⟩ := h
  exact ⟨_,i.pull a,j.pull a⟩

lemma shift (h : XMatch x y) (d : ℝ) : XMatch (shift d x) (shift d y) := by
  obtain ⟨_,i,j⟩ := h
  exact ⟨_,i.shift d,j.shift d⟩

lemma prod (h : XMatch x y) {u v : XCfg S K Ω'} (k : XMatch u v) :
    XMatch (x.prod u) (y.prod v) :=
  (h.pull _).add (k.pull _)

lemma eq_of (h : XMatch x y) {P : XCfg S K Ω → Prop} {c : XCfg S K Ω → ℝ}
    (a : XChordCompatible P c) (hx : P x) (hy : P y) :
    c x = c y := by
  obtain ⟨_,i,j⟩ := h
  exact (a.amend hx i).trans (a.amend hy j).symm

lemma cost [NumberField K] [Finite Ω] [Nonempty Ω] (h : XMatch x y)
    (C : Costs S K) (v : Flavor K) (hx : x.Valid) (hy : y.Valid) :
    C.cost v x = C.cost v y :=
  h.eq_of (.config C v) hx hy
end XMatch

/-- Recoverable reading. -/
def XRD (x : XCfg S K Ω) (p : S.Site) (f : Ω → α) : Prop :=
  XMatch x (x + record p f)

namespace XRD

lemma cert (h : XRD x p f) : XMatch x (x + record p f) := h

lemma holds (h : x.Holds p f) : XRD x p f :=
  ⟨_,.chord (t := 0) ⟨le_rfl,zero_le_one⟩ (.refl ..) h h,.refl _⟩

lemma record_self : XRD (record (K := K) p f) p f := holds holds_record

lemma change_base (h : XRD x p f) (k : XMatch x y) : XRD y p f :=
  k.symm.trans (h.cert.trans (k.add_right _))

lemma mono (h : XRD x p f) {g : Ω → β}
    (a : ∀ ⦃i j⦄, f i = f j → g i = g j) : XRD x p g :=
  (holds (holds_record.add_left.mono a)).change_base h.cert.symm

lemma comp (h : XRD x p f) (g : α → β) : XRD x p (g ∘ f) :=
  h.mono fun _ _ => congrArg g

lemma add (h : XRD x p f) : XRD (x+y) p f := by
  unfold XRD
  rw [add_right_comm]
  exact h.cert.add_right _

lemma add_left (h : XRD y p f) : XRD (x+y) p f :=
  add_comm y x ▸ h.add

lemma cert_two (h : XRD x p f) {g : Ω → β} {q} (k : XRD x q g) :
    XMatch x (x + record p f + record q g) :=
  h.cert.trans k.add.cert

lemma pair (h : XRD x p f) {g : Ω → β} (k : XRD x p g) :
    XRD x p (fun i => (f i,g i)) :=
  change_base
    (holds (fun i j a => Prod.ext
      (show f i = f j from holds_record.add_left.add a)
      (show g i = g j from holds_record.add_left a)))
    (h.cert_two k).symm

lemma pull (h : XRD x p f) (g : Ω' → Ω) : XRD (pull g x) p (f ∘ g) := by
  simpa [XRD] using h.cert.pull g

lemma shift (h : XRD x p f) (d : ℝ) :
    XRD (shift d x) (Scene.shift d p) f := by
  simpa [XRD] using h.cert.shift d

lemma chord {t : ℝ} {q m} (ht : t ∈ Set.Icc 0 1) (hm : Scene.Mix t p q m)
    (hp : XRD x p f) (hq : XRD x q f) :
    XRD x m f :=
  change_base
    ⟨_,.chord ht hm holds_record.add_left.add holds_record.add_left,.refl _⟩
    (hp.cert_two hq).symm

lemma between {a b d : ℝ} (ha : XRD x (S.core a) f) (hb : XRD x (S.core b) f)
    (hl : a ≤ d) (hr : d ≤ b) :
    XRD x (S.core d) f := by
  rcases (hl.trans hr).eq_or_lt with e|h
  · rw [← le_antisymm hl (hr.trans e.ge)]
    exact ha
  have hp := sub_pos.mpr h
  have ht : (d-a)/(b-a) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hl) hp.le, (div_le_one hp).mpr (sub_le_sub_right hr _)⟩
  rw [show d = (1-(d-a)/(b-a))*a+(d-a)/(b-a)*b by field_simp; ring]
  exact chord ht (.core ..) ha hb

lemma separated [Finite Ω]
    (h : ∀ i j, f i ≠ f j →
      ∃ (B : Type) (g : Ω → B), XRD x p g ∧ g i ≠ g j) :
    XRD x p f := by
  classical
  have key (s : Finset (Ω × Ω)) :
      ∃ (B : Type) (g : Ω → B), XRD x p g ∧
        ∀ i j, (i,j) ∈ s → g i = g j → f i = f j := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨Unit,fun _ => (),holds (fun _ _ _ => rfl), by simp⟩
    | @insert k s _ ih =>
      obtain ⟨i,j⟩ := k
      obtain ⟨_,g,hg,d⟩ := ih
      by_cases a : f i = f j
      · refine ⟨_,g,hg,?_⟩
        simp only [Finset.mem_insert,Prod.mk.injEq]
        rintro r t (⟨rfl,rfl⟩|h')
        · exact fun _ => a
        · exact d r t h'
      · obtain ⟨_,b,hb,c⟩ := h i j a
        refine ⟨_,_,hg.pair hb,?_⟩
        simp only [Finset.mem_insert,Prod.mk.injEq]
        rintro r t (⟨rfl,rfl⟩|h') e
        · exact (c e.2).elim
        · exact d r t h' e.1
  let := Fintype.ofFinite Ω
  obtain ⟨_,_,hg,d⟩ := key Finset.univ
  exact hg.mono fun i j => d i j (Finset.mem_univ _)

end XRD

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Attach -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace XReel

/-- Install one more (slowest) scale. -/
def install (x : XReel C Ω α) (D : ℝ → XShot C α) : XReel C Ω α where
  shot s := x.shot s.rest + XShot.pull x.port (D s.now)
  port := x.port

variable {x y z : XReel C Ω α} {D : ℝ → XShot C α} {s : Clock}

@[simp] lemma install_shot :
    (x.install D).shot s = x.shot s.rest + XShot.pull x.port (D s.now) := rfl
@[simp] lemma install_port : (x.install D).port = x.port := rfl

lemma Ported.install (hx : x.Ported) (D : ℝ → XShot C α) : (x.install D).Ported :=
  fun s hs => (hx ((s.parts_nonneg).mp hs).2).add

lemma Joined.install (j : Joined x y z) {E F : ℝ → XShot C α}
    (h : ∀ a b, 0 ≤ a → 0 ≤ b → (D a).Adv (E b) (F (a+b))) :
    Joined (x.install D) (y.install E) (z.install F) := by
  refine ⟨j.left,j.right,?_⟩
  intro s t hs ht
  rw [parts_nonneg] at hs ht
  simp only [install_shot,now_add,rest_add,j.left,j.right]
  exact (j.adv hs.2 ht.2).add ((h _ _ hs.1 ht.1).pull _)

lemma Scaled.install {r : ℝ} (j : Scaled x y r) {E : ℝ → XShot C α}
    (h : ∀ a, 0 ≤ a → E (r*a) = XShot.scale r (D a)) :
    Scaled (x.install D) (y.install E) r := by
  refine ⟨j.port,?_⟩
  intro s hs
  rw [parts_nonneg] at hs
  rw [install_shot,install_shot,now_smul,rest_smul,j.port,j.eq hs.2,
    h _ hs.1, XShot.pull_scale,map_add]

variable [Finite Ω] [Nonempty Ω]

lemma install_bill (v : Flavor K) (T : XCfg S K α) :
    ((x.install D).trial T s).bill v =
      (x.trial ((D s.now).cfg + T) s.rest).bill v - (D s.now).q := by
  simp [XShot.bill,add_assoc,sub_add_eq_sub_sub]

lemma Roll.install_pulse (hx : x.Roll)
    (hg : ∀ t, 0 ≤ t → (D t).cfg.Good)
    (hd : ∀ᶠ t in atTop, x.price .cold (D t).cfg = (D t).q) :
    (x.install D).Pulse where
  light := .step fun t => hx.light.map (fun u => u + XShot.pull x.port (D t))
  valid := by
    intro s hs
    rw [parts_nonneg] at hs
    exact (hx.valid hs.2).add ((good_pull _).mpr (hg _ hs.1))
  capture a := by
    refine tendsto_cons (g := fun _ => 0) ?_ tendsto_const_nhds
    apply Eventually.filter_mono slow_le
    have h := (tendsto_atTop_add_const_right atTop (-a.now) tendsto_id).eventually hd
    simp only [id_eq, ← sub_eq_add_neg] at h
    filter_upwards [h,eventually_ge_atTop a.now] with t ht tt
    have m := hx.tendsto_sub .cold (hg _ (sub_nonneg.mpr tt)) a.rest
    rw [ht] at m
    have n := m.sub_const (D (t-a.now)).q
    rw [sub_self] at n
    exact n.congr (fun s => by
      rw [← trial_zero (x := x.install D), install_bill, add_zero,
        now_sub,rest_sub,now_cons,rest_cons])

def tariff (x : XReel C Ω α) (T : XCfg S K α) : XShot C α :=
  ⟨T,x.price .cold T⟩

/-- Attach a test and pay its asymptotic cold price. -/
def attach (x : XReel C Ω α) (T : XCfg S K α) : XReel C Ω α :=
  x.install (fun t => XShot.scale t (x.tariff T))

variable {T U : XCfg S K α}

lemma attach_shot :
    (x.attach T).shot s =
      x.shot s.rest + XShot.pull x.port (XShot.scale s.now (x.tariff T)) := rfl

@[simp] lemma attach_cfg :
    ((x.attach T).shot s).cfg =
      (x.shot s.rest).cfg + pull x.port (scale s.now T) := rfl

@[simp] lemma attach_q :
    ((x.attach T).shot s).q = (x.shot s.rest).q + s.now * x.price .cold T := rfl

@[simp] lemma attach_port : (x.attach T).port = x.port := rfl

lemma Stock.attach (hx : x.Stock) (hT : T.Good) : (x.attach T).Stock where
  toPulse := hx.roll.install_pulse (fun _ ht => hT.scale ht)
    ((eventually_ge_atTop 0).mono fun _ ht => hx.scale hT ht)
  onto := hx.onto
  ported := hx.ported.install _
  joined := hx.joined.install fun _ _ ha hb => XShot.Adv.along _ ha hb
  hom := fun _ hr _ hs =>
    ((hx.hom.scaled hr).install (D := fun t => XShot.scale t (x.tariff T))
      (fun _ ht => (XShot.scale_scale hr ht).symm)).eq hs

lemma attach_bill (v : Flavor K) (T U : XCfg S K α) (t : ℝ) (s : Clock) :
    ((x.attach T).trial U (cons t s)).bill v =
      (x.trial (scale t T + U) s).bill v - t * x.price .cold T :=
  install_bill ..

namespace Stock

lemma attach_upper (hx : x.Stock) (v : Flavor K) (hT : T.Good) (hU : U.Good)
    {t : ℝ} (ht : 0 ≤ t) :
    (x.attach T).price v U ≤
      x.price v (XCfg.scale t T + U) - t * x.price .cold T := by
  apply ge_of_tendsto ((hx.roll.tendsto v ((hT.scale ht).add hU)).sub_const _)
  filter_upwards [eventually_ge 0] with s hs
  rw [← attach_bill]
  exact (hx.attach hT).roll.price_le v hU ((parts_nonneg _).mpr ⟨ht,hs⟩)

lemma attach_tendsto (hx : x.Stock) (v : Flavor K) (hT : T.Good) (hU : U.Good) :
    Tendsto (fun t => x.price v (XCfg.scale t T + U) - t * x.price .cold T)
      atTop (𝓝 ((x.attach T).price v U)) := by
  refine tendsto_order.mpr ⟨fun b hb => (eventually_ge_atTop 0).mono fun _ ht =>
    hb.trans_le (hx.attach_upper v hT hU ht), fun b hb => ?_⟩
  obtain ⟨s,hs,hs'⟩ := ((eventually_ge 0).and
    (((hx.attach hT).roll.tendsto v hU).eventually (gt_mem_nhds hb))).exists
  rw [parts_nonneg] at hs
  rw [← cons_eta s,attach_bill] at hs'
  have g := (hT.scale hs.1).add hU
  have a := (sub_le_sub_right (hx.roll.price_le v g hs.2) _).trans_lt hs'
  filter_upwards [eventually_ge_atTop s.now] with t ht
  have hp := sub_nonneg.mpr ht
  have k := hx.price_push v g ((hT.scale hp).add (good_collapseX U))
    ((XPush.along T hs.1 hp).add (XPush.stationary U))
  rw [add_sub_cancel, hx.roll.collapse hx.ported (hT.scale hp), hx.scale hT hp, sub_mul] at k
  linarith only [a,k]

lemma attach_base (hx : x.Stock) (v : Flavor K) (hT : T.Good) :
    (x.attach T).price v 0 ≤ x.price v T - x.price .cold T := by
  simpa using hx.attach_upper v hT good_zero zero_le_one

end Stock
end XReel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Rebase -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace XReel

def rebase (x : XReel C Ω α) (f : α → β) (d : Clock → ℝ) : XReel C Ω β where
  shot s := XShot.shift (d s) (x.shot s)
  port := f ∘ x.port

variable {x y z : XReel C Ω α} {f : α → β} {d : Clock → ℝ} {s : Clock}

@[simp] lemma rebase_shot :
    (x.rebase f d).shot s = XShot.shift (d s) (x.shot s) := rfl
@[simp] lemma rebase_port : (x.rebase f d).port = f ∘ x.port := rfl

lemma Joined.rebase (j : Joined x y z) (f : α → β) {d e g : Clock → ℝ}
    (h : ∀ s t, g (s+t) = d s + e t) :
    Joined (x.rebase f d) (y.rebase f e) (z.rebase f g) :=
  ⟨by simp [j.left],by simp [j.right],fun hs ht => by
    simp only [rebase_shot,h]; exact (j.adv hs ht).shift ..⟩

lemma Scaled.rebase {r : ℝ} (j : Scaled x y r) (f : α → β) {d e : Clock → ℝ}
    (h : ∀ s, e (r • s) = r * d s) :
    Scaled (x.rebase f d) (y.rebase f e) r :=
  ⟨by simp [j.port],fun hs => by rw [rebase_shot,rebase_shot,h,j.eq hs,XShot.scale_shift]⟩

def placeAt (x : XReel C Ω α) (t : ℝ) : XReel C Ω α := x.rebase id (fun _ => t)

variable {a b : ℝ}

@[simp] lemma placeAt_shot : (x.placeAt a).shot s = XShot.shift a (x.shot s) := rfl
@[simp] lemma placeAt_port : (x.placeAt a).port = x.port := rfl

@[simp] lemma placeAt_zero : x.placeAt 0 = x :=
  XReel.ext (funext fun _ => XShot.shift_zero) rfl

lemma placeAt_placeAt : (x.placeAt a).placeAt b = x.placeAt (a+b) :=
  XReel.ext (funext fun _ => XShot.shift_shift) rfl

lemma placeAt_prod {y : XReel C Ω' β} :
    (x.prod y).placeAt a = (x.placeAt a).prod (y.placeAt a) :=
  XReel.ext (funext fun _ => XShot.shift_prod) rfl

lemma Joined.placeAt (j : Joined x y z) (a b : ℝ) :
    Joined (x.placeAt a) (y.placeAt b) (z.placeAt (a+b)) :=
  j.rebase id fun _ _ => rfl

lemma Scaled.placeAt {r : ℝ} (j : Scaled x y r) (a : ℝ) :
    Scaled (x.placeAt a) (y.placeAt (r*a)) r :=
  j.rebase id fun _ => rfl

lemma Iso.placeAt {y : XReel C Ω' β} {e E} (h : x.Iso y e E) (a : ℝ) :
    (x.placeAt a).Iso (y.placeAt a) e E :=
  ⟨fun _ => by rw [placeAt_shot,placeAt_shot,h.shot,XShot.pull_shift],h.port⟩

lemma placeAt_trial {T : XCfg S K α} :
    (x.placeAt a).trial (shift a T) s = XShot.shift a (x.trial T s) := by
  ext1
  · simp [pull_shift]
  · rfl

variable [Finite Ω] [Nonempty Ω]

lemma Pulse.rebase (hx : x.Pulse) (f : α → β) (hd : Light d) :
    (x.rebase f d).Pulse where
  light := hd.combine hx.light (fun t u => XShot.shift t u)
  valid hs := (valid_shift _).mpr (hx.valid hs)
  capture a := by
    refine (hx.capture a).congr' ?_
    filter_upwards [eventually_ge a] with s hs
    exact (XShot.shift_bill _ (hx.valid (sub_nonneg.mpr hs)) _).symm

lemma Stock.rebase (hx : x.Stock) (hf : Function.Surjective f)
    (hd : Light d) (hp : (x.rebase f d).Ported)
    (ha : ∀ s t, d (s+t) = d s + d t)
    (hh : ∀ (r : ℝ) s, d (r • s) = r * d s) :
    (x.rebase f d).Stock :=
  ⟨hx.toPulse.rebase _ hd,hf.comp hx.onto,hp,hx.joined.rebase _ ha,
    fun r hr _ hs => ((hx.hom.scaled hr).rebase f (hh r)).eq hs⟩

lemma Roll.rebase_base (hx : x.Roll) (hy : (x.rebase f d).Roll) (v : Flavor K) :
    (x.rebase f d).price v 0 = x.price v 0 := by
  apply tendsto_nhds_unique (hy.tendsto_base v)
  refine (hx.tendsto_base v).congr' ?_
  exact (eventually_ge 0).mono fun _ hs => (XShot.shift_bill _ (hx.valid hs) _).symm

lemma Pulse.placeAt (hx : x.Pulse) (a : ℝ) : (x.placeAt a).Pulse :=
  hx.rebase _ (.const _)

lemma Reaches.placeAt (h : x.Reaches z) (a : ℝ) :
    (x.placeAt a).Reaches (z.placeAt a) := by
  obtain ⟨y,hp,ho,j⟩ := h
  exact ⟨y,hp,ho,by simpa using j.placeAt a 0⟩

lemma Roll.placeAt (hx : x.Roll) (a : ℝ) : (x.placeAt a).Roll :=
  ⟨hx.toPulse.placeAt _,hx.reaches.placeAt _⟩

lemma Roll.placeAt_price (hx : x.Roll) (a : ℝ) (v : Flavor K)
    {T : XCfg S K α} (hT : T.Good) :
    (x.placeAt a).price v (shift a T) = x.price v T := by
  apply tendsto_nhds_unique ((hx.placeAt a).tendsto v ((good_shift _).mpr hT))
  refine (hx.tendsto v hT).congr' ?_
  filter_upwards [eventually_ge 0] with s hs
  rw [placeAt_trial,XShot.shift_bill _ (hx.trial_valid hT hs)]

lemma Roll.placeAt_base (hx : x.Roll) (a : ℝ) (v : Flavor K) :
    (x.placeAt a).price v 0 = x.price v 0 := by
  simpa using hx.placeAt_price a v good_zero

end XReel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Behind -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace XReel

/-- This bit of the port can be recovered arbitrarily far behind. The
record may be different for each bit. -/
def Trail (x : XReel C Ω α) (f : α → Bool) :=
  ∀ a : ℝ, ∀ᶠ s in horizon, ∃ d ≤ a, (x.shot s).cfg.Holds (S.core d) (f ∘ x.port)

/-- The bits recovered behind separate the alphabet. -/
def Behind (x : XReel C Ω α) :=
  ∀ ⦃i j : α⦄, i ≠ j → ∃ f : α → Bool, x.Trail f ∧ f i ≠ f j

variable {x : XReel C Ω α} {y : XReel C Ω' β}

lemma Iso.trail {e E} (h : x.Iso y e E) {f : β → Bool} (hy : y.Trail f) :
    x.Trail (f ∘ e) := by
  intro a
  filter_upwards [hy a] with s hs
  obtain ⟨d,hd,u⟩ := hs
  refine ⟨d,hd,?_⟩
  rw [h.shot,Function.comp_assoc,h.port]
  exact u.pull E

lemma Iso.behind {e E} (h : x.Iso y e E) (hy : y.Behind) : x.Behind := by
  intro i j hij
  obtain ⟨f,t,n⟩ := hy (e.injective.ne hij)
  exact ⟨_,h.trail t,n⟩

lemma Trail.prod_fst {f} (t : x.Trail f) :
    (x.prod y).Trail (f ∘ Prod.fst) := by
  intro a
  filter_upwards [t a] with s hs
  obtain ⟨d,hd,u⟩ := hs
  exact ⟨d,hd,(u.pull Prod.fst).add⟩

lemma Trail.prod_snd {f} (t : y.Trail f) :
    (x.prod y).Trail (f ∘ Prod.snd) :=
  (prod_comm_iso ..).trail t.prod_fst

lemma Behind.prod (hx : x.Behind) (hy : y.Behind) :
    (x.prod y).Behind := by
  intro i j hij
  by_cases h : i.1 = j.1
  · obtain ⟨_,t,n⟩ := hy (show i.2 ≠ j.2 from fun e => hij (Prod.ext h e))
    exact ⟨_,t.prod_snd,n⟩
  · obtain ⟨_,t,n⟩ := hx h
    exact ⟨_,t.prod_fst,n⟩

lemma behind_unit : (unit C).Behind :=
  fun _ _ h => (h (Subsingleton.elim ..)).elim

lemma Trail.install {f} (t : x.Trail f) (D : ℝ → XShot C α) :
    (x.install D).Trail f := by
  intro a
  filter_upwards [rest_tendsto.eventually (t a)] with s hs
  obtain ⟨d,hd,u⟩ := hs
  exact ⟨d,hd,u.add⟩

lemma Behind.install (h : x.Behind) (D : ℝ → XShot C α) :
    (x.install D).Behind := by
  intro i j hij
  obtain ⟨_,t,n⟩ := h hij
  exact ⟨_,t.install D,n⟩

lemma Trail.placeAt {f} (t : x.Trail f) (b : ℝ) : (x.placeAt b).Trail f := by
  intro a
  filter_upwards [t (a-b)] with s hs
  obtain ⟨d,hd,u⟩ := hs
  exact ⟨d+b,le_sub_iff_add_le.mp hd,u.shift b⟩

lemma Behind.placeAt (h : x.Behind) (b : ℝ) : (x.placeAt b).Behind := by
  intro i j hij
  obtain ⟨_,t,n⟩ := h hij
  exact ⟨_,t.placeAt b,n⟩

lemma behind_of_full
    (h : ∀ a : ℝ, ∀ᶠ s in horizon, ∃ d ≤ a,
      (x.shot s).cfg.Holds (S.core d) x.port) :
    x.Behind := by
  classical
  intro i j hij
  refine ⟨fun u => decide (u = j),fun a => ?_,by simp [hij]⟩
  filter_upwards [h a] with s hs
  obtain ⟨d,hd,u⟩ := hs
  exact ⟨d,hd,u.comp _⟩

lemma Trail.recover {f} (t : x.Trail f) (hp : x.Ported) {a : ℝ} (ha : a ≤ 0) :
    ∀ᶠ s in horizon, XRD (x.shot s).cfg (S.core a) (f ∘ x.port) := by
  filter_upwards [t a,eventually_ge 0] with s hs s0
  obtain ⟨_,hl,u⟩ := hs
  exact (XRD.holds u).between (XRD.holds ((hp s0).comp f)) hl ha

lemma Behind.recover [Finite Ω] (h : x.Behind) (hp : x.Ported)
    {a : ℝ} (ha : a ≤ 0) :
    ∀ᶠ s in horizon, XRD (x.shot s).cfg (S.core a) x.port := by
  have g : ∀ᶠ s in horizon, ∀ i j, x.port i ≠ x.port j →
      ∃ (B : Type) (f : Ω → B), XRD (x.shot s).cfg (S.core a) f ∧ f i ≠ f j := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases e : x.port i = x.port j
    · exact Eventually.of_forall fun _ k => (k e).elim
    obtain ⟨_,t,n⟩ := h e
    exact (t.recover hp ha).mono fun _ r _ => ⟨_,_,r,n⟩
  exact g.mono fun _ => XRD.separated

end XReel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
