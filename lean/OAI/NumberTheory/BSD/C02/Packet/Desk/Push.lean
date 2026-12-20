module

public import OAI.NumberTheory.BSD.C02.Packet.Arena
public import OAI.NumberTheory.BSD.C02.Fiscal.Config
public import OAI.NumberTheory.RankCircuits.DeskTheory.Clock

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mill.BuildDesk

open RankCircuits hiding Config
open DeskTheory
open DeskTheory.Proof

variable {O : Objects}

section

open BSD.C02.Mill.Config Filter
open scoped Topology NumberField

variable {S : Scene} {K α β : Type} [Field K]
variable {x y z : Config O S K α} {s t : ℝ}

lemma mix_site_shift {p q r : S.Site} (h : Scene.Mix t p q r) (a b : ℝ) :
    Scene.Mix t (Scene.shift a p) (Scene.shift b q) (Scene.shift ((1-t)*a+t*b) r) := by
  cases h with
  | apt A p q =>
    simp only [← Scene.Apt.site_shift]
    rw [show ((1-t) • p + t • q) + ((1-t)*a+t*b) • Scene.up _ =
      (1-t) • (p+a • Scene.up _) + t • (q+b • Scene.up _) by module]
    exact .apt ..

lemma mix_shift_same (x : Config O S K α) (t a b : ℝ) :
    Mix t (shift a x) (shift b x) (shift ((1-t)*a+t*b) x) := by
  induction x using Mill.Config.induction_on with
  | zero => simpa only [map_zero] using Mix.refl _
  | add _ _ ih ih' => simpa only [map_add] using ih.add ih'
  | record p f =>
    simp only [shift_record]
    exact .record _ (mix_site_shift (.refl ..) a b)
  | mask =>
    simp only [shift_mask]
    convert Mix.mask using 2 <;> ring
  | matrix =>
    simp only [shift_matrix]
    convert Mix.matrix using 2 <;> ring

lemma mix_shift (h : Mix t x y z) (a b : ℝ) :
    Mix t (shift a x) (shift b y) (shift ((1-t)*a+t*b) z) := by
  induction h with
  | refl x => exact mix_shift_same ..
  | add _ _ ih ih' => simpa only [map_add] using ih.add ih'
  | record _ h =>
    simp only [shift_record]
    exact .record _ (mix_site_shift h a b)
  | mask =>
    simp only [shift_mask]
    convert Mix.mask using 2
    ring
  | matrix =>
    simp only [shift_matrix]
    convert Mix.matrix using 2
    ring

lemma mix_scale (x : Config O S K α) (ht : t ∈ Set.Icc 0 1) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Mix t (scale a x) (scale b x) (scale ((1-t)*a+t*b) x) := by
  induction x using Mill.Config.induction_on with
  | zero => simpa only [map_zero] using Mix.refl _
  | add _ _ ih ih' => simpa only [map_add] using ih.add ih'
  | record p f =>
    simp only [scale_record]
    apply Mix.record
    obtain ⟨A,q,rfl⟩ := Scene.exists_site p
    rw [← A.site_smul ha, ← A.site_smul hb,
      ← A.site_smul (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ha) (mul_nonneg ht.1 hb)),
      add_smul, mul_smul, mul_smul]
    exact .apt ..
  | mask =>
    simp only [scale_mask]
    convert Mix.mask using 2 <;> ring
  | matrix =>
    simp only [scale_matrix]
    convert Mix.matrix using 2 <;> ring

/-- Compatibility of `x` with a recession direction `y` and endpoint `z`.
Typically these are matching lists of records, sensors and matrices, with sites of
corresponding records in `x` and `y` adding in some apartment to give
the site in `z`. -/
def Push (x y z : Config O S K α) : Prop :=
  ∀ t ∈ Set.Ioo (0:ℝ) 1, Mix t (scale (1-t)⁻¹ x) (scale t⁻¹ y) z

namespace Push

lemma mix (ht : t ∈ Set.Ioo 0 1) (h : Push (scale (1-t) x) (scale t y) z) :
    Mix t x y z := by
  have hp := ht.1
  have hq := sub_pos.mpr ht.2
  have m := h t ht
  simpa only [scale_scale (inv_pos.mpr hp).le hp.le,
    scale_scale (inv_pos.mpr hq).le hq.le, inv_mul_cancel₀ hp.ne', inv_mul_cancel₀ hq.ne',
    scale_one] using m

lemma add (h : Push x y z) {x' y' z' : Config O S K α} (g : Push x' y' z') :
    Push (x+x') (y+y') (z+z') :=
  fun t ht => by simpa only [map_add] using (h t ht).add (g t ht)

private lemma mean {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (u v : ℝ) :
    (1-t) * ((1-t)⁻¹ * u) + t * (t⁻¹ * v) = u + v := by
  rw [mul_inv_cancel_left₀ (sub_pos.mpr ht.2).ne', mul_inv_cancel_left₀ ht.1.ne']

lemma along (x : Config O S K α) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Push (scale s x) (scale t x) (scale (s+t) x) := by
  intro r hr
  have hp := (inv_pos.mpr hr.1).le
  have hq := (inv_pos.mpr (sub_pos.mpr hr.2)).le
  rw [scale_scale hq hs, scale_scale hp ht, ← mean hr s t]
  exact mix_scale _ ⟨hr.1.le,hr.2.le⟩ (mul_nonneg hq hs) (mul_nonneg hp ht)

lemma stationary (x : Config O S K α) : Push x (scale 0 x) x := by
  simpa using along x zero_le_one le_rfl

lemma zero : Push (0 : Config O S K α) 0 0 := by
  simpa using stationary (0 : Config O S K α)

lemma pull (h : Push x y z) (f : β → α) : Push (pull f x) (pull f y) (pull f z) :=
  fun r hr => by simpa only [pull_scale] using (h r hr).pull f

lemma prod (h : Push x y z) {x' y' z' : Config O S K β} (g : Push x' y' z') :
    Push (x.prod x') (y.prod y') (z.prod z') :=
  (h.pull _).add (g.pull _)

lemma shift (h : Push x y z) (s t : ℝ) :
    Push (shift s x) (shift t y) (shift (s+t) z) := by
  intro r hr
  rw [scale_shift, scale_shift, ← mean hr s t]
  exact mix_shift (h r hr) ..

lemma shift_left (h : Push x y z) (s : ℝ) : Push (Mill.Config.shift s x) y (Mill.Config.shift s z) := by
  simpa using h.shift s 0

lemma core (f : α → β) (s t : ℝ) :
    Push (O := O)
      (record (K := K) (S.core s) f) (record (S.core t) f) (record (S.core (s+t)) f) := by
  intro r hr
  rw [scale_record, scale_record, Scene.smul_core (inv_pos.mpr (sub_pos.mpr hr.2)).le,
    Scene.smul_core (inv_pos.mpr hr.1).le, ← mean hr s t]
  exact .record _ (.core ..)

lemma mask (b : Band) (f : α → 𝓞 K) (s t u v : ℝ) :
    Push (O := O) (mask (S := S) b f s t) (mask b f u v) (mask b f (s+u) (t+v)) := by
  intro r hr
  rw [scale_mask, scale_mask, ← mean hr s u, ← mean hr t v]
  exact .mask

end Push

variable [Finite α] [Nonempty α]

lemma fees_add (f : Fees O K) (x y : Config O S K α) : f.total (x+y) = f.total x + f.total y := by
  simp [Fees.total]
  exact add_add_add_comm ..

lemma fees_scale (f : Fees O K) (x : Config O S K α) (t : ℝ) : f.total (scale t x) = f.total x := by
  simp [Fees.total,Mill.Config.scale]

lemma fees_nonneg (f : Fees O K) (x : Config O S K α) : 0 ≤ f.total x := by
  apply add_nonneg <;> apply Multiset.sum_nonneg <;> intro r hr <;>
    obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp hr
  · exact f.nonneg ..
  · exact f.matrixFee_nonneg ..

lemma mix_fees (f : Fees O K) (h : Mix t x y z) :
    f.total x = f.total y ∧ f.total x = f.total z := by
  induction h with
  | refl => exact ⟨rfl,rfl⟩
  | add _ _ a b =>
    simp only [fees_add]
    exact ⟨congrArg₂ _ a.1 b.1,congrArg₂ _ a.2 b.2⟩
  | record => exact ⟨rfl,rfl⟩
  | mask => simp [Fees.total,mask]
  | matrix => simp [Fees.total,matrix]

lemma Push.fees (h : Push x y z) (f : Fees O K) :
    f.total x = f.total y ∧ f.total x = f.total z := by
  simpa only [fees_scale] using mix_fees f (h (1/2) ⟨by norm_num, by norm_num⟩)

variable [NumberField K] (C : Costs O S K)

lemma cost_upper (v : Flavor K) (hx : x.Valid) :
    C.cost v x ≤ C.cost .cold x + C.fees.total x := by
  have h := le_add_of_nonneg_right (a := C.cost .cold x) (fees_nonneg C.fees x)
  cases v with
  | cold => exact h
  | fin v => exact (C.fin_le hx v).trans h
  | arch σ => exact C.arch_le hx σ

lemma cost_lower (v : Flavor K) (hx : x.Valid) :
    C.cost .cold x ≤ C.cost v x + Fintype.card (Arch K) * C.fees.total x := by
  let f (σ : Arch K) := C.cost (.arch σ) x - C.cost .cold x
  have nn := fees_nonneg C.fees x
  have h (σ) : f σ ≤ C.fees.total x := sub_le_iff_le_add'.mpr (C.arch_le hx σ)
  cases v with
  | cold => exact le_add_of_nonneg_right (by positivity)
  | fin v =>
    have p : C.cost .cold x - C.cost (.fin v) x ≤ ∑ σ, f σ := by simpa [f] using C.pf hx {v}
    refine sub_le_iff_le_add'.mp (p.trans ?_)
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun σ _ => h σ))
  | arch σ =>
    have p : 0 ≤ ∑ i, f i := by simpa [f] using C.pf hx ∅
    have e := Finset.single_le_sum (f := fun i => C.fees.total x - f i)
      (fun i _ => sub_nonneg.mpr (h i)) (Finset.mem_univ σ)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e
    unfold f at e p
    linarith only [p,e,nn]

private lemma cost_ramp (v : Flavor K) (hx : x.Valid)
    (ht : 0 < t) (hh : t < 1/2) :
    (1-t) * C.cost v (scale (1-t)⁻¹ x) ≤
      (1-2*t) * C.cost v x + t * C.cost v (scale 2 x) := by
  have hp : 0 < 1-t := by linarith only [hh]
  have hq : t/(1-t) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(div_pos ht hp).le, (div_le_one hp).mpr (by linarith only [hh])⟩
  have two : (0:ℝ) ≤ 2 := by norm_num
  have m := mix_scale x hq zero_le_one two
  rw [scale_one,
    show (1 - t/(1-t))*1+t/(1-t)*2 = (1-t)⁻¹ by field_simp; ring] at m
  refine (mul_le_mul_of_nonneg_left (C.convex v hx (hx.scale two) hq m) hp.le).trans_eq ?_
  field_simp
  ring

lemma cost_push (v : Flavor K) (hx : x.Valid) (hy : y.Valid)
    (h : Push x y z) :
    C.cost v z ≤ C.cost v x + C.cost .cold y := by
  let f (t : ℝ) :=
    ((1-2*t) * C.cost v x + t * C.cost v (scale 2 x)) +
    (C.cost .cold y + t * C.fees.total y)
  have cont : Continuous f := by unfold f; fun_prop
  have tends : Tendsto f (𝓝[>] 0) (𝓝 (C.cost v x + C.cost .cold y)) := by
    rw [← show f 0 = C.cost v x + C.cost .cold y by simp [f]]
    exact (cont.tendsto 0).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto tends
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with t ht
  have hp : t < 1 := ht.2.trans (by norm_num)
  have hq := (inv_pos.mpr ht.1).le
  have xi := hx.scale (inv_pos.mpr (sub_pos.mpr hp)).le
  have yi := hy.scale hq
  refine (C.convex v xi yi ⟨ht.1.le,hp.le⟩ (h t ⟨ht.1,hp⟩)).trans ?_
  refine add_le_add (cost_ramp C v hx ht.1 ht.2) ?_
  refine (mul_le_mul_of_nonneg_left (cost_upper C v yi) ht.1.le).trans_eq ?_
  rw [C.scale hy hq, fees_scale, mul_add, mul_inv_cancel_left₀ ht.1.ne']

omit [Finite α] [Nonempty α] [NumberField K] in
lemma good_collapse (T : Config O S K α) : (scale 0 T).Good := by
  induction T using Mill.Config.induction_on <;> simp [*]

lemma cost_collapse {w : Flavor K} (hw : w.NA) (hx : x.Valid) {f : α → β} (hh : x.Holds 0 f)
    (T : Config O S K β) :
    C.cost w (x + pull f (scale 0 T)) = C.cost w x := by
  induction T using Mill.Config.induction_on generalizing x with
  | zero => simp
  | add u g ih ik =>
    rw [map_add, map_add, ← add_assoc]
    exact (ik (hx.add ((good_pull _).mpr (good_collapse u))) hh.add).trans (ih hx hh)
  | record p g =>
    rw [scale_record, Scene.zero_smul_site, pull_record]
    exact C.free _ hx (hh.comp g)
  | mask b g =>
    rw [scale_mask, zero_mul, zero_mul, pull_mask, C.mask_zero hw hx]
    exact C.free _ hx (hh.comp g)
  | matrix v g =>
    rw [scale_matrix, zero_mul, zero_mul, pull_matrix]
    exact C.collapsed hw hx _ (hh.comp g)


end

section


open BSD.C02.Mill.Config

variable {S : Scene} {K Ω Ω' α β : Type} [Field K]
variable {x y z : Config O S K Ω} {p : S.Site} {f : Ω → α}

/-- Appending records by chords. -/
inductive Amend : Config O S K Ω → Config O S K Ω → Prop where
  | chord {x : Config O S K Ω} {p q m : S.Site} {A : Type} {g : Ω → A} {t : ℝ}
      (ht : t ∈ Set.Icc 0 1) (hm : Scene.Mix t p q m)
      (hp : x.Holds p g) (hq : x.Holds q g) :
      Amend x (x + record m g)
  | refl (x : Config O S K Ω) : Amend x x
  | trans {x y z : Config O S K Ω} : Amend x y → Amend y z → Amend x z

namespace Amend

lemma add_right (h : Amend x y) (z : Config O S K Ω) : Amend (x+z) (y+z) := by
  induction h with
  | chord ht hm hp hq =>
    rw [add_right_comm _ _ z]
    exact chord ht hm hp.add hq.add
  | refl => exact refl _
  | trans _ _ a b => exact a.trans b

lemma extra (h : Amend x y) : ∃ z : Config O S K Ω, z.Good ∧ y = x + z := by
  induction h with
  | chord => exact ⟨_,good_record,rfl⟩
  | refl => exact ⟨_,good_zero,(add_zero _).symm⟩
  | trans _ _ a b =>
    obtain ⟨_,h,rfl⟩ := a
    obtain ⟨_,k,rfl⟩ := b
    exact ⟨_,h.add k,add_assoc ..⟩

lemma join (h : Amend x y) (k : Amend x z) : ∃ w, Amend y w ∧ Amend z w := by
  obtain ⟨u,_,rfl⟩ := h.extra
  obtain ⟨v,_,rfl⟩ := k.extra
  exact ⟨_,k.add_right u,(add_right_comm x u v) ▸ h.add_right v⟩

lemma pull (h : Amend x y) (a : Ω' → Ω) : Amend (pull a x) (pull a y) := by
  induction h with
  | chord ht hm hp hq =>
    rw [map_add,pull_record]
    exact chord ht hm (hp.pull _) (hq.pull _)
  | refl => exact refl _
  | trans _ _ i j => exact i.trans j

lemma shift (h : Amend x y) (d : ℝ) : Amend (shift d x) (shift d y) := by
  induction h with
  | chord ht hm hp hq =>
    rw [map_add,shift_record]
    exact chord ht (by simpa [← add_mul] using mix_site_shift hm d d) (hp.shift d) (hq.shift d)
  | refl => exact refl _
  | trans _ _ i j => exact i.trans j

end Amend

/-- Conditions sufficient to show free recovery. -/
structure ChordCompatible (P : Config O S K Ω → Prop) (c : Config O S K Ω → ℝ) : Prop where
  valid {x y : Config O S K Ω} : P x → y.Good → P (x+y)
  mono {x y : Config O S K Ω} : P x → y.Good → c x ≤ c (x+y)
  free {x : Config O S K Ω} {p : S.Site} {A : Type} {g : Ω → A} :
    P x → x.Holds p g → c (x + record p g) = c x
  convex {x y z : Config O S K Ω} {t : ℝ} :
    P x → P y → P z → t ∈ Set.Icc 0 1 → Mix t x y z → c z ≤ (1-t)*c x + t*c y

namespace ChordCompatible

variable {P : Config O S K Ω → Prop} {c : Config O S K Ω → ℝ}

lemma config [NumberField K] [Finite Ω] [Nonempty Ω] (C : Costs O S K) (v : Flavor K) :
    ChordCompatible (@Valid O S K Ω _) (C.cost v) :=
  ⟨.add,C.mono v,fun a h => C.free v a h,fun a b _ => C.convex v a b⟩

lemma step (a : ChordCompatible P c) (hx : P x) (h : Amend x y) : P y := by
  obtain ⟨_,k,rfl⟩ := h.extra
  exact a.valid hx k

lemma amend (a : ChordCompatible P c) (hx : P x) (h : Amend x y) :
    c x = c y := by
  induction h with
  | @chord x p q m A g t ht hm hp hq =>
    refine le_antisymm (a.mono hx good_record) ?_
    have k := a.convex (a.valid hx good_record) (a.valid hx good_record)
      (a.valid hx good_record) ht ((Mix.refl x).add (.record g hm))
    rwa [a.free hx hp, a.free hx hq, ← add_mul, sub_add_cancel, one_mul] at k
  | refl => rfl
  | trans h _ i j => exact (i hx).trans (j (a.step hx h))

end ChordCompatible

/-- Equivalent up to recovery. -/
def Match (x y : Config O S K Ω) : Prop := ∃ z, Amend x z ∧ Amend y z

namespace Match

lemma refl (x : Config O S K Ω) : Match x x := ⟨_,.refl _,.refl _⟩
lemma symm (h : Match x y) : Match y x := h.imp fun _ => And.symm

lemma trans (h : Match x y) (k : Match y z) : Match x z := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,c,d⟩ := k
  obtain ⟨_,i,j⟩ := b.join c
  exact ⟨_,a.trans i,d.trans j⟩

lemma add_right (h : Match x y) (z : Config O S K Ω) : Match (x+z) (y+z) := by
  obtain ⟨_,a,b⟩ := h
  exact ⟨_,a.add_right z,b.add_right z⟩

lemma add_left (h : Match x y) (z : Config O S K Ω) : Match (z+x) (z+y) := by
  simpa [add_comm _ z] using h.add_right z

lemma add (h : Match x y) {x' y' : Config O S K Ω} (k : Match x' y') :
    Match (x+x') (y+y') :=
  (h.add_right x').trans (k.add_left y)

lemma pull (h : Match x y) (a : Ω' → Ω) : Match (pull a x) (pull a y) := by
  obtain ⟨_,i,j⟩ := h
  exact ⟨_,i.pull a,j.pull a⟩

lemma shift (h : Match x y) (d : ℝ) : Match (shift d x) (shift d y) := by
  obtain ⟨_,i,j⟩ := h
  exact ⟨_,i.shift d,j.shift d⟩

lemma prod (h : Match x y) {u v : Config O S K Ω'} (k : Match u v) :
    Match (x.prod u) (y.prod v) :=
  (h.pull _).add (k.pull _)

lemma eq_of (h : Match x y) {P : Config O S K Ω → Prop} {c : Config O S K Ω → ℝ}
    (a : ChordCompatible P c) (hx : P x) (hy : P y) :
    c x = c y := by
  obtain ⟨_,i,j⟩ := h
  exact (a.amend hx i).trans (a.amend hy j).symm

lemma cost [NumberField K] [Finite Ω] [Nonempty Ω] (h : Match x y)
    (C : Costs O S K) (v : Flavor K) (hx : x.Valid) (hy : y.Valid) :
    C.cost v x = C.cost v y :=
  h.eq_of (.config C v) hx hy
end Match

/-- Recoverable reading. -/
def RD (x : Config O S K Ω) (p : S.Site) (f : Ω → α) : Prop :=
  Match x (x + record p f)

namespace RD

lemma cert (h : RD x p f) : Match x (x + record p f) := h

lemma holds (h : x.Holds p f) : RD x p f :=
  ⟨_,.chord (t := 0) ⟨le_rfl,zero_le_one⟩ (.refl ..) h h,.refl _⟩

lemma record_self : RD (O := O) (record (K := K) p f) p f := holds holds_record

lemma change_base (h : RD x p f) (k : Match x y) : RD y p f :=
  k.symm.trans (h.cert.trans (k.add_right _))

lemma mono (h : RD x p f) {g : Ω → β}
    (a : ∀ ⦃i j⦄, f i = f j → g i = g j) : RD x p g :=
  (holds (holds_record.add_left.mono a)).change_base h.cert.symm

lemma comp (h : RD x p f) (g : α → β) : RD x p (g ∘ f) :=
  h.mono fun _ _ => congrArg g

lemma add (h : RD x p f) : RD (x+y) p f := by
  unfold RD
  rw [add_right_comm]
  exact h.cert.add_right _

lemma add_left (h : RD y p f) : RD (x+y) p f :=
  add_comm y x ▸ h.add

lemma cert_two (h : RD x p f) {g : Ω → β} {q} (k : RD x q g) :
    Match x (x + record p f + record q g) :=
  h.cert.trans k.add.cert

lemma pair (h : RD x p f) {g : Ω → β} (k : RD x p g) :
    RD x p (fun i => (f i,g i)) :=
  change_base
    (holds (fun i j a => Prod.ext
      (show f i = f j from holds_record.add_left.add a)
      (show g i = g j from holds_record.add_left a)))
    (h.cert_two k).symm

lemma pull (h : RD x p f) (g : Ω' → Ω) : RD (pull g x) p (f ∘ g) := by
  simpa [RD] using h.cert.pull g

lemma shift (h : RD x p f) (d : ℝ) :
    RD (shift d x) (Scene.shift d p) f := by
  simpa [RD] using h.cert.shift d

lemma chord {t : ℝ} {q m} (ht : t ∈ Set.Icc 0 1) (hm : Scene.Mix t p q m)
    (hp : RD x p f) (hq : RD x q f) :
    RD x m f :=
  change_base
    ⟨_,.chord ht hm holds_record.add_left.add holds_record.add_left,.refl _⟩
    (hp.cert_two hq).symm

lemma between {a b d : ℝ} (ha : RD x (S.core a) f) (hb : RD x (S.core b) f)
    (hl : a ≤ d) (hr : d ≤ b) :
    RD x (S.core d) f := by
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
      ∃ (B : Type) (g : Ω → B), RD x p g ∧ g i ≠ g j) :
    RD x p f := by
  classical
  have key (s : Finset (Ω × Ω)) :
      ∃ (B : Type) (g : Ω → B), RD x p g ∧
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

end RD


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

/-- Configuration with a charge to be deducted. -/
@[ext]
structure Shot (C : Costs O S K) (Ω : Type) where
  cfg : Config O S K Ω
  q : ℝ

namespace Shot

variable {x y z : Shot C Ω} {s t : ℝ}

instance : Zero (Shot C Ω) := ⟨⟨0,0⟩⟩
instance : Add (Shot C Ω) := ⟨fun x y => ⟨x.cfg+y.cfg,x.q+y.q⟩⟩

@[simp] lemma cfg_zero : (0 : Shot C Ω).cfg = 0 := rfl
@[simp] lemma q_zero : (0 : Shot C Ω).q = 0 := rfl
@[simp] lemma cfg_add : (x+y).cfg = x.cfg + y.cfg := rfl
@[simp] lemma q_add : (x+y).q = x.q + y.q := rfl

instance : AddCommMonoid (Shot C Ω) where
  add_assoc _ _ _ := by ext1 <;> simp [add_assoc]
  zero_add _ := by ext1 <;> simp
  add_zero _ := by ext1 <;> simp
  add_comm _ _ := by ext1 <;> simp [add_comm]
  nsmul := nsmulRec

def pull (f : Ω' → Ω) : Shot C Ω →+ Shot C Ω' where
  toFun x := ⟨Mill.Config.pull f x.cfg,x.q⟩
  map_zero' := rfl
  map_add' _ _ := by ext1 <;> simp

def prod (x : Shot C Ω) (y : Shot C Ω') : Shot C (Ω × Ω') :=
  pull Prod.fst x + pull Prod.snd y

def shift (s : ℝ) : Shot C Ω →+ Shot C Ω where
  toFun x := ⟨Mill.Config.shift s x.cfg,x.q⟩
  map_zero' := rfl
  map_add' _ _ := by ext1 <;> simp

def scale (s : ℝ) : Shot C Ω →+ Shot C Ω where
  toFun x := ⟨Mill.Config.scale s x.cfg,s*x.q⟩
  map_zero' := by ext1 <;> simp
  map_add' _ _ := by ext1 <;> simp [mul_add]

variable {f : Ω' → Ω}

@[simp] lemma cfg_pull : (pull f x).cfg = Mill.Config.pull f x.cfg := rfl
@[simp] lemma q_pull : (pull f x).q = x.q := rfl

@[simp] lemma cfg_shift : (shift s x).cfg = Mill.Config.shift s x.cfg := rfl
@[simp] lemma q_shift : (shift s x).q = x.q := rfl

@[simp] lemma cfg_scale : (scale s x).cfg = Mill.Config.scale s x.cfg := rfl
@[simp] lemma q_scale : (scale s x).q = s * x.q := rfl

@[simp] lemma cfg_prod {y : Shot C Ω'} : (x.prod y).cfg = x.cfg.prod y.cfg := rfl
@[simp] lemma q_prod {y : Shot C Ω'} : (x.prod y).q = x.q + y.q := rfl

@[simp] lemma pull_id : pull id x = x := by ext1 <;> simp
@[simp] lemma shift_zero : shift 0 x = x := by ext1 <;> simp
@[simp] lemma scale_one : scale 1 x = x := by ext1 <;> simp

lemma pull_pull {g : β → Ω'} : pull g (pull f x) = pull (f ∘ g) x := by
  ext1 <;> simp [Mill.Config.pull_pull]

lemma pull_shift : pull f (shift s x) = shift s (pull f x) := by
  ext1 <;> simp [Mill.Config.pull_shift]

lemma pull_scale : pull f (scale s x) = scale s (pull f x) := by
  ext1 <;> simp [Mill.Config.pull_scale]

lemma scale_shift : scale s (shift t x) = shift (s*t) (scale s x) := by
  ext1 <;> simp [Mill.Config.scale_shift]

lemma shift_shift : shift t (shift s x) = shift (s+t) x := by
  ext1 <;> simp [Mill.Config.shift_shift]

lemma scale_scale (hs : 0 ≤ s) (ht : 0 ≤ t) : scale s (scale t x) = scale (s*t) x := by
  ext1 <;> simp [Mill.Config.scale_scale hs ht, mul_assoc]

lemma scale_prod {y : Shot C Ω'} : scale s (x.prod y) = (scale s x).prod (scale s y) := by
  simp [prod,pull_scale]

lemma shift_prod {y : Shot C Ω'} : shift s (x.prod y) = (shift s x).prod (shift s y) := by
  simp [prod,pull_shift]

/-- Lift push to charged configurations. -/
structure Adv (x y z : Shot C Ω) : Prop where
  push : Push x.cfg y.cfg z.cfg
  q : z.q = x.q + y.q

namespace Adv

lemma add (h : Adv x y z) {a b c : Shot C Ω} (h' : Adv a b c) :
    Adv (x+a) (y+b) (z+c) :=
  ⟨h.push.add h'.push, by simp only [q_add, h.q, h'.q]; abel⟩

lemma along (x : Shot C Ω) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Adv (scale s x) (scale t x) (scale (s+t) x) :=
  ⟨Push.along _ hs ht,add_mul ..⟩

lemma stationary (x : Shot C Ω) : Adv x (scale 0 x) x := by
  simpa using along x zero_le_one le_rfl

lemma zero : Adv (0 : Shot C Ω) 0 0 := ⟨Push.zero, (add_zero _).symm⟩

lemma shift (h : Adv x y z) (s t : ℝ) : Adv (shift s x) (shift t y) (shift (s+t) z) :=
  ⟨h.push.shift s t,h.q⟩

lemma shift_left (h : Adv x y z) (s : ℝ) : Adv (Shot.shift s x) y (Shot.shift s z) :=
  ⟨h.push.shift_left _,h.q⟩

lemma pull (h : Adv x y z) (f : Ω' → Ω) : Adv (pull f x) (pull f y) (pull f z) :=
  ⟨h.push.pull _,h.q⟩

lemma prod (h : Adv x y z) {a b c : Shot C Ω'} (h' : Adv a b c) :
    Adv (x.prod a) (y.prod b) (z.prod c) :=
  (h.pull _).add (h'.pull _)

end Adv

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

def bill (x : Shot C Ω) (v : Flavor K) : ℝ :=
  C.cost v x.cfg - x.q

variable (v : Flavor K)

lemma pull_bill (hx : x.cfg.Valid) (e : Ω' ≃ Ω) :
    (pull e x).bill v = x.bill v := by
  simp [bill, C.pull _ hx]

lemma shift_bill (hx : x.cfg.Valid) (s : ℝ) :
    (shift s x).bill v = x.bill v := by
  simp [bill, C.shift _ hx]

lemma scale_bill (hx : x.cfg.Valid) (hs : 0 ≤ s) :
    (scale s x).bill .cold = s * x.bill .cold := by
  simp [bill, C.scale hx hs, mul_sub]

lemma prod_bill (hx : x.cfg.Valid) {y : Shot C Ω'} (hy : y.cfg.Valid) :
    (x.prod y).bill v = x.bill v + y.bill v := by
  simp [bill, C.prod _ hx hy]
  abel

lemma Adv.bill (h : Adv x y z) (hx : x.cfg.Valid) (hy : y.cfg.Valid) :
    z.bill v ≤ x.bill v + y.bill .cold := by
  rw [Shot.bill, Shot.bill, Shot.bill, h.q, sub_add_sub_comm]
  exact sub_le_sub_right (cost_push C v hx hy h.push) _

lemma upper (hx : x.cfg.Valid) :
    x.bill v ≤ x.bill .cold + C.fees.total x.cfg := by
  rw [bill,bill, sub_add_eq_add_sub]
  exact sub_le_sub_right (cost_upper C v hx) _

lemma lower (hx : x.cfg.Valid) :
    x.bill .cold ≤ x.bill v + Fintype.card (Arch K) * C.fees.total x.cfg := by
  rw [bill,bill, sub_add_eq_add_sub]
  exact sub_le_sub_right (cost_lower C v hx) _

end Shot


end

end OAI.NumberTheory.BSD.C02.Mill.BuildDesk
