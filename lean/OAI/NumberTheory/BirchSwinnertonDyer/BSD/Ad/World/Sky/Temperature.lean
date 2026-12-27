module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Gates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad




open CAT Info Set Function
namespace World.Sky
variable {S : World} {X Y Z : Type}
  [Finite X] [Finite Y] [Finite Z] {l u : ℝ}

section
variable [Nonempty X] [Nonempty Y] [Nonempty Z] {A B : Type}
variable {x : S.Sky X} {f : X → A}

/-- Control any coarser statistic. -/
theorem Supplies.mono (h : x.Supplies f u) {g : X → B} (d : Determines f g) :
    x.Supplies g u := by
  have e a : g (invFun f (f a)) = g a := d (invFun_eq ⟨_,rfl⟩)
  intro V _ _ k
  simpa only [e] using h (fun a => k (g (invFun f a)))

theorem supplies_ten_left (y : S.Sky Y) :
    (x ⊗ₛ y).Supplies (fun a => f a.1) u ↔ x.Supplies f u := by
  unfold Supplies
  refine forall_congr' fun V => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun g => ?_
  exact quiet_strip (((Equiv.prodAssoc ..).trans ((Equiv.refl _).prodCongr
    (Equiv.prodComm ..))).trans (Equiv.prodAssoc ..).symm) y
    (by dance; intros; rfl) (fun _ => rfl)

theorem supplies_ten_right (y : S.Sky Y) :
    (y ⊗ₛ x).Supplies (fun a => f a.2) u ↔ x.Supplies f u := by
  unfold Supplies
  refine forall_congr' fun V => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun g => ?_
  exact quiet_strip ((Equiv.prodAssoc ..).trans (Equiv.prodComm ..)) y
    (by dance; intros; rfl) (fun _ => rfl)

theorem supplies_perm (e : X ≃ Y) (g : Y → A) :
    (e ◂ₛ x).Supplies g u ↔ x.Supplies (fun a => g (e a)) u := by
  unfold Supplies
  refine forall_congr' fun V => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  symm
  exact quiet_rewire (e.prodCongr (Equiv.refl _)) (by dance; intros; rfl) (fun _ => rfl)

theorem supplies_shift (t : ℝ) :
    (x.shift t).Supplies f (u+t) ↔ x.Supplies f u := by
  unfold Supplies
  refine forall_congr' fun V => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [add_comm u, ← shift_beacon, ← shift_ten]
  exact quiet_shift _

theorem Lower.supplies (h : x.Lower l) (f : X → A) : x.Supplies f l :=
  Supplies.mono h (fun _ _ => congrArg f)

theorem lower_beacon (h : l ≤ u) : (S.beacon X u).Lower l := by
  intro V _ _ g
  rw [← S.read_fst X V h]
  exact quiet_read _ h (fun _ _ => Iff.rfl)

theorem lower_perm (e : X ≃ Y) : (e ◂ₛ x).Lower l ↔ x.Lower l := by
  rw [Lower, supplies_perm,Lower]
  exact ⟨fun h => h.mono (g:=id) (fun _ _ k => e.injective k), fun h => Lower.supplies h _⟩

/-- Reassociate to let a gate on Y × Z act, controlled by X. -/
private def wide (f : X → Equiv.Perm (Y × Z)) : Equiv.Perm ((X × Y) × Z) :=
  ((Equiv.prodAssoc ..).trans (control f)).trans (Equiv.prodAssoc ..).symm

private theorem wide_quiet (h : x.Supplies f u) (k : A → Equiv.Perm (Y × Z)) :
    (x ⊗ₛ S.beacon Y u ⊗ₛ S.beacon Z u).Quiet (wide fun a => k (f a)) := by
  refine (quiet_rewire (j:=control (fun a => k (f a))) (Equiv.prodAssoc ..) (ten_assoc ..)
    (fun _ => rfl)).mpr ?_
  rw [ten_beacon]
  exact h k


theorem Supplies.pair {g : X → B} (h : x.Supplies f u) (h' : x.Supplies g u) :
    x.Supplies (fun a => (f a,g a)) u := by
  intro V _ _ k
  -- Fresh table P. Lookup via f, update via g.
  let P := X → Equiv.Perm V
  let put (b : B) := Equiv.mulLeft (fun i => k (f i,b))
  let look (a : A) := controlL (fun p : P => p (invFun f a))
  let write (b : B) := (Equiv.refl V).prodCongr (put b)
  change (x ⊗ₛ S.beacon V u).Quiet (control fun a => k (f a, g a))
  apply quiet_via _ (S.beacon P u) (wide_quiet h' write) (wide_quiet h look)
  rintro ⟨⟨a,v⟩,p⟩
  dsimp only
  refine Prod.ext (Prod.ext rfl ?_) rfl
  change k (f (invFun f (f a)), g a) (p (invFun f (f a)) v) =
    k (f a, g a) (p (invFun f (f a)) v)
  rw [invFun_eq (show ∃ x, f x = f a from ⟨_,rfl⟩)]

theorem Supplies.weaken (h : x.Supplies f u) (e : l ≤ u) :
    x.Supplies f l := by
  intro V _ _ k
  let P := Equiv.Perm V
  let undo : P → Equiv.Perm (X × V) := fun p => (Equiv.refl _).prodCongr p
  let w := x ⊗ₛ S.beacon V l
  let y := S.beacon P u
  have b : (w ⊗ₛ y).Quiet (controlL undo) := by
    apply (quiet_strip ((Equiv.prodAssoc ..).trans (Equiv.prodComm ..)) x
      (y:=S.beacon V l ⊗ₛ y) (j:=controlL id) (by unfold w; dance; intros; rfl) (fun _ => rfl)).mpr
    rw [quiet_controlL]
    exact lower_beacon e id
  have a : (w ⊗ₛ y).Quiet (control fun z => Equiv.mulLeft (k (f z.1))) :=
    (supplies_ten_left (S.beacon V l)).mpr h (fun a => Equiv.mulLeft (k a))
  exact quiet_via w y a b (fun _ => rfl)


theorem Lower.weaken (h : x.Lower u) (e : l ≤ u) : x.Lower l := Supplies.weaken h e

theorem lower_ten {y : S.Sky Y} :
    (x ⊗ₛ y).Lower l ↔ x.Lower l ∧ y.Lower l :=
  ⟨fun h =>
    ⟨(supplies_ten_left y).mp (h.supplies Prod.fst),
     (supplies_ten_right x).mp (h.supplies Prod.snd)⟩,
    fun ⟨hx,hy⟩ =>
      ((supplies_ten_left y).mpr (hx.supplies id)).pair
        ((supplies_ten_right x).mpr (hy.supplies id))⟩

theorem lower_shift (t : ℝ) : (x.shift t).Lower (l+t) ↔ x.Lower l := supplies_shift _

/-- Single cap test suffices. -/
theorem supplies_iff_push {V : Type} [Finite V] [AddCommGroup V] {g : X → V} :
    x.Supplies g u ↔ x.Push g (S.beacon V u) := by
  refine ⟨fun h => h (fun a => Equiv.subRight a), fun h => ?_⟩
  let y := S.beacon V u
  have a : (x ⊗ₛ y).Supplies Prod.snd u :=
    (supplies_ten_right x).mpr ((lower_beacon le_rfl).supplies id)
  have b := (supplies_perm (x:=x ⊗ₛ y) (u:=u) (shear g) Prod.snd).mp
  have c : (shear g ◂ₛ (x ⊗ₛ y)).Supplies Prod.snd u := by unfold y; rw [h]; exact a
  apply (supplies_ten_left y).mp
  apply (a.pair (b c)).mono
  simp [Determines]


theorem read_lower (f : X → A) (h : l ≤ u) : (S.read f l u).Lower l := by
  intro V _ _ g
  rw [← S.read_left X V f h]
  exact quiet_read _ h (fun _ _ => Iff.rfl)

theorem read_supplies (f : X → A) (h : l ≤ u) : (S.read f l u).Supplies f u := by
  intro V _ _ g
  rw [← S.read_id (X:=V) h, ← S.read_prod _ _ h]
  apply quiet_read _ h
  intro a b
  simp only [Prod.ext_iff, Prod.map_fst, Prod.map_snd,id_eq,control_apply]
  exact and_congr_right fun e => by simp [e]

end

section
variable [AddCommGroup X] [AddCommGroup Y] [Nonempty Z]
variable {x : S.Sky X} {y : S.Sky Y} {z : S.Sky Z}

theorem lower_iff_push : x.Lower l ↔ x.Push id (S.beacon X l) := supplies_iff_push

theorem upper_iff_push : x.Upper u ↔ (S.beacon X u).Push id x := by
  refine ⟨fun h => h id, fun h => ?_⟩
  intro V _ _ f
  exact (supplies_iff_push.mp ((lower_beacon le_rfl).supplies f)).trans h


theorem upper_beacon (h : l ≤ u) : (S.beacon X l).Upper u :=
  upper_iff_push.mpr (lower_iff_push.mp (lower_beacon h))

theorem Upper.weaken (h : x.Upper l) (e : l ≤ u) : x.Upper u :=
  upper_iff_push.mpr ((lower_iff_push.mp (lower_beacon e)).trans (h id))

theorem Supplies.push {f : Z → X} (h : z.Supplies f u) (hx : x.Upper u) :
    z.Push f x :=
  (supplies_iff_push.mp h).trans (hx id)

theorem Lower.push (h : z.Lower u) (hx : x.Upper u) (f : Z → X) : z.Push f x :=
  (h.supplies f).push hx

theorem upper_shift (t : ℝ) : (x.shift t).Upper (u+t) ↔ x.Upper u := by
  rw [upper_iff_push,upper_iff_push,add_comm u, ← shift_beacon,push_shift]

theorem upper_perm (e : X ≃+ Y) :
    ((e : X ≃ Y) ◂ₛ x).Upper u ↔ x.Upper u := by
  rw [upper_iff_push,upper_iff_push,← disp_zero_iff, ← disp_zero_iff]
  have p := disp_perm (S.beacon X u) x id e
  rw [← perm_beacon (S:=S) (e : X ≃ Y), perm_disp]
  rw [← p]
  rfl

theorem upper_ten : (x ⊗ₛ y).Upper u ↔ x.Upper u ∧ y.Upper u := by
  rw [upper_iff_push,upper_iff_push,upper_iff_push,← ten_beacon]
  exact push_prod _ _ _ id _ id

theorem read_upper_of {A : Type} (f : X → A) (h : l ≤ u)
    (hf : ∀ a b t, f (a+t) = f (b+t) ↔ f a = f b) :
    (S.read f l u).Upper u := by
  intro V _ _ g
  rw [push_iff,← S.read_id (X:=V) h,← S.read_prod _ _ h]
  apply quiet_read _ h
  intro a b
  simp only [Prod.ext_iff,Prod.map_fst,Prod.map_snd,id_eq,shear_apply]
  exact and_congr_right fun e => by rw [e, sub_eq_add_neg, sub_eq_add_neg,hf]

theorem read_upper {A : Type} [AddCommGroup A] (f : X →+ A) (h : l ≤ u) :
    (S.read f l u).Upper u :=
  read_upper_of _ h (by simp)

variable {s t : ℝ}

theorem Caps.weaken (h : x.Caps l u) (hs : s ≤ l) (ht : u ≤ t) :
    x.Caps s t :=
  ⟨(hs.trans h.le).trans ht,h.lower.weaken hs,h.upper.weaken ht⟩

theorem caps_iff : x.Caps l u ↔ l ≤ u ∧ x.Lower l ∧ x.Upper u :=
  ⟨fun h => ⟨h.le,h.lower,h.upper⟩, fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

theorem caps_beacon (hl : l ≤ t) (hu : t ≤ u) : (S.beacon X t).Caps l u :=
  ⟨hl.trans hu, lower_beacon hl, upper_beacon hu⟩

theorem caps_shift (t : ℝ) : (x.shift t).Caps (l+t) (u+t) ↔ x.Caps l u := by
  rw [caps_iff,caps_iff,lower_shift,upper_shift,add_le_add_iff_right]

theorem caps_perm (e : X ≃+ Y) :
    ((e : X ≃ Y) ◂ₛ x).Caps l u ↔ x.Caps l u := by
  rw [caps_iff,caps_iff,lower_perm,upper_perm]

theorem caps_ten : (x ⊗ₛ y).Caps l u ↔ x.Caps l u ∧ y.Caps l u := by
  simp only [caps_iff,lower_ten,upper_ten]
  tauto

theorem Caps.shift (h : x.Caps l u) (t : ℝ) : (x.shift t).Caps (l+t) (u+t) :=
  (caps_shift _).mpr h

theorem Caps.perm (h : x.Caps l u) (e : X ≃+ Y) :
    ((e : X ≃ Y) ◂ₛ x).Caps l u :=
  (caps_perm e).mpr h

theorem Caps.ten (h : x.Caps l u) (g : y.Caps l u) : (x ⊗ₛ y).Caps l u :=
  caps_ten.mpr ⟨h,g⟩

theorem caps_read {A : Type} [AddCommGroup A] (f : X →+ A) (h : l ≤ u) :
    (S.read f l u).Caps l u :=
  ⟨h,read_lower _ h,read_upper f h⟩

theorem read_flag {K : Type} [Finite K] [AddCommGroup K] (F : Flag X Y K) (h : l ≤ u) :
    S.read F.proj l u = F.e.symm ◂ₛ (S.beacon Y u ⊗ₛ S.beacon K l) := by
  rw [← S.read_fst Y K h, ← S.read_pre _ F.e h]
  simp [F.fst]

theorem Caps.capped (h : x.Caps l u) : x.Capped := ⟨_,_,h⟩

theorem capped_beacon (t : ℝ) : (S.beacon X t).Capped :=
  (caps_beacon le_rfl le_rfl).capped

theorem Capped.pair (h : x.Capped) (g : y.Capped) :
    ∃ l u, x.Caps l u ∧ y.Caps l u := by
  obtain ⟨l,u,h⟩ := h
  obtain ⟨s,t,g⟩ := g
  exact ⟨min l s,max u t,h.weaken (min_le_left ..) (le_max_left ..),
    g.weaken (min_le_right ..) (le_max_right ..)⟩

theorem Capped.ten (h : x.Capped) (g : y.Capped) : (x ⊗ₛ y).Capped := by
  obtain ⟨_,_,a,b⟩ := h.pair g
  exact (a.ten b).capped

theorem Capped.perm (h : x.Capped) (e : X ≃+ Y) :
    ((e : X ≃ Y) ◂ₛ x).Capped := by
  obtain ⟨_,_,a⟩ := h
  exact (a.perm _).capped

theorem Capped.shift (h : x.Capped) (t : ℝ) : (x.shift t).Capped := by
  obtain ⟨_,_,a⟩ := h
  exact (a.shift _).capped

end

/-! ## Geometry -/

section
variable [Nonempty X] {A : Type} {x y : S.Sky X} {f : X → A}

theorem isClosed_supplies (f : X → A) (u : ℝ) :
    IsClosed {x : S.Sky X | x.Supplies f u} := by
  simp only [Supplies,_root_.Set.ofPred_forall]
  repeat' apply isClosed_iInter; intro
  exact (isClosed_quiet _).preimage (continuous_ten continuous_id continuous_const)


theorem blend_beacon (l u : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mix t (S.beacon X l) (S.beacon X u) = S.beacon X ((1-t)*l+t*u) := by
  have e := (S.central X).mix_shift ht (S.beacon X 0) (S.beacon X 0) l u
  rw [← shift,← shift,← shift] at e
  simpa only [shift_beacon, mix_self,add_zero] using e

theorem Supplies.blend (h : x.Supplies f l) (g : y.Supplies f u)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (mix t x y).Supplies f ((1-t)*l+t*u) := by
  intro V _ _ k
  rw [← blend_beacon l u ht,← mix_ten]
  exact Quiet.mix (h k) (g k) t

theorem Supplies.mix (h : x.Supplies f l) (g : y.Supplies f l) (t : ℝ) :
    (CAT.mix t x y).Supplies f l := by
  intro V _ _ k
  rw [← mix_self t (S.beacon V _),← mix_ten]
  exact Quiet.mix (h k) (g k) t

theorem Lower.blend (h : x.Lower l) (g : y.Lower u)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (mix t x y).Lower ((1-t)*l+t*u) :=
  Supplies.blend h g ht

theorem Lower.mix (h : x.Lower l) (g : y.Lower l) (t : ℝ) :
    (CAT.mix t x y).Lower l :=
  Supplies.mix h g t

theorem isClosed_lower (l : ℝ) : IsClosed {x : S.Sky X | x.Lower l} :=
  isClosed_supplies id l

theorem region_lower (l : ℝ) : Region {x : S.Sky X | x.Lower l} :=
  ⟨isClosed_lower _, ⟨fun _ _ _ _ h g => Lower.mix h g _⟩, ⟨_, lower_beacon le_rfl⟩⟩

end

section
variable [AddCommGroup X] {x y : S.Sky X}

theorem Upper.blend (h : x.Upper l) (g : y.Upper u)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (mix t x y).Upper ((1-t)*l+t*u) := by
  intro V _ _ k
  rw [← blend_beacon l u ht,push_iff,← mix_ten]
  exact Quiet.mix (h k) (g k) t

theorem Upper.mix (h : x.Upper l) (g : y.Upper l) (t : ℝ) :
    (CAT.mix t x y).Upper l := by
  intro V _ _ k
  rw [← mix_self t (S.beacon V _),push_iff,← mix_ten]
  exact Quiet.mix (h k) (g k) t

theorem isClosed_upper (u : ℝ) : IsClosed {x : S.Sky X | x.Upper u} := by
  simp only [upper_iff_push,push_iff]
  exact (isClosed_quiet _).preimage (continuous_ten continuous_const continuous_id)

theorem region_upper (u : ℝ) : Region {x : S.Sky X | x.Upper u} :=
  ⟨isClosed_upper _, ⟨fun _ _ _ _ h g => Upper.mix h g _⟩, ⟨_, upper_beacon le_rfl⟩⟩

theorem Caps.blend {l' u' : ℝ} (h : x.Caps l u) (g : y.Caps l' u')
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (mix t x y).Caps ((1-t)*l+t*l') ((1-t)*u+t*u') :=
  ⟨add_le_add (mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left g.le ht.1), h.lower.blend g.lower ht,h.upper.blend g.upper ht⟩

theorem Caps.mix (h : x.Caps l u) (g : y.Caps l u) (t : ℝ) :
    (CAT.mix t x y).Caps l u :=
  ⟨h.le,h.lower.mix g.lower t,h.upper.mix g.upper t⟩

theorem isClosed_caps (l u : ℝ) :
    IsClosed {x : S.Sky X | x.Caps l u} := by
  simp only [caps_iff,_root_.Set.ofPred_and]
  exact (isClosed_le continuous_const continuous_const).inter
    ((isClosed_lower l).inter (isClosed_upper u))

theorem region_caps (h : l ≤ u) : Region {x : S.Sky X | x.Caps l u} :=
  ⟨isClosed_caps .., ⟨fun _ _ _ _ a b => Caps.mix a b _⟩, ⟨_, caps_beacon le_rfl h⟩⟩

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
