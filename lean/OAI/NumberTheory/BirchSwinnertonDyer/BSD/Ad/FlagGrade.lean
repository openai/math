module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Estimates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.TensorGrade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad




open CAT Info _root_.Filter Filter Topology Set
namespace World.Sky

/-! ## After flowing to the quotient

In product coordinates (choice of section), the late state is fixed by
all changes of representatives. This is the heart of D6.
-/

variable {S : World} {X A : Type} [Finite X] {l u t : ℝ}

section
variable [Nonempty X] {x : S.Sky X}

theorem Supplies.advance {f : X → A} (h : x.Supplies f l) (ht : 0 ≤ t) :
    ((S.lamp f).flow x t).Supplies f (l+t) := by
  intro V _ _ g
  rw [add_comm l,← shift_beacon,← lamp_id_flow _ ht, ← flow_prod]
  refine Quiet.flow (h g) _ _ ?_
  intro a b
  simp only [Prod.ext_iff,Prod.map_fst,Prod.map_snd,id_eq,control_apply]
  exact and_congr_right fun e => by simp [e]

theorem Supplies.flow_any {f : X → A} (h : x.Supplies f l) {B : Type} (g : X → B) (t : ℝ) :
    ((S.lamp g).flow x t).Supplies f l := by
  intro V _ _ k
  rw [← flow_left]
  exact Quiet.flow (h k) _ _ (fun _ _ => Iff.rfl)

theorem Lower.flow (h : x.Lower l) (f : X → A) (t : ℝ) :
    ((S.lamp f).flow x t).Lower l :=
  Supplies.flow_any h f t

end

variable [AddCommGroup X] {x : S.Sky X}

theorem Upper.advance [AddCommGroup A] (h : x.Upper u) (f : X →+ A) (ht : 0 ≤ t) :
    ((S.lamp f).flow x t).Upper (u+t) := by
  intro V _ _ g
  rw [add_comm u,← shift_beacon, ← lamp_id_flow _ ht,push_iff,← flow_prod]
  refine Quiet.flow (h g) _ _ ?_
  intro a b
  simp only [Prod.ext_iff,Prod.map_fst,Prod.map_snd,id_eq,shear_apply]
  exact and_congr_right fun e => by simp [e]

theorem Caps.advance [AddCommGroup A] (h : x.Caps l u) (f : X →+ A) (ht : 0 ≤ t) :
    ((S.lamp f).flow x t).Caps l (u+t) :=
  ⟨h.le.trans (by simpa), h.lower.flow f t, h.upper.advance f ht⟩

theorem Upper.push_flow (h : x.Upper u) (f : X → A)
    {K : Type} [Finite K] [Nonempty K] (j : K → X)
    (p : ∀ a k, f (a - j k) = f a) (t : ℝ) :
    (S.beacon K u).Push j ((S.lamp f).flow x t) := by
  rw [push_iff,← flow_right]
  refine Quiet.flow (h j) _ _ ?_
  simp [p]


/-- Internal feed-through: translate the kernel according to quotient info. -/
theorem Supplies.feed {f : X → A} (h : x.Supplies f u)
    {K : Type} [Finite K] [AddCommGroup K] (j : K →+ X)
    (k : (S.beacon K u).Push j x)
    (p : ∀ a k, f (a - j k) = f a)
    (g : A → K) (i : Equiv.Perm X) (hi : ∀ a, i a = a + j (g (f a))) :
    x.Quiet i := by
  have a : (x ⊗ₛ S.beacon K u).Quiet (BSD.Ad.shear (fun a => g (f a))) :=
    h (fun b => Equiv.subRight (g b))
  have b : (x ⊗ₛ S.beacon K u).Quiet (shearL j) :=
    (quiet_controlL ..).mpr k
  refine quiet_via x _ a b ?_
  simp [hi,p]
  intros; abel

variable {Q K : Type} [AddCommGroup Q] [AddCommGroup K]
variable (F : Flag X Q K)

theorem Caps.twist_quiet [Finite K] (h : x.Caps l u) (g : Q → K)
    (i : Equiv.Perm X) (hi : ∀ a, i a = a + F.incl (g (F.proj a)))
    (ht : u-l ≤ t) :
    ((S.lamp F.proj).flow x t).Quiet i := by
  have k := ((h.lower.supplies F.proj).advance ((sub_nonneg.mpr h.le).trans ht)).weaken
    (show u ≤ l+t by linarith)
  exact k.feed F.incl (h.upper.push_flow _ _ (by simp) _) (by simp) g i hi

variable [Finite Q] [Finite K]
variable {Y R L : Type} [AddCommGroup Y] [AddCommGroup R] [AddCommGroup L]
  [Finite Y] [Finite R] [Finite L]

theorem Caps.align (h : x.Caps l u) {G : Flag Y R L}
    {e : X ≃ Y} {q : Q ≃ R} {k : K ≃ L} (p : F.Respects G e q k) (ht : u-l ≤ t) :
    G.e ◂ₛ e ◂ₛ ((S.lamp F.proj).flow x t) =
    q.prodCongr k ◂ₛ F.e ◂ₛ ((S.lamp F.proj).flow x t) := by
  let d := F.e.trans (q.prodCongr k)
  rw [← perm_trans, ← perm_trans]
  apply (isometry_perm d.symm).injective
  change _ = d.symm ◂ₛ d ◂ₛ ((S.lamp F.proj).flow x t)
  rw [perm_symm_perm, ← perm_trans]
  obtain ⟨g,hg⟩ := p.twist k.surjective
  refine h.twist_quiet F g _ (fun a => ?_) ht
  apply d.injective
  simp [d,hg,F.step,F.fst]

theorem Caps.align_flow (h : x.Caps l u) {G : Flag Y R L}
    {e : X ≃ Y} {q : Q ≃ R} {k : K ≃ L} (p : F.Respects G e q k) (ht : u-l ≤ t) :
    (S.lamp Prod.fst).flow (G.e ◂ₛ e ◂ₛ x) t =
    q.prodCongr k ◂ₛ (S.lamp Prod.fst).flow (F.e ◂ₛ x) t := by
  rw [← perm_flow_pre, ← perm_flow_pre,← perm_flow_pre]
  simp only [F.fst,G.fst,p.proj]
  rw [S.lamp_congr (f:=fun a => q (F.proj a)) (g:=F.proj) (by simp)]
  exact h.align F p ht

variable {F} {G : Flag Y R L}

/-- Equivariance when the second flag is transported from the first, possibly
changing section at the same time. Only the source state needs caps. -/
theorem Caps.grade_perm (h : x.Caps l u)
    {e : X ≃ Y} {q : Q ≃ R} {k : K ≃ L} (p : F.Respects G e q k) :
    (e ◂ₛ x).head G.e = q ◂ₛ x.head F.e ∧
    (e ◂ₛ x).tail G.e = k ◂ₛ x.tail F.e := by
  apply grade_congr_flow
  exact (eventually_ge_atTop (u-l)).mono fun _ ht => h.align_flow F p ht

theorem Caps.grade_eq (h : x.Caps l u) (F F' : Flag X Q K)
    (hi : F.incl = F'.incl) (hp : F.proj = F'.proj) :
    x.head F.e = x.head F'.e ∧ x.tail F.e = x.tail F'.e := by
  have p : F'.Respects F (Equiv.refl X) (Equiv.refl Q) (Equiv.refl K) :=
    ⟨by simp [hp],by simp [hi]⟩
  simpa using h.grade_perm p


theorem Caps.head_eq (h : x.Caps l u) (F : Flag X Q K) (G : Flag X Q L)
    (p : F.proj = G.proj) :
    x.head F.e = x.head G.e := by
  have g (a : K) : ∃ b, G.incl b = F.incl a :=
    (G.exact _).mp (by rw [← p,F.proj_incl])
  choose f hf using g
  have b : Function.Bijective f := by
    constructor
    · intro a b e
      exact F.inj (by rw [← hf, ← hf,e])
    · intro b
      obtain ⟨a,ha⟩ := (F.exact (G.incl b)).mp (by rw [p,G.proj_incl])
      exact ⟨a,G.inj ((hf a).trans ha)⟩
  have r : F.Respects G (Equiv.refl X) (Equiv.refl Q) (Equiv.ofBijective f b) :=
    ⟨by simp [p],by simp [hf]⟩
  simpa using (h.grade_perm r).1.symm

theorem Caps.tail_eq (h : x.Caps l u) (F : Flag X Q K) (G : Flag X R K)
    (p : F.incl = G.incl) :
    x.tail F.e = x.tail G.e := by
  have e (a b : X) : F.proj a = F.proj b ↔ G.proj a = G.proj b := by
    rw [← sub_eq_zero,← map_sub,F.exact,p,← G.exact,map_sub,sub_eq_zero]
  let f := fun q => G.proj (F.sec q)
  have hf a : G.proj a = f (F.proj a) := (e ..).mp (by simp)
  have g : Function.Bijective f := by
    constructor
    · intro a b h
      simpa using (e ..).mpr h
    · intro b
      obtain ⟨a,rfl⟩ := G.surj b
      exact ⟨_,(hf a).symm⟩
  have r : F.Respects G (Equiv.refl X) (Equiv.ofBijective f g) (Equiv.refl K) :=
    ⟨hf,by simp [p]⟩
  simpa using (h.grade_perm r).2.symm


theorem head_flag_prod (x : S.Sky X) (y : S.Sky Y) (F : Flag X Q K) (G : Flag Y R L) :
    (x ⊗ₛ y).head (F.prod G).e = x.head F.e ⊗ₛ y.head G.e :=
  head_ten ..

theorem tail_flag_prod (x : S.Sky X) (y : S.Sky Y) (F : Flag X Q K) (G : Flag Y R L) :
    (x ⊗ₛ y).tail (F.prod G).e = x.tail F.e ⊗ₛ y.tail G.e :=
  tail_ten ..

@[simp] theorem head_allQ (x : S.Sky X) : x.head (Flag.allQ X).e = x := head_all ..
@[simp] theorem tail_allK (x : S.Sky X) : x.tail (Flag.allK X).e = x := tail_all ..

variable {y : S.Sky Y} {a b : ℝ}


theorem Caps.ten_joint (hx : x.Caps l u) (hy : y.Caps a b) :
    (x ⊗ₛ y).Caps (min l a) (max u b) :=
  (hx.weaken (min_le_left ..) (le_max_left ..)).ten (hy.weaken (min_le_right ..) (le_max_right ..))

variable {f : X → Y} {q : Q → R} {k : K → L}

local notation "σ" => BSD.Ad.shear

theorem Caps.grade_shear (hx : x.Caps l u) (hy : y.Caps a b) (p : F.Respects G f q k) :
    (σ f ◂ₛ (x ⊗ₛ y)).head (F.prod G).e = σ q ◂ₛ (x.head F.e ⊗ₛ y.head G.e) ∧
    (σ f ◂ₛ (x ⊗ₛ y)).tail (F.prod G).e = σ k ◂ₛ (x.tail F.e ⊗ₛ y.tail G.e) := by
  rw [← head_flag_prod, ← tail_flag_prod]
  exact (hx.ten_joint hy).grade_perm p.shear

theorem Caps.disp_grade (hx : x.Caps l u) (hy : y.Caps a b) (p : F.Respects G f q k) :
    (x.head F.e).disp q (y.head G.e) ^ 2 + (x.tail F.e).disp k (y.tail G.e) ^ 2 ≤
      x.disp f y ^ 2 := by
  have h := dist_grade (x ⊗ₛ y) (σ f ◂ₛ (x ⊗ₛ y)) (F.prod G).e
  rw [(hx.grade_shear hy p).1,(hx.grade_shear hy p).2, head_flag_prod,tail_flag_prod] at h
  exact h

theorem Caps.defect_grade (hx : x.Caps l u) (hy : y.Caps a b) (p : F.Respects G f q k) :
    (x.head F.e).defect q (y.head G.e) + (x.tail F.e).defect k (y.tail G.e) ≤
      x.defect f y := by
  have h := h_grade_le (σ f ◂ₛ (x ⊗ₛ y)) (F.prod G).e Prod.snd Prod.snd
  rw [(hx.grade_shear hy p).1,(hx.grade_shear hy p).2] at h
  have step : _ ≤ (σ f ◂ₛ (x ⊗ₛ y)).h Prod.snd :=
    h.trans_eq (h_congr _ (fun a b => G.e.injective.eq_iff))
  rw [defect_eq,defect_eq,defect_eq,h_snd,h_snd,h_snd]
  linear_combination step + y.len_grade G.e

theorem Caps.defect_head (hx : x.Caps l u) (hy : y.Caps a b) (p : F.Respects G f q k) :
    (x.head F.e).defect q (y.head G.e) ≤ x.defect f y :=
  le_trans (le_add_of_nonneg_right (defect_nonneg ..)) (hx.defect_grade hy p)

theorem Caps.defect_tail (hx : x.Caps l u) (hy : y.Caps a b) (p : F.Respects G f q k) :
    (x.tail F.e).defect k (y.tail G.e) ≤ x.defect f y :=
  le_trans (le_add_of_nonneg_left (defect_nonneg ..)) (hx.defect_grade hy p)


theorem Caps.disp_head (hx : x.Caps l u) (hy : y.Caps a b) (p : F.Respects G f q k) :
    (x.head F.e).disp q (y.head G.e) ≤ x.disp f y :=
  le_of_sq_le_sq (le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hx.disp_grade hy p))
    (disp_nonneg ..)

theorem Caps.disp_tail (hx : x.Caps l u) (hy : y.Caps a b) (p : F.Respects G f q k) :
    (x.tail F.e).disp k (y.tail G.e) ≤ x.disp f y :=
  le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) (hx.disp_grade hy p))
    (disp_nonneg ..)

theorem Caps.push_grade (hx : x.Caps l u) (hy : y.Caps a b) (p : F.Respects G f q k)
    (h : x.Push f y) :
    (x.head F.e).Push q (y.head G.e) ∧ (x.tail F.e).Push k (y.tail G.e) := by
  obtain ⟨r,s⟩ := hx.grade_shear hy p
  rw [h,head_flag_prod] at r
  rw [h,tail_flag_prod] at s
  exact ⟨r.symm,s.symm⟩


variable (F)

omit [Finite Q] [Finite K] [Finite X] in
theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Flag.respects_id : F.Respects F id id id := ⟨fun _ => rfl,fun _ _ => rfl⟩

theorem Caps.grade (h : x.Caps l u) :
    (x.head F.e).Caps l u ∧ (x.tail F.e).Caps l u := by
  have lo := h.push_grade (caps_beacon le_rfl h.le) F.respects_id (lower_iff_push.mp h.lower)
  have hi := (caps_beacon h.le le_rfl).push_grade h F.respects_id (upper_iff_push.mp h.upper)
  rw [head_beacon,tail_beacon,← lower_iff_push,← lower_iff_push] at lo
  rw [head_beacon,tail_beacon,← upper_iff_push,← upper_iff_push] at hi
  exact ⟨⟨h.le,lo.1,hi.1⟩,⟨h.le,lo.2,hi.2⟩⟩

theorem Caps.head (h : x.Caps l u) : (x.head F.e).Caps l u := (h.grade F).1

theorem Caps.tail (h : x.Caps l u) : (x.tail F.e).Caps l u := (h.grade F).2

theorem Caps.gap_grade {y : S.Sky X} (hx : x.Caps l u) (hy : y.Caps a b) :
    (x.head F.e).gap (y.head F.e) + (x.tail F.e).gap (y.tail F.e) ≤ x.gap y :=
  hy.defect_grade hx F.respects_id


end World.Sky

namespace Flag

variable {X Y Q K : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Q] [AddCommGroup K]
  (F : Flag X Q K)

theorem fromQ (f : Y → X) :
    (allQ Y).Respects F f (fun b => F.proj (f b)) (fun _ => 0) where
  proj _ := rfl
  step a b := by simp [allQ]

theorem toQ (f : Q → Y) :
    F.Respects (allQ Y) (fun a => f (F.proj a)) f (fun _ => ()) where
  proj _ := rfl
  step a b := by simp [allQ]

theorem fromK (f : Y →+ K) :
    (allK Y).Respects F (fun a => F.incl (f a)) (fun _ => 0) f where
  proj _ := F.proj_incl _
  step a b := by simp [allK]

theorem toK (f : X →+ Y) :
    F.Respects (allK Y) f (fun _ => ()) (fun a => f (F.incl a)) where
  proj _ := rfl
  step a b := by simp [allK]

theorem respects_neg :
    F.Respects F (fun a => -a) (fun a => -a) (fun a => -a) where
  proj _ := by simp
  step a b := by simp [add_comm]

end Flag

namespace World.Sky
variable {S : World} {l u a b : ℝ}
variable {X Y Q K : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Q] [AddCommGroup K]
  [Finite X] [Finite Y] [Finite Q] [Finite K]


variable {x : S.Sky X} {y : S.Sky Y}

/-! ## One-sided laws -/

theorem Caps.defect_proj (hx : x.Caps l u) (hy : y.Caps a b) (F : Flag Y Q K) (f : X → Y) :
    x.defect (fun a => F.proj (f a)) (y.head F.e) ≤ x.defect f y := by
  simpa only [head_allQ] using hx.defect_head hy (F.fromQ f)

theorem Caps.defect_of_proj (hx : x.Caps l u) (hy : y.Caps a b) (F : Flag X Q K) (f : Q → Y) :
    (x.head F.e).defect f y ≤ x.defect (fun a => f (F.proj a)) y := by
  simpa only [head_allQ] using hx.defect_head hy (F.toQ f)

theorem Caps.defect_incl (hx : x.Caps l u) (hy : y.Caps a b) (F : Flag X Q K) (f : X →+ Y) :
    (x.tail F.e).defect (fun a => f (F.incl a)) y ≤ x.defect f y := by
  simpa only [tail_allK] using hx.defect_tail hy (F.toK f)

theorem Caps.defect_of_incl (hx : x.Caps l u) (hy : y.Caps a b) (F : Flag Y Q K) (f : X →+ K) :
    x.defect f (y.tail F.e) ≤ x.defect (fun a => F.incl (f a)) y := by
  simpa only [tail_allK] using hx.defect_tail hy (F.fromK f)


theorem Caps.disp_proj (hx : x.Caps l u) (hy : y.Caps a b) (F : Flag Y Q K) (f : X → Y) :
    x.disp (fun a => F.proj (f a)) (y.head F.e) ≤ x.disp f y := by
  simpa only [head_allQ] using hx.disp_head hy (F.fromQ f)

theorem Caps.disp_of_proj (hx : x.Caps l u) (hy : y.Caps a b) (F : Flag X Q K) (f : Q → Y) :
    (x.head F.e).disp f y ≤ x.disp (fun a => f (F.proj a)) y := by
  simpa only [head_allQ] using hx.disp_head hy (F.toQ f)

theorem Caps.disp_incl (hx : x.Caps l u) (hy : y.Caps a b) (F : Flag X Q K) (f : X →+ Y) :
    (x.tail F.e).disp (fun a => f (F.incl a)) y ≤ x.disp f y := by
  simpa only [tail_allK] using hx.disp_tail hy (F.toK f)

theorem Caps.disp_of_incl (hx : x.Caps l u) (hy : y.Caps a b) (F : Flag Y Q K) (f : X →+ K) :
    x.disp f (y.tail F.e) ≤ x.disp (fun a => F.incl (f a)) y := by
  simpa only [tail_allK] using hx.disp_tail hy (F.fromK f)


theorem Caps.defect_proj_gap (h : x.Caps l u) (F : Flag X Q K) :
    x.defect F.proj (x.head F.e) ≤ x.gap x :=
  h.defect_proj h F id

theorem Caps.defect_incl_gap (h : x.Caps l u) (F : Flag X Q K) :
    (x.tail F.e).defect F.incl x ≤ x.gap x :=
  h.defect_incl h F (.id X)

/-- In particular, quotient along an isomorphism is relabeling. -/
theorem Caps.head_iso (h : x.Caps l u) (F : Flag X Q K) (e : X ≃ Q) (p : ∀ a, F.proj a = e a) :
    x.head F.e = e ◂ₛ x := by
  let G : Flag X Q Unit := {
    proj := F.proj
    incl := 0
    e := e.trans (Equiv.prodPUnit _).symm
    fst := fun a => (p a).symm
    step := fun a _ => Prod.ext (by simpa using (p a).symm) rfl
  }
  rw [h.head_eq F G rfl]
  exact (head_perm ..).symm.trans (head_all ..)

theorem Caps.tail_iso (h : x.Caps l u) (F : Flag X Q K) (e : X ≃ K)
    (p : ∀ a, F.incl a = e.symm a) :
    x.tail F.e = e ◂ₛ x := by
  let G : Flag X Unit K := {
    proj := 0
    incl := F.incl
    e := e.trans (Equiv.punitProd _).symm
    fst := fun _ => rfl
    step := by
      intro a k
      refine Prod.ext rfl ?_
      change e (a + F.incl k) = e a + k
      apply F.inj
      rw [map_add F.incl]
      simp [p]
  }
  rw [h.tail_eq F G rfl]
  exact (tail_perm ..).symm.trans (tail_all ..)

end BSD.Ad.World.Sky

namespace BSD.Ad





open CAT
namespace World.Sky

variable {S : World} {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Finite X] [Finite Y]
  {x y : S.Sky X} {z : S.Sky Y} {a b c d s t : ℝ}

theorem compare_sep (x y : S.Sky X) :
    dist (x.low y) x ^ 2 + dist (x.high y) y ^ 2 ≤ y.disp id x ^ 2 := by
  rw [← dist_sq_ten,← wobble_shearL,wobble]
  gcongr
  have h := dist_gradePair (shearL id ◂ₛ (x ⊗ₛ y)) (x ⊗ₛ y)
  rw [gradePair_ten,← isTensor.isometry.dist_eq] at h
  rwa [dist_comm (x ⊗ₛ y)]


theorem Push.compare (h : y.Push id x) : x.low y = x ∧ x.high y = y := by
  refine grade_of (x ⊗ₛ y) (Flag.diff X).e ?_
  exact (quiet_controlL ..).mpr h

theorem Caps.compare_swap (hx : x.Caps a b) (hy : y.Caps c d) :
    y.low x = Equiv.neg X ◂ₛ (x.low y) ∧ y.high x = x.high y := by
  have r : (Flag.diff X).Respects (Flag.diff X) (Equiv.prodComm X X) (Equiv.neg X)
      (Equiv.refl X) :=
    ⟨by simp, fun _ _ => rfl⟩
  have h := (hx.ten_joint hy).grade_perm r
  rw [ten_swap,perm_refl] at h
  exact h

theorem Caps.compare_section (hx : x.Caps a b) (hy : y.Caps c d) :
    x.low y = (x ⊗ₛ y).head (Flag.diff' X).e ∧
    x.high y = (x ⊗ₛ y).tail (Flag.diff' X).e :=
  (hx.ten_joint hy).grade_eq (Flag.diff X) _ rfl rfl


theorem compare_beacon (s t : ℝ) :
    (S.beacon X s).low (S.beacon X t) = S.beacon X (min s t) ∧
    (S.beacon X s).high (S.beacon X t) = S.beacon X (max s t) := by
  have tail (u v : ℝ) (h : u ≤ v) :
      (S.beacon X u).low (S.beacon X v) = S.beacon X u ∧
      (S.beacon X u).high (S.beacon X v) = S.beacon X v :=
    (lower_iff_push.mp (caps_beacon h le_rfl).lower).compare
  rcases le_total s t with h|h
  · rw [min_eq_left h,max_eq_right h]
    exact tail _ _ h
  · obtain ⟨h₁,h₂⟩ := (caps_beacon (X:=X) (S:=S) le_rfl h).compare_swap (caps_beacon h le_rfl)
    rw [min_eq_right h,max_eq_left h,h₁,h₂,(tail _ _ h).1,(tail _ _ h).2,perm_beacon]
    exact ⟨rfl,rfl⟩

theorem compare_perm (x y : S.Sky X) (e : X ≃+ Y) :
    (e.toEquiv ◂ₛ x).low (e.toEquiv ◂ₛ y) = e.toEquiv ◂ₛ (x.low y) ∧
    (e.toEquiv ◂ₛ x).high (e.toEquiv ◂ₛ y) = e.toEquiv ◂ₛ (x.high y) := by
  unfold low high
  apply grade_congr
  dance
  simp

theorem compare_ten (x y : S.Sky X) (z w : S.Sky Y) :
    (x ⊗ₛ z).low (y ⊗ₛ w) = x.low y ⊗ₛ z.low w ∧
    (x ⊗ₛ z).high (y ⊗ₛ w) = x.high y ⊗ₛ z.high w := by
  have h := grade_ten_of (x ⊗ₛ y) (z ⊗ₛ w) (Flag.diff X).e (Flag.diff Y).e
    (v:=(x ⊗ₛ z) ⊗ₛ (y ⊗ₛ w)) (f:=(Flag.diff _).e) (r:=.refl _) (s:=.refl _)
    (by dance; intros; rfl)
  rw [perm_refl,perm_refl] at h
  exact h

/-! ## Displacement bounds -/

theorem Caps.disp_to_low (hx : x.Caps a b) (hy : y.Caps c d) (hz : z.Caps s t) (f : Y → X) :
    z.disp f (x.low y) ≤ min (z.disp f x) (z.disp f y) := by
  apply le_min
  · have h := hz.disp_proj (hx.ten_joint hy) (Flag.diff X) (fun a => (f a,0))
    rw [disp_inl] at h
    simpa [Sky.low] using h
  · have h := hz.disp_proj (hx.ten_joint hy) (Flag.diff X) (fun a => (0,f a))
    rw [disp_inr] at h
    simpa [Sky.low] using h

theorem Caps.disp_from_low (hx : x.Caps a b) (hy : y.Caps c d) (hz : z.Caps s t) (f : X →+ Y) :
    (x.low y).disp f z ≤ x.disp f z + y.disp f z := by
  refine ((hx.ten_joint hy).disp_of_proj hz (Flag.diff X) f).trans ?_
  simpa [sub_eq_add_neg] using disp_row x z f y (fun a => -f a)

theorem Caps.disp_to_high (hx : x.Caps a b) (hy : y.Caps c d) (hz : z.Caps s t) (f : Y →+ X) :
    z.disp f (x.high y) ≤ z.disp f x + z.disp f y :=
  (hz.disp_of_incl (hx.ten_joint hy) (Flag.diff X) f).trans (disp_column ..)

theorem Caps.disp_from_high (hx : x.Caps a b) (hy : y.Caps c d) (hz : z.Caps s t) (f : X →+ Y) :
    (x.high y).disp f z ≤ min (x.disp f z) (y.disp f z) :=
  le_min
    (((hx.ten_joint hy).disp_incl hz (Flag.diff X) (f.comp (.fst ..))).trans_eq
      (disp_fst x z f y))
    (((hx.ten_joint hy).disp_incl hz (Flag.diff X) (f.comp (.snd ..))).trans_eq
      (disp_snd y z f x))

/-! ## Tighter caps -/

theorem Caps.low_upper (hx : x.Caps a b) (hy : y.Caps c d) (h : x.Upper t ∨ y.Upper t) :
    (x.low y).Upper t := by
  rw [upper_iff_push]
  refine push_of_nonpos ((hx.disp_to_low hy (caps_beacon le_rfl le_rfl) id).trans ?_)
  rcases h with h|h
  · exact min_le_of_left_le (upper_iff_push.mp h).disp.le
  · exact min_le_of_right_le (upper_iff_push.mp h).disp.le

theorem Caps.high_lower (hx : x.Caps a b) (hy : y.Caps c d) (h : x.Lower t ∨ y.Lower t) :
    (x.high y).Lower t := by
  rw [lower_iff_push]
  refine push_of_nonpos ((hx.disp_from_high hy (caps_beacon le_rfl le_rfl) (.id _)).trans ?_)
  rcases h with h|h
  · exact min_le_of_left_le (lower_iff_push.mp h).disp.le
  · exact min_le_of_right_le (lower_iff_push.mp h).disp.le

theorem Caps.low_min (hx : x.Caps a b) (hy : y.Caps c d) :
    (x.low y).Caps (min a c) (min b d) := by
  refine ⟨min_le_min hx.le hy.le,((hx.ten_joint hy).head (Flag.diff X)).lower,hx.low_upper hy ?_⟩
  rcases min_choice b d with e|e
  · rw [e]; exact .inl hx.upper
  · rw [e]; exact .inr hy.upper


theorem Caps.high_max (hx : x.Caps a b) (hy : y.Caps c d) :
    (x.high y).Caps (max a c) (max b d) := by
  refine ⟨max_le_max hx.le hy.le,hx.high_lower hy ?_,((hx.ten_joint hy).tail (Flag.diff X)).upper⟩
  rcases max_choice a c with e|e
  · rw [e]; exact .inl hx.lower
  · rw [e]; exact .inr hy.lower

theorem Caps.low (hx : x.Caps a b) (hy : y.Caps a b) :
    (x.low y).Caps a b :=
  (hx.ten hy).head (Flag.diff X)

theorem Caps.high (hx : x.Caps a b) (hy : y.Caps a b) :
    (x.high y).Caps a b :=
  (hx.ten hy).tail (Flag.diff X)

theorem Caps.cut (hx : x.Caps a b) (hs : a ≤ t) (ht : t ≤ b) :
    (x.low (S.beacon X t)).Caps a t ∧ (x.high (S.beacon X t)).Caps t b := by
  constructor
  · simpa [min_eq_left hs,min_eq_right ht] using hx.low_min (caps_beacon (t:=t) le_rfl le_rfl)
  · simpa [max_eq_left ht,max_eq_right hs] using hx.high_max (caps_beacon (t:=t) le_rfl le_rfl)


/-! ## Comparator on both sides -/

variable {w : S.Sky Y}

omit [Finite X] [Finite Y] in
theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Flag.diff_respects (f : X →+ Y) :
    (Flag.diff X).Respects (Flag.diff Y) (Prod.map f f) f f :=
  ⟨by simp, by intros; ext <;> simp⟩

theorem Caps.defect_compare (hx : x.Caps a b) (hy : y.Caps c d) (hz : z.Caps s t)
    {v u : ℝ} (hw : w.Caps v u) (f : X →+ Y) :
    (x.low y).defect f (z.low w) + (x.high y).defect f (z.high w) ≤
      x.defect f z + y.defect f w := by
  rw [← defect_prod x]
  exact (hx.ten_joint hy).defect_grade (hz.ten_joint hw) (Flag.diff_respects f)

theorem Caps.disp_compare (hx : x.Caps a b) (hy : y.Caps c d) (hz : z.Caps s t)
    {v u : ℝ} (hw : w.Caps v u) (f : X →+ Y) :
    (x.low y).disp f (z.low w)^2 + (x.high y).disp f (z.high w)^2 ≤
      x.disp f z^2 + y.disp f w^2 := by
  rw [← disp_prod x]
  exact (hx.ten_joint hy).disp_grade (hz.ten_joint hw) (Flag.diff_respects f)

end BSD.Ad.World.Sky

end OAI.NumberTheory.BirchSwinnertonDyer
