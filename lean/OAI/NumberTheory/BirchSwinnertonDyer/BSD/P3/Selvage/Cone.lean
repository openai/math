module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Cost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Amount
import OAI.NumberTheory.BirchSwinnertonDyer.FiberKernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FormalBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProjectiveOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SlotBounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SlotExact

/-!
# Total cone length
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal

namespace BSD.P3.Selvage
open P2 SharedCat
open scoped Cut

variable {I P : Type*} [Fintype I] [LinearOrder I]
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ]
  [Controls P] [HasOrdinary P] [RefinesPole P]
  {A : Type*} [Category* A] [Abelian A] [LengthInf A]

local notation "T" => Twist I P Seam

open _root_.CochainComplex CochainComplex _root_.CochainComplex.mappingCone CochainComplex.mappingCone _root_.HomologicalComplex HomologicalComplex

-- We keep uniform parameter constraints corresponding to our frame setting.

section Chinese

variable {R S : ChDiagram (Twist I P Seam) A} (u : R ⟶ S)

def πcone : mappingCone.diagram u ⟶ R ⋙ (CategoryTheory.shiftFunctor _ (1 : ℤ)) where
  app i :=
    { f := fstX (u.app i)
      comm' := by
        rintro n _ rfl
        change fstX (u.app i) n ≫ (Int.negOnePow 1 •
          (R.obj i).d (n+1) (n+1+1)) = (mappingCone (u.app i)).d n (n+1) ≫
            fstX (u.app i) (n+1)
        simpa using (d_fstX (u.app i) n).symm }
  naturality i j t := by
    ext n
    exact map_fstX _ _ _ _ (u.naturality t).symm n

theorem ses_cone {I P : Type*} [Fintype I] [LinearOrder I]
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ]
    [Controls P] [HasOrdinary P] [RefinesPole P]
    {A : Type*} [Category* A] [Abelian A] [LengthInf A]
    {R S : ChDiagram (Twist I P Seam) A} (u : R ⟶ S) :
    IsSES (diagramInr u) (πcone u) :=
  .of_app fun i => .of_f fun n => by
    change IsSES ((inr (u.app i)).f n) (fstX (u.app i) n)
    exact .of_split (sndX ..) (inlX ..) (inr_f_fstX ..) (inr_f_sndX ..) (inlX_fstX ..)
      ((add_comm ..).trans (fstX_inlX_add ..))

/-- Chinese vanishing passes to cones, by the two SES's for identity cone
and comparison cone. -/
theorem cone_chinese (hr : Chinese R) (hs : Chinese S) : Chinese (diagram u) := by
  intro i p q h d
  let F := slot (C := A) ([unaryCut i p, unaryCut i q] : List (Cut T)) ⋙
    (evaluation _ _).obj d
  refine ((ses_cone u).map F).les.acyclic₂ (hs i h d)
    (((ses_cone (𝟙 R)).map F).les.acyclic₃ ?_ (hr i h d))
  exact Slot.acyclic _ _ _ fun _ _ =>
    (mappingCone.les (𝟙 _)).quasiIso_f_iff.mp (by infer_instance)

end Chinese

/-! ### Triangle estimates -/

local notation "amt" => amount (LengthInf.std A)

theorem amount_qi_expl {K L : CochainComplex A ℤ} (f : K ⟶ L) (hf : QuasiIso f) :
    amt K = amt L :=
  amount_qi _ f

section
variable {K L M : CochainComplex A ℤ} {f : K ⟶ L} {g : L ⟶ M}

theorem amount_heart (h : ComplexLES f g)
    (hk : ∀ i, i ≠ 0 → IsZero (K.homology i)) (hl : ∀ i, i ≠ 0 → IsZero (L.homology i))
    {U V : A} (a : U ≅ K.homology 0) (b : V ≅ L.homology 0)
    (k : U ⟶ V) (sq : k ≫ b.hom = a.hom ≫ homologyMap f 0) (hk0 : Mono k) :
    amt M ≤ elen (cokernel k) := by
  have t (i) : Mono (homologyMap f i) := by
    by_cases hi : i = 0
    · subst i
      rw [← Category.id_comp (homologyMap f 0), ← a.inv_hom_id,
        Category.assoc, ← sq]
      infer_instance
    · exact (hk i hi).mono _
  have z i (hi : i ≠ 0) : M.ExactAt i :=
    (M.exactAt_iff_isZero_homology i).mpr ((h.isZero₃_iff i).mpr ⟨(hl i hi).epi _, t _⟩)
  rw [amount_eq _ z]
  have e : k ≫ b.hom ≫ homologyMap g 0 = 0 := by
    rw [← Category.assoc, sq, Category.assoc, (h.exact₂ 0).zero, comp_zero]
  have := h.epi_g 0 (hk _ (by decide))
  have := epi_of_epi_fac (cokernel.π_desc k _ e)
  exact elen_le_of_epi (cokernel.desc k _ e)

end

/-! ### Iterated unary Čech estimates -/

theorem split_amount {I P : Type*} [Fintype I] [LinearOrder I]
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ]
    [Controls P] [HasOrdinary P] [RefinesPole P]
    {A : Type*} [Category* A] [Abelian A] [LengthInf A]
    {R : ChDiagram (Twist I P Seam) A} (t : Twist I P Seam)
    (p q : Cut (Twist I P Seam))
    (h : ∀ D, ((KSlot R [q,p]).obj D).Acyclic) :
    amount (LengthInf.std A) (R.obj t) ≤
      amount (LengthInf.std A) (R.obj (t+p.val)) +
      (amount (LengthInf.std A) (R.obj (t+(p.val+q.val))) +
        amount (LengthInf.std A) (R.obj (t+q.val))) := by
  have a := amount_les₁ (LengthInf.std A) (Slot.les p R (t+p.val))
  rw [add_sub_cancel_right, add_comm (amount (LengthInf.std A) _) _] at a
  apply a.trans
  apply add_le_add le_rfl
  have k := amount_qi_expl _ ((Slot.acyclic_cons_iff ..).mp (h (t+(p.val+q.val))))
  rw [show t + (p.val + q.val) - q.val = t+p.val by abel] at k
  rw [k]
  have b := amount_les₃ (LengthInf.std A) (Slot.les p R (t+(p.val+q.val)))
  rwa [show t + (p.val + q.val) - p.val = t+q.val by abel] at b

variable {B : ℝ} {s u : Finset I} {t D D' d : Twist I P Seam}

/-- Unary boost on s except the axes u not yet processed. -/
structure Boost (B : ℝ) (s u : Finset I) (t : T) : Prop where
  seam : t.seam = 0
  high : ∀ i ∈ s \ u, t.width i ∈ Set.Icc (2*B) (4*B)
  low : ∀ i ∈ u, t.width i = 0

theorem Boost.next {I P : Type*} [Fintype I] [LinearOrder I]
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ]
    [Controls P] [HasOrdinary P] [RefinesPole P]
    {B : ℝ} {s u : Finset I} {t : Twist I P Seam}
    {i : I} (hi : i ∉ u) (ht : Boost B s (insert i u) t) (p : P)
    (hp : mass p ∈ Set.Icc (2*B) (4*B)) :
    Boost B s u (t + Twist.unary i p) where
  seam := by simp [ht.seam]
  high j hj := by
    by_cases e : j = i
    · subst j
      simpa [ht.low i (Finset.mem_insert_self ..)]
    · rw [Finset.mem_sdiff] at hj
      simpa [Twist.width_unary,e] using ht.high j (by simp [hj,e])
  low j hj := by
    have e : j ≠ i := by rintro rfl; contradiction
    simp [e, ht.low j (Finset.mem_insert_of_mem hj)]

theorem boosted (hB : 1 ≤ B) {R : ChDiagram T A} (hr : Chinese R) {K : ℝ≥0∞}
    (endpoints : ∀ t, Boost B s ∅ t → amt (R.obj t) ≤ K)
    (ht : Boost B s u t) :
    amt (R.obj t) ≤ 3^u.card * K := by
  induction u using Finset.induction_on generalizing t with
  | empty => simpa using endpoints t ht
  | @insert i u hi ih =>
    let m : I → Cut ℝ := fun _ => ⟨2*B, by linarith⟩
    let p := fleet P 0 m i
    let q := fleet P 1 m i
    have hp : mass p.val = 2*B := mass_fleet ..
    have hq : mass q.val = 2*B := mass_fleet ..
    have h : apart q.val p.val :=
      RefinesPole.apart_pinCut P ((freshPlace I).injective.ne (by simp)) _ _
    rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc,
      show ∀ a : ℝ≥0∞, 3 * a = a + (a + a) from fun _ => by ring]
    apply (split_amount t (unaryCut i p) (unaryCut i q) (hr i h)).trans
    apply add_le_add
    · exact ih (ht.next hi _ (by rw [hp]; constructor <;> linarith))
    apply add_le_add
    · apply ih
      change Boost B s u (t+(Twist.unary i p.val+Twist.unary i q.val))
      rw [← Twist.unary_add]
      exact ht.next hi _ (by rw [map_add,hp,hq]; constructor <;> linarith)
    · exact ih (ht.next hi _ (by rw [hq]; constructor <;> linarith))

variable {X Y : Sh I (Twist I P Seam) A}

theorem Boost.endgame (hB : 1 ≤ B) (ht : Boost B s ∅ t) (wx : Wallet s X)
    (b : Budget s D D.width B) :
    Budget s (t+D) (t+D).width (5*B) ∧ Concentrated X (t+D) := by
  have lo (i) (hi : i ∈ s) : (t+D).width i ∈ Set.Icc B (5*B) := by
    obtain ⟨h₁,h₂⟩ := ht.high i (by simpa)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (b.bound i hi)
    simp only [Twist.width_add, Pi.add_apply]
    constructor <;> linarith
  have fit : (t+D).seam.Fits s (fun _ => B) := by simpa [ht.seam] using b.fits
  refine ⟨⟨fun _ _ => rfl, ?_, fit.mono (fun _ _ => by linarith)⟩, ?_⟩
  · intro i hi
    obtain ⟨h₁,h₂⟩ := lo i hi
    rw [abs_of_nonneg (by linarith : 0 ≤ (t+D).width i)]
    exact h₂
  · have k : (t+D).BigOn s 0 := by
      rw [Twist.BigOn, sub_zero]
      exact fit.mono (fun i hi => (lo i hi).1)
    have z := wx.upper_nil (Finset.Subset.refl _) k
    rw [sub_self] at z
    exact concentrated_iff.mpr z

public theorem addL {I P : Type*} [Fintype I] [LinearOrder I]
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ]
    [Controls P] [HasOrdinary P] [RefinesPole P]
    {D D' d : Twist I P Seam}
    (h : D + d ≤ D') (t : Twist I P Seam) : t + D + d ≤ t + D' := by
  rw [add_assoc]; gcongr

variable (f : Sat X Y d) (h : D + d ≤ D')

def along :
    (TMap.translate D).functor ⋙ RΓ X ⟶ (TMap.translate D').functor ⋙ RΓ Y where
  app t := (cech I).cochainFunctor.map (f.app _ _ (addL h t))
  naturality _ _ g := by
    let k (U : T) := (TMap.translate U).functor.map g
    change (cech I).cochainFunctor.map (X.map (k D)) ≫ _ =
      _ ≫ (cech I).cochainFunctor.map (Y.map (k D'))
    rw [← Functor.map_comp, ← Functor.map_comp, Sat.pre, Sat.post]

private theorem revSq {A : Type*} [Category* A] [Abelian A] [LengthInf A]
    {X₁ X₂ Y₁ Y₂ : A} (a : X₁ ≅ X₂) (b : Y₁ ≅ Y₂)
    {k : X₁ ⟶ Y₁} {k' : X₂ ⟶ Y₂} (z : k ≫ b.hom = a.hom ≫ k') :
    k' ≫ b.inv = a.inv ≫ k := by
  rw [← cancel_epi a.hom, ← Category.assoc, ← z, Category.assoc,
    b.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

/-- Grid-cost, total comparison-cone length. The constants depend only on the budget and
the number of active axes. -/
public theorem Fund.cone_bound {c : ℝ} (wy : Fund s Y c) (wx : Wallet s X) (hB : 1 ≤ B)
    (b : Budget s D D.width B) (b' : Budget s D' D'.width B)
    (hc : ∀ t, Clear s f (addL h t)) :
    amt (mappingCone ((cech I).cochainFunctor.map (f.app D D' h))) ≤
      3^s.card * ENNReal.ofReal
        (c * (2*(5*B))^s.card * ∑ i ∈ s, |D'.width i - D.width i|) := by
  have hr := cone_chinese (along f h) (wx.chinese.translate D) (wy.chinese.translate D')
  have h0 : Boost B s s (0:T) := ⟨rfl,by simp,by simp⟩
  have val (t : T) {a b : T} (ha : t+D = a) (hb : t+D' = b) (g : a+d ≤ b) :
      amt ((diagram (along f h)).obj t) =
      amt (mappingCone ((cech I).cochainFunctor.map (f.app _ _ g))) := by
    subst a b; rfl
  rw [← val 0 (zero_add _) (zero_add _) h]
  refine boosted hB hr (fun t ht => ?_) h0
  obtain ⟨β,C⟩ := ht.endgame hB wx b
  obtain ⟨β',C'⟩ := ht.endgame hB wy.toWallet b'
  let k := f.app _ _ (addL h t)
  have cost := (wy.ledger (t+D')).cost (fun _ => wx) (by linarith : 1 ≤ 5*B)
    (fun _ => β) (fun _ => β') (fun _ => f) (fun _ => addL h t) (fun _ => hc t)
  have cmp := amount_heart (mappingCone.les ((cech I).cochainFunctor.map k))
    C.isZero C'.isZero ((ΓzeroIso X).app _).symm ((ΓzeroIso Y).app _).symm
    ((sections I A).map k)
    (revSq _ _ (Cech.zeroIso_naturality k)) (wx.mono _ _ (hc t))
  rw [val t rfl rfl (addL h t)]
  apply cmp.trans
  simp at cost
  exact cost

/-- Total cost for touching increases, expressed in slot convention. -/
public theorem Fund.slot_bound {c : ℝ} (wx : Fund s X c) (hB : 1 ≤ B)
    (p : Cut T) (hp : Touch s p.val) (e : D + p.val = D')
    (b : Budget s D D.width B) (b' : Budget s D' D'.width B) :
    amt ((KSlot (RΓ X) [p]).obj D') ≤
      3^s.card * ENNReal.ofReal
        (c * (2*(5*B))^s.card * ∑ i ∈ s, |p.val.width i|) := by
  obtain rfl : D = D' - p.val := by rw [← e]; abel
  have z : D'-p.val + 0 ≤ D' := by simpa using sub_le_self D' p.property
  have q := wx.cone_bound (Sat.id X) z wx.toWallet hB b b' (fun t =>
    wx.toWallet.clear_inc (by simpa using hp) _)
  have k := Slot.oneAt p (RΓ X) D'
  have shift := amount_qi_expl k.hom (by infer_instance)
  rw [shift]
  simp at q
  exact q

end BSD.P3.Selvage

end OAI.NumberTheory.BirchSwinnertonDyer
