module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.PilotPrelim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ZoneReads
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WZone.ZoneColors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.WordFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sector

/-!
# A sector selector for pin operations

As for crossings, but no fee here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 SharedCat _root_.CategoryTheory CategoryTheory Limits WZone
open scoped SharedCat.Cut Classical

variable {p : Nat.Primes} {I : Type} {i : I} {v : Place ℚ} {s t : Cut ℝ}
variable {x y : Wrd I} {a : WAtom x y}

private lemma gate (ha : a.WFAt p) (hk : a.key = .pin i v s) {n : ℕ}
    (M : Matrix y.ι x.ι (ZMod (p.val ^ n))) (t : Cut ℝ) :
    ∃ b : Cut Pole, b ≤ WKey.duration v t ∧
      ∀ g : I → GQ, b.val (g i • PlaceOver.origin v).lab =
        if a.testMat p n (a.key.label g) = M then t.val else 0 := by
  obtain ⟨F,hF⟩ := (ha.eventually_readsAt n).exists
  let f (c : Place F) : ℝ :=
    if ∃ g : I → GQ, pinColor F v (g i) = c ∧ a.testMat p n (a.key.label g) = M
    then t.val else 0
  have hf : IsLocallyConstant f := fun _ => isOpen_discrete _
  let φ : LocallyConstant (PlaceOver v) ℝ := ⟨_,hf.comp_continuous
    ((AbsPlace.continuous_res _).comp continuous_subtype_val)⟩
  refine ⟨⟨Pole.extendPlace φ,?_⟩,?_,?_⟩
  · intro z
    induction z using PlaceOver.lab_cases v with
    | onLab w =>
      rw [Pole.extendPlace_lab]
      change 0 ≤ f _
      unfold f
      split
      · exact t.2
      · rfl
    | off _ h => rw [Pole.extendPlace_off φ h]; exact le_rfl
  · intro z
    change Pole.extendPlace φ z ≤ _
    induction z using PlaceOver.lab_cases v with
    | onLab w =>
      apply le_trans _ (WKey.duration_on v t w).ge
      rw [Pole.extendPlace_lab]
      change f _ ≤ _
      unfold f
      split
      · rfl
      · exact t.2
    | off _ h => rw [Pole.extendPlace_off φ h]; exact (WKey.duration v t).2 _
  · intro g
    change Pole.extendPlace φ _ = _
    rw [Pole.extendPlace_lab]
    change f (pinColor F v (g i)) = _
    unfold f
    split
    · next h =>
      obtain ⟨_,hs,hm⟩ := h
      rw [ite_eq_left ((hF (by rw [hk]; exact hs)).symm.trans hm)]
    · next h => rw [ite_eq_right (fun e => h ⟨_,rfl,e⟩)]

private lemma pair (ha : a.WFAt p) (hk : a.key = .pin i v s) {n : ℕ}
    (M : Matrix y.ι x.ι (ZMod (p.val ^ n))) (t : Cut ℝ) :
    ∃ b c : Cut Pole, b + c = WKey.duration v t ∧ apart b.val c.val ∧
      ∀ r ≤ (pin i v (WKey.duration v t)), ∀ g, a.Steady p n r g →
        if M = a.testMat p n (a.key.label g) then r ≤ pin i v b else r ≤ pin i v c := by
  obtain ⟨b,hb,bg⟩ := gate ha hk M t
  let c := Cut.diff hb
  have dt (w : PlaceOver v) : (WKey.duration v t).val w.lab = t.val :=
    WKey.duration_on ..
  have cg (g : I → GQ) : c.val (g i • PlaceOver.origin v).lab =
      if a.testMat p n (a.key.label g) = M then 0 else t.val := by
    change (WKey.duration v t).val _ - b.val _ = _
    rw [dt,bg]
    split <;> simp
  have cover (w : PlaceOver v) : ∃ g : I → GQ, g i • PlaceOver.origin v = w :=
    let ⟨g,h⟩ := MulAction.exists_smul_eq GQ (PlaceOver.origin v) w
    ⟨fun _ => g,h⟩
  refine ⟨b,c,Cut.add_diff hb,?_,?_⟩
  · intro z
    induction z using PlaceOver.lab_cases v with
    | onLab w =>
      obtain ⟨g,rfl⟩ := cover w
      rw [bg,cg]
      split <;> simp
    | off _ h => exact Or.inl ((show Over v b from ⟨_,hb⟩).off h)
  · intro r hr g hg
    cases hr with
    | @pin _ _ q _ hq =>
      have h : Over v q := ⟨_,hq⟩
      have le (d : Cut Pole)
          (e : ∀ g', a.testMat p n (a.key.label g') = a.testMat p n (a.key.label g) →
            d.val (g' i • PlaceOver.origin v).lab = t.val) :
          pin i v q ≤ pin i v d := by
        refine Under.pin (h.le ?_)
        intro w
        by_cases hp : 0 < q.val w.lab
        · obtain ⟨g',rfl⟩ := cover w
          rw [e _ (hg.eq g' hp)]
          exact (hq _).trans (dt _).le
        · exact (not_lt.mp hp).trans (d.2 _)
      split
      · next he => exact le b (fun _ ht => by rw [bg,ht,ite_eq_left he.symm])
      · next he => exact le c (fun _ ht => by rw [cg,ht,ite_eq_right (Ne.symm he)])

variable {R : Realization} [R.World] [Finite I] [LinearOrder I] (S : Sense R p I)

private lemma killed_iso {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C : Type*} [Category* C] [Abelian C] {F : T ⥤ C} {d : Cut T}
    (h : QSlot.Killed F d) (hi : ∀ t, IsIso (QSlot.inc F d t)) : QSlot.Killed F 0 := by
  intro t
  rw [← cancel_epi (QSlot.inc F d (t-(0 : Cut T))), h _, zero_comp, zero_comp]

private lemma killed_ordPin_pair (i : I) {b c : Cut Pole} (ap : apart b.val c.val) :
    S.Killed [STw.ordPin p i c, STw.ordPin p i b] 0 := by
  intro x
  have kb := S.killed (show STw.ordPin p i b ∈ [STw.ordPin p i c,STw.ordPin p i b] by simp)
  have kc := S.killed (show STw.ordPin p i c ∈ [STw.ordPin p i c,STw.ordPin p i b] by simp)
  exact killed_iso (kc x) (S.iso_inc_of_acyclic x (S.acyclic_ordPin_pair x i ap) kb)

abbrev port (i : I) (v : Place ℚ) (t : Cut ℝ) := pin i v (WKey.duration v t)

lemma pin_selector (ha : a.WFAt p) (hk : a.key = .pin i v s)
    (M : Matrix y.ι x.ι (ZMod (p.val ^ S.n))) (t : Cut ℝ) :
    ∃ f : Sat (S.slot y ((port i v t).scuts p)) (S.slot y ((port i v t).scuts p)) 0,
      ∀ r ≤ port i v t, ∀ g, a.Steady p S.n r g →
        ∀ h : S.Restr ((port i v t).scuts p) (r.scuts p),
          f.descend (h y) (h y) =
            if M = a.testMat p S.n (a.key.label g) then Sat.id _ else 0 := by
  obtain ⟨b,c,e,ap,h⟩ := pair ha hk M t
  have lb : pin i v b ≤ port i v t := Under.pin (le_self_add.trans e.le)
  have lc : pin i v c ≤ port i v t := Under.pin (le_add_self.trans e.le)
  have reg := S.reg_of_acyclic y (S.acyclic_ordPin_pair y i ap)
    (S.killed (List.mem_singleton_self _))
  obtain ⟨f,hb,hc⟩ := projector_pair (by rw [← map_add,e]) reg
    (S.killed_ordPin_pair i ap y) (S.restr_zone lb y) (S.restr_zone lc y)
  refine ⟨f,fun r hr g hg _ => ?_⟩
  have hz := h r hr g hg
  split at hz
  · next eq =>
      have := congrArg (fun u => u.descend (S.restr_zone hz y) (S.restr_zone hz y)) hb
      rw [ite_eq_left eq]
      simpa only [Sat.descend_descend,Sat.descend_relax,Sat.descend_id] using! this
  · next ne =>
      have := congrArg (fun u => u.descend (S.restr_zone hz y) (S.restr_zone hz y)) hc
      rw [ite_eq_right ne]
      simpa only [Sat.descend_descend,Sat.descend_zero] using! this

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
