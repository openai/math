module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder.Aligned

/-!
# Depth comparison on both axes

The guard transports x-tail into y-tail, already covered by the y-scalar
on a contact predicated on a redundant y-window.

We also verify place matching and assemble the shift estimates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat P2 QSlot
open scoped ENNReal NNReal

variable {I P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [HasOrdinary P]

local notation "T" => Twist I P Seam

variable [Finite I] [LinearOrder I]
variable [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
variable {C A : Type*} [Category* C] [Category* A] [Abelian C] [Abelian A] [LengthInf A]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]

attribute [local instance] Abelian.hasFiniteBiproducts


variable {X : Sh I (Twist I P Seam) C} {Q : C ⥤ A} {c : ℝ} (S : Sounder X Q c)

open Common.Hodge

variable [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
variable {p : Nat.Primes} {i j : I}
variable {W : WindowActions p (TowerEnd X [window p j 1])}
variable (laws : W.Laws) (stamp : W.TowerStamp 1 Q)
variable {u v : ℝ≥0}

open RankCalc Filter

variable (ij : Twins i j) {E : Cut Seam}
variable {s : ℝ≥0} {x y : Twist I P Seam}


include S ij in
/-- A sufficiently long redundant window. -/
lemma reverse_extra (p : Nat.Primes) (hE : E.val.Compact) (s v : ℝ≥0) :
    ∀ᶠ t in atTop,
      Restr X (contactCuts p j i (revCut E) (t+v)) (contactCuts p i j E s) := by
  obtain ⟨q,k⟩ := window_live_iff.mp (S.inlet_live (p := p) ij hE s j)
  filter_upwards [eventually_ge_atTop q] with t ht
  simp only [Restr,contactCuts,seamCut_rev,List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl|rfl)
  · exact killed _ List.mem_cons_self
  · exact k.mono ((window p j).monotone' (ht.trans le_self_add))


include laws stamp

lemma covers_of_guard (hE : E.val.Compact) (t : ℝ≥0) (d : Cut T)
    (st : Step X x (contactCuts p j i E (t+v)) y (contactCuts p j i E (t+v)))
    (eq : x + d ≤ y)
    (rule : FrameRule (seamCut j i E) (window p j v) d)
    (B : Set ℝ) (a : TiltInt p)
    (ha : ∀ b ∈ B, Tilt.v a.val ≤ ↑((v : ℝ) * Real.exp b)) :
    Covers (S.inlet ij.symm p hE (t+v) y j (W.t (AInf.teich a))).coeHom
      (S.send (S.regular_contact p ij.ne.symm E _) (S.regular_contact p ij.ne.symm E _) st ≫
        (S.inlet ij.symm p hE (t+v) y j (W.time B)).coeHom) 0 := by
  have xy : (y - (window p j v : Cut T).val) + (window p j v : Cut T).val = y :=
    sub_add_cancel ..
  have s := S.contact_ses ij.symm hE (s := t) rfl xy
  let k := S.send (S.regular_contact p ij.ne.symm E _) (S.regular_contact p ij.ne.symm E _) st
  have h := (S.covers_left laws stamp ij.symm hE t xy B a ha).by_less (s.lift k (by
    rw [show k = S.send _ _ st from rfl, send_trans]
    exact S.send_zero _ _ _ (S.frame.killed_pair S.sheaf rule) eq))
  rwa [ctail, s.lift_f_assoc] at h


lemma covers_right (hE : E.val.Compact) (s : ℝ≥0)
    (eq : x + (window p i u : Cut T).val = y)
    (rule : FrameRule (seamCut j i (revCut E) : Cut T) (window p j v) (window p i u))
    (B : Set ℝ) (a : TiltInt p)
    (ha : ∀ b ∈ B, Tilt.v a.val ≤ ↑((v : ℝ) * Real.exp b)) :
    Covers (S.inlet ij p hE (s+u) y j (W.t (AInf.teich a))).coeHom
      (S.ctail ij E s eq ≫ (S.inlet ij p hE (s+u) y j (W.time B)).coeHom) 0 := by
  obtain ⟨t,rt,rb⟩ := ((S.reverse_extra ij p hE (s+u) v).and (S.reverse_extra ij p hE s v)).exists
  have rev : (revCut E).val.Compact := hE.transpose
  have r := S.regular_contact p ij.ne.symm (revCut E) (t+v)
  let c := S.send r (S.regular_contact p ij.ne E (s+u)) (x := y) (Step.self.mpr rt)
  let b := S.send r (S.regular_contact p ij.ne E s) (x := x) (Step.self.mpr rb)
  have : Epi b := S.epi_nil p _ _ _
    (S.nil_contact p ij.symm rev _) (S.nil_contact p ij hE _)
  have xy : x ≤ y := by rw [← eq]; exact le_add_of_nonneg_right (window p i u : Cut T).2
  refine (S.covers_of_guard laws stamp ij rev t _ (.inc xy) eq.le rule B a ha).push c b c
    (S.send_listen ..) ?_
  unfold c b inlet ctail
  rw [Category.assoc, ← S.send_listen _ _ _ _ _ (S.inlet_live ij hE (s+u) j)]
  simp


omit laws stamp

open TopologicalSpace

lemma apart_sectors (U V : Clopens (PhasePlace p)) (d e : ℝ)
    (h : ∀ w ∈ U, w ∉ V) : apart (Pole.wsector U d) (Pole.wsector V e) := by
  rintro (w|t)
  · rw [Pole.wsector_inl, Pole.wsector_inl]
    split_ifs <;> first | exact .inl rfl | exact .inr rfl | exact False.elim (h _ ‹_› ‹_›)
  · exact .inl (Pole.wsector_inr ..)

include S in
omit [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q] in
lemma unit_sector [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    {p : Nat.Primes} {j : I} {ps} (U V : Clopens (PhasePlace p)) (s t : ℝ≥0)
    (h : ∀ w ∈ U, w ∉ V)
    (k : Killed (QSlot X ps) (wsector V j t)) :
    UnitCut (QSlot X ps) (wsector U j s) := by
  let w (U : Clopens (PhasePlace p)) (s : ℝ≥0) : Cut P :=
    ⟨ordinary P (Pole.wsector U s), by
      simpa using OrderHomClass.monotone (ordinary P) (OrderHomClass.monotone (Pole.wsector U) s.coe_nonneg)⟩
  exact S.deck.unit_apart (a := w U s) (b := w V t)
    (RefinesPole.apart_ordinary (apart_sectors U V s t h)) k


include S in
lemma place_sector_zero {n : ℕ} (tW : W.TowerStamp n Q)
    {ps} (lp : Live X [window p j 1] ps)
    (V : Clopens (PhasePlace p)) (t : ℝ≥0)
    (k : Killed (QSlot X ps) (wsector Vᶜ j t)) :
    TowerEnd.slot ps lp (W.place V) = 0 := by
  apply NatTrans.ext
  funext d
  have u := S.unit_sector V Vᶜ t t (fun _ h h' => h' h) k
  have := u.inc_iso d
  rw [← cancel_epi (inc _ (wsector V j t) d),
    tW.place ps lp t (k.mono (wsector_le_window ..))]
  exact comp_zero.symm


section
omit [HasOrdinary P] [Finite I] [LinearOrder I] [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]

lemma mul_zero_res [HasOrdinary P] [Finite I] [LinearOrder I]
    [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
    {C : Type*} [Category* C] [Abelian C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I (Twist I P Seam) C} {us vs ps qs}
    (h : Restr X ps qs) (lu : Live X us ps) (lv : Live X vs ps)
    (a : TowerEnd X us) (b : TowerEnd X vs)
    (ha : ∀ d, Kills (QSlot X ps) qs ((TowerEnd.slot ps lu a).app d))
    (hb : TowerEnd.slot qs (lv.res h) b = 0) :
    TowerEnd.slot ps lu a * TowerEnd.slot ps lv b = 0 := by
  apply NatTrans.ext
  funext d
  change (TowerEnd.slot ps lv b).app d ≫ (TowerEnd.slot ps lu a).app d = 0
  obtain ⟨f,e⟩ := (res_isQuotient h d).factors _ (ha d)
  rw [← e, ← Category.assoc, ← NatTrans.comp_app,
    ← TowerEnd.res_slot, hb]
  rw [NatTrans.comp_app]
  change ((res X ps qs h).app d ≫ (0 : (QSlot X qs).obj d ⟶ _)) ≫ f = 0
  rw [Category.assoc, zero_comp, comp_zero]


private lemma kills2 [HasOrdinary P] [Finite I] [LinearOrder I]
    [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
    {C : Type*} [Category* C] [Abelian C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I (Twist I P Seam) C}
    {ps} {d : T} {m n : Cut T} {f : (QSlot X ps).obj d ⟶ (QSlot X ps).obj d}
    (k : Killed (QSlot X ps) m) (h : inc (QSlot X ps) n d ≫ f = 0) :
    Kills (QSlot X ps) [m,n] f := by
  simp only [Kills,List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl)
  · rw [k d, zero_comp]
  · exact h

end

variable {L : WindowActions p (TowerEnd X [window p i 1])}

include stamp


lemma place_incompatible (tL : L.TowerStamp 1 Q)
    (hE : E.val.Compact) (s : ℝ≥0) (d : T)
    (U V : Clopens (PhasePlace p))
    (h : ∀ x, 0 < E.val x → ∀ u v : PhasePlace p,
      x.g • v.val = u.val → u ∈ U → v ∉ V) :
    S.wire p ij.ne hE s d (pairL X p i j (L.place U) * pairR X p i j (W.place V)) = 0 := by
  obtain ⟨t,rule⟩ := exists_rule_wsector (P := P) U Vᶜ s hE h ij.ne
  have r : Restr X (contactCuts p i j E s) [seamCut i j E, wsector U i s] := by
    simp only [Restr, contactCuts, List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl)
    · exact killed _ List.mem_cons_self
    · exact (killed _ (by simp)).mono (wsector_le_window U i s)
  rw [map_mul, S.inlet_L ij, S.inlet_R ij]
  simp only [inlet,listen,RingHom.comp_apply,← map_mul]
  rw [mul_zero_res r, _root_.map_zero]
  · intro x
    exact kills2 (killed X List.mem_cons_self) (tL.place _ _ _ (killed _ (by simp [contactCuts])) U x)
  · exact S.place_sector_zero stamp _ V t (S.frame.killed_pair S.sheaf rule)

include laws

lemma shiftContact_impl (hL : L.Laws) (tL : L.TowerStamp 1 Q) :
    ShiftContact S p ij (L.map (pairL X p i j)) (W.map (pairR X p i j)) where
  rowRank_shift hE s d _ _ a ha u :=
    S.rowRank_eq_shift hL tL ij hE s (u := u) rfl a ha
  rank_shift hE s d a ha u :=
    S.rank_eq_shift hL tL ij hE s (u := u) rfl a ha
  rowRank_nsmul hE s d _ _ a ha :=
    S.rowRank_amp p ij hE s d a fun u _ =>
      S.rowRank_eq_shift hL tL ij hE s (u := u) rfl a ha
  rank_nsmul hE s d e idem he :=
    S.rank_amp p ij hE s d e idem fun u _ =>
      S.rank_eq_shift hL tL ij hE s (u := u) rfl e he
  rank_left hE s u d e h B hB a ha := by
    refine S.rank_compare hL tL ij hE s (sub_add_cancel ..) e h _ _ (h.t _) (h.time B) hB ?_
    simp only [WindowActions.map_t, WindowActions.map_time_apply, S.inlet_L ij]
    exact S.covers_left hL tL ij hE s (sub_add_cancel ..) B a ha
  rank_right hE s u v d rule e h h' B hB a ha := by
    refine S.rank_compare hL tL ij hE s (sub_add_cancel ..) e h _ _ (h'.t _) (h'.time B) hB ?_
    simp only [WindowActions.map_t, WindowActions.map_time_apply, S.inlet_R ij]
    exact S.covers_right laws stamp ij hE s (sub_add_cancel ..) rule B a ha
  place := S.place_incompatible stamp ij tL

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder
