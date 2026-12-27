module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Gear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder.Clean
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameGrid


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
variable {W : WindowActions p (TowerEnd X [window p i 1])}
variable (laws : W.Laws) (stamp : W.TowerStamp 1 Q)
variable {u v : ℝ≥0}

open RankCalc Filter

variable (ij : Twins i j) {E : Cut Seam}
variable {s : ℝ≥0} {x y : Twist I P Seam}


include S in
omit [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q] in
lemma wide_window [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    {p : Nat.Primes} {i : I} {u : ℝ≥0} {x y : Twist I P Seam}
    (eq : x + (window p i u : Cut T).val = y)
    (h : y.Wide) (s : ℝ≥0) : Concentrated (QSlot X [window p i s]) x := by
  subst y
  rw [Twist.Wide,Twist.WideWith,Twist.BigOn,sub_zero] at h
  refine S.frame.gates_concentrated S.sheaf (vs := [i]) ?_ (by simp)
    (a := (x + (window p i u : Cut T).val).width) ?_ ?_
  · exact .cons ⟨windowPole P p s,rfl⟩ .nil
  · simpa [window_eq_unary] using h
  · intro k hk
    simp only [List.mem_singleton] at hk
    simp [window_eq_unary,hk]

include ij in
lemma wide_length (eq : x + (window p i u : Cut T).val = y)
    (h : y.Wide) (s : ℝ≥0) :
    len (S.read [window p i s] (S.regular _) x) =
      c * (s * Real.log p.val) * y.width j := by
  rw [S.len_window p ij s x (S.wide_window eq h s)]
  simp [← eq, window_eq_unary, ij.ne.symm]

omit [Finite I] [LinearOrder I] [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P] in
lemma stripe_window [Finite I] [LinearOrder I]
    [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
    {p : Nat.Primes} {i : I} {u s : ℝ≥0} {x y : Twist I P Seam} {w : ℝ≥0}
    (h : s + u = w) (eq : x + (window p i u : Cut T).val = y) :
    Stripe x y [window p i s] [window p i w] [window p i u] :=
  .tail eq (by rw [← map_add, h])


include ij laws stamp in
lemma gear_rank (g : Gear p u v) (h : y.Wide) {d d' : ℝ≥0} (eq : d' + v = d) :
    c * (d' * Real.log p.val) * y.width j ≤
      rk (S.radio p i d y (g.op W)).coeHom := by
  let x := y - (window p i d' : Cut T).val
  have xy : x + (window p i d' : Cut T).val = y := sub_add_cancel ..
  have t := stripe_window ((add_comm ..).trans eq) xy
  have k := S.stripe_ses t (S.regular _) (S.regular _) (S.regular _) (S.wide_window xy h v)
  have := k.epi
  have r := rk_le_of_kernel _ _ (fun Z a ha => S.gear_kernel stamp g eq.le y t.snd.step Z a ha laws)
  rw [rk_of_epi, S.wide_length ij (p := p) (u := 0) (by simp) h] at r
  exact r


open Topology

include ij laws stamp in
lemma gear_rank_approx (u s : ℝ≥0) (h : y.Wide) {ε : ℝ} (pos : 0 < ε) :
    ∃ (v : ℝ≥0) (g : Gear p u v), c * (s * Real.log p.val) * y.width j ≤
      rk (S.radio p i (s+u) y (g.op W)).coeHom + ε := by
  let f (t : ℝ≥0) := c * (t * Real.log p.val) * y.width j
  have ev : ∀ᶠ t in 𝓝 (0:ℝ≥0), f s < f (s-t) + ε :=
    (isOpen_lt continuous_const (by unfold f; fun_prop)).mem_nhds (by simpa)
  obtain ⟨t,ht,cost⟩ := ((frequently_gt_nhds 0).and_eventually ev).exists
  obtain ⟨g⟩ := Gear.nonempty p (lt_add_of_pos_right u ht)
  refine ⟨_,g,cost.le.trans (add_le_add ?_ le_rfl)⟩
  rcases le_total s t with le|le
  · simpa [f,tsub_eq_zero_of_le le] using rk_nonneg (S.radio p i (s+u) y (g.op W)).coeHom
  · exact S.gear_rank laws stamp ij g h
      (by rw [add_comm u, ← add_assoc, tsub_add_cancel_of_le le])


abbrev wtail (s : ℝ≥0) (eq : x + (window p i u : Cut T).val = y) :=
  S.send (S.regular _) (S.regular _) (stripe_window (s := s) rfl eq).fst.step

include ij laws stamp in
lemma gear_wtail (s : ℝ≥0) (eq : x + (window p i u : Cut T).val = y)
    (h : y.Wide) {ε : ℝ} (pos : 0 < ε) :
    ∃ (v : ℝ≥0) (g : Gear p u v),
      Covers (S.radio p i (s+u) y (g.op W)).coeHom (S.wtail s eq) ε := by
  obtain ⟨v,g,le⟩ := S.gear_rank_approx laws stamp ij u s h pos
  let t := stripe_window (s := s) rfl eq
  have k := S.stripe_ses t (S.regular _) (S.regular _) (S.regular _) (S.wide_window eq h s)
  refine ⟨v,g,Covers.by_ses k ?_ (by rwa [S.wide_length ij eq h])⟩
  rw [radio, ← S.send_listen _ _ _ _ _ (window_live X p i u),
    S.gear_zero stamp g _ _ y (killed _ List.mem_cons_self)]
  exact comp_zero


local notation "ray" => Atlas.rays I Seam (atlas P)

lemma epi_high {ps qs} (rp : Regular X ps) (rq : Regular X qs) (h : Restr X ps qs) :
    ∀ᶠ x in (ray).high, Epi (S.send rp rq (x := x) (Step.self.mpr h)) := by
  filter_upwards [rq.isProjection_high (S.frame.toInertia.concentratedHigh (atlas P))]
    with x hx
  apply S.send_epi
  have := hx.epi
  exact epi_of_epi_fac (h := (Γmap (π X qs)).app x)
    (f := (Γmap (π X ps)).app x) (by simp [Step.π_sections])

lemma epi_nil (p : Nat.Primes) {ps qs} (rp : Regular X ps) (rq : Regular X qs)
    (h : Step X x ps x qs)
    (np : ∀ i, Nil (QSlot X ps) (window p i 1))
    (nq : ∀ i, Nil (QSlot X qs) (window p i 1)) : Epi (S.send rp rq h) := by
  obtain ⟨u,e,t⟩ := S.reach p x (S.epi_high rp rq (Step.self.mp h))
  have le := le_add_of_nonneg_right (a := x) u.2
  have i := S.send_unit rp (.inc le) rfl (t _ np)
  have j := S.send_unit rq (.inc le) rfl (t _ nq)
  have eq : _ = S.send rp rq h :=
    (show S.send rp rp (.inc le) ≫
        S.send rp rq (Step.self.mpr (Step.self.mp h)) ≫ inv (S.send rq rq (.inc le)) =
        S.send rp rq h from by rw [← Category.assoc, IsIso.comp_inv_eq]; simp)
  rw [← eq]
  infer_instance


abbrev ctail (E : Cut Seam) (s : ℝ≥0) (eq : x + (window p i u : Cut T).val = y) :=
  S.send (S.regular_contact p ij.ne E s) (S.regular_contact p ij.ne E (s+u))
    (stripe_contact p rfl eq).fst.step

lemma mono_ctail (E : Cut Seam) (s : ℝ≥0)
    (eq : x + (window p i u : Cut T).val = y) :
    Mono (S.ctail ij E s eq) :=
  S.stripe_mono (stripe_contact p rfl eq) _ _ (S.regular_contact p ij.ne E u)

include S in
omit [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q] in
lemma inlet_live [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    {p : Nat.Primes} {i j : I} (ij : Twins i j) {E : Cut Seam}
    (hE : E.val.Compact) (s : ℝ≥0) (k : I) :
    Live X [window p k 1] (contactCuts p i j E s) :=
  .single (S.nil_contact p ij hE s k)

abbrev inlet (p : Nat.Primes) (hE : E.val.Compact) (s : ℝ≥0) (y : T) (k : I) :=
  S.listen _ (S.regular_contact p ij.ne E s) y _ (S.inlet_live ij hE s k)

lemma inlet_L (hE : E.val.Compact) (s : ℝ≥0) (y : T) (a) :
    S.wire p ij.ne hE s y (pairL X p i j a) = S.inlet ij p hE s y i a := rfl

lemma inlet_R (hE : E.val.Compact) (s : ℝ≥0) (y : T) (a) :
    S.wire p ij.ne hE s y (pairR X p i j a) = S.inlet ij p hE s y j a := rfl


include laws stamp

/-- At high sections an approximate scalar covers the tail up to ε. -/
lemma gear_ctail_high (hE : E.val.Compact) (u s : ℝ≥0) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ x in (ray).high,
      ∀ (y : T) (eq : x + (window p i u : Cut T).val = y),
        ∃ (v : ℝ≥0) (g : Gear p u v),
          Covers (S.inlet ij p hE (s+u) y i (g.op W)).coeHom (S.ctail ij E s eq) ε := by
  have r (s) : Restr X [window p i s] (contactCuts p i j E s) := by
    simp only [Restr, List.mem_singleton]
    rintro _ rfl
    exact killed _ (by simp [contactCuts])
  filter_upwards [S.epi_high (S.regular _) (S.regular_contact p ij.ne E s) (r s),
    ((ray).high_shift (window p i u : Cut T).val).eventually (atlas P).wide_high] with x epi hw y eq
  have wide : y.Wide := by subst y; exact hw
  obtain ⟨v,g,h⟩ := S.gear_wtail laws stamp ij s eq wide pos
  let a := S.send (S.regular _) (S.regular_contact p ij.ne E (s+u))
    (x := y) (Step.self.mpr (r _))
  refine ⟨v,g,h.push a
    (S.send (S.regular _) (S.regular_contact p ij.ne E s)
      (x := x) (Step.self.mpr (r _))) a ?_ ?_⟩
  · exact S.send_listen ..
  · simp [a, ctail, wtail]


/-- Approximate translation at contact. -/
lemma gear_ctail (hE : E.val.Compact) (s : ℝ≥0)
    (eq : x + (window p i u : Cut T).val = y) {ε : ℝ} (pos : 0 < ε) :
    ∃ (v : ℝ≥0) (g : Gear p u v),
      Covers (S.inlet ij p hE (s+u) y i (g.op W)).coeHom (S.ctail ij E s eq) ε := by
  obtain ⟨c,h,unit⟩ := S.reach p x (S.gear_ctail_high laws stamp ij hE u s pos)
  obtain ⟨v,g,k⟩ := h (y + c.val) (by rw [add_right_comm, eq])
  let a (t : ℝ≥0) (d : T) := S.send (S.regular_contact p ij.ne E t) (S.regular_contact p ij.ne E t)
    (x := d) (y := d + c.val) (.inc (le_add_of_nonneg_right c.2))
  have iso t d : IsIso (a t d) := S.send_unit _ _ rfl (unit _ (S.nil_contact p ij hE t))
  refine ⟨v,g,k.pull (a (s+u) y) (a s x) (a (s+u) y) ?_ ?_⟩
  · exact S.send_listen ..
  · simp [a,ctail]


/-- Exact depth coverage on the aligned axis. -/
lemma covers_left (hE : E.val.Compact) (s : ℝ≥0)
    (eq : x + (window p i u : Cut T).val = y)
    (B : Set ℝ) (a : TiltInt p)
    (ha : ∀ t ∈ B, Tilt.v a.val ≤ ↑((u : ℝ) * Real.exp t)) :
    Covers (S.inlet ij p hE (s+u) y i (W.t (AInf.teich a))).coeHom
      (S.ctail ij E s eq ≫ (S.inlet ij p hE (s+u) y i (W.time B)).coeHom) 0 := by
  apply Covers.approx
  intro ε pos
  obtain ⟨v,g,h⟩ := S.gear_ctail laws stamp ij hE s eq pos
  obtain ⟨b,hb⟩ := g.time_dvd laws B a ha
  let f := S.inlet ij p hE (s+u) y i
  refine (h.post _).by_more (f b).coeHom ?_
  simp only [f, ← End.coeHom_mul, ← map_mul, hb]


omit laws stamp

lemma contact_ses (hE : E.val.Compact) {t : ℝ≥0} (sum : s + u = t)
    (eq : x + (window p i u : Cut T).val = y) :
    IsSES
      (S.send (S.regular_contact p ij.ne E s) (S.regular_contact p ij.ne E t)
        (stripe_contact p sum eq).fst.step)
      (S.send (S.regular_contact p ij.ne E t) (S.regular_contact p ij.ne E u)
        (stripe_contact p sum eq).snd.step) :=
  S.stripe_ses (stripe_contact p sum eq) _ _ _ (S.concentrated_contact p ij hE s x)



local notation "L" => W.map (pairL X p i j)
local notation "Op" => TowerEnd X (pairAxes p i j)

include laws stamp

/-- Translation invariance of joint kernel codimension. -/
lemma rowRank_eq_shift (hE : E.val.Compact) (s : ℝ≥0)
    (eq : x + (window p i u : Cut T).val = y)
    {κ : Type*} [Finite κ] (a : κ → Op) (ha : ∀ k, (L).Calm (a k)) :
    S.rowRank p ij.ne hE s y a = S.rowRank p ij.ne hE s x a := by
  let z := y - (window p i s : Cut T).val
  rw [rowRank_eq,rowRank_eq]
  apply row_eq_of_bridge _ _ (fun k => (S.wire p ij.ne hE (s+u) y (a k)).coeHom)
    _ (S.contact_ses ij hE (add_comm u s) (x := z) (y := y) (sub_add_cancel ..))
    (S.contact_ses ij hE rfl eq) (fun _ => S.send_listen ..) (fun _ => S.send_listen ..)
  swap; · exact (S.len_contact p ij hE s y).trans (S.len_contact p ij hE s x).symm
  intro ε pos
  obtain ⟨v,g,h⟩ := S.gear_ctail laws stamp ij hE s eq pos
  refine ⟨_,fun k => ?_,?_,?_,h⟩
  · rw [← S.inlet_L, g.map]
    simp only [← End.coeHom_mul, ← map_mul, (g.commute (ha k)).eq]
  · rw [inlet, S.send_listen _ _ _ _ (S.inlet_live ij hE u i),
      S.gear_zero stamp g _ _ _ (killed _ (by simp [contactCuts]))]
    exact zero_comp
  · rw [inlet, ← S.send_listen _ _ _ _ _ (S.inlet_live ij hE u i),
      S.gear_zero stamp g _ _ _ (killed _ (by simp [contactCuts]))]
    exact comp_zero

lemma rank_eq_shift (hE : E.val.Compact) (s : ℝ≥0)
    (eq : x + (window p i u : Cut T).val = y)
    (a : Op) (ha : (L).Calm a) :
    S.rank p ij.ne hE s y a = S.rank p ij.ne hE s x a := by
  simp only [← rowRank_single]
  exact S.rowRank_eq_shift laws stamp ij hE s eq _ (fun _ => ha)

/-- If scalar a covers the tail on event b,
compare the ranks of e supported there. -/
lemma rank_compare (hE : E.val.Compact) (s : ℝ≥0)
    (eq : x + (window p i u : Cut T).val = y)
    (e : Op) (he : (L).Calm e)
    (a b : Op) (ha : Commute a e) (hb : Commute b e) (hbe : b * e = e)
    (h : Covers (S.wire p ij.ne hE (s+u) y a).coeHom
      (S.ctail ij E s eq ≫ (S.wire p ij.ne hE (s+u) y b).coeHom) 0) :
    S.rank p ij.ne hE s y e ≤ S.rank p ij.ne hE (s+u) y (a * e) := by
  rw [S.rank_eq_shift laws stamp ij hE s eq e he]
  have r := h (S.wire p ij.ne hE (s+u) y e).coeHom
  rw [add_zero, Category.assoc, ← End.coeHom_mul, ← map_mul, ← hb.eq, hbe,
    ← End.coeHom_mul, ← map_mul, ← ha.eq] at r
  have k : S.ctail ij E s eq ≫ (S.wire p ij.ne hE (s+u) y e).coeHom =
      (S.wire p ij.ne hE s x e).coeHom ≫ _ := S.send_listen ..
  have := S.mono_ctail ij E s eq
  rw [k, rk_comp_mono] at r
  exact r

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder
