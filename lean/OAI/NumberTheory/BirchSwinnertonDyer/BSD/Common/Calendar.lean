module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.LiftProfile.Reads
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BoundedReading

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open FrameGrid Seat

lemma FrameGrid.Seat.eval_gap {R A : Type} [CommRing R] [AddCommGroup A]
    {P : FrameGrid R A A} {r n : ℕ} {M : Seat P r} {y : Row r} {s : M.J} {t}
    (h : M.u y = n • s + M.tor t) (z : Row r) :
    P.h.mul n (s.eval z) = (dot t z).toMul⁻¹ • (M.u y).eval z := by
  rw [← BlochPt.nsmul_eval,h,BlochPt.add_eval,BlochPt.torus_eval,dot_apply]
  conv => rhs; enter [2,2]; rw [← one_smul Rˣ ((n • s).eval z)]
  rw [P.h_add_smul _ _ (by rw [BlochPt.snd_eval,P.h.idx_zero]),
    P.h.add_zero_of (by rw [BlochPt.snd_eval]),one_mul,inv_smul_smul]

namespace LiftFile

open Function _root_.CategoryTheory CategoryTheory BSDSpec.Conductor P8

variable {A : AV ℚ} {P : Biext A.toGS A.toGS} {r : ℕ} (C : LiftFile A.toGS r)

def pageArrow (p : Nat.Primes) : (C.integral p).Arrow (C.M.atSeat C.marks (adic p)) :=
  ⟨_,_,(C.sheet p).send,C.match_lift p⟩

lemma page_eval (p : Nat.Primes) (y z) :
    (C.sheet p).send.app (((C.integral p).u y).eval z) =
      C.M.map (adic p) (g := adic p) rfl ((C.marks.u y).eval z) := by
  change (C.pageArrow p).f.app _ = (C.M.moveSeat C.marks (adic p)).f.app _
  rw [Arrow.app_eval,Arrow.points_u,Arrow.app_eval,Arrow.points_u]

lemma page_point (p : Nat.Primes) (y) : (C.sheet p).G.points ((C.integral p).point y) =
    A.extend ℚ ℚ_[p] (C.marks.point y) :=
  ((C.pageArrow p).g_point _).trans ((C.M.moveSeat C.marks (adic p)).g_point _).symm

variable {C} {q : Nat.Primes} {n : ℕ}

lemma has_gap (hg : C.Good q) {y}
    (h : A.localizeShort n q (Modn.mk n (C.marks.point y)) = 0) :
    ∃ s t, (C.integral q).u y = n • s + (C.integral q).tor t := by
  obtain ⟨v,hv⟩ := (Modn.mk_eq_zero n (A.extend ℚ ℚ_[q] (C.marks.point y))).mp h
  obtain ⟨a,rfl⟩ := (adic_bijective hg).surjective v
  obtain ⟨s,rfl⟩ := (C.sheet q).L.seat_base (C.integral q) a
  have e : (n • s).base = ((C.integral q).u y).base := (adic_bijective hg).injective (by
    rw [BlochPt.nsmul_base,u_base,map_nsmul,C.page_point,hv])
  obtain ⟨t,ht⟩ := BlochPt.exists_torus_add e
  exact ⟨s,t,ht.symm.trans (add_comm ..)⟩

variable [NeZero n] {p : Nat.Primes} (hn : ∃ a, n = p.val ^ a)
    (hc : A.ComponentUnit p.val)

include hn hc in
lemma gap_cost {m : ℤ} (F : C.M.Morphism P (𝟙 _) (m • 𝟙 _))
    (χ : Character q n) (y z)
    (hy : (χ.wheel A).absolute.IsLocal (C.marks.point y))
    (hz : (χ.wheel A).absolute.IsLocal (m • C.marks.point z))
    (s t) (he : (C.integral q).u y = n • s + (C.integral q).tor t)
    (u : (ZMod q.val)ˣ) (hu : reduce q (dot t z).toMul.val = ZMod.cast u.val) :
    χ.contact P (C.marks.point y) (m • C.marks.point z) = QModZ.ofZMod n (χ u) := by
  let f := F.app (.id ℚ) ((C.marks.u y).eval z)
  have hf : (P.obj (.id ℚ)).fst f = C.marks.point y := by simp [f,F.fst_app]
  have hs : (P.obj (.id ℚ)).snd f = m • C.marks.point z := by simp [f,F.snd_app,point,dot_apply,Finset.smul_sum]
  have marked (l) :
      F.app (adic l) ((C.sheet l).send.app (((C.integral l).u y).eval z)) =
        P.map (adic l) rfl f := by rw [C.page_eval]; exact F.naturality ..
  obtain ⟨D⟩ := (χ.wheel A).window_nonempty P f hf hs
  have cyc := χ.wheel_cyclo A
  rw [Character.contact, ← D.cost_sum hy hz, finsum_eq_single _ (.finite (ratPlace q))]
  swap
  · intro v hne
    cases v with
    | infinite w =>
        rw [show w = ratInf from Subsingleton.elim ..]
        exact D.cost_split hy hz cyc.split
    | finite l =>
        change Nat.Primes at l
        have h : l ≠ q := by rintro rfl; exact hne rfl
        refine D.cost_unram hy hz hf hs (cyc.unram h) (C.sheet l).G ?_ (C.sheet l).L
          ((C.sheet l).matchLine.trans (F.bc (adic l))) _ (marked l)
        exact ⟨inferInstance, inferInstance, (C.sheet l).usable.elim
          (fun g => .inr ⟨g,hc.tame hn _⟩) Or.inl⟩
  have ns : n • s.base = (C.integral q).point y := by
    rw [← u_base,he,BlochPt.add_base,BlochPt.nsmul_base,BlochPt.torus_base,add_zero]
  refine (D.cost_diag (.finite (ratPlace q)) hy hz ((C.sheet q).G.points s.base)
    ((map_nsmul ..).symm.trans (by rw [ns]; exact C.page_point q y))
    (F.app (adic q) ((C.sheet q).send.app (s.eval z))) ?_ ?_
    (Units.map (frac q).toMonoidHom (dot t z).toMul⁻¹) ?_).trans ?_
  · refine (F.fst_app (adic q) _).trans ?_
    rw [Hom.fst_app, BlochPt.fst_eval]
    rfl
  · refine (F.snd_app (adic q) _).trans ?_
    rw [Hom.snd_app,BlochPt.snd_eval,map_zsmul]
    exact congrArg (m • ·) (C.page_point q z)
  · refine (F.app_h_mul (adic q) _ _).symm.trans ?_
    rw [← Hom.app_h_mul, eval_gap he,Hom.app_smul,F.app_smul,marked]
    rfl
  · have anti (v : Place ℚ) (a) : (χ.wheel A).symbol v a⁻¹ = -(χ.wheel A).symbol v a := by
      have := (χ.wheel A).symbol_div v a a
      rw [div_self',sub_self] at this
      rw [← one_div, Wheel.symbol_div, this,zero_sub]
    rw [map_inv,anti,cyc.symbol_unit _ u hu,neg_neg]

private lemma shift (W : Wheel A n) (P : Biext A.toGS A.toGS) {y z y' z' : A.pts ℚ}
    (hy : W.absolute.IsLocal y) (hz : W.absolute.IsLocal z)
    (ey : Modn.mk n y = Modn.mk n y') (ez : Modn.mk n z = Modn.mk n z') :
    W.contact P y z = W.contact P y' z' := by
  have lift {x x' : A.pts ℚ} (h : W.absolute.IsLocal x) (e : Modn.mk n x = Modn.mk n x') :
      ∃ h', W.absolute.shaTau x h = W.absolute.shaTau x' h' := by
    obtain ⟨k,hk⟩ := (Modn.mk_eq_zero n (x - x')).mp (by rw [map_sub,e,sub_self])
    have g : W.absolute.tau x = W.absolute.tau x' := by
      rw [← sub_eq_zero,← map_sub,← hk,map_nsmul]
      simpa only [Nat.div_one] using W.absolute.tau_nsmul k
    exact ⟨by rw [← W.absolute.tau_mem_sha,← g]; exact (W.absolute.tau_mem_sha _).mpr h, Subtype.ext g⟩
  obtain ⟨hy',u⟩ := lift hy ey
  obtain ⟨hz',v⟩ := lift hz ez
  rw [W.contact_eq P hy hz,W.contact_eq P hy' hz',u,v]

include hn hc in
lemma Displays.reads (D : C.Displays n P) (hg : C.Good q) (hq : 2*n ∣ q.val - 1) :
    D.profile.Reads q hq := by
  have hg' := place_good hg
  refine ⟨hg',?_⟩
  intro χ a b ha hb
  obtain ⟨m,hm,-,⟨F⟩⟩ := D.matched
  obtain ⟨y,ey⟩ := D.row_rep (Modn.mk n a)
  obtain ⟨z,ez⟩ := D.row_rep (Modn.mk n b)
  have ez' : Modn.mk n (m • C.marks.point z) = Modn.mk n b := by
    rw [map_zsmul,← Int.cast_smul_eq_zsmul (ZMod n),(ZMod.intCast_eq_intCast_iff ..).mpr hm,
      Int.cast_one,one_smul,ez]
  have k := A.relators_arithFrob n q hg' (residue_ne_of_dvd q χ.dvd)
  have locY := (congrArg (A.localizeShort n q) ey).trans (LinearMap.mem_ker.mp (k ▸ ha))
  have locZ := (congrArg (A.localizeShort n q) ez').trans (LinearMap.mem_ker.mp (k ▸ hb))
  obtain ⟨s,t,e⟩ := has_gap hg locY
  obtain ⟨u,hu,read⟩ := D.base_read hg (y := y) (z := z) (ey.symm ▸ ha) (ez.symm ▸ hb) hq s t e
  have hy := (χ.isLocal_iff hn hc hg' (C.marks.point y)).mpr locY
  have hz := (χ.isLocal_iff hn hc hg' (m • C.marks.point z)).mpr locZ
  refine (shift _ P hy hz ey ez').symm.trans ((gap_cost hn hc F χ y z hy hz s t e u hu).trans ?_)
  rw [χ.ratio_eq (power q n hq) u, read]
  congr 2
  exact congrArg₂ (fun x y => D.profile.c (wind q) x y) ey ez

end LiftFile
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
