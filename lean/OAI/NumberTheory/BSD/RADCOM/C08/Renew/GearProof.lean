module
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Gear
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Push
public import OAI.NumberTheory.BSD.RADCOM.ST.Services
public import OAI.NumberTheory.BSD.RADCOM.C07.PrSlot.Task
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.PhaseTask
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Reduction

/-!
# Gear proof: moving phases to the renewed family

The matching of generic fibers and specializing isomorphisms
gives masks on renewed slots. We check all the properties needed
for phase readiness.

* Evaluated transport of masks works because the identity comparison
  specializes to isomorphisms intertwining crossings.
* The slot quotient degree upper bound transfers phase separators.
  Thus ST upgrade applies.
* By phase price universality we have test-profile equivalence and
  universal normalized slot degrees. This last step will be crucial
  to ensure equality in relaxation and hence recovery.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Arr Coh PhaseRF

/-- Local conjugation, special case of specialization API. -/
private theorem conjugate {D : Coh} [D.Here]
    {p : Nat.Primes} {d A B ℓ}
    (c : (D.place p).Specializes d A B (D.η.ob A).id ℓ)
    (i : ℓ.Iso)
    {f g} (s : (D.place p).Specializes d A A f g) :
    (D.place p).Specializable d B B f ∧
    (D.place p).shadow d B B f ⊚ ℓ = ℓ ⊚ g := by
  have ext := D.extended p
  have iso := (D.η.ob A).iso_id
  have inv : (D.η.ob A).id.inv = (D.η.ob A).id :=
    iso.inv_eq_of_left rfl (id_comp rfl)
  have law := (c.comp s ext).comp (c.inv ext iso i) ext
  rwₒ [inv, id_comp, comp_id] at law
  refine ⟨law.specializable, ?_⟩
  rwₒ [law.shadow, comp_assoc, i.inv_comp, comp_id]

private lemma commute {C : Sheet} (r : C.LocLen)
    {A B A' B' f f' s s' t t' u v}
    (hu : u :ₒ A ⟶ A') (hv : v :ₒ B ⟶ B')
    (hf : f :ₒ A ⟶ B) (hf' : f' :ₒ A' ⟶ B')
    (hs : s :ₒ A ⟶ A) (hs' : s' :ₒ A' ⟶ A')
    (ht : t :ₒ B ⟶ B) (ht' : t' :ₒ B' ⟶ B')
    (iu : u.Iso) (iv : v.Iso)
    (cf : f' ⊚ u = v ⊚ f)
    (cs : s' ⊚ u = u ⊚ s)
    (ct : t' ⊚ v = v ⊚ t)
    (hl : r.Local B.full) :
    r.arr (t' ⊚ f' - f' ⊚ s') = r.arr (t ⊚ f - f ⊚ s) := by
  have e : (t' ⊚ f' - f' ⊚ s') ⊚ u = v ⊚ (t ⊚ f - f ⊚ s) := by
    change (t' ⊚ f' + -(f' ⊚ s')) ⊚ u = v ⊚ (t ⊚ f + -(f ⊚ s))
    rwₒ [add_comp, comp_add, neg_comp, comp_neg, comp_assoc, comp_assoc f', cf, cs,
      ← comp_assoc t', ← comp_assoc f', ct, cf, comp_assoc, comp_assoc]
  have hi : (t ⊚ f - f ⊚ s).im ≤ B.full := by wt
  rwₒ [LocLen.arr, ← iu.epi.im_comp, e, im_comp, r.map_eq iv.mono (hl.of_le hi)]
  rfl

variable {W D : Coh} [W.Here] [D.Here] {S : GoodSet} {G : QGroup} {t : ℝ}

namespace Match
variable {X : PhaseRF D S G} {Y : D.C.RF}
  (m : Match S t X.fam Y)

/-- Transfer phase data along the slot match. -/
private def rephase : PhaseRF D S G where
  fam := Y
  proj B v E := X.proj B (v-t) E
  intensity := X.intensity
  proj_on B v E := by
    obtain ⟨w,rfl⟩ := unshift t v
    rw [m.obj, add_sub_cancel_right]
    exact X.proj_on ..

lemma proj (B w E) : m.rephase.proj B (w+t) E = X.proj B w E :=
  congrArg (fun u => X.proj B u E) (add_sub_cancel_right w t)

lemma fam : m.rephase.fam = Y := rfl
lemma intensity : m.rephase.intensity = X.intensity := rfl

lemma slotKer (B w P) : m.rephase.slotKer B (w+t) P = X.slotKer B w P := by
  simp only [PhaseRF.slotKer, check, m.proj, m.fam, m.res]

lemma base (h : X.Base) (hr : Y.ρ = X.fam.ρ) : m.rephase.Base where
  ρ_pos := by rw [m.fam, hr]; exact h.ρ_pos
  proj_univ B v := by
    obtain ⟨w,rfl⟩ := unshift t v
    rw [m.proj, m.fam, m.obj, h.proj_univ]
  proj_compl B v E he := by
    obtain ⟨w,rfl⟩ := unshift t v
    rw [m.proj, m.fam, m.obj, m.proj]
    exact h.proj_compl _ _ he
  proj_inter B v E F he hf := by
    obtain ⟨w,rfl⟩ := unshift t v
    rw [m.proj, m.proj, m.proj]
    exact h.proj_inter _ _ he hf
  len_proj B v E he := by
    obtain ⟨w,rfl⟩ := unshift t v
    rw [m.proj, m.fam, m.intensity, hr]
    exact h.len_proj _ _ he
  proj_res B A v E he := by
    obtain ⟨w,rfl⟩ := unshift t v
    rw [m.proj, m.proj, m.fam, m.res]
    exact h.proj_res _ _ _ he
  proj_rad B p u v E he := by
    obtain ⟨w,rfl⟩ := unshift t u
    obtain ⟨w',rfl⟩ := unshift t v
    rw [m.proj, m.proj, m.fam, m.rad]
    exact h.proj_rad _ _ _ _ he

variable (h : X.Valid)
include h

lemma shadow {p : Nat.Primes} (hp : p ∈ S) {d} (hd : 0 ≤ d)
    (B w) {E} (he : MeasurableSet E) :
    (D.place p).Specializable d (Y.S B (w+t)) (Y.S B (w+t)) (m.rephase.proj B (w+t) E) ∧
    m.rephase.loc p d B (w+t) E ⊚ matchArrow t X.fam Y B w p d =
      matchArrow t X.fam Y B w p d ⊚ X.loc p d B w E := by
  rw [loc, m.proj, m.fam]
  exact conjugate ((m.spec B w).specializes ⟨p,hp⟩ hd)
    ((m.spec B w).shadow_iso ⟨p,hp⟩ hd) (h.specializes hp hd B w he)

lemma valid (hy : Y.WeakRF S) (hr : Y.ρ = X.fam.ρ) : m.rephase.Valid where
  toBase := m.base h.toBase hr
  rf := hy
  specializable hp hd B v E he := by
    obtain ⟨w,rfl⟩ := unshift t v
    exact (m.shadow h hp hd B w he).1

lemma transport [EvalTheory] {R} (hr : X.Transport R) : m.rephase.Transport R where
  loc_cross := by
    intro p d hp hd ω B A ha n hn v E he
    obtain ⟨w,rfl⟩ := unshift t v
    apply Eq.trans _ (hr.loc_cross hp hd ω ha hn w he)
    have on Z := ((m.spec Z w).specializes ⟨p,hp⟩ hd).on'
    have iso Z := (m.spec Z w).shadow_iso ⟨p,hp⟩ hd
    exact commute _ (on B) (on A) (X.fam.cross_on ..) (Y.cross_on ..)
      (X.loc_on ..) (m.rephase.loc_on ..) (X.loc_on ..) (m.rephase.loc_on ..)
      (iso B) (iso A) (m.cross hp hd ha w)
      (m.shadow h hp hd B w (he.preimage (measurable_mul_const _))).2
      (m.shadow h hp hd A w he).2 (ω.local_full ((D.place p).local_red hd _))

end Match

open Filter Topology

variable [KernelTheory] [PrSlotTheory]

omit [D.Here] in
private lemma separates {F : PhaseRF W S G} {F' : PhaseRF D S G}
    (h : F.Valid) (hs : F.Separates)
    (hr : F'.fam.ρ = F.fam.ρ)
    (upper : ∀ {B : Box} {P}, F.Test P → P ≤ B.profile →
      D.Reg (F'.fam.S B 0) (F'.slotKer B 0 P) ∧
      D.qdeg (F'.fam.S B 0) (F'.slotKer B 0 P) ≤ W.d (F.PS B P 0)) :
    F'.Separates := by
  intro A U ha hu hsub
  filter_upwards [hs ha hu hsub] with ℓ hℓ
  obtain ⟨C,hc,b⟩ := hℓ
  refine ⟨C,hc,fun B hb => ?_⟩
  obtain ⟨P,hp,lo,hi,cost⟩ := b B hb
  have l : P ≤ B.profile := hi.trans (B.sector_le_profile _)
  have reg := h.k.regular_of_charge_ne_top l
    (lt_of_le_of_lt cost (EReal.coe_lt_top _)).ne
  obtain ⟨r,d⟩ := upper ⟨reg,hp⟩ l
  refine ⟨P,hp,lo,hi,le_trans ?_ cost⟩
  rw [F'.charge_of_reg r, h.ps.charge reg, EReal.coe_le_coe_iff, hr]
  exact div_le_div_of_nonneg_right d h.ρ_pos.le

variable [EvalTheory] [D.Scaled] [D.TorComplete] [C08.PhasePriceTheory]

private lemma priceLimit {F : PhaseRF D S G} {R} (h : F.Ready R) (B : Box) (w : ℝ)
    {P} (hp : P.Lsc) :
    Tendsto (fun v => R.rotor.price.cost v (P ⊓ B.profile) -
      ↑((v-w) * (Intensity.haar G).M (P ⊓ B.profile) : ℝ)) atTop (𝓝 (F.charge B w P)) := by
  have l : (P ⊓ B.profile).Lsc := LowerSemicontinuous.inf hp B.lsc_profile
  have e : F.intensity = Intensity.haar G := h.haar
  have lim := h.ps.recover h.isRF (show P ⊓ B.profile ≤ B.profile from inf_le_right) w
  simp only [fun v => h.h_eq_price v l, e, PhaseRF.charge, h.k.slotKer_clip] at lim
  exact lim

variable [PushThm] [ST.UpgradeService]

public theorem gearTheory : GearTheory where
  ready := by
    intro W D _ _ _ _ S G R i _ J hn r t F h Y g
    have push := h.pushLaw i
    have hp := push.ready h
    have right := hp.rightLaw hn (by rw [r]; exact zero_lt_one)
    let X := (F.push i).right J
    have hx : X.Ready (R.push i) := right.ready hp
    have m : Match S t X.fam Y := g.toMatch
    let F' := m.rephase
    have rho : X.fam.ρ = F.fam.ρ := by
      change D.r (i.c.ob (F.fam.T 1) * J) = W.r (F.fam.T 1)
      rw [D.r_mul, r, mul_one, Coh.r, i.eta_ob, i.rk]; rfl
    have ker (B w P) : F'.slotKer B (w+t) P =
        i.g.cut (F.slotKer B w P) * (D.η.ob J).full := by
      rw [m.slotKer, right.slotKer, push.slotKer]
    have hs : F'.Seeded (R.push i) := {
      toValid := m.valid hx.toValid g.rf.toWeakRF (g.rho.trans rho.symm)
      transport := m.transport hx.toValid hx.transport
      separates := by
        apply separates h.toValid h.separates g.rho
        intro B P ht hl
        obtain ⟨w,hw⟩ := unshift t 0
        rw [← hw, ker]
        exact g.upper ht hl w
    }
    have h' : F'.Ready (R.push i) := ⟨ST.UpgradeService.prefull hs hp.rotation_haar, g.rf⟩
    have rho' : F'.fam.ρ = F.fam.ρ := g.rho
    have test P : F'.Test P ↔ F.Test P := by
      rw [h'.test_iff, ← hp.test_iff, push.test]
    refine ⟨F', rfl, {
      rho := rho'
      matchesSlots := g.toMatch
      obj := ?_
      proj B w E := m.proj B w E
      slotKer := ker
      test := test
      d_PS := ?_
      transfer := g.transfer
    }, h'⟩
    · intro B w
      apply (m.obj B w).trans
      change D.η.ob (i.c.ob (F.fam.S B w) * J) = _
      rwₒ [D.η.ob_mul, i.eta_ob]
    · intro P ht B w
      have e := tendsto_nhds_unique (priceLimit h' B w ht.lsc) (priceLimit hp B w ht.lsc)
      rw [push.charge, h'.ps.charge ((test P).mpr ht).regular, h.ps.charge ht.regular,
        EReal.coe_eq_coe_iff, rho', div_left_inj' h.ρ_pos.ne'] at e
      exact e

end OAI.NumberTheory.BSD.RADCOM.Renew
