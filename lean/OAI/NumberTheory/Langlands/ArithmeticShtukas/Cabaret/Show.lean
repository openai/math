module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.Open

/-!
Double appointment overlap and authority.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret

open _root_.Filter _root_.Topology LatticeModifications Supply Anchor Almanac Stereo
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
    {I J : Type} {W : I → WireSys B.N} {U : UFrame I}
    [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
    {D : Daylight S} {good : Customs S B} {b : Pins} {p q : Program S W J b}
    {E : U.Epoch} {f g : Face}
    {τ : Tuner} {φ : ∀ i, Broadcast S B (W i) g τ}

private abbrev price (x : Fare) (w : Bool) := if w then x.2 else x.1

variable
    {s : I → Shipment} {z : I → Badge → ℕ} {l : I → ℝ} {μ ν : ℝ}

omit [GenericKit] [VelocityKit] [Serre.Available] in
private lemma valid_price {x : Fare} {j} (h : x.Fits j) :
    ∀ w, price x w ∈ Set.Ioo 0 j
  | false => h.left
  | true => h.right

variable {a : Role p} {a' : Role q}

lemma Partners.hour (k : Club D good)
    {r r'} (h : Partners D good E g s a a' r r')
    (nv : p.banner.Native) (nv' : q.banner.Native)
    {v v' o : Portico S} {m : Bool → Anchor.Plaque S}
    (d : v.d = a.d) (d' : v'.d = a'.d)
    (origin : p.banner.Reads o) (do' : o.d = a.d) (reads : q.banner.Reads v')
    (carry : ∀ᶠ z in r, ∀ w, Fits (m w) (mask w o) z ∧ Fits (mask w v) (m w) z⁻¹)
    (land : ∀ᶠ z in r', ∀ w, Fits (m w) (mask w v') z)
    {x y : Fare} (vx : x.Fits b.j) (vy : y.Fits b.j)
    (hx : x.1 < y.1) (hy : x.2 < y.2) :
    Hour (p.journal s) (q.journal s) U ⟨v,x,a.seat.c⟩ ⟨v',y,a'.seat.c⟩ := by
  choose z lo hi using fun w => exists_between (show price x w < price y w by
    cases w <;> [exact hx; exact hy])
  have mid w := Set.mem_Ioo.mpr
    ⟨(valid_price vx w).1.trans (lo w),(hi w).trans (valid_price vy w).2⟩
  apply Across.of (e := E.inn) (L := U)
  · exact E.eventually_iff
  have xl : ∀ᶠ u in 𝓝 p.speed, ∀ w i, price x w * u i ≤ z w * p.speed i :=
    eventually_all.mpr fun w => eventually_all.mpr fun i =>
      ((continuous_apply i).continuousAt.const_mul _).eventually (ge_mem_nhds
        (mul_lt_mul_of_pos_right (lo w) (nv.pos i)))
  have yl : ∀ᶠ u in 𝓝 q.speed, ∀ w i, z w * q.speed i ≤ price y w * u i :=
    eventually_all.mpr fun w => eventually_all.mpr fun i =>
      ((continuous_apply i).continuousAt.const_mul _).eventually (le_mem_nhds
        (mul_lt_mul_of_pos_right (hi w) (nv'.pos i)))
  filter_upwards [h xl yl carry land] with i pair
  obtain ⟨_,_,_,w,j,j',f,f',e,e'⟩ := pair
  have both axis := w.twin k j j' d d' origin do' reads (e axis).1 (e axis).2 (e' axis)
    (mid axis) (lo axis).le (hi axis).le (f axis axis) (f' axis axis)
  exact ⟨_,_,_,j.registered,j'.registered,both false,both true⟩

theorem Ensemble.overlaps (k : Club D good) (c : Ensemble D good p q E f g)
    (fee : Fee D p s f E z l μ) (fee' : Fee D q s f E z l ν) :
    Overlaps (p.journal s) (q.journal s) U p.n := by
  intro A near H pos d
  obtain ⟨a,a',rfl,reach,pair⟩ := c.casts fee.supports fee'.supports A near H pos d
  refine ⟨a.seat.c,a'.seat.c,a'.d,reach,pair.right,?_⟩
  intro v v' reads reads' eq eq' room x y vx vy hx hy
  refine (pair.partners fee fee' c.sub c.mem).hour k fee.crown.native fee'.crown.native
    (m := fun w => mask w v) eq eq' reads eq reads' ?_ ?_ vx vy hx hy
  · exact eventually_pure.mpr fun _ => ⟨Fits.stay _,by rw [inv_one]; exact Fits.stay _⟩
  · exact eventually_all.mpr fun w => Fits.nhds _ _ (by cases w <;> [exact room.1; exact room.2])

lemma valid_fee (fee : Fee D p s f E z l μ)
    (h : p.run.Works U) (pos : ∀ᶠ i in U.f, 0 < l i) :
    ∃ k, (p.journal s).Good U l k μ := by
  obtain ⟨k,hk,t⟩ := fee.pays
  exact ⟨k,⟨h,hk,pos,t⟩,fee.crown.redeemed⟩

lemma Ensemble.share [U.CI] (k : Club D good) (c : Ensemble D good p q E f g)
    (pos : ∀ᶠ i in U.f, 0 < l i)
    (fee : Fee D p s f E z l μ) (fee' : Fee D q s f E z l ν) :
    Share U (swatch S W s) (p.journal s) (q.journal s) := by
  obtain ⟨_,a⟩ := valid_fee fee c.left.works pos
  obtain ⟨_,a'⟩ := valid_fee fee' c.right.works pos
  exact k.hour a.calib a'.calib fee.crown fee'.crown c.left.bright c.right.bright rfl
    (c.overlaps k fee fee') (c.swap.overlaps k fee' fee)

variable [∀ i, (W i).Attained] [∀ i, (W i).Independent]

theorem Concert.overlaps (k : Club D good) (c : Concert good p q E f g)
    (fee : Fee D p s f E z l μ) (fee' : Fee D q s f E z l ν) :
    Overlaps (p.journal s) (q.journal s) U p.n :=
  (c.ensemble k).overlaps k fee fee'

lemma Concert.share [U.CI] (k : Club D good) (c : Concert good p q E f g)
    (pos : ∀ᶠ i in U.f, 0 < l i)
    (fee : Fee D p s f E z l μ) (fee' : Fee D q s f E z l ν) :
    Share U (swatch S W s) (p.journal s) (q.journal s) :=
  (c.ensemble k).share k pos fee fee'

section
variable {Fdy : Foundry B S} {shop : Fdy.Shop}
    {K : Career shop U W} {wide : PIT.Qty → Prop} {cost price' : PIT.Qty → ℝ}

omit [∀ i, (W i).Attained] [∀ i, (W i).Independent]
  [GenericKit] [VelocityKit] [Serre.Available] in
lemma stipend_pos (h : K.Runs) (t) (w : K.Covers wide t) :
    ∀ᶠ i in U.f, 0 < K.stipend t i :=
  (h.pos t w.2).mono fun _ i => div_pos i.1 i.2

omit [∀ i, (W i).Attained] [∀ i, (W i).Independent] in
lemma audited (h : K.Runs) (works : p.run.Works U)
    (pay : K.Funded p.meeting D E p.n wide cost) :
    K.Audited p.meeting wide cost :=
  fun t w => valid_fee (pay t w) works (stipend_pos h t w)

theorem Concert.couple (k : Club D good) (h : K.Runs)
    (c : Concert good p q E K.f g)
    (pay : K.Funded p.meeting D E p.n wide cost)
    (pay' : K.Funded q.meeting D E q.n wide price') :
    K.Audited p.meeting wide cost ∧ K.Audited q.meeting wide price' ∧
    K.Coupled p.meeting q.meeting wide := by
  refine ⟨audited h c.works pay, audited h c.swap.works pay', fun t w Ω => ?_⟩
  have := h.ci
  obtain ⟨x,-,u,v⟩ := c.share k (stipend_pos h t w) (pay t w) (pay' t w) Ω
  exact ⟨x,u,v⟩
end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret
