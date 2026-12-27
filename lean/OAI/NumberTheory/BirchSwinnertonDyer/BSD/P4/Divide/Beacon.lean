module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Lane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.PlateauNu
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Broad.Broad

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
open _root_.CategoryTheory CategoryTheory Limits Filter P2 SharedCat BSD.Bound


/-!
# The marked Tate transfer for translation

Statement interfaces. The transfer is determined by a prescription on
*beacons*, i.e. sufficiently late short edges. It is available at
hard precision for the indicated fees.

All times logarithmic; physical cutoff exp(q) for log q.
-/

open Time Real QSlot LegTwist
open scoped Cut

/-- Beacon over log cutoff q: time-difference (y−x) ≥ q,
height ≤ 1 in y units. -/
abbrev Beacon {α : Type} {u : α → ℝ} (q : α → ℝ) (p : Edge u) : Prop := Piece q 0 p

section
variable {C : Context} {W : WX C}

namespace Lane

variable (m : Lane W) {a : W.α → ℝ} {p : Edge W.b.u}

abbrev sun (W : WX C) : Cut W.P :=
  ⟨Ctrl.const _ Pole.H, fun _ => Pole.H_nonneg⟩

abbrev beam : Cut W.T := pinCut m.y (sun W)

lemma ticket (ha : Lin W.b.u a) (h : Beacon a p) :
    m.Ticket a 0 p true (sun W) m.beam.val :=
  ⟨ha,.const ..,h.short,h.forward,fun i => by simpa using h.pays i,le_rfl⟩
end Lane

/-- Setting for a transfer across axes (at fixed x cutoff q). -/
structure Coast (W : WX C) where
  m : Lane W
  q : W.α → ℝ
  w : W.α → Wrd W.I
  mark : Marker W.b.u
  lin : Lin W.b.u q
  valid : W.Valid w

namespace Coast
variable (c : Coast W)

/-- Source word (Tate at x). -/
abbrev X := c.m.X c.q c.w
/-- Target word (Tate at y). -/
abbrev Y := c.m.Y c.w

abbrev markCut : Cut W.T := c.mark.atCut c.m.y
abbrev rim : List (Cut W.T) := [c.markCut]
abbrev atSea (p : Edge W.b.u) := c.m.e p :: c.rim
abbrev fee (z : Cut W.P) : Cut W.T := pinCut c.m.x z

lemma validX : W.Valid c.X := c.m.validX c.lin c.valid
lemma validY : W.Valid c.Y := c.m.validY c.valid

/-- Edge transport in the prescription: fee a single arch unit on y.
By `(c.m.ticket c.lin beacon).works c.valid`. -/
abbrev ship (N) (p) :=
  c.m.cross c.q 0 c.w p true (Lane.sun W) c.m.beam.val N

/-- Exact exponential at negative rate, on joint slot,
pushed down to hard precision. -/
abbrev wake (N) (p) : Oar N c.Y c.Y (c.atSea p) 0 :=
  fog N (Sat.ofNat (c.m.steam (-1) _))

abbrev signal (N) (p) : Oar N c.X c.Y (c.atSea p) (c.m.beam.val + 0) :=
  (dip .head (c.ship N p)).comp (c.wake N p)

abbrev Going (N) (z) := Oar N c.X c.Y c.rim (c.fee z).val
abbrev Coming (N) := Oar N c.Y c.X c.rim 0

/-- A transfer in both directions, at hard precision N with x-pin z. -/
structure Gauge (N : W.α → ℝ) (z : Cut W.P) where
  there : c.Going N z
  back : c.Coming N
  inverted : there.InvertedBy back
  prescription ⦃p⦄ : Beacon c.q p → (dip .more back).InvertedBy (c.signal N p)

end Coast

/-- Parameters in the cost bound. -/
structure Tariff where
  K : ℝ
  one_le : 1 ≤ K

def Tariff.Covers {α : Type} {u : α → ℝ} (t : Tariff) (q N : α → ℝ)
    (z : Cut (Ctrl u Pole)) : Prop :=
  ∀ i, (t.K * exp (q i) * (N i + 1)) • Pole.H ≤ z.val i

def Offers (C : Context) (t : Tariff) : Prop :=
  ∀ ⦃W : WX C⦄ (c : Coast W) ⦃N : W.α → ℝ⦄, (∀ i, 0 ≤ N i) →
      ∀ ⦃z⦄, t.Covers c.q N z → Nonempty (c.Gauge N z)

end

/-!
# Beacon geometry for triangle tests

Given a spoke e = (x,w) of span ≤0.5, join a new spoke
p = (y,w), a beacon with as much w-mass as needed; such that
p,e implies also a beacon f on (y,x).
-/

open Real

variable {α : Type} {u a b : α → ℝ}

namespace Lights

/-- A frosted beacon at q, of span d. -/
structure Frost (q : α → ℝ) (d : ℝ) (p : Edge u) (h : ℝ) : Prop where
  support {i z} : 0 < p.val i z → q i+1 ≤ z.t ∧ z.t ≤ q i+1+d
  bound (i z) : p.val i z ≤ h
  plateau {i} (z) : q i+1+0.01 ≤ z.t → z.t ≤ q i+1+d-0.01 → p.val i z = h
  large (i) : h * (exp (q i+1+d-0.01) - exp (q i+1+0.01)) ≤
    mass (rev (p.val i))

lemma frost {q : α → ℝ} (hq : Lin u q) (d h : ℝ) (hh : 0 ≤ h) :
    ∃ p : Edge u, Frost q d p h := by
  let P i := Seam.plateau (q i+1) (q i+1+0.01) (q i+1+d-0.01) (q i+1+d)
  have ctrl : Controlled u P :=
    Seam.controlled_plateau (hq.add (.const ..)) ((hq.add (.const ..)).add (.const ..))
      ((ExpLin.const u (0.01)⁻¹).congr (fun _ => by ring_nf))
      ((ExpLin.const u (0.01)⁻¹).congr (fun _ => by ring_nf))
  let p : Edge u := ⟨⟨_,ctrl.seam_smul (.const _ h)⟩,
    fun _ => smul_nonneg hh (Seam.plateau_nonneg _ _ _ _)⟩
  refine ⟨p,?_,?_,?_,?_⟩

  · intro i z hz
    have : 0 < P i z := pos_of_mul_pos_right hz hh
    obtain ⟨a,b⟩ := Seam.plateau_support this.ne'
    exact ⟨a.le,b.le⟩
  · exact fun i z => mul_le_of_le_one_right hh (Seam.plateau_le_one ..)
  · intro i z lo hi
    change h * P i z = _
    dsimp only [P]
    rw [Seam.plateau_one (by linarith) (by linarith) ⟨lo,hi⟩,mul_one]
  · intro i
    rw [Seam.mass_rev]
    change _ ≤ (h • (P i).toProfile).nu
    rw [Profile.nu_smul]
    exact mul_le_mul_of_nonneg_left (Seam.le_plateau_nu (by linarith) (by linarith)) hh

lemma Frost.beacon {q : α → ℝ} {d h : ℝ} {p : Edge u}
    (f : Frost q d p h) (hq : Lin u q)
    (l : a ≤ q) (hd : d ≤ 0.6) (hh : h ≤ 1) : Beacon a p := by
  refine ⟨fun i z e => ⟨by simpa using (f.bound i z).trans hh, ?_⟩,
    _, hq.add (.const _ 1), ?_⟩
  · simpa using (l i).trans (le_trans (by linarith) (f.support e).1)
  · rintro i x ⟨z,e⟩
    exact ⟨(f.support e).1, (f.support e).2.trans (by gcongr)⟩

lemma late {H g : α → ℝ} (hH : Lin u H) (hg : ExpLin u g)
    (v : Ctrl u ℝ) :
    ∃ q, Lin u q ∧ H ≤ q ∧ (∀ i, g i ≤ exp (q i)) ∧
      ∃ p : Edge u, Frost q 0.04 p (1/2) ∧ v ≤ mass (rev p.val) := by
  let c := 1/2 * (exp (1+0.04-0.01) - exp (1+0.01))
  have cpos : 0 < c := mul_pos (by norm_num) (sub_pos.mpr
    (exp_lt_exp.mpr (by norm_num)))
  let q i := max (H i) (max (ell (g i)) (ell (v i * c⁻¹)))
  have he x y (l : ell x ≤ y) : x ≤ exp y :=
    le_trans (by rw [exp_ell]; linarith [le_abs_self x]) (exp_le_exp.mpr l)
  have hq : Lin u q := hH.max (Lin.max hg (v.expLin.mul (.const ..)))
  obtain ⟨p,hp⟩ := frost hq 0.04 (1/2) (by norm_num)
  refine ⟨q,hq,fun _ => le_max_left ..,
    fun _ => he _ _ (le_max_of_le_right (le_max_left ..)),p,hp,?_⟩
  intro i
  have le : v i / c ≤ exp (q i) := by
    rw [div_eq_mul_inv]
    exact he _ _ (le_max_of_le_right (le_max_right ..))
  refine ((div_le_iff₀ cpos).mp le).trans (le_trans ?_ (hp.large i))
  unfold c
  simp only [sub_eq_add_neg,exp_add]
  exact le_of_eq (by ring)

end Lights

lemma beacon_mass (ha : Lin u a) (v : Ctrl u ℝ) :
    ∃ p : Edge u, Beacon a p ∧ v ≤ mass (rev p.val) := by
  obtain ⟨q,hq,l,-,p,hp,large⟩ := Lights.late ha (.const _ 0) v
  exact ⟨p,hp.beacon hq l (by norm_num) (by norm_num),large⟩

/-- Given a spoke e : x,w, of spans ≤0.5, construct
new spoke p : y,w with w-mass ≥v, and closing edge f : y,x,
beacons over a,b respectively. -/
lemma beacon_triangle (ha : Lin u a) (hb : Lin u b) (e : Edge u)
    {c : α → ℝ} (hc : Lin u c)
    (span : ∀ i z, 0 < e.val i z → c i ≤ z.t ∧ z.t ≤ c i + 0.5)
    (v : Ctrl u ℝ) :
    ∃ p f : Edge u, Beacon a p ∧ Beacon b f ∧ v ≤ mass (rev p.val) ∧
      Triangles.triangle (revCut p).val (revCut e).val f.val := by
  have d := (rev e.val).2.seam_decay_of_le le_rfl
  let L i := ((rev e.val) i).decayNorm (1/2) 0
  have bound (i z) : (rev e.val) i z ≤ L i := by
    apply le_of_abs_le
    simpa [L] using (d.decay i).bound.abs_le z
  obtain ⟨q,hq,l,m,p,hp,large⟩ :=
    Lights.late (ha.max ((hb.add hc).add (.const _ 1)))
      ((d.norm 0).mul (.const _ 2)) v
  let s i := q i - c i - 0.52
  have hs : Lin u s := (hq.sub hc).sub (.const ..)

  obtain ⟨f,hf⟩ := Lights.frost hs 0.6 1 zero_le_one
  have aq : a ≤ q := fun i => (le_max_left ..).trans (l i)
  have bs : b ≤ s := by
    intro i
    have : b i + c i + 1 ≤ q i := (le_max_right ..).trans (l i)
    unfold s
    linarith
  refine ⟨p,f,hp.beacon hq aq (by norm_num) (by norm_num),
    hf.beacon hs bs le_rfl le_rfl,large,?_⟩
  intro i w y x
  change 0 < (p.val i).toProfile.transpose.thick w y →
    0 < (e.val i).toProfile.transpose.thick w x →
    (p.val i).toProfile.transpose.thick w y + _ ≤ _
  intro hp' he'
  rw [Profile.thick_transpose,Profile.thick_pos] at hp' he'
  obtain ⟨p1,p2⟩ := hp.support hp'
  obtain ⟨e1,e2⟩ := span _ _ he'
  rw [TimeType.div_t] at p1 p2 e1 e2
  have one : f.val i (y/x) = 1 :=
    hf.plateau _ (by rw [TimeType.div_t]; unfold s; linarith)
      (by rw [TimeType.div_t]; unfold s; linarith)

  have l : L i * 2 ≤ exp (q i) := m i
  have le : w.R * L i ≤ y.R * (1/2) := by
    have big : w.R * exp (q i) ≤ y.R := by
      rw [TimeType.R,TimeType.R, ← exp_add, exp_le_exp]
      linarith only [p1]
    linarith only [big,mul_le_mul_of_nonneg_left l w.R_pos.le]
  rw [Profile.thick_transpose]
  change y.R * p.val i (y/w) + _ ≤ y.R * f.val i (y/x)
  rw [one]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hp.bound i (y/w)) y.R_pos.le)
    ((mul_le_mul_of_nonneg_left (bound i (w/x)) w.R_pos.le).trans le)).trans ?_
  exact le_of_eq (by ring)

/-!
# Detection by adding a beacon

Given existing rooted forest (including y marker), count its
assigned nodes together with x. Move to gain enough on all assigned
nodes; pay the deficit at x with edge mass. As the test edge varies,
the new allowance costs boundedly except on y, which is free.
-/

open LegTwist
variable {C : Context} {W : WX C} {w : W.α → Wrd W.I} {b : Bool}
    {g : Glass C.R} (l : W.Loose g b) (hw : W.Valid w)
    {ps : List (Cut W.T)} {vs : List W.I} (f : W.Rooted b ps vs)
    {x y : W.I}

private lemma corner (x y : W.I) (d : W.T) :
    ∀ᶠ t : W.I → Ctrl W.b.u ℝ in atTop,
      ∀ (p : Cut W.S) (δ : W.I → Ctrl W.b.u ℝ) (U : Set W.I),
      let E : W.T := (edgeCut y x p).val
      (∀ i ∈ U, i ≠ y → t i ≤ δ i + E.twist.width i) →
      ∀ᶠ a in atTop, (d-E).twist.seam.Fits U
        (δ + unitVec y a - (d-E).twist.width - W.margins hw (d-E).leg) := by
  obtain ⟨b,hb⟩ := d.twist.seam.exists_fits
  let ε := Ctrl.const W.b.u (1 : ℝ)
  let v (i) := b i + Nat.card W.I • ε
  filter_upwards [eventually_ge_atTop (v + W.margins hw d.leg + d.twist.width)] with t ht
  intro p δ U E ht'
  have hh : (d-E).twist.seam.Fits {i | i ≠ y} b := by
    refine (hb.subset (Set.subset_univ _)).congr (fun i (hi : i ≠ y) j (hj : j ≠ y) => ?_)
    have eq : E.twist = Twist.pair y x p.val := rfl
    simp [eq, Twist.seam_pair,SeamTuple.pair_apply,hi,hj]
  obtain ⟨c,hc,low⟩ := hh.enlarge ε (fun _ => zero_le_one)
    (fun _ _ _ _ => Ctrl.exists_allowance_le _ (fun _ => zero_lt_one) (.const _ 1⁻¹))
  have leg : (d-E).leg = d.leg := by rw [leg_sub]; exact sub_zero _
  filter_upwards [eventually_ge_atTop
    (SeamTuple.due Set.univ c y + W.margins hw d.leg y + (d-E).twist.width y - δ y)] with a la
  refine (hc.fits.subset (Set.subset_univ U)).mono (fun i hi => ?_)
  rw [Pi.sub_apply,Pi.sub_apply,Pi.add_apply,leg,le_sub_iff_add_le,le_sub_iff_add_le]
  by_cases h : i = y
  · rw [h,unitVec_same]; exact sub_le_iff_le_add'.mp la
  · rw [unitVec_ne h, add_zero,twist_sub,Twist.width_sub, Pi.sub_apply,
      ← add_sub_assoc, sub_le_iff_le_add]
    exact (add_le_add (add_le_add (low i h) le_rfl) le_rfl).trans
      ((ht i).trans (ht' i hi h))
private lemma evcorners {α : Type} {l : Filter α} {P : W.T → α → Prop}
    (ps : List (Cut W.T)) (d : W.T) (h : ∀ z, ∀ᶠ t in l, P z t) :
    ∀ᶠ t in l, Corners ps d (fun z => P z t) :=
  Corners.eventually (fun _ _ => h _)


include l hw f
lemma dark (hy : Move.Free rectangle (RΓ (W.XG g w)) ps y)
    (ne : y ≠ x) (hx : x ∉ vs) (d : W.T) :
    ∃ v, ∀ p : Cut W.S, v ≤ mass (rev p.val) →
      IsZero ((Γ (QSlot (W.XG g w) ps)).obj (d - (edgeCut y x p).val)) := by
  obtain ⟨t,ht⟩ := (evcorners ps d (corner hw x y)).exists
  obtain ⟨δ,m,hδ⟩ := f.gain (l.flex hw).allows t
  let U : Set W.I := (x :: vs).toFinset
  refine ⟨t x - δ x,fun p hp => ?_⟩
  let E : W.T := (edgeCut y x p).val
  have high : ∀ᶠ a in atTop, Corners ps (d - E) fun z =>
      z.twist.seam.Fits U (δ + unitVec y a - z.twist.width - W.margins hw z.leg) := by
    refine Corners.eventually (fun qs hq => ?_)
    rw [sub_right_comm d E]
    refine ht qs hq p δ U (fun i hi n => ?_)
    change t i ≤ δ i + (Twist.pair (P := W.P) y x p.val).width i
    rw [Twist.width_pair ne, ite_eq_right n]
    by_cases r : i = x
    · rw [ite_eq_left r, r]; exact sub_le_iff_le_add'.mp hp
    · rw [ite_eq_right r, add_zero]; exact hδ i (by simpa [U,r] using hi)
  obtain ⟨a,c⟩ := high.exists
  exact (l.regular hw f.forest).Γ_zero ((l.flex hw).lower_move (m.add (hy a)) c)
    (by rw [Set.ncard_coe_finset,List.toFinset_card_of_nodup (.cons hx f.nodup)]
        simp [f.length])

lemma detector (hy : ∃ d ∈ ps, Mark b y d) (ne : y ≠ x) (hx : x ∉ vs) (d : W.T) :
    ∃ v, ∀ p : Cut W.S, W.Forest b (edgeCut y x p :: ps) → v ≤ mass (rev p.val) →
      Mono ((Γmap (QSlot.π (QSlot (W.XG g w) ps) [edgeCut y x p])).app d) := by
  obtain ⟨_,e,h⟩ := hy
  obtain ⟨v,hv⟩ := dark l hw f ((l.flex hw).allows.free_of_mem h e) ne hx d
  exact ⟨v,fun p g hp => (l.regular hw g).head.mono_sections (hv p hp)⟩

omit l hw f
section
variable {I T A B : Type*} [Finite I] [Category* T] [Category* A] [Abelian A]
    [Category* B] [Abelian B]
    (F : A ⥤ B) [PreservesFiniteLimits F]
    {X Y : Sh I T A} (f : X ⟶ Y) {d : T}

lemma pushed_Γmap :
    (Γmap ((Sh.push F).map f)).app d = (Sh.Γpush F X).inv.app d ≫
      F.map ((Γmap f).app d) ≫ (Sh.Γpush F Y).hom.app d := by
  rw [← cancel_epi ((Sh.Γpush F X).hom.app d), Iso.hom_inv_id_app_assoc]
  exact NatTrans.congr_app (Sh.Γpush_naturality F f).symm d

lemma mono_pushed (h : Mono ((Γmap f).app d)) :
    Mono ((Γmap ((Sh.push F).map f)).app d) := by
  have : Mono ((Functor.whiskerRight (Γmap f) F).app d) :=
    inferInstanceAs (Mono (F.map ((Γmap f).app d)))
  rw [pushed_Γmap]
  exact inferInstanceAs (Mono ((Sh.Γpush F X).inv.app d ≫
    (Functor.whiskerRight (Γmap f) F).app d ≫ (Sh.Γpush F Y).hom.app d))

lemma epi_pushed [PreservesFiniteColimits F] (h : Epi ((Γmap f).app d)) :
    Epi ((Γmap ((Sh.push F).map f)).app d) := by
  have : Epi ((Functor.whiskerRight (Γmap f) F).app d) :=
    inferInstanceAs (Epi (F.map ((Γmap f).app d)))
  rw [pushed_Γmap]
  exact inferInstanceAs (Epi ((Sh.Γpush F X).inv.app d ≫
    (Functor.whiskerRight (Γmap f) F).app d ≫ (Sh.Γpush F Y).hom.app d))
end

abbrev Deck.pass {I T A : Type*} [Finite I] [Category* A] [Abelian A] [AddCommGroup T]
    [Preorder T] [IsOrderedAddMonoid T] (X : Deck T (Chart I ⥤ A))
    {ps qs : List (Cut T)} (e : Press ps qs) (d) :=
  (Γmap (X.drop e)).app d

variable {qs : List (Cut W.T)} {e : Press ps qs} {d : W.T}

lemma mono_sea (N) (h : Mono ((earth W w).pass e d)) :
    Mono ((sea W N w).pass e d) :=
  mono_pushed _ _ (mono_pushed _ _ h)

lemma epi_sea (N) (h : Epi ((earth W w).pass e d)) :
    Epi ((sea W N w).pass e d) :=
  epi_pushed _ _ (epi_pushed _ _ h)

lemma drop_more {p} :
    (earth W w).drop (Press.more (p:=p) (ps:=ps)) =
      QSlot.π (QSlot (W.XQ w) ps) [p] :=
  QSlot.res_cons_pi ..

include hw in
lemma detector_earth (f : W.Rooted false ps vs)
    (hy : ∃ d ∈ ps, Mark false y d) (ne : y ≠ x) (hx : x ∉ vs) (d : W.T) :
    ∃ v, ∀ p : Cut W.S, W.Forest false (edgeCut y x p :: ps) → v ≤ mass (rev p.val) →
      Mono ((earth W w).pass (Press.more (ps:=ps) (p:=edgeCut y x p)) d) := by
  obtain ⟨v,hv⟩ := detector (W.loose_ord (.rat _)) hw f hy ne hx d
  refine ⟨v,fun p g hp => ?_⟩
  rw [Deck.pass,drop_more]
  exact hv p g hp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
