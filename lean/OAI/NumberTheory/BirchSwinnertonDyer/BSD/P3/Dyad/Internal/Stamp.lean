module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Disc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Haar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.VolScalar
import OAI.NumberTheory.BirchSwinnertonDyer.LC

/-!
# Calibration

Families 'stamped' with log volumes of presenting packs. Differences
of stamps equal differences of volumes, for subexponential rank germs.
Then a calibration by capacity against small noise (can be measured in
an ambient space, for a signal supported in the finite space in germs).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal

open Filter
open scoped ENNReal Topology

open _root_.CategoryTheory CategoryTheory
open Vol Probe
open scoped Pointwise

universe u
variable {G : Grid} {P : Probe.{u}}

open Real
variable {X Y Z : Obj G P} {c : Width} {a b : ℝ}
  {s t : G.I → ℝ}

variable [P.Saturated]

namespace Pack

def mass (S : Pack X) := offer (fun i => Vol.vol (S i))

theorem pad₁ (S E : Pack X) {y : H G} (hy : E.mass = y.val) :
    S.mass ≤ S.cost E + E.mass := by
  obtain ⟨f,rfl⟩ := rep_surjective y
  have g := (offer_le.mp hy.ge).not_bot (Eventually.of_forall (by simp))
  unfold mass cost fee
  rw [← offer_add]
  exact offer_mono (g.mono fun _ hi => Vol.vol_le (Or.inl hi))

theorem mass_mono {S E : Pack X} {y : H G} (hy : E.mass = y.val) (h : S.body ⊆ E.body) :
    S.mass ≤ E.mass := by simpa [cost_zero _ _ h] using pad₁ S E hy

theorem pad₂ (hx : SubexpRank X) (S E : Pack X) :
    S.cost E + E.mass ≤ (S + -E).mass := by
  unfold cost fee mass
  rw [← offer_add]
  exact offer_mono (Eventually.of_forall fun i => by
    simpa only [sub_eq_add_neg] using! (hx.finite i).lc.pad_sub (S i) (E i))

end Pack

variable {d : Width} {A : Strip (Elt X) c} {B : Strip (Elt X) d}

def Stamp (A : Strip (Elt X) c) (x : H G) : Prop :=
  ∀ j : Dial G c, ∃ S : Pack X, S.Shows (A j.up) ∧ S.Contains (A j.dn) ∧ S.mass = x.val

theorem stamp_diff (hx : SubexpRank X) (h : Above A B) (hb : Belt B)
    {x y} (sx : Stamp A x) (sy : Stamp B y) :
    vol A - vol B = x - y := by
  have k := vol_difference hx.finiteSpace h hb
  refine le_antisymm (k.le ?_) (k.ge ?_)
  · intro i j
    obtain ⟨S,p,q,r⟩ := sx i.up
    obtain ⟨E,u,v,w⟩ := sy j.dn
    simp only [Dial.up_dn, Dial.dn_up] at q u
    refine Upper.by_plot p.plot q.lifts.via E ?_ (fun _ _ he => u.mem he)
    have e := Pack.pad₂ hx S E
    obtain ⟨T,_,t,m⟩ := sx i.up.up.up.up
    simp only [Dial.up_dn] at t
    have g := e.trans (Pack.mass_mono m ((p.add u.neg).subset (t.mono (by
      rintro _ ⟨_,ha,_,hb,rfl⟩
      exact h.neg_right.slide ha hb))))
    rw [w,m] at g
    simpa [sub_eq_add_neg] using add_le_add g (le_refl y.neg)
  · intro i j
    obtain ⟨S,p,q,r⟩ := sx i.dn
    obtain ⟨E,u,v,w⟩ := sy j.up
    simp only [Dial.up_dn, Dial.dn_up] at p v
    refine ⟨_,S,_,p.plot,p.mem,E,?_,fun _ ha hb => v hb (p.rep ha)⟩
    have g := Pack.pad₁ S E w
    rw [w,r] at g
    simpa [sub_eq_add_neg] using add_le_add g (le_refl y.neg)

/-! ## Stamping the discs -/

theorem Region.mass_eq (R : Region X) (hx : SubexpRank X) (c : Width)
    (h : ∀ᶠ i in G.F, |s i - t i| ≤ 2*c.η i) :
    (R.pack s).mass = (R.pack t).mass := by
  let d i := (X i).rank.toReal * (s i - t i)
  have e : (R.pack s).mass = (R.pack t).mass + (rep d).val := by
    rw [Pack.mass,Pack.mass,rep_val,← offer_add]
    refine offer_eq (Eventually.of_forall fun i => ?_)
    have k := (hx.finite i).isLogDet_exp (s i - t i) (R i (t i))
    change Vol.vol ((R i _).image (dil (X i) (s i - t i)).hom) = _ at k
    rw [(R i).scale,
      add_sub_cancel] at k
    exact k
  suffices e₀ : rep d = 0 by rw [e,e₀]; simp
  obtain ⟨p,hp⟩ := hx
  rw [← map_zero rep,rep_eq]
  refine (G.small_div (show (0:ℝ) ≤ 4 by norm_num)).mono ?_
  filter_upwards [h, G.tendsto_n.eventually
    (((p*tEnv).tendsto c.pos).eventually (ge_mem_nhds zero_lt_one))] with i hi he
  apply ENNReal.ofReal_le_ofReal
  rw [Pi.zero_apply,sub_zero,le_div_iff₀ i.T_pos]
  unfold d
  rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  have r : (X i).rank.toReal ≤ p i.n :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hp i)).trans
      (ENNReal.toReal_ofReal (p.nonneg _)).le
  refine (mul_le_mul_of_nonneg_right (mul_le_mul r hi (abs_nonneg _) (p.nonneg _))
    i.T_pos.le).trans ?_
  change p i.n * i.T * exp (-(c.c * i.T)) ≤ 1 at he
  unfold Width.η
  linarith

theorem Region.mass_rad (R : Region X) (hx : SubexpRank X)
    (j : Dial G c) (s) : (R.pack (j.rad s)).mass = (R.pack s).mass :=
  R.mass_eq hx c <| j.warp_bound.mono fun i hi => by
    rw [Dial.rad, add_sub_cancel_left]
    linarith [abs_nonneg (j.warp i)]

def imprint (X : Obj G P) (s) := rep (fun i => volR (X.std.pack s i))

theorem imprint_val (hx : SubexpRank X) (s) :
    (X.std.pack s).mass = (imprint X s).val :=
  offer_eq (Eventually.of_forall fun i =>
    ((hx.finite i).isLC.finiteVol (exp_pos _)).coe_volR.symm)

theorem mass_ball (hx : SubexpRank X) (s) (j : Dial G c) :
    (j.ball X s).mass = (imprint X s).val :=
  (X.std.mass_rad hx j s).trans (imprint_val hx s)

theorem Rate.stamp (h : Rate s a b) (hx : SubexpRank X) (c) :
    Stamp (Disc X s c) (imprint X s) :=
  fun j => ⟨_,(h.shows_ball X j).mono (h.buffer X c).step,h.contains_ball X j,mass_ball hx s j⟩

def offset (X : Obj G P) := vol (disc X 0) - imprint X (slope G 0)

theorem Stamp.vol_eq {x} (h : Stamp A x) (hx : SubexpRank X) (ha : Belt A) :
    vol A = x + offset X := by
  obtain ⟨a,hb⟩ := ha.buffer
  let t := min a (0-1) - 1
  have k := (disc_buffer X t).belt
  have s := (rate G t).stamp hx narrow
  have v := stamp_diff hx ⟨_,hb,disc_fits X ((sub_one_lt _).trans_le (min_le_left ..))⟩ k h s
  have w := stamp_diff hx ⟨_,disc_buffer X 0,disc_fits X ((sub_one_lt _).trans_le (min_le_right ..))⟩ k
    ((rate G 0).stamp hx narrow) s
  rw [offset,sub_eq_iff_eq_add.mp v,sub_eq_iff_eq_add.mp w]
  abel

theorem Rate.vol_near (hs : Rate s a b) (hx : SubexpRank X) (c)
    (he : ∀ᶠ i in G.F, |t i - s i| ≤ 2*c.η i) :
    vol (Disc X t c) = vol (Disc X s c) := by
  have ht : Rate t a b := hs.adjust 4 (he.mono fun i hi => by linarith [c.η_le i])
  rw [(ht.stamp hx c).vol_eq hx (ht.buffer X c).belt,(hs.stamp hx c).vol_eq hx (hs.buffer X c).belt]
  refine congrArg (· + _) (AddUnits.ext ?_)
  rw [← imprint_val hx,← imprint_val hx]
  exact X.std.mass_eq hx c he

/-! ## Cost calibration

If a belt in X is presented in Y through an isometric inclusion, we
can read off its volume (relative to a noise disc) through the cost
in Y (relative to noise at the same scale, in Y). -/

variable {p : Raw X Y}

omit [P.Saturated] in
private theorem iso_map (h : Rate s a b) (hp : p.Isometric)
    (j : Dial G c) {ξ} (hx : ξ ∈ Disc X s c j) : p.germ ξ ∈ Disc Y s c j :=
  let ⟨_,hu,r⟩ := h.lifts_ball X j hx
  ⟨_,(hp.mem _ _).mpr hu,Pack.view_eq (hp.strict.direct r)⟩

omit [P.Saturated] in
private theorem iso_back (h : Rate s a b) (hp : p.Isometric)
    (j : Dial G c) {ξ} (hx : p.germ ξ ∈ Disc Y s c j) : ξ ∈ Disc X s c j.up :=
  let ⟨_,r⟩ := exists_rep ξ
  ⟨_,(hp.mem _ _).mp (h.contains_next Y j hx (hp.strict.direct r)),Pack.view_eq r⟩

theorem calibrated (hx : SubexpRank X) (hp : p.Isometric)
    (R : Region Y)
    (hs : ∀ j : Dial G c, (R.pack j.warp).Shows (p.germ '' A j.up))
    (hl : ∀ j : Dial G c, (R.pack j.warp).Lifts (p.germ '' A j.dn))
    (h : Rate s a b) {l : ℝ} (lt : b < l) (ha : Buffer A l) :
    vol A - vol (Disc X s c) = rep (fun i => ((R i).gap (Y.std i) (s i)).toReal) := by
  have r := hp.strict.reflects
  let S (j : Dial G c) := R.pack j.warp
  have lift (j) : ∃ φ, Plot (S j) φ ∧ φ '' (S j).body ⊆ A j.up ∧
      A j.dn ⊆ φ '' (S j).body ∧ ∀ u ∈ (S j).body, Rep u (p.germ (φ u)) := by
    obtain ⟨φ,g,e⟩ := (hs j).plot.factor _ r (by
      intro _ hu
      obtain ⟨_,_,w⟩ := (hs j).mem hu
      exact ⟨_,w⟩)
    refine ⟨φ,g,?_,?_,fun u hu => by rw [e u hu]; exact (hs j).rep hu⟩
    · rintro _ ⟨u,hu,rfl⟩
      obtain ⟨_,hx,w⟩ := (hs j).mem hu
      exact (r.inj (w.trans (e u hu).symm)) ▸ hx
    · intro ξ hx
      obtain ⟨u,hu,t⟩ := hl j ⟨ξ,hx,rfl⟩
      exact ⟨u,hu,r.inj ((e u hu).trans (Pack.view_eq t))⟩
  let bill i := (R i).gap (Y.std i) (s i)
  have cost (j) : (S j).cost (j.ball Y s) = fee bill :=
    congrArg fee <| funext fun i => by
      simpa only [add_sub_cancel_right] using!
        (R i).h_eq_gap (Y.std i) (j.warp i) (s i + j.warp i)
  let x := vol A - vol (Disc X s c)
  have same {t} (he : ∀ᶠ i in G.F, |t i - s i| ≤ 2*c.η i) :
      Rate t a b ∧ Attained A (Disc X t c) x := by
    have g := h.adjust 4 (he.mono fun i hi => hi.trans (by linarith [c.η_le i]))
    unfold x
    rw [← Rate.vol_near h hx c he]
    exact ⟨g,vol_difference hx.finiteSpace ⟨_,ha,g.fits X c lt⟩ (g.buffer X c).belt⟩
  suffices fee bill = (rep (fun i => (bill i).toReal)).val ∧
      rep (fun i => (bill i).toReal) ≤ x by
    obtain ⟨w,lo⟩ := this
    refine le_antisymm ?_ lo
    let t i := s i + 2*c.η i
    obtain ⟨g,m⟩ := same (t := t) (Eventually.of_forall fun i => by
      simp [t,abs_of_nonneg (show 0 ≤ c.η i by unfold Width.η; positivity)])
    refine m.le (fun j k => ?_)
    obtain ⟨_,f,_,a,v⟩ := lift j.up
    rw [Dial.up_dn] at a
    refine Upper.by_plot f a (j.up.ball Y s) ((cost _).trans w).le fun u hu he => ?_
    rw [← k.dn_up]
    refine iso_back g hp k.dn ⟨_,Y.std.pack_mono ?_ he,Pack.view_eq (v u hu)⟩
    filter_upwards [j.up.warp_bound,k.dn.warp_bound] with i u v
    rw [abs_le] at u v
    simp only [Dial.rad,t]; linarith
  let t i := s i - 2*c.η i
  obtain ⟨g,m⟩ := same (t := t) (Eventually.of_forall fun i => by
    simp [t,abs_of_nonneg (show 0 ≤ c.η i by unfold Width.η; positivity)])
  have low (j k) : Lower (A j) (Disc X t c k) (fee bill) := by
    obtain ⟨_,f,n,_,v⟩ := lift j.dn
    rw [Dial.dn_up] at n
    refine ⟨_,_,_,f,Set.image_subset_iff.mp n,_,(cost _).ge,fun u hu he => ?_⟩
    refine Y.std.pack_mono ?_ (g.contains_next Y k (iso_map g hp k he) (v u hu))
    filter_upwards [j.dn.warp_bound,k.up.warp_bound] with i u v
    rw [abs_le] at u v
    simp only [Dial.rad,t]; linarith
  obtain ⟨_,_,q⟩ := m.2
  have w := fee_real (fee_finite ((low 0 0).le (q ..)))
  rw [w] at low
  exact ⟨w,m.ge low⟩

/-! ## Calibration of defects along cellwise sequences -/

namespace Pack

omit [P.Saturated] in
theorem fubini {p : Raw X Y} {q : Raw Y Z} {δ : G.I → ℝ}
    (h : ∀ i, IsDefect (p i).hom (q i).hom (δ i))
    (T : Pack Y) (S : Pack X) :
    (T.image q).mass + S.mass + (rep δ).val ≤ (T + S.image p).mass ∧
    T.mass ≤ (T.image q).mass + (T.preimage p).mass + (rep δ).val := by
  simp only [mass,rep_val,← offer_add]
  exact ⟨offer_mono (Eventually.of_forall fun i => (h i).sum (T i) (S i)),
    offer_mono (Eventually.of_forall fun i => (h i).fiber (T i))⟩

omit [P.Saturated] in
theorem Contains.image {U : Set (Elt X)} {S : Pack X} (h : S.Contains U)
    (hp : p.Projects) : (S.image p).Contains (p.germ '' U) := by
  rintro _ ⟨ξ,hx,rfl⟩ y r
  obtain ⟨x,v⟩ := exists_rep ξ
  have tiny := r.sub_tiny (hp.direct v)
  obtain ⟨t,k,e⟩ := Region.push_tiny.mp (fun a => (hp a _).mpr (tiny a))
  rw [image_body]
  exact ⟨x+t,h hx (by simpa using v.add (Rep.zero_iff.mpr k)),by simp [e]⟩

end Pack

theorem glog_raw (hx : SubexpRank X) {p : Raw X X}
    (hp : p.Projects) [IsIso p.germ]
    {d : G.I → ℝ} (h : ∀ i, IsLogDet (p i).hom (d i)) : glog p.germ = rep d := by
  let r := rate G 0
  have s : Stamp (push p.germ (disc X 0)) (imprint X (slope G 0) + rep d) := by
    intro j
    refine ⟨_,((r.shows_ball X j).mono (r.buffer X narrow).step).image hp.direct,
      (r.contains_ball X j).image hp,?_⟩
    rw [AddUnits.val_add,← mass_ball hx _ j, Pack.mass, Pack.mass, rep_val,← offer_add]
    exact offer_eq (Eventually.of_forall fun i => h i _)
  have b := (disc_buffer X 0).belt
  rw [glog_eq hx.finiteSpace p.germ b,s.vol_eq hx (b.push (covers_iso _)),
    disc,(r.stamp hx narrow).vol_eq hx b]
  abel

theorem defect_raw (hx : SubexpRank X) (hy : SubexpRank Y) (hz : SubexpRank Z)
    (hp : p.Strict) {q : Raw Y Z} (hq : q.Projects)
    (s : SeqOK p.germ q.germ) [∀ i, Epi (q i).hom]
    {δ : G.I → ℝ} (h : ∀ i, IsDefect (p i).hom (q i).hom (δ i)) :
    defect p.germ q.germ = rep δ + offset Y - (offset Z + offset X) := by
  let t := slope G 0
  let m := rep (fun i => volR ((Y.std.push q).pack t i))
  let U (j : Dial G narrow) := j.ball Y t
  have mass j : ((U j).image q).mass = m.val :=
    ((Y.std.push q).mass_rad hz j t).trans (offer_eq (Eventually.of_forall fun i =>
      ((hy.finite i).isLC.finiteVol_image_ball (hz.finite i).lc (q i).hom
        (exp_pos (t i))).coe_volR.symm))
  have out j := ((rate G 0).contains_ball Y (c := narrow) j).image hq
  have b := (disc_buffer Y 0).belt
  have v : Stamp (push q.germ (disc Y 0)) m :=
    fun j => ⟨_,(((rate G 0).shows_ball Y j).mono b.step).image hq.direct,out j,mass j⟩
  let V (j : Dial G narrow) := j.ball X (slope G 2)
  let n := imprint X (slope G 2)
  let W := disc Y 0 + push p.germ (disc X 2)
  have r := s.stretch (disc_buffer X 2) b (disc_fits Y (by norm_num))
  have w : Stamp W (m + n + rep δ) := by
    intro j
    let T := U j + (V j).image p
    have inT : T.Shows (W j) := ((rate G 0).shows_ball Y j).add
      (((rate G 2).shows_ball X j).image hp.direct)
    refine ⟨_,inT.mono r.middle.step,((rate G 0).contains_ball Y j).add
      (((rate G 2).contains_ball X j).lifts.image hp.direct), ?_⟩
    have mass' j : (V j).mass = n.val := mass_ball hx _ _
    rw [AddUnits.val_add,AddUnits.val_add]
    apply le_antisymm
    · refine (Pack.fubini h T (V j)).2.trans (add_le_add (add_le_add ?_ ?_) le_rfl)
      · refine (Pack.mass_mono (mass j.up) ?_).trans (mass j.up).le
        refine (inT.image hq.direct).subset ((out j.up).mono ?_)
        exact (congrFun (r.projection s) j).le.trans (by rw [Dial.up_dn]; exact Set.Subset.rfl)
      · refine (Pack.mass_mono (mass' j.up.up) ?_).trans (mass' j.up.up).le
        intro x hx
        obtain ⟨_,a,g⟩ := inT (Pack.mem_preimage.mp hx)
        obtain ⟨_,t,rfl⟩ := hp.rep_of_image g
        exact (rate G 2).contains_next X j.up (r.fiber a) t
    · rw [← mass j,← mass' j]
      exact (Pack.fubini h _ _).1
  rw [defect_eq s hx.finiteSpace hy.finiteSpace hz.finiteSpace r,
    w.vol_eq hy r.middle,v.vol_eq hz r.right,disc,
    ((rate G 2).stamp hx narrow).vol_eq hx r.left]
  unfold n; abel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal
