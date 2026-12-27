module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays.Hatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PrismBand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid.Pure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Die.Assembled
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Polish


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays

open _root_.CategoryTheory CategoryTheory Depth RankCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Time Ribbon Wide Log P2

variable {C : Context} {W : WX C}

private lemma select_rect (e : Crossing W) {w} (hw : W.Valid w) (one : w = fun _ => 1)
    {b : W.T} {d} (rect : b = LegTwist.rectangle d)
    (g : W.α → Ticks) (z : W.α → Set ℤ) (N : W.α → ℝ) :
    Select e w b g z N := by
  subst b
  intro a X R r
  choose s fit using fun i => Slide.fits _ (Seam.Short.compact e.short i) (g i) (z i) (N i)
  have x := Bright.crossing e hw a (.inl rfl)
  have y := Bright.crossing e hw a (.inr rfl)
  have h := Die.assembled _ x.blank one x.crt x.marked y.marked e.ne r
    (fun i => (s i).tile) (fun i => (s i).s)
  exact ⟨⟨_,fun _ => VP.Hom.over _ _,h⟩,s,fun i => ⟨fit i,rfl⟩⟩

namespace Jig
variable (j : Jig W) {X : W.α → Ribbon} (hx : j.pose.Lays X)

private lemma raster (scalar : ∀ i, (X i).coeff = 1) (z N) : j.Menu hx z N := by
  intro g _ b
  have one : j.pose.word X = fun _ => 1 := by funext; simp [WX.Pose.word,scalar]
  let := Classical.typeDecidableEq W.I
  apply select_rect _ hx.valid_word one
    (d := hx.base + (fun i => if i = j.pose.root then b.uniform else 0))
  rw [map_add]; rfl

end Jig

section

variable {X : W.α → TreeWire C} {x : W.WireBox} (h : x.Records X)

/- We can lift a band to sections, jointly. -/

private lemma exists_read_epi_of_le (v : W.Plc) {k l : W.Depth} (e : k ≤ l) :
    ∃ (a : W.Cap) (ha : x.High a) (hk : k ≤ -v.get a), IsSplitEpi (h.read v l ha hk) := by
  let b := v.high (-l) x.ceil
  let a := v.set b (-k)
  have hb : x.High b := v.high_high _ _
  have ek : -v.get a = k := by simp [a]
  have el : -v.get b = l := by simp [b]
  have z : v.Bump b a := fun i => Wide.Bump.update (by
    have : v.get b ≤ -k := by simpa only [b, Places.get_high] using neg_le_neg e
    exact this i)
  have go {k l} (ek : -v.get a = k) (el : -v.get b = l) :
      IsSplitEpi (h.read v l (hb.trans (P2.Ctrl.deg_mono z.le)) ek.ge) := by
    cases ek; cases el
    obtain ⟨s⟩ := h.splits_bump hb z
    exact .mk' ⟨s.s,s.s_p⟩
  exact ⟨_,_,_,go ek el⟩

private lemma tr_epi (v : W.Plc) (k l : W.Depth) :
    IsSplitEpi (h.tr v (le_refl k) (le_sup_left (a := l) (b := k))) := by
  refine (h.lifts_tr v _ _).epi.mp ?_
  suffices (x.boxB v k l).Refines (x.boxB v k (l ⊔ k)) by
    have := (x.refinesB v le_rfl le_sup_left).isIso this
    infer_instance
  have e : x.boxB v k l = x.boxB v k (l ⊔ k) := by
    unfold WX.WireBox.boxB WX.WireBox.boxR
    congr 1
    apply Subtype.ext
    simp [WX.WireBox.mark,WX.pin,sup_sub]
  rw [e]
  exact .refl _

private lemma read_epi (v : W.Plc) (k l : W.Depth) :
    ∃ (a : W.Cap) (ha : x.High a) (hk : k ≤ -v.get a), IsSplitEpi (h.read v l ha hk) := by
  obtain ⟨a,ha,hk,e⟩ := exists_read_epi_of_le h v (show k ≤ l ⊔ k from le_sup_right)
  have z := tr_epi h v k l
  refine ⟨a,ha,hk,?_⟩
  rw [show h.read v l ha hk = h.read v (l ⊔ k) ha hk ≫ h.tr v le_rfl le_sup_left from
    VP.Hom.ext (fun i => ((X i).wide.read_tr _ _ _ _ _).symm)]
  infer_instance

end

/-- Band trial with one cheap divisor for all test discrepancies. -/
private def BandTrial {x : Ribbon} (hx : x.Valid C) (p : Nat.Primes) (k l j : ℝ)
    (s : Set ℝ) (ε : ℝ)
    (f : (x.raysBand C p).B k l ⟶ (x.raysBand C p).B k l) : Prop :=
  ∃ Q, ∃ q : (x.raysBand C p).B k l ⟶ Q, rk q ≤ ε ∧
    ∀ {y} (hy : y.Valid C) (r : x.Shrink y),
      SpotMark (y.star.spoke j).times s q
        (f ≫ hx.bandTrim hy p k l r) (hx.bandTrim hy p k l r)

private lemma pre_divides {A B Q D : Raw C.R.A} {q : A ⟶ Q} {f : A ⟶ B}
    (h : Divides q f) (k : D ⟶ A) : Divides (k ≫ q) (k ≫ f) :=
  let ⟨_,e⟩ := h
  ⟨_,(Category.assoc ..).trans (congrArg (k ≫ ·) e)⟩

private lemma SpotMark.pre {s t} {A B Q D : Raw C.R.A} {q : A ⟶ Q} {f g : A ⟶ B}
    (h : SpotMark s t q f g) (k : D ⟶ A) :
    SpotMark s t (k ≫ q) (k ≫ f) (k ≫ g) where
  neg e := pre_divides (h.neg e) k
  pos e := by rw [← Preadditive.comp_sub]; exact pre_divides (h.pos e) k

private lemma Spotted.band {x : Ribbon} {hx : x.Valid C} {a b}
    {ha : (x.wide C).High a} {ab : a ≤ b} {j s ε H} (h : Spotted hx j s ε ha ab H)
    {p : Nat.Primes} {k l} (xa : k ≤ -a (.finite p)) (xb : k ≤ -b (.finite p))
    {t} (eq : t ≫ (x.wide C).read _ l ha xa = 𝟙 _) :
    BandTrial hx p k l j s ε (t ≫ H ≫ (x.wide C).read _ l (ha.mono ab) xb) := by
  obtain ⟨_,q,v,u⟩ := h
  refine ⟨_, t ≫ q, (rk_comp_le_right ..).trans v, ?_⟩
  intro y hy r
  obtain ⟨c,hc,bc,e⟩ := (y.wide C).raise_away b (.finite p)
  have xc : k ≤ -c (.finite p) := by rwa [e]
  conv => rhs; rw [← Category.id_comp (hx.bandTrim ..), ← eq, Category.assoc]
  unfold Ribbon.Valid.bandTrim
  rw [Category.assoc,Category.assoc,
    Hom.read_app' _ _ hc ((r.restrict.fits hx hy).le bc) _ _ xc,
    Hom.read_app' _ _ hc ((r.restrict.fits hx hy).le (ab.trans bc)) _ _ xc, ← Category.assoc H]
  exact ((u hy r hc bc).post _).pre t

private lemma BandTrial.close {x : Ribbon} {hx : x.Valid C} {p} (hp : x.ShortAt p)
    {k l j v ε f} (h : BandTrial hx p k l j v ε f)
    (hj : j ∈ x.leaves) {s} (hs : IsSector x.star.face s)
    (eq : ∀ t ∈ x.times, t ∈ s ↔ t j - t x.star.root ∈ v) :
    dist f ((hx.bandPrism hp k l).cut s) ≤ ε := by
  rw [dist_eq_rk]
  obtain ⟨_,_,b,test⟩ := h
  refine (hx.bandRank_le hp hs ?_).trans b
  intro y hy r ne e
  rw [Preadditive.sub_comp]
  rcases e with e|e
  · rw [hx.bandPrism_trim_of_times hy hp k l r hs e]
    refine (test hy r).pos (times_replace (r.leaves ▸ hj) ne ?_)
    intro t ht
    exact r.root ▸ (eq t (r.times ht)).mp (e ht)
  · rw [hx.bandPrism_trim_empty hy hp k l r hs (Set.disjoint_left.mpr (fun _ a b => e b a)),sub_zero]
    refine (test hy r).neg (times_replace (r.leaves ▸ hj) ne ?_)
    intro t ht
    exact r.root ▸ (eq t (r.times ht)).not.mp (e ht)

/-- The band approximant. Lift to sections, use coupon, then read. -/
lemma raster {I : Type} {b : Budget I} {X : I → Ribbon} {j : I → ℝ}
    (hx : Ribbon.Ctrl C b.u X) (pair : ∀ i, (X i).leaves = {j i})
    (solo : ∀ i, (X i).axes C ⊆ (X i).star.face)
    (scalar : ∀ i, (X i).coeff = 1)
    {p : I → Nat.Primes} (hp : ∀ i, (X i).ShortAt (p i))
    (small : ExpLin b.u (fun i => ((p i).val : ℝ)))
    {k l} (hk : ExpLin b.u k) (hl : ExpLin b.u l)
    {g : I → Time.Ticks} (loss : ExpLin b.u (fun i => (g i).loss))
    {s : I → Times} (hs : ∀ i, IsSector (X i).star.face (s i))
    (eq : ∀ i, ∃ z : Set ℤ, ∀ t ∈ (X i).times, t ∈ s i ↔ (g i).bin (t (j i) - t (X i).star.root) ∈ z)
    {R} (pr : ExpLin b.u R) :
    ∃ c f, C.R.plot.Good b (VP.matrices f) ∧
      ∀ i, dist (f i) (((hx.valid i).bandPrism (hp i) (k i) (l i)).cut (s i)) ≤
        Real.exp (c * b.u i - 2 * |R i| / 3) := by
  let d : Board C b X j :=
    ⟨fun i => ⟨pair i⟩,solo,hx,.inr fun i => by simp [scalar]⟩
  choose z eq using eq
  let σ : d.win.Plc := ⟨fun i => .finite (p i),small⟩
  let L : d.win.Depth := ⟨_,hl⟩
  let K : d.win.Depth := ⟨_,hk⟩
  let r := d.lays.records
  obtain ⟨a,ha,ka,⟨⟨⟨q,hq⟩⟩⟩⟩ := read_epi r σ K L
  choose f fit using fun i => fitsTick ((d.jig.ctrl d.lays).valid i) (g i)
  obtain ⟨c,mb,m,ab,hb,H,_,test⟩ := d.jig.collect d.lays (Lin.refl _) d.ctrl.toGeo
    loss fit ((ExpLin.const _ (1/2)).mul pr) (d.jig.raster d.lays scalar z _) ha
  have ke : σ.get ⟨_,mb⟩ = σ.get a := by
    ext i
    dsimp [σ]
    rw [tariff_off ((d.ctrl.valid i).off_reef.mpr (hp i)),add_zero]
  have kb : K ≤ -σ.get ⟨_,mb⟩ := by rwa [ke]
  let u := q ≫ H ≫ r.read σ L hb kb
  have strict := d.lays.strictB σ K L
  refine ⟨m,u.raw,(VP.good_iff_concrete strict strict _).mp u.good,fun i => ?_⟩
  erw [show (fun i => 2 * (1 / 2 * R i)) = R from funext fun _ => by ring] at test
  refine BandTrial.close (hp i) (v := (g i).bin ⁻¹' z i) ?_ (d.duo i).mem (hs i) (eq i)
  exact (test i).band (ka i) (kb i) (l := l i) (t := q.raw i) (congrArg (fun z => VP.Hom.raw z i) hq)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays
