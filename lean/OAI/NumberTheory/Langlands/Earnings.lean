module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Honor
public import OAI.NumberTheory.Langlands.LatticeModifications.BoothService
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.UniformAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Coupon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Afterglow
import OAI.NumberTheory.Langlands.LatticeModifications.Privilege
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.IncomeChanges
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Edition

/-!
# Earnings on year's end

* Payment bounds as long as presenting faces are rich, for actual
  campaigns over seasons varying their numeraires.
* Recall at an arc and a twilight desk
  On the same admitted scene these compare calls along the still jog.
  The incoming leg needed for WT coincides with recall since this
  jog uses the very same quake pair.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall.Ordnance.ChartBook.Bounty

open _root_.CategoryTheory DG _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab AG WTProgram

variable {R : Roster} {S : Shape R} [BM (Space R.k)] [WTProgram R]

section
variable [WTUniformAPI R]

/-- Uniform income funds at rays over changing dials, with fixed
measurement, tariff and principal lifting bound.
This also allows varying (finite) palette. -/
theorem income_rich (A : Ordnance S) (ready : A.WTReady)
    (i : R.I) (j : ℕ) (e : (S.profile i).Aux → ℕ)
    (z : MarkCH A.D.wtRep (S.profile i).word) (T : Tariff) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ : Type} [Finite σ] {d : Dial S σ} {V : Lab.Venue (orthant σ)}
      {p : (A.alcove d).Bounty V}, d.Valid → d.Riches M → p.Pays T → V.Staffed →
      ∀ ⦃y r⦄, 0 < r → (∀ u, r ≤ y u) →
        V.Funds (ic y) (C / r ^ j) (p.income i j e z) := by
  obtain ⟨C,c,g⟩ := WTUniformAPI.bound A ready i j e z T M
  refine ⟨C,c,fun {σ} _ {d V p} vd w h v y r hr b X => ?_⟩
  rw [div_mul_eq_mul_div]
  have hp : (orthant σ).Pos y := fun u => hr.trans_le (b u)
  exact g d vd w (h.trusted X v) (h.affords X v hp.nn) hr b

end

variable [WTCoarsenAPI R]

/-- Income agreement for bounties co-issued under recall of labels.
'B' uses unit width here and both alcoves have the same dial. -/
theorem income_recall (A B : Ordnance S)
    (a : A.WTReady) (b : (B.usingLabels A.D).WTReady)
    (hf : A.floor = B.floor) (hd : A.depth = B.depth) (n : B.N = fun _ => some 1)
    {σ : Type} [Finite σ] {d : Dial S σ} (vd : d.Valid)
    {V : Lab.Venue (orthant σ)} {q : (A.alcove d).Bounty V}
    {p : ((B.usingLabels A.D).alcove d).Bounty V}
    (same : p.Duet (A.called B) LinearMap.id q Eq)
    (s : V.Staffed) {T T'} (pa : p.Pays T) (qa : q.Pays T')
    (i j e) :
    p.income i j e = q.income i j e := by
  have incl : d.Includes d LinearMap.id :=
    { nonneg := fun h => by rwa [Edition.rx_id, LinearMap.id_apply]
      lit := fun _ h => by rwa [Edition.rx_id, LinearMap.id_apply]
      equals := fun _ => by rw [Edition.rx_id, LinearMap.id_apply] }
  apply LinearMap.ext
  intro z
  funext X
  have tilt := WTCoarsenAPI.tilt A B a b hf hd n vd vd incl i j e
  symm
  rw [← one_mul (p.income i j e z X)]
  exact tilt.recall_eq (pa.trusted X s) (qa.trusted X s)
    (by
      intro _ _ _ _ _ i j _ h
      rw [one_mul]
      exact congrFun (same i j h) X)
    z

end Wall.Ordnance.ChartBook.Bounty

end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac

open LatticeModifications FieldSetup Wall Supply Rush Lander Author Emission

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {g : Config F} {l : g.setup.Scope p} {floor : ℕ}
variable {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}

namespace Sash

variable {y : ℕ → g.setup.QuakeShape}
    {r : Sash g l floor} {j : ℕ} {c : Face} {t : Terrain l y}

variable [Serre.Available.{0}]
    {o : x.Slot H} {k : Census}

namespace Hired

variable (rdy : r.Hired k) (v : o.Serves (k.emblem l))
include rdy v

theorem issue {W} (h : 1 ≤ W) {d m}
    (sp : P.film.Spots t c d m) (holds : r.Holds t j c) :
    (r.photo (o.snap h t d m) j c).Issued (k.emblem l) :=
  v.issue sp (rdy.active holds sp.fits)

open AG Lab

variable [BM (Space (l.roster Unit).k)] [WTProgram (l.roster Unit)]
    [WTBasicAPI (l.roster Unit)]
    (z : g.HolderClass l) (n : Seal.Mode)

omit v [GenericKit] [Serre.Available] in
theorem state (p : r.Prom t j c) :
    WTProgram.State r.A (g.arcDial l c (t.sched.paint c)) () (g.clock.totalDim / 2) 0 :=
  WTBasicAPI.state _ rdy.ready _ p.valid ..

theorem walk_earning {W} (h : 1 ≤ W) (p : r.Prom t j c)
    {f : Face} (le : c ⊆ f) (fit : t.Fits f)
    {δ : TempoBand frame} {i i'}
    (hi : (P.film.patch fun _ => t).Fits δ c f i)
    (hi' : (P.film.patch fun _ => t).Fits δ c f i') (step : i.tempo ≤ i'.tempo) :
    ((bareDepot K n).walk (P.film.years fun _ => W)
      (P.film.patch fun _ => t) c f i i').pull (r.earning z n (o.stop h t i') j c)
      = r.earning z n (o.stop h t i) j c := by
  have act := rdy.active p.toHolds (fit.mono le)
  have a := rdy.issue v h (Film.spots_pad p.nonempty fit hi) p.toHolds
  have b := rdy.issue v h (Film.spots_pad p.nonempty fit hi') p.toHolds
  have d := (v.carries h le fit act hi hi' step n).income (rdy.state p) z
    (a.lights n).staffed (b.lights n).staffed (a.pays n) (b.pays n)
  rw [DG.DMap.collect_one] at d
  exact d

theorem honors {W} (h : 1 ≤ W) (p : r.Prom t j c)
    {f : Face} (le : c ⊆ f) (fit : t.Fits f) :
    (r.honor z n o).Honors c f t W := by
  unfold Film.Tariff.Honors
  rw [r.honor_fee z n o t p.slots f h,r.honor_fee z n o t p.slots c h]
  exact rdy.walk_earning v z n h p le fit
    (v.evergreen.pad p.nonempty le_rfl le fit)
    (v.evergreen.pad p.nonempty le le_rfl fit) (le_refl tempo)

variable [WTUniformAPI (l.roster Unit)]

/-- Uniform payment on a visible face over booths in this service.
In particular uniform in the wage width (at least one). Not asserted
uniform in the prime. The base polarization used in Coupon need
not have all coordinates equal to one; absorb the minimum into C. -/
theorem coupon (c : Face) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃y⦄ ⦃t : Terrain l y⦄ ⦃j : ℕ⦄ ⦃W : ℝ⦄ ⦃f : Face⦄,
      1 ≤ W → c ⊆ f → t.Fits f → r.Prom t j c →
      (g.arcDial l c (t.sched.paint c)).Riches M →
      (r.honor z n o).Coupon (g.clock.totalDim / 2) C c f t W := by
  obtain ⟨C,c₀,b⟩ := Ordnance.ChartBook.Bounty.income_rich r.A rdy.ready ()
    (g.clock.totalDim / 2) 0 z (tariff (c.light (fun _ => g.clock.totalDim))) M
  obtain ⟨u,up,small⟩ : ∃ u : ℝ, 0 < u ∧ ∀ a, u ≤ (orth c).unit a := by
    cases isEmpty_or_nonempty c
    · exact ⟨1, one_pos, isEmptyElim⟩
    obtain ⟨a,ha⟩ := Finite.exists_min (orth c).unit
    exact ⟨_, (orth c).unit_pos a, ha⟩
  refine ⟨C / u ^ (g.clock.totalDim / 2), div_nonneg c₀ (pow_nonneg up.le _), ?_⟩
  intro y t j W f h le fit p rich
  have a := rdy.issue v h (v.evergreen.spots p.nonempty le fit) p.toHolds
  refine ⟨rdy.honors v z n h p le fit, ?_, ?_⟩
  · rw [r.honor_fee z n o t p.slots f h]
    exact (a.pays n).income_isCharge (rdy.state p) z (a.lights n).staffed
  intro m mp
  rw [r.honor_fee z n o t p.slots f h]
  rw [Lab.base, ← map_smul, div_div, ← mul_pow]
  exact b p.valid rich (a.pays n) (a.lights n).staffed (mul_pos up mp)
    (fun a => (mul_comm u m).le.trans (mul_le_mul_of_nonneg_left (small a) mp.le))

end Hired
end Sash

namespace Config

/-- The quake for the arc stage with given tags. In applications this equals
the slot quake, but allows us to have the correct arc form definitionally. -/
abbrev sashQuake (g : Config F) (l : g.setup.Scope p)
    (z : g.setup.clock.Panel → StringTag p) : l.Quake :=
  (g.arcRise l).solo (fun _ => z)

omit [GenericKit] in
theorem sash_sound (g : Config F) (l : g.setup.Scope p) (z) :
    (g.sashQuake l z).SoundWave :=
  (g.arcRise l).solo_sound _

omit [GenericKit] in
theorem venue_eq_sashQuake {y} (t : Terrain l y) {j} (e : y j = g.slot l) :
    t.venue.quake j = g.sashQuake l (t.venue.tag j) := by
  rw [Venue.quake,e]

variable (g) in
abbrev latePhoto {b : Album x U}
    (B : (l.twilight floor).Tables) (a : b.Snap) (j : ℕ) (c : Face) : a.Photo :=
  a.capture j ((B.table _ (g.sash_sound l (a.t.venue.tag j))).plain c (a.t.sched.paint c))

end Config

namespace Sash

variable {b : Album x U} {a : b.Snap} {j : ℕ} {c : Face} {k : Census}
    {B : (l.twilight floor).Tables} {r : Sash g l floor}

omit [GenericKit] in
/-- At terrain points where the twilight table applies, the ribbon fits too. -/
theorem holds_late (r : Sash g l floor) {y} {t : Terrain l y}
    (shape : y j = g.slot l) (slots : c.slots = {j})
    (late : (l.twilight floor).Fits (t.venue.quake j)) :
    r.Holds t j c :=
  ⟨shape,slots,r.fits_of late⟩

omit [GenericKit] in
/-- Portrait licensing is enough to hire an accepted sash. -/
theorem Accepted.hired [Bunker.EstateAPI l.ground]
    (h : r.Accepted k) (port : (l.setting Unit).Portrait) :
    r.Hired k :=
  ⟨h, fun {_} => r.k.worthy h, ⟨inferInstanceAs (Subsingleton Unit),r.k.epoch.body,port⟩⟩

omit [GenericKit] in
theorem Hired.late_ready (h : r.Hired k) (tab : B.Enamel k)
    {y} {t : Terrain l y} (shape : y j = g.slot l)
    (late : (l.twilight floor).Fits (t.venue.quake j)) :
    ((l.twilight floor).ord _ (g.sash_sound l (t.venue.tag j))).WTReady := by
  rw [Config.venue_eq_sashQuake _ shape] at late
  obtain ⟨lateK,-⟩ := tab.from_crown _ (g.sash_sound l _) late (.inl (g.slot_ordinary l))
  exact ⟨inferInstanceAs (Subsingleton Unit),lateK.epoch.body,h.ready.portrait⟩

theorem late_admitted (tab : B.Ready (k.emblem l))
    (adm : (r.photo a j c).Admitted (k.emblem l))
    (shape : a.y j = g.slot l)
    (late : (l.twilight floor).Fits (a.t.venue.quake j)) :
    (g.latePhoto B a j c).Admitted (k.emblem l) := by
  rw [Config.venue_eq_sashQuake _ shape] at late
  refine ⟨adm.focus,adm.covers,?_⟩
  obtain ⟨_,focus,le⟩ := adm.focus
  exact (tab.worthy _ (g.sash_sound l _) late (.inl (g.slot_ordinary l))).active_plain
    (g.slot_ordinary l) adm.active.slots (focus.fits.mono le).legal
      (Config.venue_eq_sashQuake _ shape)


omit [GenericKit] in
lemma recall_call (r : Sash g l floor) (tab : B.Enamel k)
    (z : g.setup.clock.Panel → StringTag p) (u : (g.sashQuake l z).Pair) :
    ((l.twilight floor).ord _ (g.sash_sound l z)).called r.A
      ((r.k.table (fun _ => z)).call u) ((B.table _ (g.sash_sound l z)).call u) := by
  rw [tab.call]
  rfl

variable [Serre.Available.{0}]
open AG Lab

namespace Hired

variable (rdy : r.Hired k) (tab : B.Enamel k)

omit [Serre.Available] in
include tab in
/-- Comparison at the same quake uses the recall leg relation. -/
private theorem recall
    (a : b.Snap) (j : ℕ) (c : Face) :
    ∀ x y, (r.photo a j c).compare (g.latePhoto B a j c) .still x y →
      ((l.twilight floor).ord _ (g.sash_sound l (a.t.venue.tag j))).called r.A x y := by
  rintro _ _ ⟨u,v,rel,rfl,rfl⟩
  have e : u = v := eq_of_heq rel.2
  subst u
  exact r.recall_call tab _ v

variable [BM (Space (l.roster Unit).k)] [WTProgram (l.roster Unit)]
    [WTCoarsenAPI (l.roster Unit)]

include rdy tab

/-- Incomes agree wherever both desks are issuing at the same photograph. -/
theorem income_eq_of_both
    (reg : b.Registers (k.emblem l))
    (adm : (r.photo a j c).Admitted (k.emblem l))
    (adm' : (g.latePhoto B a j c).Admitted (k.emblem l))
    (vd : (g.arcDial l c (a.t.sched.paint c)).Valid)
    (ready : ((l.twilight floor).ord _ (g.sash_sound l (a.t.venue.tag j))).WTReady)
    (n : Seal.Mode) (d : ℕ) :
    ((r.photo a j c).bounty n).income () d 0 =
      ((g.latePhoto B a j c).bounty n).income () d 0 := by

  let A := (l.twilight floor).ord _ (g.sash_sound l (a.t.venue.tag j))
  let wa := (g.latePhoto B a j c).bounty n
  let wb := (r.photo a j c).bounty n
  have same : wb.Duet (A.called r.A) LinearMap.id wa Eq :=
    (reg.duet (a := a) (t := a.t) (J := .still)
      adm adm' ⟨rfl, fun _ _ _ => ⟨rfl,rfl⟩⟩ n).enlarge (recall tab a j c)
  have issued := reg.issue adm
  have issued' := reg.issue adm'
  exact Ordnance.ChartBook.Bounty.income_recall A r.A ready rdy.ready rfl rfl rfl vd same
    (issued.lights n).staffed (issued.pays n) (issued'.pays n) () d 0

theorem earning_late
    (reg : b.Registers (k.emblem l))
    (adm : (r.photo a j c).Admitted (k.emblem l))
    (prom : r.Prom a.t j c)
    (late : (l.twilight floor).Fits (a.t.venue.quake j))
    (z : g.HolderClass l) (n : Seal.Mode) :
    r.earning z n a j c =
      ((g.latePhoto B a j c).bounty n).income () (g.clock.totalDim/2) 0 z :=
  DFunLike.congr_fun (rdy.income_eq_of_both tab reg adm
    (late_admitted tab.ready adm prom.shape late) prom.valid
    (rdy.late_ready tab prom.shape late) n _) z

end Hired
end Sash
end OAI.NumberTheory.Langlands.ArithmeticShtukas
