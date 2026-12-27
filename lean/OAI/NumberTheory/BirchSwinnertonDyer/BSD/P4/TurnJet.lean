module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.White
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Plays
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Push
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Day.TestJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TestF

/-!
# Brume and wind

Their commutation and simple-band label relation. Compare also Seed/Helm.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
namespace BSD.P4.Sense

open _root_.CategoryTheory CategoryTheory SharedCat Log P2 P3 Common.Hodge
variable {R : Realization} [R.World] {p : Nat.Primes} (S : Sense R p Unit)
variable {ps : List (Cut (STw p Unit))} {e : Pole}
  {u v : STw p Unit}

abbrev spume (h : S.Moored ps ()) (m : Brume p) : S.slot 1 ps ⟶ S.slot 1 ps :=
  S.brume 1 h m

abbrev fog (h : S.Moored ps ()) (m : Brume p) (u) :=
  (Γmap (S.spume h m)).app u

abbrev howl (ps) (f : R.OSat S.dir e) :=
  (S.wind 1 f).qslot ps

abbrev gustAtom (ps) (f : R.OSat S.dir e) (c : u + STw.path p e ≤ v) :=
  (S.howl ps f).Γ.app _ _ c

lemma fog_gust (h : S.Moored ps ()) (f : R.OSat S.dir e)
    (c : u + STw.path p e ≤ v) (m : Brume p) :
    S.fog h m u ≫ S.gustAtom ps f c = S.gustAtom ps f c ≫ S.fog h m v := by
  have eq : (S.howl ps f).prepend (S.spume h m) =
      (S.howl ps f).append (S.spume h m) :=
    (S.wind_sky 1 f).slot () (h.live _) (h.live _) _
  have a := congrArg (fun g => g.Γ.app _ _ c) eq
  rw [Sat.Γ_prepend, Sat.Γ_append] at a
  exact a

lemma spume_mist (h : S.Moored ps ()) (m : Mist p) :
    S.spume h (Brume.ofMist p m) =
      S.mist 1 () (h.live _) m := by
  rw [spume, brume_apply, Brume.red_ofMist]; rfl

lemma fog_nat (h : S.Moored ps ()) (k : ℕ) (v) :
    S.fog h (Brume.ofMist p k) v = k • 𝟙 _ := by
  have eq : S.spume h (Brume.ofMist p k) = k • 𝟙 _ := by
    rw [spume, map_natCast, map_natCast, ← nsmul_one]
    rfl
  rw [fog, eq, Γmap, Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rfl

def LegValue {a b : ℝ} (_ : a ≤ b) (m : Mist p) (k : ℕ) (z : Qbar) : Prop :=
  ∀ q j, freqVal q j ∈ Set.Ico a b →
    (AInf.leg j (m q) : Cp p) = (AInf.leg j ((k : Mist p) q) : Cp p) * q.readRep z

lemma gust_labeled (h : S.Moored ps ()) {a b : ℝ} (ab : a ≤ b)
    (leg : ps = [STw.logCut p ab]) {f : R.OSat S.dir e} (he : 0 ≤ e)
    {z : Qbar} (hf : (R.ops S.dir).Plays (PGood p) f.motion
      ⟨⟨Real.exp a, Real.exp b⟩, Real.exp_le_exp.mpr ab⟩ z)
    (c : u + STw.path p e ≤ v) (hu : u ≤ v)
    (m : Mist p) (k : ℕ) (hz : LegValue ab m k z) :
    k • S.gustAtom ps f c = S.fog h (Brume.ofMist p m) u ≫ (Γ (S.slot 1 ps)).go hu := by
  have eq : (S.howl ps f).append (S.spume h (Brume.ofMist p k)) =
      (Sat.ofNat (S.spume h (Brume.ofMist p m))).relax (_root_.map_nonneg (STw.path p) he) := by
    rw [S.spume_mist, S.spume_mist]
    subst ps
    exact S.wind_plays 1 ab he (h.live _) hf hz
  have t := congrArg (fun g => g.Γ.app _ _ c) eq
  rw [Sat.Γ_append, Sat.Γ_relax, Sat.relax_app, Sat.Γ_ofNat, Sat.ofNat_app] at t
  erw [← Category.comp_id (S.gustAtom ps f c), ← Preadditive.comp_nsmul, ← S.fog_nat h k v]
  exact t


lemma gust_labeled' (h : S.Moored ps ()) {a b : ℝ} (ab : a ≤ b)
    (leg : ps = [STw.logCut p ab]) {f : R.OSat S.dir e} (he : 0 ≤ e)
    {z : Qbar} (hf : (R.ops S.dir).Plays (PGood p) f.motion
      ⟨⟨Real.exp a, Real.exp b⟩, Real.exp_le_exp.mpr ab⟩ z)
    (c : u + STw.path p e ≤ v)
    {w} (hu : w ≤ u) (hv : w ≤ v)
    (m : Mist p) (k : ℕ) (hz : LegValue ab m k z) :
    (Γ (S.slot 1 ps)).go hu ≫ (k • S.gustAtom ps f c) =
      S.fog h (Brume.ofMist p m) w ≫ (Γ (S.slot 1 ps)).go hv := by
  have l : u ≤ v := le_trans
    (le_add_of_nonneg_right (_root_.map_nonneg (STw.path p) he)) c
  rw [S.gust_labeled h ab leg he hf c l m k hz, fog, ← Category.assoc,
    NatTrans.go_naturality, Category.assoc, CategoryTheory.Functor.go_go]

end BSD.P4.Sense

end

/-!
# Scalar motions and finite jets

* commutation at simple and double multiplicities;
* motion playing z on the simple sector.
-/

@[expose] public noncomputable section

namespace BSD.P4.Viewer

open _root_.CategoryTheory CategoryTheory Log P2
universe h
variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]
variable {F : P ⥤ Q} [F.Additive]
variable {A B C : Obj P}

lemma peer_slide {x y : Q} (a : Viewer F A x) (b : Viewer F B y)
    {f g} (hf : a.peer b f = g) {m n} (e : m ≫ f = f ≫ n) :
    a.peer a m ≫ g = g ≫ b.peer b n := by
  rw [← hf, ← peer_comp, ← peer_comp, e]

variable (G : R ⥤ Q) [G.Additive] {x y z : R}
    (a : Viewer F A (G.obj x)) (b : Viewer F B (G.obj y))
    (c : Viewer F C (G.obj z))

lemma peer_fee {k : ℕ} {e f g m} {u : x ⟶ y} {v : y ⟶ z} {w : x ⟶ z}
    (he : a.peer b e = G.map u) (hf : b.peer c f = G.map v)
    (hg : a.peer c g = G.map w) (hm : e ≫ (k • f) = m ≫ g) :
    G.map (u ≫ (k • v)) = a.peer a m ≫ G.map w := by
  rw [G.map_comp, G.map_nsmul, ← he, ← hf, ← hg, ← peer_nsmul,
    ← peer_comp, hm, peer_comp _ a]

end BSD.P4.Viewer

namespace BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory P2 P3 Log SharedCat Common.Hodge

variable {C : Context} {B : Bead C}
variable {P Q : Width}
namespace Day

variable (d : B.Day)

abbrev spark (τ) (m : Brume d.p) (P) :=
  (d.bandView 1 P τ).peer (d.bandView 1 P τ) ((Γmap (d.wisp τ m)).app (d.date P))

lemma wisp_raise (τ) (m : Brume d.p) (hp : B.roofS ≤ P) :
    d.wispPeer τ m ≫ d.red.map (B.raise hp τ) =
      d.red.map (B.raise hp τ) ≫ d.spark τ m P := by
  exact Viewer.peer_slide (d.beadView 1 τ) (d.bandView 1 P τ)
    (d.peer_rise 1 (B.reaches hp) τ)
    ((Γmap (d.wisp τ m)).go_naturality (d.zero_date (B.reaches hp))).symm

variable {e : Pole}

lemma wisp_turnArrow (τ) (f : B.mover e)
    (h : totalPole P + e ≤ totalPole Q) (m : Brume d.p) :
    (Γmap (d.wisp τ m)).app (d.date P) ≫ d.turnArrow τ f h =
      d.turnArrow τ f h ≫ (Γmap (d.wisp τ m)).app (d.date Q) :=
  d.watch.fog_gust (d.moored τ) f (d.due h) m

lemma spark_turn {τ} (ht : Small τ) (hp : B.roofS ≤ P) (hq : B.roofS ≤ Q)
    {x} (pay : B.Pays x P Q) (m : Brume d.p) :
    d.spark τ m P ≫ d.red.map (B.turn hp hq ht x) =
      d.red.map (B.turn hp hq ht x) ≫ d.spark τ m Q := by
  obtain ⟨f,rfl⟩ := pay
  have h : totalPole P + fee P Q ≤ totalPole Q := (add_sub_cancel ..).le
  exact Viewer.peer_slide (d.bandView 1 P τ) (d.bandView 1 Q τ)
    (d.peer_turn hp hq ht f h) (d.wisp_turnArrow τ f h m)

end Day

variable (B) (p : Nat.Primes)

lemma commute_mild {τ} (ht : Small τ) {x} (hx : B.Fit x)
    (z : GJet p τ) (m : Brume p)
    (hz : Vapor.ofG p B.lo B.hi τ z = Vapor.of p B.lo B.hi τ m) :
    (B.enact x τ).toFinite p ≫ (B.jet p τ z).coeHom =
      (B.jet p τ z).coeHom ≫ (B.enact x τ).toFinite p := by
  obtain ⟨Q,hq,pay⟩ := (hx.wide B.roofS).exists
  have h := B.act_raise le_rfl hq ht pay
  rw [← Proj.Hom.rational_comp] at h
  refine Realization.TestF.commutes C.R p _ _ _ h _ (fun n => ?_)
  let d : B.Day := ⟨p,n⟩
  refine ⟨_, d.spark τ m Q, d.test_jet τ z m hz, d.wisp_raise τ m hq, ?_⟩
  change d.wispPeer τ m ≫ d.red.map _ = d.red.map _ ≫ _
  rw [Functor.map_comp, ← Category.assoc, d.wisp_raise τ m,
    Category.assoc, d.spark_turn ht _ _ pay, Category.assoc]

lemma jet_nsmul {τ} (z : GJet p τ) (k : ℕ) :
    (B.jet p τ (k • z)).coeHom = k • (B.jet p τ z).coeHom :=
  congrArg End.coeHom (map_nsmul _ _ _)

@[reassoc] lemma act_jet {τ} (ht : Small τ) {x} (hx : B.Fit x)
    (z : GJet p τ) :
    (B.enact x τ).toFinite p ≫ (B.jet p τ z).coeHom =
      (B.jet p τ z).coeHom ≫ (B.enact x τ).toFinite p := by
  obtain ⟨n,m,hm⟩ := Vapor.clear (Vapor.ofG p B.lo B.hi τ z)
  apply Realization.ncancel (pow_pos p.property.pos n)
  rw [← Preadditive.comp_nsmul, ← Preadditive.nsmul_comp, ← jet_nsmul]
  exact B.commute_mild p ht hx _ m (by rw [map_nsmul, nsmul_eq_mul, Nat.cast_pow]; exact hm)

abbrev Spec.window (s : Spec) : NonemptyInterval ℝ :=
  ⟨⟨Real.exp s.lo, Real.exp s.hi⟩, Real.exp_le_exp.mpr s.lt.le⟩

abbrev Plays (x : B.Move) (z : Qbar) :=
  (C.R.ops B.axis).Plays (PGood p) x B.window z

namespace Day

variable {B} (d : B.Day)

lemma cuts_one : d.cuts 1 = [STw.logCut d.p B.lt.le] := by
  rw [cuts_leg, Spec.edge]
  congr 2
  exact Subtype.ext (one_nsmul _)

lemma label_eq {z : Qbar} (hp : B.roofS ≤ P) (le : P ≤ Q)
    (f : B.mover (fee P Q)) (hx : B.Plays d.p f.motion z)
    (h : totalPole P + fee P Q ≤ totalPole Q)
    (m : Mist d.p) (k : ℕ) (hz : Sense.LegValue B.lt.le m k z) :
    d.riseArrow 1 (B.reaches hp) 1 ≫ (k • d.turnArrow 1 f h) =
      (Γmap (d.wisp 1 (Brume.ofMist d.p m))).app d.zero ≫
        d.riseArrow 1 (B.reaches (hp.trans le)) 1 :=
  d.watch.gust_labeled' (d.moored _) B.lt.le d.cuts_one
    (sub_nonneg.mpr (Pole.uniform_le.mpr le)) (f := f) hx (d.due h)
    (d.zero_date (B.reaches hp)) (d.zero_date (B.reaches (hp.trans le))) m k hz

lemma label_turn {z : Qbar} (hp : B.roofS ≤ P) (le : P ≤ Q)
    {x} (hx : B.Plays d.p x z) (pay : B.Pays x P Q)
    (m : Mist d.p) (k : ℕ) (hz : Sense.LegValue B.lt.le m k z) :
    d.red.map (B.raise hp 1 ≫ (k • B.turn hp (hp.trans le) (.inl rfl) x)) =
      d.wispPeer 1 (Brume.ofMist d.p m) ≫ d.red.map (B.raise (hp.trans le) 1) := by
  obtain ⟨f,rfl⟩ := pay
  have h : totalPole P + fee P Q ≤ totalPole Q := (add_sub_cancel ..).le
  exact Viewer.peer_fee d.red (d.beadView 1 1) (d.bandView 1 P 1) (d.bandView 1 Q 1)
    (d.peer_rise 1 (B.reaches hp) 1) (d.peer_turn hp (hp.trans le) (.inl rfl) f h)
    (d.peer_rise 1 (B.reaches (hp.trans le)) 1) (d.label_eq hp le f hx h m k hz)

end Day

open _root_.MeasureTheory MeasureTheory

/-- As in Stamp or Unison: phase conjugate of z as a simple function. -/
def phaseInverse (z : Qbar) : SimpleFunc (Phase p) Qbar where
  toFun q := q.rep.g⁻¹ z
  measurableSet_fiber' x :=
    ((PhasePlace.isLocallyConstant_apply z) {x}).measurableSet.preimage
      ((TimeType.continuous_g.measurable.comp Phase.measurable_rep).inv)
  finite_range' :=
    (PhasePlace.isLocallyConstant_apply z).range_finite.subset
      (by rintro _ ⟨q,rfl⟩; exact ⟨_,rfl⟩)

lemma hasMist_embed (a b τ) (z : Qbar) :
    Vapor.HasMist (Vapor.ofG p a b τ (GJet.embed p τ z)) :=
  let v := fun x => algebraMap (PadicAlgCl p) (Jet p τ) ((ratPlace p).prolong x)
  Vapor.hasMist (fun _ => (phaseInverse p z).map v)
    (fun q i hi => by rw [Vapor.eval_ofG, GJet.embed_apply]; rfl)

lemma legValue {a b : ℝ} (ab : a ≤ b) (m : Mist p) (k : ℕ) (z : Qbar)
    (h : Vapor.ofG p a b 1 (k • GJet.embed p 1 z) = Vapor.ofMist p a b 1 m) :
    Sense.LegValue ab m k z := by
  intro q i hi
  have hi' : i ∈ freqs p a b q := by rwa [mem_freqs]
  have t := congrArg (Vapor.eval q i hi') h.symm
  rw [Vapor.eval_ofMist, legJ_apply, Vapor.eval_ofG] at t
  have e := congrArg Jet.θ t
  rw [Jet.θ_algebraMap, Disk.θ_legPlus] at e
  rw [e, ContinuousMap.smul_apply, map_nsmul, ← GJet.res_apply, GJet.res_embed, Phase.readRep_apply]
  simp [nsmul_eq_mul]

lemma play_jet {x} (hx : B.Fit x) {z} (plays : B.Plays p x z) :
    (B.enact x 1).toFinite p = (B.jet p 1 (GJet.embed p 1 z)).coeHom := by
  obtain ⟨t,m,hm⟩ := (hasMist_embed p B.lo B.hi 1 z).clear
  let k := p.val ^ t
  have hz : Vapor.ofG p B.lo B.hi 1 (k • GJet.embed p 1 z) =
      Vapor.ofMist p B.lo B.hi 1 m := by
    rw [map_nsmul, nsmul_eq_mul, show k = p.val ^ t from rfl, Nat.cast_pow]
    exact hm
  obtain ⟨Q,hq,pay⟩ := (hx.wide B.roofS).exists
  have := Proj.Hom.finite_iso p (B.raise hq 1)
  apply Realization.ncancel (show 0 < k from pow_pos p.property.pos _)
  apply (cancel_mono ((B.raise hq 1).finite p)).mp
  rw [← jet_nsmul, ← Proj.Hom.toFinite_nsmul, ← Proj.Hom.rational_toFinite,
    ← Proj.Hom.toFinite_comp, Preadditive.nsmul_comp,
    B.act_raise le_rfl hq (.inl rfl) pay,
    ← Preadditive.comp_nsmul, ← Proj.Hom.rational_nsmul,
    ← Proj.Hom.rational_comp, Proj.Hom.rational_toFinite, Proj.Hom.rational_toFinite]
  refine Realization.TestF.joint (fun n => ?_)
  let d : B.Day := ⟨p,n⟩
  have j := d.test_jet 1 (k • GJet.embed p 1 z) (Brume.ofMist p m) hz
  refine ⟨_, Realization.TestF.finite C.R p n _, ?_⟩
  erw [d.label_turn le_rfl hq plays pay m k (legValue p _ m k z hz)]
  exact j.comp (Realization.TestF.finite C.R p n _)

end BSD.P4.Bead

end
end OAI.NumberTheory.BirchSwinnertonDyer
