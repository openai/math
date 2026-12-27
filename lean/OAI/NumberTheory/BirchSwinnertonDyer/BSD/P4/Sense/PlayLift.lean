module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Sound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.More
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Zoom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Splice.White
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Splice.Chord.StripChord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SkyTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Descends
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Label

/-!
# Lifting from the scalar test

Zoom and the white coordinates identify the word calculation with
copies of the scalar calculation. Then reduction from higher precision
permits cancellation of `p`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open _root_.CategoryTheory CategoryTheory SharedCat P2 P3 Patch Patch.Space Odd.LegTest Marker Common.Hodge
open Function _root_.MeasureTheory MeasureTheory
open scoped Cut

variable {R : Realization} [R.World] {p : Nat.Primes}
variable (S : Sense R p Unit) (w : Wrd Unit)
variable {d : Pole}

open LegTwist
variable (c : Cut Leg)

abbrev spray : Mist p →+* End (S.slot w [legCut () c]) :=
  (TowerEnd.slot _ ((S.moored_leg () c).live w)).comp
    (((S.sky w).op ()).comp (Mist.red p S.n))

private abbrev toss (f : R.OSat S.dir d) (e : Mist p) :=
  ((S.wind w f).append (S.π w [legCut () c])).append (S.spray w c e)

section
variable (r : TestAb S.P)

private abbrev carryWave (f : R.OSat S.dir d) (e : Mist p)
    (x : (test (S.X w) (Obj.eval r)).compAt (S.net.c ())) :=
  ((((S.sky w).test (Obj.eval r)).w ()).act (Mist.red p S.n e))
    ((testMap (S.wind w f) (Obj.eval r)).compAt (S.net.c ()) x)

private lemma toss_test (f : R.OSat S.dir d) (e) (x) :
    testMap (S.toss w c f e) (Obj.eval r) x =
      S.legπ w (Obj.eval r) () c (S.carryWave w r f e
        ((test _ _).toComp _ x)) := by
  rw [toss, testMap_append, testMap_append, legπ, carryWave,
    Skylight.winπ_act, Map.compAt_toComp, winπ_toComp]
  rfl

variable (l : Unit → Leg) (W : (S.fixed w l).Strip ())

private lemma carryWave_strip {f : R.OSat S.dir d} (e x a) :
    W.π (Obj.eval r) a (S.zoom w (Obj.eval r) () l (S.carryWave w r f e x)) =
      ((S.scalar.eval r).w ()).act (Mist.red p S.n e)
        ((testMap (S.gust () f) (Obj.eval r)).compAt (S.unet.c ())
          (W.π (Obj.eval r) a (S.zoom w (Obj.eval r) () l x))) := by
  have h : l + (STw.path p d).leg = l := add_zero _
  have key := ((S.wind_lifts w f).fixed l).strip_π (S.gust_respects_all () f)
    W W (Obj.eval r) a (S.zoom w (Obj.eval r) () l x)
  rw [carryWave, zoom_act, W.π_act, zoom_sat _ _ _ _ h]
  exact congrArg _ key

end

private lemma toss_killed {f g : R.OSat S.dir d} {e β} {N : ℕ}
    (h : S.SoundPays f g e β (Leg.xi p c) N) :
    (p.val^N) • (S.toss w c f e - S.toss w c g β) = 0 := by
  refine testMap_ext fun r => Map.ext fun x => ?_
  rw [testMap_zero, Map.zero_apply, ← testMapAdd_apply, map_nsmul, map_sub,
    testMapAdd_apply, testMapAdd_apply, Map.nsmul_apply, Map.sub_apply,
    toss_test, toss_test, ← map_sub, ← map_nsmul]
  rw [legπ_zoom]
  intro l
  let W := (S.fixed w l).strip () fun j hj => absurd rfl hj
  rw [W.dvd_iff]
  intro a
  rw [map_nsmul, map_nsmul, map_sub, map_sub, carryWave_strip, carryWave_strip]
  exact h r _

/-! Cancel `p` on Sat via representatives at high Γ and reduction. -/

open Log Filter Limits

variable {n N : ℕ}

private lemma red_rep_zero (hn : n ≤ S.n) (hN : S.n = N+n)
    {X Y : S.P} {f : X ⟶ Y} (hf : (p.val^N) • f = 0) :
    (S.redOver hn).map f = 0 := by
  refine Proj.Hom.raw_ext (Proj.Hom.ext_matrix (Matrix.ext fun i j => ?_))
  let entry : (X ⟶ Y) →+ End (R.Wmod (p.val^S.n)) := {
    toFun f := f.raw.matrix i j
    map_zero' := rfl
    map_add' _ _ := rfl }
  let he : p.val^S.n = p.val^N * p.val^n := by rw [hN, pow_add]
  refine (R.red_zero_iff he (pow_ne_zero _ p.prop.ne_zero) (entry f)).mpr ?_
  rw [← map_nsmul, hf, map_zero]

private lemma red_obj_zero (hn : n ≤ S.n) (hN : S.n = N+n)
    {X Y : Obj S.P} (hX : (reps S.P).essImage X) (hY : (reps S.P).essImage Y)
    {f : X ⟶ Y} (hf : (p.val^N) • f = 0) :
    (Obj.change (S.redOver hn)).map f = 0 := by
  obtain ⟨X', ⟨e⟩⟩ := hX
  obtain ⟨Y', ⟨i⟩⟩ := hY
  let F := Obj.change (S.redOver hn)
  obtain ⟨g, hg⟩ := (reps S.P).map_surjective (e.hom ≫ f ≫ i.inv)
  have hg' : (p.val^N) • g = 0 := by
    apply (reps S.P).map_injective
    rw [Functor.map_nsmul, Functor.map_zero, hg, ← Preadditive.comp_nsmul,
      ← Preadditive.nsmul_comp, hf, zero_comp, comp_zero]
  change F.map f = _
  rw [← cancel_mono (F.map i.inv), ← cancel_epi (F.map e.hom),
    zero_comp, comp_zero, ← Functor.map_comp, ← Functor.map_comp, ← hg]
  change (reps _).map ((S.redOver hn).map g) = 0
  rw [S.red_rep_zero hn hN hg', Functor.map_zero]

private lemma reg_leg_cut :
    QSlot.Regular (S.X w) [legCut () c] :=
  QSlot.regular_singleton.mpr (S.reg_leg w () c)

private abbrev legTxn (hn : n ≤ S.n) :=
  (S.red hn w).qslot (S.red_descends hn w (S.reg_leg_cut w c)
    ((S.withN n).reg_leg_cut w c))

private lemma red_sat_zero (hn : n ≤ S.n) (hN : S.n = N+n) {D}
    {f : Sat (S.X w) (S.slot w [legCut () c]) D}
    {g : Sat ((S.withN n).X w) ((S.withN n).slot w [legCut () c]) D}
    (rel : (S.red hn w).Rel (S.legTxn w c hn) f g) (hf : (p.val^N) • f = 0) :
    g = 0 := by
  have fromHi := S.isPMat w
  have toHi := fromHi.qslot (S.reg_leg_cut w c)
  have fromLo := (S.withN n).isPMat w
  have toLo := fromLo.qslot ((S.withN n).reg_leg_cut w c)
  refine Sat.ext_Γ_high fromLo.toIsSheaf toLo.toIsSheaf ?_
  filter_upwards [fromHi.repr_high,
    (S.rays.high_shift D).eventually toHi.repr_high] with t ht ht'
  rw [Sat.Γ_zero, Sat.zero_app]
  have hf' : (p.val^N) • f.Γ.app t _ le_rfl = 0 := by
    rw [← Sat.nsmul_app, ← Sat.Γ_nsmul, hf, Sat.Γ_zero, Sat.zero_app]
  let i : _ ≅ (Γ ((S.withN n).X w)).obj t := (S.red hn w).app t
  rw [← cancel_epi i.hom, comp_zero]
  refine (rel.comm t _ le_rfl).symm.trans ?_
  exact (congrArg (· ≫ ((S.legTxn w c hn).app (t+D)).hom)
    (S.red_obj_zero hn hN ht ht' hf')).trans zero_comp

private lemma toss_red (hn : n ≤ S.n) (f : R.OSat S.dir d) (e : Mist p) :
    (S.red hn w).Rel (S.legTxn w c hn) (S.toss w c f e) ((S.withN n).toss w c f e) := by
  have hπ : (S.red hn w).NatRel (S.legTxn w c hn) (S.π w [legCut () c])
      ((S.withN n).π w [legCut () c]) :=
    (S.red hn w).natRel_π _
  unfold toss
  refine ((S.wind_red_aux w f hn).append hπ).append ?_
  have h := S.red_sky hn w () (Mist.red p S.n e)
  rw [show S.reduceA hn (Mist.red p S.n e) = Mist.red p n e from Mist.reduce_red hn e] at h
  exact h (S.reg_leg_cut w c) ((S.withN n).reg_leg_cut w c)
    ((S.moored_leg () c).live w) (((S.withN n).moored_leg () c).live w) hπ

private lemma spray_eq {f g : R.OSat S.dir d} {e β} {N}
    (h : ∀ m, (S.withN m).SoundPays f g e β (Leg.xi p c) N) :
    ((S.wind w f).qslot _).append (S.spray w c e) =
      ((S.wind w g).qslot _).append (S.spray w c β) := by
  let T := S.withN (N+S.n)
  have hn : S.n ≤ T.n := Nat.le_add_left _ _
  have eq : S.toss w c f e = S.toss w c g β :=
    sub_eq_zero.mp (T.red_sat_zero w c hn (N := N) rfl
      ((T.toss_red w c hn f e).sub (T.toss_red w c hn g β))
      (T.toss_killed w c (h _)))
  refine Sat.ext fun t u l => ?_
  rw [← cancel_epi ((QSlot.π _ _).app t), Sat.append_app, Sat.append_app,
    Sat.π_qslot_assoc, Sat.π_qslot_assoc, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun k => k.app t u l) eq

variable {a b : ℝ}

abbrev legBand (h : a ≤ b) : Cut Leg := ⟨Leg.band a b, Leg.band_nonneg.mpr h⟩

theorem spray_plays (h : a ≤ b) (hd : 0 ≤ d)
    {f : R.OSat S.dir d} {z}
    (hf : (R.ops S.dir).Plays (PGood p) f.motion (band h) z)
    {e β : Mist p}
    (hz : ∀ q j, freqVal q j ∈ Set.Ico a b →
      (AInf.leg j (β q) : Cp p) = (AInf.leg j (e q) : Cp p) * q.readRep z) :
    ((S.wind w f).qslot _).append (S.spray w (legBand h) e) =
      (Sat.ofNat (S.spray w (legBand h) β)).relax (_root_.map_nonneg (STw.path p) hd) := by
  let g : R.OSat S.dir d := (Sat.id _).relax hd
  have one : g.motion = 1 := by simp [g]
  obtain ⟨_, pays⟩ := S.panel_pays h hf g hz (.inr ⟨hd, one⟩)
  rw [S.spray_eq w (legBand h) pays]
  unfold g
  rw [wind_relax, wind_id, Sat.relax_relax, Sat.relax_qslot, Sat.id_qslot]
  exact Sat.ext fun _ _ _ => (S.spray w (legBand h) β).naturality _

theorem spray_plays_zero (h : a ≤ b) {f : R.OSat S.dir d}
    (hf : (R.ops S.dir).Plays (PGood p) f.motion (band h) 0) :
    (S.wind w f).qslot [legCut () (legBand h)] = 0 := by
  obtain ⟨_, pays⟩ := S.panel_pays h hf f (e := 1) (β := 0)
    (fun _ _ _ => by simp) (.inl ⟨rfl, rfl⟩)
  have eq := S.spray_eq w (legBand h) pays
  rw [map_one (S.spray ..), map_zero (S.spray ..)] at eq
  refine Sat.ext fun x y k => ?_
  have := congrArg (fun t => t.app x y k) eq
  rw [Sat.zero_app]
  exact (Category.comp_id _).symm.trans (this.trans comp_zero)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
