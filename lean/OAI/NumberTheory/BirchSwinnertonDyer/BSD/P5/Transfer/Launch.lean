module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Forecast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Depot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Booking

/-!
# Launch

Running the transfer.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open P4 OpenPort Invariant _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol Log Panel Filter Real

variable {I J : Type} {C : Context} {Y : Primary} {d : I → Port}
  {A : Type} [Fintype A] {m : A → Shades Y}
  {n a b : I → ℝ} {c : ℝ} {z : I → ℂ}
  {x y : I → Braid C}
  {p : ∀ i, Prism Y m (d i) (x i) (y i)}

namespace Tinge
variable {d : Port} {x y : Braid C} {f : Linker d x.pool y.pool}
  (t : Tinge f)

lemma inland_U (a b : ℝ) (z : ℂ) :
    (InkCat.propU C).map (liftVal a b z t.inland) =
      boost a b z • (glimmer z).map f.port := by
  rw [liftVal,Functor.map_smul,InkCat.U_eval]
  rfl

lemma out_U (a b : ℝ) (z : ℂ) (v) :
    (InkCat.propU C).map (liftVal a b z (t.out v)) =
      boost a b z • (glimmer z).map (f.spot v) := by
  rw [liftVal,Functor.map_smul,InkCat.U_eval]
  rfl

end Tinge

namespace Barometer
variable (w : Barometer a b c z p)

abbrev scale (d : I → Port) := tide d (.refl _)
abbrev basin (d : I → Port) := sea d (.refl _)

@[reducible] def storm : Weather (scale d) where
  ℓ := fine (reach d) w.ab c
  w := altitude z
  base := Cut.ceil (((ExpLin.const _ 4).mul (w.sky.add (Lin.refl _).exp)).mul
      (fine_budget _ w.ab c))
  margin i := ⟨(slopeHeight_pos _).le,w.delay i,Int.le_ceil _⟩
  bound := w.bound

section
variable {X X' : I → Braid C}
  (r : Firm d X) (r' : Firm d X')
  {f : ∀ i, Linker (d i) (X i).pool (X' i).pool}
  {t : ∀ i, Tinge (f i)}
  (h : Cloud w.ab c z t)

@[reducible] def swell :
    Swell w.storm (r.buoy (.refl _)) (r'.buoy (.refl _)) where
  port := ⟨_,_,h.port.loose⟩
  spots := ⟨_,_,h.spots.loose⟩
  port_pw := h.port.fine
  spots_pw := h.spots.fine
  joint := ⟨_,h.port.loose.regular,h.spots.loose⟩
  square v := by
    refine Panel.ext (fun i => (InkCat.propU C).map_injective ?_)
    change (InkCat.propU C).map (liftVal (a i) (b i) (z i) ((t i).out (v i)) ≫ _) =
      (InkCat.propU C).map (_ ≫ liftVal (a i) (b i) (z i) (t i).inland)
    rw [Functor.map_comp,Functor.map_comp,Tinge.inland_U,Tinge.out_U,
      r'.project _ _ _ (z i), r.project _ _ _ (z i)]
    change (boost (a i) (b i) (z i) • (glimmer (z i)).map _) ≫ (glimmer (z i)).map _ =
      (glimmer (z i)).map _ ≫ (boost (a i) (b i) (z i) • (glimmer (z i)).map _)
    rw [Linear.smul_comp,Linear.comp_smul,
      ← Functor.map_comp, ← Functor.map_comp,(f i).nat]

lemma spot (v) (i) :
    (InkCat.propU C).map (((w.swell r r' h).spot v).atI i) =
      boost (a i) (b i) (z i) • (glimmer (z i)).map ((f i).spot (v i)) :=
  Tinge.out_U (t i) ..

variable {l l' j : Cut (reach d)}

private lemma sent (i) :
    (InkCat.propU C).map (((w.swell r r' h).band (basin d).giant l l' j).atI i) =
      boost (a i) (b i) (z i) •
        (glimmer (z i)).map
          (clip (d i) (-l i) (j i) (-l' i) (j i) ((f i).spot (base _))) := by
  rw [Swell.band,comp_atI,comp_atI,Functor.map_comp,Functor.map_comp,spot,
    r.raw _ _ _ _ _ (z i), r'.take _ _ _ _ _ (z i)]
  change (glimmer (z i)).map _ ≫ (boost (a i) (b i) (z i) • (glimmer (z i)).map _) ≫
    (glimmer (z i)).map _ =
    boost (a i) (b i) (z i) • (glimmer (z i)).map _
  rw [clip,Functor.map_comp,Functor.map_comp,Linear.smul_comp,Linear.comp_smul]
  rfl

private lemma fee (i) :
    |(fine (reach d) w.ab c i).K| ≤ w.storm.base i := by
  rw [abs_of_pos (fine ..).pos]
  refine le_trans (le_mul_of_one_le_left (fine ..).pos.le ?_) (w.storm.margin i).size
  have h : 1 ≤ w.storm.w i := one_le_slopeHeight _
  linarith [exp_pos ((scale d).t i)]

lemma funded (pay : Breakers w.ab c z f) (o : w.storm.Open l l') (hj : w.storm.base ≤ j) :
    Good ((w.swell r r' h).band (basin d).giant l l' j) := by
  have g := pay (s:=⟨-l,j⟩) (t:=⟨-l',j⟩)
    (Silver.room _
      (fun i => (log_le_iff_le_exp zero_lt_two).mp (w.delay i))
      (fun i => (w.fee i).trans (Int.cast_le.mpr (o i).1))
      (fun i => (o i).2)
      (fun i => (w.fee i).trans (Int.cast_le.mpr (hj i))))
  apply Soft.of
  change SubQ (reach d) (fun i =>
    (InkCat.U C).map (((w.swell r r' h).band (basin d).giant l l' j).cell i))
  exact g.clip_price.congr fun i =>
    congrArg (fun u => u.mat () ()) (w.sent (l:=l) (l':=l') (j:=j) r r' h i).symm

end

variable (r : Firm d x) (r' : Firm d y)

lemma polar (b) (i) :
    (InkCat.propU C).map (((r.sign Y (.refl _)).polar b).atI i) =
      (glimmer (z i)).map ((x i).badge (d i) Y b).wet :=
  r.polar (.refl _) Y ..

private lemma measured {d : Port} {x y : Braid C}
    (p : Prism Y m d x y) (z k : ℂ) (b') :
    (k • (glimmer z).map (p.coeff.spot (apex d))) ≫
        (glimmer z).map (y.badge d Y b').wet =
    ∑ b, ∑ a, m a b' b •
      ((glimmer z).map (x.badge d Y b).wet ≫ (k • (glimmer z).map ((p.scalar a).spot (apex d)))) := by
  rw [Linear.smul_comp,← Functor.map_comp,p.square]
  simp -proj only [Functor.map_sum,Functor.map_zsmul,Functor.map_comp,
    Finset.smul_sum,smul_comm k (_:ℤ),Linear.comp_smul]

@[reducible] def wave :
    Wave A w.storm (r.sign Y (.refl _)) (r'.sign Y (.refl _)) where
  coeff := w.swell (r.prim Y) (r'.prim Y) w.coeff
  scalar t := w.swell r.bare r'.bare (w.scalar t)
  m := m
  square b' := by
    refine Panel.ext (fun i => (InkCat.propU C).map_injective ?_)
    have smul_atI {P Q : Panel (InkCat C) (scale d)} (f : P ⟶ Q) (n : ℤ) :
        (n • f).atI i = n • f.atI i := (Panel.eval i).map_zsmul ..
    simp -proj only [comp_atI,sum_atI,smul_atI,Functor.map_comp,Functor.map_sum,Functor.map_zsmul,
      spot,polar (z:=z)]
    exact measured ..

theorem launched : (w.wave r r').Launched :=
  fun t _ _ o _ hj => w.funded r.bare r'.bare (w.scalar t) (w.giant t) o hj

end Barometer

variable {u v : I → ℝ} {j : Cut u} {k : Cut v}
    {s : Roll Y d x j} {t : Roll Y d y k}

lemma Barometer.priced (w : Barometer a b c z p)
    (hs : s.Silk) (ht : t.Silk)
    (hu : Lin (reach d) u) (hv : Lin (reach d) v) :
    Priced s t a b (fun i => (p i).beam) z := by
  obtain ⟨_,⟨m⟩,⟨f⟩⟩ := hs id hu
  obtain ⟨_,⟨n⟩,⟨g⟩⟩ := ht id hv
  have r := Wave.sharp (w.launched s.stock.bright.firm t.stock.bright.firm) m n f g
  apply (r.test id (.refl _)).congr
  intro i
  change (s.spool.t.atI i ≫ (boost (a i) (b i) (z i) •
    (EntCat.eval (z i)).map (p i).beam) ≫ t.spool.s.atI i).mat () () = _
  rw [Linear.smul_comp,Linear.comp_smul]
  rfl

theorem strategy {K : ℝ} (a : Workshop C Y K) : Nonempty (Strategy C Y) := by
  refine ⟨Roll.Silk,Roll.Silk.reindex, fun b => b.ready a, ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ hs ht hu hv _ _ _ _ tone hn lower upper _ hz
  obtain ⟨_,f⟩ := (tone.prepare lower upper).exists
  exact (f id hn hz).priced hs ht hu hv

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
