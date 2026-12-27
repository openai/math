module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Curtain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.AddLat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Speed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SectorMeasure


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon

open Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {I : Type} {u : I → ℝ}

open Depth RCat Atlantic G Rays Log

open RankCat MeasureTheory
variable {X Y : Ribbon} (hx : X.Valid C) (hy : Y.Valid C)
variable {R S : Raw C.R.A} {p : Nat.Primes} {k l : ℝ}

lemma weight_eq (X : Ribbon) (C : Context) (p : Nat.Primes) (k l : ℝ) :
    X.bWeight C p k l = rk (𝟙 ((X.raysBand C p).B k l)) :=
  C.R.rankA_raw _

namespace Captures
variable {hx} {P : Test X C} {J : Type} (A : Captures hx p k l P J)

private abbrev π (i : J) := hx.bandTrim (A.valid i) p k l (A.shrink i)

private lemma got (i : J) :
    rk (A.π i ≫ A.vote i) = (A.tile i).bWeight C p k l := by
  rw [weight_eq]
  apply le_antisymm
  · exact (rk_comp_le_right ..).trans (by simpa using rk_comp_le_left (𝟙 _) (A.vote i))
  · have h := (rk_comp_le_right (A.vote i) ((A.π i ≫ A.vote i) ≫ A.π i)).trans
      (rk_comp_le_left ..)
    rwa [Category.assoc, A.wins,Category.comp_id,A.wins] at h

variable [Fintype J]
private abbrev screen := ∑ i, A.π i ≫ A.vote i

private lemma caught (i : J) :
    A.vote i ≫ A.screen = A.vote i := by
  rw [screen,Preadditive.comp_sum,Finset.sum_eq_single i,← Category.assoc,
      A.wins, Category.id_comp]
  · intro j _ ne
    rw [← Category.assoc,A.loses i j ne.symm,Limits.zero_comp]
  · simp

private lemma kernel :
    rk (𝟙 _ - A.screen) = X.bWeight C p k l - ∑ i, (A.tile i).bWeight C p k l := by
  have e : A.screen ≫ A.screen = A.screen := by
    rw [show A.screen ≫ A.screen = ∑ i, (A.π i ≫ A.vote i) ≫ A.screen from
      Preadditive.sum_comp ..]
    exact Finset.sum_congr rfl (fun _ _ => by rw [Category.assoc,A.caught])
  rw [RankAdd.diff (by simp) e (by simp) (by simp),screen,weight_eq,RankAdd.sum]
  · simp_rw [A.got]
  · intro i _
    rw [Category.assoc, ← Category.assoc (A.vote i),A.wins,Category.id_comp]
  · intro i _ j _ ne
    rw [Category.assoc,← Category.assoc (A.vote i),A.loses i j ne,Limits.zero_comp,Limits.comp_zero]
end Captures

private lemma detecting (hp : X.ShortAt p)
    (f : R ⟶ (X.raysBand C p).B k l) (P : Test X C) {ε : ℝ}
    (h : ∀ (J : Type) [Fintype J] (A : Captures hx p k l P J), rk (f ≫ A.screen) ≤ ε) :
    rk f ≤ ε + X.brightness C k l * X.beams.real (safe P)ᶜ := by
  rw [measureReal_compl (safe_open P).measurableSet,mul_sub,← add_sub_assoc,
    le_sub_comm]
  refine capture_bound hx _ _ hp P (fun J _ A => ?_)
  have k := (rk_add_le (f ≫ A.screen) (f ≫ (𝟙 _ - A.screen))).trans
    (add_le_add (h _ A) (rk_comp_le_right ..))
  rwa [← Preadditive.comp_add,add_sub_cancel,Category.comp_id,
    A.kernel,bWeight_eq hx,← add_sub_assoc,le_sub_comm] at k

namespace Valid

abbrev clearsBand (f : R ⟶ (X.raysBand C p).B k l) (q : R ⟶ S) : Test X C :=
  fun _ hy g => ∃ y, f ≫ hx.bandTrim hy p k l g = q ≫ y

lemma detect_band (hp : X.ShortAt p)
    (f : R ⟶ (X.raysBand C p).B k l) (q : R ⟶ S) :
    rk f ≤ rk q + X.brightness C k l * X.beams.real (safe (hx.clearsBand f q))ᶜ := by
  refine detecting hx hp f _ (fun J _ A => ?_)
  choose y e using A.test
  rw [show f ≫ A.screen = q ≫ ∑ i, y i ≫ A.vote i by
    rw [Captures.screen,Preadditive.comp_sum,Preadditive.comp_sum]
    exact Finset.sum_congr rfl (fun _ _ => by rw [← Category.assoc,e,Category.assoc])]
  exact rk_comp_le_left ..

variable {a : Pole (Place ℚ)}

local notation "core" => RCat.core C.tame Regime.L

private lemma reader (v : Place ℚ) (ha : (X.wide C).High a) (hk : k ≤ -a v) (l : ℝ) :
    ∃ d, hx.atl.expand v ha ≫ d = (core).map ((X.wide C).read v l ha hk) := by
  obtain ⟨i,u⟩ := exists_int_le k
  obtain ⟨j,w⟩ := exists_int_ge l
  let s := (hx.atl.frame.band v).suffix u l
  refine ⟨hx.atl.bandProj v i j ≫ (core).map
    ((hx.atl.band v).tr le_rfl w ≫ s.retraction),?_⟩
  rw [← Category.assoc,hx.atl.expand_bandProj _ _ (u.trans hk),
    ← Functor.map_comp,hx.atl.wide.read_tr_assoc,
    ← hx.atl.wide.read_tr _ ha hk u le_rfl,Category.assoc,s.id,Category.comp_id]

private lemma trim_reader (ha : (X.wide C).High a) (hk : k ≤ -a (.finite p)) (l : ℝ)
    (g : X.Shrink Y) :
    ∃ d, hx.atl.expand (.finite p) ha ≫ (hx.trim hy g).localMap (.finite p) ≫ d =
      (core).map ((X.wide C).read (.finite p) l ha hk ≫ hx.bandTrim hy p k l g) := by
  let b := raiseTo (Y.wide C).ceil a (.infinite ())
  have hb : (Y.wide C).High b := raiseTo_deg ..
  have kb : k ≤ -b (.finite p) := by
    have e : a (.finite p) = b (.finite p) := (raiseTo_bump ..).away (by simp)
    rwa [← e]
  obtain ⟨d,w⟩ := hy.reader _ hb kb l
  have f := g.restrict.fits hx hy
  have t : (res C X Y).Allows a b := (f.refl a).mono le_rfl (raiseTo_bump ..).le
  refine ⟨d, ?_⟩
  rw [← Category.assoc,trim, hx.atl.expand_ofSmooth _ _ _ _ ha hb t,Category.assoc,w,
    ← Functor.map_comp]
  exact congrArg _ ((res C X Y).read_app' ha hb t _ hk kb _ _).symm

abbrev clearsGlobal (x : hx.atl.G R) : Test X C :=
  fun _ hy g => act (hx.trim hy g) x = 0

variable (ha : (X.wide C).High a) (w : R ⟶ (X.wide C).E a) (x : hx.atl.G R)

private lemma capture_global (hk : k ≤ -a (.finite p)) {J : Type} [Fintype J]
    (A : Captures hx p k l (hx.clearsGlobal x) J) :
    rk ((w ≫ (X.wide C).read (.finite p) l ha hk) ≫ A.screen) ≤
      ‖plant hx.atl ha w - x‖ := by
  let v : Place ℚ := .finite p
  choose d e using fun i => hx.trim_reader (A.valid i) ha hk l (A.shrink i)
  let m := ∑ i, (hx.trim (A.valid i) (A.shrink i)).localMap v ≫ d i ≫
      (core).map (A.vote i)
  have z : Point.post m (localAt v x) = 0 := by
    rw [Point.post_sum]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [Point.post_comp,← localAt_act,A.test i,map_zero,map_zero]
  have through :
      hx.atl.expand v ha ≫ m =
        (core).map ((X.wide C).read v l ha hk ≫ A.screen) := by
    rw [Preadditive.comp_sum,Captures.screen,Preadditive.comp_sum,Functor.map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Category.assoc (g:=d i),← Category.assoc,e,← Functor.map_comp,Category.assoc]
  rw [← total_localAt v,map_sub]
  apply le_trans _ (Point.total_post (f:=m) ..)
  rw [map_sub,z,sub_zero,localAt_plant,Point.post_of,Category.assoc (g:=hx.atl.expand _ _),through,← Functor.map_comp,
    Point.total_of_core,Category.assoc]

lemma detect_global :
    ‖x‖ ≤ 2 * ‖x - plant hx.atl ha w‖ +
      X.brightness C 0 (deg a - (X.wide C).floor) * X.beams.real (safe (hx.clearsGlobal x))ᶜ := by
  obtain ⟨p,hp⟩ := hx.exists_short_prime
  let v : Place ℚ := .finite p
  let d := lowerTo (X.wide C).floor a v
  let s := hx.atl.frame.detect (lowerTo_deg ..) ha (lowerTo_bump _ a v)
  have e : X.brightness C (-a v) (-d v) = X.brightness C 0 (deg a - (X.wide C).floor) := by
    simp only [brightness,sub_zero]
    rw [show -d v - -a v = max (deg a - (X.wide C).floor) 0 from ?_, max_assoc,max_self]
    classical
    unfold d lowerTo
    rw [Finsupp.update_apply,ite_eq_left rfl]
    rw [min_def,max_def]; split_ifs <;> linarith
  have k := (rk_comp_le_left (w ≫ _) s.retraction).trans
    (detecting hx hp _ _ (fun _ _ A => hx.capture_global ha w x le_rfl A))
  rw [Category.assoc,s.id,Category.comp_id,e,norm_sub_rev] at k
  have m := norm_add_le (x - plant hx.atl ha w) (plant hx.atl ha w)
  rw [sub_add_cancel,norm_plant] at m
  exact (m.trans (add_le_add le_rfl k)).trans_eq (by ring)

lemma detect_global_zero (s : ∀ᵐ y ∂X.beams, y ∈ safe (hx.clearsGlobal x)) : x = 0 := by
  rw [← norm_le_zero_iff]
  apply le_of_forall_pos_le_add
  intro ε h
  obtain ⟨a,ha,f,e⟩ := G.approx x (half_pos h)
  refine (hx.detect_global ha f x).trans ?_
  rw [measureReal_def,show X.beams (safe (hx.clearsGlobal x))ᶜ = 0 from s, ENNReal.toReal_zero,mul_zero]
  linarith

end Valid

open P3.Stars

include hx in
lemma Valid.beams_inside : ∀ᵐ x ∂X.beams, X.layTime x ∈ X.times := by
  have m (i : X.leaves) : MeasurableSet (X.star.spoke i).times := by
    have o : IsOpen (X.star.spoke i).times := by
      simp only [Spoke.times,Set.ofPred_exists]
      exact isOpen_iUnion (fun _ => isOpen_lt continuous_const (Window.smooth _).continuous)
    exact o.measurableSet
  have t (i : X.leaves) : (X.star.spoke i).inMass (X.star.spoke i).times = (X.star.spoke i).mass := by
    rw [← (X.star.spoke i).inMass_compl (m i)]
    have z : (X.star.spoke i).inMass (X.star.spoke i).timesᶜ = 0 := by
      rw [Spoke.inMass,setIntegral_eq_zero_of_forall_eq_zero]
      intro y h
      rw [(hx.arithmetic i (X.mem_leaves.mp i.2)).apply]
      exact le_antisymm (le_of_not_gt fun p => h ⟨_,p⟩) (Window.nonneg ..)
    rw [z,add_zero]
  have a : ∀ᵐ x ∂X.beams, x ∈ Set.univ.pi (fun i : X.leaves => (X.star.spoke i).times) := by
    change X.beams (Set.univ.pi (fun i : X.leaves => (X.star.spoke i).times))ᶜ = 0
    rw [← measureReal_eq_zero_iff,
      measureReal_compl (.univ_pi m), X.beams_box m, beams_univ,← Finset.prod_attach]
    simp [t]
  filter_upwards [a] with x h
  refine X.mem_times.mpr (fun i hi => ?_)
  rw [X.lay_leaf _ ⟨i,hi⟩,lay_root,sub_zero]
  exact h ⟨i,hi⟩ trivial

variable {s : Rays.Times}

/-- Local side test: a.e., if a shrink test always holds on
the side containing the point, we're in the detection locus. -/
lemma safe_here (P : Test X C) (hs : IsSector X.star.face s) :
    ∀ᵐ x ∂X.beams,
      (∀ Y hy g, Y.times.Nonempty →
        (∀ r ∈ Y.times, r ∈ s ↔ X.layTime x ∈ s) → P Y hy g) →
      x ∈ safe P := by
  filter_upwards [X.beams_ac.ae_le (hs.ae_decide X.layTime)] with x e
  obtain ⟨u,sub,o,m⟩ := mem_nhds_iff.mp e
  exact fun h => ⟨u,o,m,fun _ hy g ne c => h _ hy g ne (fun _ r =>
    (hs.congr_mem (fun _ hi _ hj => (X.lay_sub _ hi hj).symm)).trans (sub (c r)))⟩

lemma unsafe_le (P : Test X C) (hs : IsSector X.star.face s)
    (h : ∀ Y hy g, Y.times.Nonempty → Y.times ⊆ sᶜ → P Y hy g) :
    X.beams.real (safe P)ᶜ ≤ X.beams.real (X.layTime ⁻¹' s) := by
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae _)
  filter_upwards [safe_here P hs] with x r
  exact fun e => by_contra fun n => e (r fun _ _ _ ne d => h _ _ _ ne
    (fun _ m t => n ((d _ m).mp t)))

lemma both_safe (P : Test X C) (hs : IsSector X.star.face s)
    (h : ∀ Y hy g, Y.times.Nonempty → Y.times ⊆ s ∨ Y.times ⊆ sᶜ → P Y hy g) :
    ∀ᵐ x ∂X.beams, x ∈ safe P := by
  filter_upwards [safe_here P hs] with x r
  refine r (fun _ _ _ ne d => h _ _ _ ne ?_)
  by_cases m : X.layTime x ∈ s
  · exact .inl (fun _ b => (d _ b).mpr m)
  · exact .inr (fun _ b t => m ((d _ b).mp t))

end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
