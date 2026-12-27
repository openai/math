module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Gap.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.JoinDef
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Entry

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Module
open scoped TensorProduct

open Coord Band Gap

structure Rail (V : CRep ℚ_[p] (Gp p)) (ι : Type) where
  S : Scale V ι
  positive : DR.fil (base p) V 0 = ⊥

namespace Rail

variable {V W : CRep ℚ_[p] (Gp p)} {ι : Type} [Fintype ι]
  (r : Rail V ι) (c : Coord V)

lemma thin (x) : x ∈ r.S.plus.thin ↔ x ∈ Periods.fil p V 0 :=
  r.S.plus_thin r.positive x

def Sat : Submodule ℚ_[p] c.ClearD := r.S.plus.wide.comap c.vD

def turn : r.Sat c →L[ℚ_[p]] r.Sat c :=
  ((c.gD (gamma p)).comp (r.Sat c).subtypeL).codRestrict _ fun x => by
    change c.vD (c.gD _ x) ∈ r.S.plus.wide
    rw [vD_gD]
    exact r.S.plus.gal_wide x.property _

def rise : c.D (core p) →L[ℚ_[p]] r.Sat c :=
  c.inD.codRestrict _ fun _ =>
    ((r.thin _).mpr ((c.inD_range _).mpr ⟨_,rfl⟩)).1

def due : r.Sat c →ₗ[ℚ_[p]] r.S.plus.Pay :=
  r.S.plus.cash.comp (c.vD.comp (r.Sat c).subtype)

lemma sat_good (x : r.Sat c) : r.S.plus.Good (c.vD x) :=
  r.S.plus.good_fix x.property fun g hg => by
    rw [← vD_gD]
    exact congrArg _ (Subtype.ext ((c.mem_ClearD _).mp x.val.property _ hg))

lemma due_turn (x) : r.due c (r.turn c x) = r.S.plus.run (r.due c x) := by
  change r.S.plus.cash (c.vD (c.gD _ _)) = _
  rw [vD_gD]
  exact r.S.plus.cash_gamma (r.sat_good c x)

lemma due_pair [IsModuleTopology ℚ_[p] V] : PairExact (r.rise c) (r.due c) := by
  refine ⟨fun _ _ e => c.inD_inj (congrArg Subtype.val e), fun x => ?_, fun y => ?_⟩
  · change r.S.plus.cash (c.vD x.val) = 0 ↔ _
    rw [r.S.plus.cash_ker (r.sat_good c x),thin,inD_range]
    exact ⟨fun ⟨z,e⟩ => ⟨z,Subtype.ext e⟩,fun ⟨z,e⟩ => ⟨z,congrArg Subtype.val e⟩⟩
  · obtain ⟨x,hx,e⟩ := r.S.plus.cash_onto y
    obtain ⟨z,hz⟩ := c.see_mod_D x (fun g hg => (r.thin _).mp (hx.2 g hg))
    have l := (r.thin _).mpr hz
    have i : c.vD z ∈ r.S.plus.wide :=
      sub_add_cancel (c.vD z) x ▸ r.S.plus.wide.add_mem l.1 hx.1
    exact ⟨⟨z,i⟩,(r.S.plus.cash_eq l).trans e⟩

/-- Target lattice agrees with the enlarged one. -/
structure Single (W : CRep ℚ_[p] (Gp p)) (ι' : Type) where
  S : Scale W ι'
  level : Weights (base p) W 1 1

variable {c} {d : Coord W} {ι' : Type} [Fintype ι']
  (s : Single W ι')

include r s

lemma forward (P : Patch c d) {x} (hx : x ∈ r.S.plus.wide) :
    P.dr x ∈ Periods.fil p W 0 :=
  (s.S.pure_wide s.level _).mp (r.S.plus_map s.S _ P.stage (fun _ => rfl) hx)

lemma backward (P : Patch d c) {y} (hy : y ∈ Periods.fil p W 0) :
    P.dr y ∈ r.S.plus.wide :=
  s.S.plus_map r.S _ P.stage (fun _ => rfl) ((s.S.pure_wide s.level _).mpr hy)

lemma regular (P : Patch c d) : P.Regular :=
  fun _ hx => r.forward s P ((r.thin _).mpr hx).1

lemma go_ok (P : Patch c d) (x : r.Sat c) :
    ∃ y, d.inD y = P.block x :=
  (d.inD_range _).mp (by rw [P.block_vD]; exact r.forward s _ x.property)

def go (s : Single W ι') (P : Patch c d) : r.Sat c →L[ℚ_[p]] d.D (core p) :=
  d.intoD (E := r.Sat c) (P.block.comp (r.Sat c).subtypeL) (r.go_ok s P)

lemma go_spec (P : Patch c d) (x) : d.inD (r.go s P x) = P.block x.val :=
  (r.go_ok s P x).choose_spec

lemma go_rise (P : Patch c d) (x) :
    r.go s P (r.rise c x) = P.bind (r.regular s P) x :=
  d.inD_inj (by rw [go_spec,P.bind_spec]; rfl)

def back (s : Single W ι') (P : Patch d c) :
    d.D (core p) →L[ℚ_[p]] r.Sat c :=
  (P.block.comp d.inD).codRestrict _ fun x => by
    change c.vD (P.block _) ∈ r.S.plus.wide
    rw [P.block_vD]
    exact r.backward s _ ((d.inD_range _).mpr ⟨_,rfl⟩)

lemma back_turn (P : Patch d c) (y) :
    r.back s P (d.gal (gamma p) y) = r.turn c (r.back s P y) :=
  Subtype.ext (by
    change P.block (d.inD (d.gal _ _)) = _
    rw [←gD_inD,P.block_gD]; rfl)

lemma due_back (P : Patch d c) (x) :
    r.due c (r.back s P x) = r.S.plus.cash (P.dr (d.vD (d.inD x))) :=
  congrArg r.S.plus.cash (P.block_vD _)

lemma due_back_continuous (P : Patch d c) :
    Continuous (fun x => r.due c (r.back s P x)) := by
  simp_rw [due_back]
  refine r.S.plus.cash_continuous d P.dr (fun _ hx => r.backward s _ hx) (fun x => ?_)
  rw [←P.block_vD]
  exact r.sat_good c (r.back s P x)

end Rail
end BSD.P6.LocalEps

namespace BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Module
open scoped TensorProduct

open Gear Coord Rail Gap Band

variable {K : Base p} {X Y : Word K} {c : X.Coords} {d : Y.Coords}

structure Train (c : X.Coords) (d : Y.Coords) where
  M : JoinMat X Y
  r (i : X.ι) : Rail (X.V i) (c i).ι
  s (j : Y.ι) : Single (Y.V j) (d j).ι

namespace Train

variable (T : Train c d)

def Car (i : X.ι) : Type := (T.r i).Sat (c i)

instance (i) : NormedAddCommGroup (T.Car i) :=
  inferInstanceAs (NormedAddCommGroup ((T.r i).Sat (c i)))
instance (i) : NormedSpace ℚ_[p] (T.Car i) :=
  inferInstanceAs (NormedSpace ℚ_[p] ((T.r i).Sat (c i)))
instance (i) : IsUltrametricDist (T.Car i) :=
  inferInstanceAs (IsUltrametricDist ((T.r i).Sat (c i)))

def rise (i) : (c i).D (core p) →L[ℚ_[p]] T.Car i := (T.r i).rise (c i)
def turn (i) : T.Car i →L[ℚ_[p]] T.Car i := (T.r i).turn (c i)

def fast (i j) (m : Slots K) : T.Car i →L[ℚ_[p]] (d j).D (core p) :=
  (T.r i).go (T.s j) (T.M.arch c d i j m)

def slow (j i) (m : Slots K) : (d j).D (core p) →L[ℚ_[p]] T.Car i :=
  (T.r i).back (T.s j) (T.M.symm.arch d c j i m)

lemma fast_law :
    Law (fun i j m => T.fast i j m) (fun j i m => T.slow j i m) :=
  Law.test (fun i => ((T.r i).Sat (c i)).subtype) (fun j => (d j).inD)
    (fun i j _ x => (T.r i).go_spec (T.s j) _ x)
    (fun _ _ _ _ => rfl) (fun _ => Subtype.val_injective)
    (T.M.arch_block_law c d)

lemma slow_law :
    Law (fun j i m => T.slow j i m) (fun i j m => T.fast i j m) :=
  Law.test (fun j => (d j).inD.toLinearMap) (fun i => ((T.r i).Sat (c i)).subtype)
    (fun _ _ _ _ => rfl)
    (fun i j _ x => (T.r i).go_spec (T.s j) _ x)
    (fun j => (d j).inD_inj)
    (T.M.symm.arch_block_law d c)

instance (i) : CompleteSpace (T.Car i) :=
  spindle_complete T.fast T.slow T.fast_law i

abbrev win (i) := (T.r i).S.plus

def punch (i) : T.Car i →L[ℚ_[p]] (T.win i).Pay :=
  ⟨(T.r i).due (c i), spindle_continuous T.fast T.slow T.fast_law _
    (fun j _ => (T.r i).due_back_continuous (T.s j) _)⟩

lemma punch_pair (i) :
    PairExact (T.rise i) (T.punch i) :=
  (T.r i).due_pair (c i)

def fees : JoinFees where
  ι := Σ i, Cuts (T.win i).n
  k ik := 1 + ik.2.2.val
  pos _ := by positivity

def sprig (i j) : Beam (c i) (d j) (Slots K) :=
  Shuttle.beam (c i) (d j) (T.M.fly i j)
    (fun _ => (T.r i).regular (T.s j) _)

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R] (ρ : K →ₐ[ℚ_[p]] R)

def head := roll fun i j =>
  ((T.sprig i j).north (ρ <| letter K ·)).toLinearMap

lemma rise_fast (i j) (x) :
    winglet ρ (T.fast i j) (Box.right p R (T.rise i) x) =
      (T.sprig i j).north (ρ <| letter K ·) x := by
  induction x using Box.induction with
  | closed =>
    exact isClosed_eq ((winglet _ _).continuous.comp (Box.right _ _ _).continuous)
      ((T.sprig i j).north _).continuous
  | add _ _ a b => rw [map_add,map_add,map_add,a,b]
  | tmul r x =>
    simp only [Box.right_tmul,winglet_tmul,Beam.north,sum_apply,smul_apply]
    exact Finset.sum_congr rfl fun m _ =>
      congrArg (_ • ·) (congrArg (Box.tmul r) ((T.r i).go_rise (T.s j) _ x))

lemma rise_head (x) :
    spool ρ T.slow (T.head ρ x) =
      fun i => Box.right p R (T.rise i) (x i) := by
  let y i := Box.right p R (T.rise i) (x i)
  have e : spool ρ T.fast y = T.head ρ x := by
    funext j
    rw [spool_apply,head,roll_apply]
    exact Finset.sum_congr rfl fun i _ => T.rise_fast ρ i j (x i)
  rw [← e]
  exact unspool ρ T.fast T.slow T.fast_law y

def fare :
    (∀ j, Box R ((d j).D (core p))) →ₗ[R] (∀ i, Box R (T.win i).Pay) :=
  (LinearMap.piMap fun i => (Box.right p R (T.punch i)).toLinearMap).comp (spool ρ T.slow)

lemma spool_bij : Function.Bijective (spool ρ T.slow) :=
  ⟨(unspool ρ T.slow T.fast T.slow_law).injective,
    (unspool ρ T.fast T.slow T.fast_law).surjective⟩

lemma fare_pair : PairExact (T.head ρ) (T.fare ρ) :=
  PairExact.via (spool ρ T.slow) (T.spool_bij ρ)
    (PairExact.pi fun i => PairExact.box R _ _ (T.punch_pair i)) _ (T.rise_head ρ)

def finalOp (w : R) := LinearMap.piMap fun i => drift (1+w) (T.win i).run

lemma slow_drift (j i m x) : T.slow j i m ((d j).gal (gamma p) x) =
    T.turn i (T.slow j i m x) :=
  (T.r i).back_turn (T.s j) _ _

lemma fare_final (w : R) (x) :
    T.finalOp w (T.fare ρ x) =
    T.fare ρ (fun j => (d j).v w (core p) (x j)) := by
  funext i
  let u := spool ρ T.slow
  have e : u (fun j => (d j).v w (core p) (x j)) i =
      drift (1+w) (T.turn i) (u x i) :=
    spool_drift ρ T.slow _ _ T.slow_drift (1+w) x i
  exact Eq.symm <| (congrArg (Box.right p R (T.punch i)) e).trans
    (Drift.map _ (fun x => (T.r i).due_turn (c i) x) _)

omit [IsUltrametricDist R] in
lemma fees_eq (w : R) :
    T.fees.fee p w = fun s => price p (T.win s.1).k (T.win s.1).n w s.2 := by
  funext s
  change ell p w + ((1 + (s.2.2.val:ℤ) : ℤ) : R) =
    ell p w + (((1:ℤ):R) + s.2.2.val)
  simp

lemma final_ticket [IsDomain R] [CompleteSpace R] (w : R) (hw : ‖w‖ < 1)
    (hf : ∀ s, T.fees.fee p w s ≠ 0) :
    Ticket (T.finalOp w) (∀ s, Ticket.Fee (T.fees.fee p w s)) := by
  rw [fees_eq] at hf ⊢
  have h (i : X.ι) := wave_ticket p (T.win i).k (T.win i).n w hw
    (fun s => hf ⟨i,s⟩)
  exact (Ticket.pi h).transport (LinearEquiv.piCurry R
    (fun i s => Ticket.Fee (price p (T.win i).k (T.win i).n w s))).symm

end Train
end BSD.P6.LocalEps

namespace BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Module
open scoped TensorProduct

namespace Trio

open Gear

variable {R S : Type} [CommRing R] [CommRing S]
  {I J : Type} [Fintype I] {A : I → Trio R} {B : J → Trio R}
  (f : ∀ i j, Hom (A i) (B j))

def criss : Hom (pi A) (pi B) where
  f0 := roll fun i j => (f i j).f0
  f1 := roll fun i j => (f i j).f1
  f2 := roll fun i j => (f i j).f2
  comm0 x := by
    funext j
    change (B j).d0 (∑ i, (f i j).f0 (x i)) = ∑ i, (f i j).f1 ((A i).d0 (x i))
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => Map.comm0 ..
  comm1 x := by
    funext j
    change (B j).d1 (∑ i, (f i j).f1 (x i)) = ∑ i, (f i j).f2 ((A i).d1 (x i))
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => Map.comm1 ..

lemma criss_f0 (x j) : (criss f).f0 x j = ∑ i, (f i j).f0 (x i) := rfl

lemma criss_f1 (x j) : (criss f).f1 x j = ∑ i, (f i j).f1 (x i) := rfl

lemma criss_f2 (x j) : (criss f).f2 x j = ∑ i, (f i j).f2 (x i) := rfl

lemma criss_z (x j) :
    (proj B j).z ((criss f).z x) = ∑ i, (f i j).z ((proj A i).z x) :=
  Subtype.ext (by rw [Submodule.coe_sum]; rfl)

lemma criss_h1 (x j) :
    piH1 B ((criss f).h1 x) j = ∑ i, (f i j).h1 (piH1 A x i) := by
  obtain ⟨x,rfl⟩ := (pi A).q1_surjective x
  change (B j).q1 ((proj B j).z ((criss f).z x)) =
    ∑ i, (B j).q1 ((f i j).z ((proj A i).z x))
  rw [criss_z,map_sum]

lemma criss_natural {σ : R →+* S} {A' : I → Trio S} {B' : J → Trio S}
    (g : ∀ i j, Hom (A' i) (B' j))
    (a : ∀ i, Map σ (A i) (A' i)) (b : ∀ j, Map σ (B j) (B' j))
    (h : ∀ i j, (b j).comp (f i j) = (g i j).comp (a i)) :
    (piMap b).comp (criss f) = (criss g).comp (piMap a) := by
  apply Map.ext
  · apply LinearMap.ext; intro x; funext j
    change (b j).f0 (∑ i, (f i j).f0 (x i)) = ∑ i, (g i j).f0 ((a i).f0 (x i))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun m => Map.f0 m (x i)) (h i j)
  · apply LinearMap.ext; intro x; funext j
    change (b j).f1 (∑ i, (f i j).f1 (x i)) = ∑ i, (g i j).f1 ((a i).f1 (x i))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun m => Map.f1 m (x i)) (h i j)
  · apply LinearMap.ext; intro x; funext j
    change (b j).f2 (∑ i, (f i j).f2 (x i)) = ∑ i, (g i j).f2 ((a i).f2 (x i))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun m => Map.f2 m (x i)) (h i j)

end Trio

open Gear Coord Rail Gap Band

variable {K : Base p} {X Y : Word K} {c : X.Coords} {d : Y.Coords}

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R] (ρ : K →ₐ[ℚ_[p]] R)


namespace JoinMat

variable (M : JoinMat X Y) (c d)

def aft (i j m) := (M.arch c d i j m).endMap

def tail := spool ρ (M.aft c d)

lemma tail_bij : Function.Bijective (M.tail c d ρ) :=
  ⟨(unspool _ _ _ (M.arch_end_law c d)).injective,
    (unspool _ _ _ (M.symm.arch_end_law d c)).surjective⟩

def tint (i j) := ∑ m, ρ (letter K m) • (M.arch c d i j m).stage.baseChange R

omit [IsUltrametricDist R] in
lemma tint_tmul (i j r x) :
    M.tint c d ρ i j (r ⊗ₜ x) =
      ∑ m, ρ (letter K m) • (r ⊗ₜ (M.arch c d i j m).stage x) := by
  simp [tint,LinearMap.sum_apply]

omit [IsUltrametricDist R] in
lemma tint_inv :
    Function.LeftInverse (roll (M.symm.tint d c ρ)) (roll (M.tint c d ρ)) :=
  (M.arch_stage_law c d).tensor ρ _ _ (M.tint_tmul c d ρ) (M.symm.tint_tmul d c ρ)

end JoinMat

namespace Train

variable (T : Train c d)

def dr : X.Parts R ≃ₗ[R] Y.Parts R :=
  _root_.LinearEquiv.ofLinearMap (roll (T.M.tint c d ρ)) (roll (T.M.symm.tint d c ρ))
    (LinearMap.ext (T.M.symm.tint_inv d c ρ)) (LinearMap.ext (T.M.tint_inv c d ρ))

lemma cover (a i j) :
    (T.sprig i j).Covers (ρ <| letter K ·) (X.factor ρ a i) (Y.factor ρ a j) :=
  Shuttle.covers (c i) (d j) (T.M.fly i j) _ ρ a

def run (a w : R) :
    Trio.Hom (X.cube c ρ a w) (Y.cube d ρ a w) :=
  Trio.criss fun i j => (T.cover ρ a i j).ray w

def vertical (w : R) :
    X.coker c w →ₗ[R] Y.coker d w :=
  roll fun i j => (T.sprig i j).prism (ρ <| letter K ·) w

lemma vertical_comm (a w x) :
    Y.proj d ρ a w ((T.run ρ a w).h1 x) = T.vertical ρ w (X.proj c ρ a w x) := by
  funext j
  change (d j).proj _ w (Trio.piH1 _ ((T.run ρ a w).h1 x) j) = _
  rw [run,Trio.criss_h1,map_sum,vertical,roll_apply]
  exact Finset.sum_congr rfl fun i _ => (T.cover ρ a i j).proj _ _

lemma at_exp [CompleteSpace R] (a x i) :
    Trio.piH1 _ (X.exp c ρ a x) i = (c i).exp _ (x i) :=
  congrFun ((Trio.piH1 _).apply_symm_apply _) i

lemma dr_comm [CompleteSpace R] (a x) :
    (T.run ρ a 0).h1 (X.exp c ρ a x) = Y.exp d ρ a (T.dr ρ x) := by
  apply (Trio.piH1 _).injective
  funext j
  rw [run,Trio.criss_h1,at_exp]
  simp_rw [at_exp]
  change _ = (d j).exp _ (roll (T.M.tint c d ρ) x j)
  rw [roll_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ => (T.cover ρ a i j).expRay _

def spine (c : X.Coords) (a w) :
    (X.cube c ρ a w).X1 ≃ₗ[R] (X.cube c ρ a w).X0 × (X.cube c ρ a w).X2 where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x i := (x.1 i,x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma edge (a w) :
    Trio.Fringe (T.run ρ a w) (T.fare ρ) (T.finalOp w)
      (spine ρ c a w) (spine ρ d a w) := by
  refine ⟨T.fare_pair ρ, ?_, T.M.tail_bij c d ρ, T.fare_final ρ w⟩
  intro x
  apply Prod.ext
  · funext j
    change (∑ i, ((T.cover ρ a i j).ray w).f1 (x i)).1 = _
    rw [Prod.fst_sum]
    rfl
  · funext j
    change (∑ i, ((T.cover ρ a i j).ray w).f1 (x i)).2 = _
    rw [Prod.snd_sum]
    rfl

def point [CompleteSpace R] : JoinPoint c d T.fees ρ where
  cube := T.run ρ
  dr := T.dr ρ
  vert := T.vertical ρ
  exp := T.dr_comm ρ
  proj := T.vertical_comm ρ
  arrow a w hw hf := (T.edge ρ a w).arrow (T.final_ticket w hw hf)

lemma natural {S : Type} [NormedCommRing S] [NormedAlgebra ℚ_[p] S]
  [IsUltrametricDist S]
    (ρ' : K →ₐ[ℚ_[p]] S)
    (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ) (h : ∀ x, σ (ρ x) = ρ' x)
    {a a' w w'} (ha : σ a = a') (hw : σ w = w') :
    (Y.cubeMap d σ hσ h ha hw).comp (T.run ρ a w) =
      (T.run ρ' a' w').comp (X.cubeMap c σ hσ h ha hw) :=
  Trio.criss_natural _ _ _ _ fun i j =>
    (T.cover ρ a i j).natural σ hσ (fun m => h (letter K m)) hw
      (X.factor_map σ h ha i) (Y.factor_map σ h ha j) (T.cover ρ' a' i j)

def pack (T : Train c d) : JoinGlue c d where
  fees := T.fees
  pt := fun ρ => T.point ρ
  natural σ hσ h := T.natural _ _ σ hσ h

end Train

namespace JoinMat
variable (m : JoinMat X Y)
include m in
lemma glue_impl (hx : ∀ i, Positive (X.V i)) (hy : ∀ i, Positive (Y.V i))
    (hyw : ∀ i, Weights (base p) (Y.V i) 1 1)
    (c : X.Coords) (d : Y.Coords) :
    Nonempty (JoinGlue c d) := by
  let T : Train c d :=
    { M := m
      r i := ⟨Classical.choice (Scale.exists_coord (c i) (hx i).dr), (hx i).fil⟩
      s j := ⟨Classical.choice (Scale.exists_coord (d j) (hy j).dr), hyw j⟩ }
  exact ⟨T.pack⟩

end JoinMat
end BSD.P6.LocalEps

end OAI.NumberTheory.BirchSwinnertonDyer
