import OAI.Geometry.DifferentialTopology.IsotopyExtension
import OAI.Geometry.DifferentialTopology.Transversality

/-!
Perturb maps into general position while preserving first-order data on a fixed set. A dimension
bound yields an injective family with the parameter unchanged.
-/

/-! Relative perturbations and general position. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y S : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

structure GeneralPosition (f : X→Y) (K L : Set X) (A : Set (TestMap Y)) : Prop where
 smoothAt : ∀x ∈ K, SmoothAt f x
 immersion : ∀x ∈ K, x ∉ L→2*localDim x ≤ localDim (f x)→ImmersionAt f x
 transverse_self : ∀x ∈ K, ∀y ∈ K, x ∉ L→x ≠ y→localDim x+localDim y ≤ localDim (f x)→f x = f y→TransverseAt f f x y
 no_triple : ∀x ∈ K, ∀y ∈ K, ∀z ∈ K, x ∉ L→x ≠ y→x ≠ z→localDim x+localDim y+localDim z < 2*localDim (f x)→
                      TransverseAt f f y z→f x ≠ f y
 transverse_test : ∀x ∈ K, x ∉ L→∀p ∈ A, ∀z : p.Dom, SmoothAt p.map z→
                     localDim x+localDim z ≤ localDim (f x)→f x = p.map z→TransverseAt f p.map x z
 no_triple_test : ∀x ∈ K, x ∉ L→∀p ∈ A, ∀y ∈ K, x ≠ y→∀z : p.Dom, localDim x+localDim y+localDim z < 2*localDim (f x)→
                     TransverseAt f p.map y z→f x ≠ f y

structure AgreesToFirstOrder (f g : X→Y) (L : Set X) : Prop where
 smoothAt : ∀x ∈ L, SmoothAt f x
 eqOn : EqOn f g L
 jet : ∀x ∈ L, ambientDeriv f x = ambientDeriv g x

variable {f g h : X→Y} {K L : Set X} {A : Set (TestMap Y)}

lemma AgreesToFirstOrder.trans (a : AgreesToFirstOrder f g L) (b : AgreesToFirstOrder g h L) :
    AgreesToFirstOrder f h L :=
 ⟨a.smoothAt, a.eqOn.trans b.eqOn, fun x m => (a.jet x m).trans (b.jet x m)⟩

lemma agreesToFirstOrder_from (a : ∀x ∈ L, SmoothAt g x) (d : f=ᶠ[𝓝ˢ L] g) :
    AgreesToFirstOrder f g L := by
 have t(x : X)(m : x ∈ L) : f=ᶠ[𝓝 x] g := d.filter_mono (nhds_le_nhdsSet m)
 exact ⟨fun x m => (a x m).congr (t x m), fun _ m => (t _ m).eq_of_nhds,
     fun x m => ambientDeriv_congr (t x m)⟩

lemma AgreesToFirstOrder.immersionAt (a : AgreesToFirstOrder f g L) {x : X} (m : x ∈ L)
    (j : ImmersionAt g x) :
    ImmersionAt f x := by
 refine ⟨a.smoothAt x m, ?_⟩
 unfold InjectiveDeriv;rw [a.jet x m]; exact j.injectiveDeriv

variable {n : X→S→L[ℝ]Ambient Y} {b : X→ℝ}

@[reducible] def eventualPredicate {α : Type*} {l : Filter α} {p : α→Prop}
    (_h : Filter.Eventually p l) := p

lemma perturb_generalPosition (a : A.Countable) (d : JetPerturbation n) (f : X→Y)
    (t : support b = Lᶜ) :
    ∀ᶠs in haarAE S, ∀K, (∀x ∈ K, RegularPerturbationAt f n b s x)→
               GeneralPosition (perturb f n b s) K L A := by
 filter_upwards [haarAE_immersionAt f d b, haarAE_self f d b, haarAE_triples f d b,
   (eventually_countable_ball a (p := fun s g _ => eventualPredicate ((haarAE_transverseAt f d b g.map).and (haarAE_triple_transverseAt f d b g.map)) s)).mpr
     (fun g _ => (haarAE_transverseAt f d b g.map).and (haarAE_triple_transverseAt f d b g.map))]
   with s i j k l K w
 have r {x:X}(v:x∉L):b x≠0:=by rwa [←mem_support,t]
 exact ⟨fun x m => (w x m).smooth_slice, fun x m v h => i x (w x m) h (r v),
   fun x m y d v e h z => j x y e (.inl (r v)) (w x m) (w y d) z h,
   fun x m y d z t v e q h => k x y z (w x m) (w y d) (w z t) h (r v) e q,
   fun x m v p q z u h e => (l p q).1 x _ (r v) (w x m) u e h,
   fun x m v p q y t e z h => (l p q).2 x _ _ (w x m) (w y t) h (r v) e⟩

lemma agreesToFirstOrder_perturb (s : S) (c : ∀x ∈ L, SmoothAt f x) (d : JetPerturbation n)
    (a : ∀x, SmoothAt b x) (r : support b = Lᶜ) :
    AgreesToFirstOrder (perturb f n b s) f L := by
 have v(x:X)(m:x∈L):b x=0:=by simpa using show x∉support b by rwa [r,notMem_compl_iff]
 have p(x : X)(m : x ∈ L) : RegularPerturbationAt f n b s x := by
    have : Nonempty Y := ⟨f x⟩
    exact ⟨c _ m,d.smoothAt _,a _,by rw[ambientPerturbation_of_zero _ _ _ (v _ m)];exact SmoothAt.retract _,
                           by rw[ambientPerturbation_of_zero _ _ _ (v _ m)];exact surjectiveDeriv_retract _⟩
 exact ⟨fun x m => (p x m).smooth_slice, fun _ m => perturb_of_zero f n s (v _ m),
        fun x m => (p x m).deriv_eq_of_cutoff_zero (v _ m)⟩

def aeNearZero (S : Type) [NormedAddCommGroup S][NormedSpace ℝ S][FiniteDimensional ℝ S] :=
     𝓝 (0 : S) ⊓ haarAE S

instance : (aeNearZero S).NeBot := neBot_nhds_inf_haarAE _

lemma eventually_generalPosition (k : IsCompact K) (a : A.Countable) (c : ∀x ∈ K, SmoothAt f x)
    (d : JetPerturbation n)
    (j : ∀x, SmoothAt b x)(r : support b = Lᶜ) :
    ∀ᶠs in aeNearZero S, GeneralPosition (perturb f n b s) K L A := by
 have m :=
   OAI.Topology.Compactness.eventually_forall_of_prod_nhds k (q := RegularPerturbationAt f n b)
    (fun x m => (regularPerturbationAt_zero (c _ m) (d.smoothAt _) (j _)).eventually)
 exact ((perturb_generalPosition a d f r).filter_mono (inf_le_right (a := 𝓝 0)) |>.and
    (m.filter_mono inf_le_left)).mono (fun s t => t.1 _ t.2)

lemma generalPosition_position (k : IsCompact K) (l : IsCompact L) (a : A.Countable)
    (c : ContinuousOn f K)(w : ∀x ∈ L, SmoothAt g x)(q : EqOn g f (L∩K)) :
    ∃ᶠh in compactOpenNhds K f, AgreesToFirstOrder h g L ∧ GeneralPosition h K L A := by
 obtain ⟨S, _, _, _, n, d⟩ := exists_jetPerturbation X (Ambient Y)
 obtain ⟨b, j, _, r⟩ := exists_smooth_support l.isClosed.isOpen_compl
 refine compactOpenNhds_frequent (smooth_approx_rel k l c w q) ?_
 rintro v ⟨t, e⟩
 have y := agreesToFirstOrder_from w e
 have h : Tendsto (perturb v n b) (aeNearZero S) (compactOpenNhds K v) :=
   (perturb_closeness t d (fun x _ => j x)).mono_left inf_le_left
 apply h.frequently
 exact (eventually_generalPosition k a t d j r).frequently.mono (fun s m =>
    ⟨(agreesToFirstOrder_perturb s y.smoothAt d j r).trans y, m⟩)

lemma frequently_generalPosition (k : IsCompact K) (a : A.Countable) (c : ContinuousOn f K) :
   ∃ᶠh in compactOpenNhds K f, GeneralPosition h K ∅ A :=
 (generalPosition_position (g := f) k isCompact_empty a c (by simp) (fun _ _ => rfl)).mono
   (fun _ m => m.2)

lemma GeneralPosition.avoids {R : Set Y} {t : ℕ} (p : GeneralPosition f K L A)
    (c : SmoothCover t R A)
    {x : X}(m : x ∈ K)(v : x ∉ L)(r : localDim x+t < localDim (f x)) : f x ∉ R := by
 intro i;obtain ⟨a, u, y, h, d, e⟩ := c _ i
 have b:localDim x+localDim y<localDim (f x):=by omega
 exact b.not_ge (p.transverse_test x m v a u _ h b.le e.symm).localDim_le

lemma GeneralPosition.miss (p : GeneralPosition f K L A)
    {x y : X}(m : x ∈ K)(d : y ∈ K)(v : x ∉ L)(r : localDim x+localDim y < localDim (f x))(e : f x =
        f y) :
    x = y := by_contra fun h => r.not_ge (p.transverse_self x m y d v h r.le e).localDim_le

variable {n m : ℕ}

lemma GeneralPosition.immersion_of_dim (p : GeneralPosition f K L A) (w : AgreesToFirstOrder f g L)
    (c : ∀x ∈ L, ImmersionAt g x)(dx : HasDimension X n)(dy : HasDimension Y m)(r : 2*n ≤ m) :
    ∀x ∈ K, ImmersionAt f x := by
 intro x i
 by_cases v : x ∈ L
 · exact w.immersionAt v (c x v)
 exact p.immersion x i v (by rw [dx, dy];exact r)

lemma GeneralPosition.injectiveImmersionOn (p : GeneralPosition f K L A)
    (w : AgreesToFirstOrder f g L)
    (c : InjectiveImmersionOn g L)(dx : HasDimension X n)(dy : HasDimension Y m)(r : 2*n < m) :
    InjectiveImmersionOn f K := by
 refine ⟨p.immersion_of_dim w c.immersionAt dx dy r.le, ?_⟩
 have b (x y:X):localDim x+localDim y<localDim (f x):=by rw [dx,dx,dy];omega
 intro x i y j h
 by_cases u : x ∈ L
 · by_cases v : y ∈ L
   · exact c.inj u v (by rwa[←w.eqOn u, ←w.eqOn v])
   exact (p.miss j i v (b y x) h.symm).symm
 exact p.miss i j u (b x y) h

lemma injectiveImmersionOn_position (k : IsCompact K) (l : IsCompact L)
    (c : ContinuousOn f K)(g0 : InjectiveImmersionOn g L)(q : EqOn g f (L∩K))
    {t : ℕ}{R : Set Y}(h : SmoothDimLE t R)(dx : HasDimension X n)(dy : HasDimension Y m)(v : 2*n <
        m)(w : n+t < m) :
    ∃ᶠa in compactOpenNhds K f,
       InjectiveImmersionOn a K ∧ AgreesToFirstOrder a g L ∧ ∀x ∈ K, x ∉ L→a x ∉ R := by
 obtain ⟨A, u, p⟩ := h
 exact (generalPosition_position k l u c g0.smoothAt q).mono fun _ z =>
    ⟨z.2.injectiveImmersionOn z.1 g0 dx dy v, z.1, fun x i j => z.2.avoids p i j (by rw[dx, dy];exact w)⟩

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {T X Y S : Type}
 [TopologicalSpace T] [SmoothRetract T] [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y]
   [SmoothRetract Y]
 [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

variable {K L : Set (T×X)} {f g : T×X→Y}

lemma AgreesToFirstOrder.track (w : AgreesToFirstOrder f g L) (a : ∀z ∈ L, SmoothAt g z) :
    AgreesToFirstOrder (track f) (track g) L where
 smoothAt _ m := (w.smoothAt _ m).track
 eqOn _ m := Prod.ext rfl (w.eqOn m)
 jet z m := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [d_track (w.smoothAt _ m), d_track (a _ m), w.jet _ m]

variable {p n m : ℕ}
variable {r : T×X→S→L[ℝ] Ambient Y} {b : T×X→ℝ}

lemma perturb_track_injectiveImmersionOn
    (hT : HasDimension T p)(hX : HasDimension X n)(hY : HasDimension Y m)(h : p+2*n < m)
    (d : JetPerturbation r)(a : ∀x, SmoothAt b x)(j : support b = Lᶜ)
    (w : InjectiveImmersionOn (track f) L) :
    ∀ᶠs in haarAE S, ∀K, (∀x ∈ K, RegularPerturbationAt f r b s x)→InjectiveImmersionOn
      (track (perturb f r b s)) K := by
 filter_upwards[haarAE_track_immersionAt f d b, haarAE_time f d b] with s i t K y
 have g : ∀z ∈ L, SmoothAt f z := fun z m => (w.smoothAt _ m).compWith (SmoothAt.snd _)
 have c : AgreesToFirstOrder (track (perturb f r b s)) (track f) L :=
   (agreesToFirstOrder_perturb s g d a j).track g
 have ne{z:T×X} (m:z∉L):b z≠0:=by rwa [←mem_support,j]
 constructor
 · intro z l
   by_cases u : z ∈ L
   · exact c.immersionAt u (w.immersionAt _ u)
   exact i _ (y _ l) (by rw [localDim_split, hX, hT, hY];omega) (ne u)
 rintro ⟨q, x⟩ m ⟨q', x'⟩ l e
 obtain ⟨rfl, z⟩ := Prod.mk.inj e
 by_cases u : (q, x) ∈ L ∧ (q, x') ∈ L
 · exact w.inj u.1 u.2 (by rw[←c.eqOn u.1, ←c.eqOn u.2, e])
 suffices x=x' by congr
 refine by_contra fun d => t q x x' d ((not_and_or.mp u).imp ne ne)
      (y _ m) (y _ l) (by rw[localDim_split, hX, hX, hT, hY];omega) z

lemma AgreesToFirstOrder.injectiveImmersionOn {f g : X→Y} {K : Set X} (a : AgreesToFirstOrder f g K)
    (p : InjectiveImmersionOn g K) :
    InjectiveImmersionOn f K :=
 ⟨fun _ m => a.immersionAt m (p.immersionAt _ m),
    fun _ m _ l e=>p.inj m l (by rwa [←a.eqOn m,←a.eqOn l])⟩

lemma time_preserving_generalPosition (k : IsCompact K) (l : IsCompact L) {A : Set (TestMap Y)}
    (a : A.Countable)
    (c : ContinuousOn f K)(w : InjectiveImmersionOn (track g) L)(q : EqOn g f (L∩K))
    (hT : HasDimension T p)(hX : HasDimension X n)(hY : HasDimension Y m)(h : p+2*n < m) :
    ∃ᶠs in compactOpenNhds K f, AgreesToFirstOrder s g L ∧ GeneralPosition s K L A ∧
      InjectiveImmersionOn (track s) K := by
 obtain ⟨S, _, _, _, u, d⟩ := exists_jetPerturbation (T×X) (Ambient Y)
 obtain ⟨b, j, _, r⟩ := exists_smooth_support l.isClosed.isOpen_compl
 have z : ∀x ∈ L, SmoothAt g x := fun _ m => (w.smoothAt _ m).compWith (SmoothAt.snd _)
 refine compactOpenNhds_frequent (smooth_approx_rel k l c z q) ?_
 rintro v ⟨t, e⟩
 have y := agreesToFirstOrder_from z e
 have q : Tendsto (perturb v u b) (aeNearZero S) (compactOpenNhds K v) :=
   (perturb_closeness t d (fun x _ => j x)).mono_left inf_le_left
 apply q.frequently
 apply Filter.Eventually.frequently
 have m :=
   OAI.Topology.Compactness.eventually_forall_of_prod_nhds k (q := RegularPerturbationAt v u b)
    (fun x m => (regularPerturbationAt_zero (t _ m) (d.smoothAt _) (j _)).eventually)
 filter_upwards[
   (perturb_track_injectiveImmersionOn hT hX hY h d j r ((y.track z).injectiveImmersionOn w)).filter_mono inf_le_right,
   eventually_generalPosition k a t d j r, m.filter_mono inf_le_left]
    using fun _ w c t => ⟨(agreesToFirstOrder_perturb _ y.smoothAt d j r).trans y, c, w _ t⟩

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y Z S : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z]
   [SmoothRetract Z]
 [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

def TransverseFamilies (e : Y→Y) (R : Set Y) (A B : Set (TestMap Y)) : Prop :=
 ∀f ∈ A, ∀g ∈ B, ∀x : f.Dom, ∀z : g.Dom, SmoothAt f.map x→SmoothAt g.map z→
   f.map x ∈ R→ localDim x+localDim z ≤ localDim (g.map z)→
   e (f.map x) = g.map z→TransverseAt (e∘f.map) g.map x z

variable {n : Y→S→L[ℝ] Ambient Y} {A B : Set (TestMap Y)}

lemma haarAE_transverseFamilies (d : JetPerturbation n) (b : Y→ℝ) (A0 : A.Countable)
    (B0 : B.Countable) :
    ∀ᶠs in haarAE S, (∀y, RegularPerturbationAt id n b s y)→TransverseFamilies (perturb id n b s)
      (support b) A B := by
 let c(f g : TestMap Y) := haarAE_out id d b (fun r : f.Dom×g.Dom => f.map r.1)
                                               (fun r => g.map r.2)
 filter_upwards[(eventually_countable_ball (A0.prod B0) (p := fun t g _ =>
    eventualPredicate (c g.1 g.2) t)).mpr (fun z _ => c _ _)] with t a m
 intro f l g r x z u v i j k
 exact TransverseCoincidenceAt.transverseAt (a (f, g) ⟨l, r⟩ (x, z) ((SmoothAt.fst _).compWith u)
     ((SmoothAt.snd _).compWith v) i
                      (m _) k (by rw [localDim_split];rwa [←k] at j))

lemma eventually_perturbFamily {b : Y→ℝ} (d : JetPerturbation n) (a : ∀x, SmoothAt b x)
    (k : HasCompactSupport b) :
   ∀ᶠs in 𝓝 (0 : S), ∀x, RegularPerturbationAt id n b s x := by
 have y :=
   OAI.Topology.Compactness.eventually_forall_of_prod_nhds k.isCompact
     (q := RegularPerturbationAt id n b)
    (fun x _ => (regularPerturbationAt_zero (SmoothAt.id x) (d.smoothAt x) (a x)).eventually)
 filter_upwards[y] with s c x
 by_cases m : x ∈ tsupport b
 · exact c _ m
 have : Nonempty Y := ⟨x⟩
 have r : b x = 0 := by_contra fun e => m (subset_closure (mem_support.mpr e))
 refine ⟨SmoothAt.id _, d.smoothAt _, a _, ?_, ?_⟩
 · rw [ambientPerturbation_of_zero _ _ _ r];exact SmoothAt.retract _
 rw [ambientPerturbation_of_zero _ _ _ r];exact surjectiveDeriv_retract _

lemma motionAt_perturbFamily {b : Y→ℝ} (d : JetPerturbation n) (a : ∀x, SmoothAt b x)
    (k : HasCompactSupport b) :
   MotionAt (perturbFamily id n b) 0 (tsupport b) where
 smoothAt x := (regularPerturbationAt_zero (SmoothAt.id x) (d.smoothAt x) (a x)).smoothAt
 eq := perturbFamily_zero _ _ _
 off _ _ m := perturb_of_zero _ _ _ (by_contra fun e => m (subset_closure (mem_support.mpr e)))
 compact := k.isCompact

lemma ambientIsotopic_transverseFamilies {R U : Set Y} (o : IsOpen R) (k : IsCompact (closure R))
    (i : closure R ⊆ U)
    (c : A.Countable)(m : B.Countable) :
    ∃ᶠg in compactOpenNhds (univ : Set Y) id, ∃e : Y≃ₜY,⇑e = g ∧ AmbientIsotopic e U ∧
      AgreesToFirstOrder ⇑e id Rᶜ ∧ TransverseFamilies ⇑e R A B := by
 obtain ⟨S, _, _, _, n, d⟩ := exists_jetPerturbation Y (Ambient Y)
 obtain ⟨b, a, _, w⟩ := exists_smooth_support o
 have j : tsupport b = closure R := congrArg closure w
 have t : Tendsto (perturb id n b) (aeNearZero S) (compactOpenNhds univ id) :=
    (perturb_closeness (fun x _ => SmoothAt.id _) d (fun x _ => a x)).mono_left inf_le_left
 rw [←j] at k i
 apply t.frequently;apply Filter.Eventually.frequently
 filter_upwards[(eventually_perturbFamily d a k).filter_mono inf_le_left,
          (haarAE_transverseFamilies d b c m).filter_mono inf_le_right,
          ((motionAt_perturbFamily d a k).ambientIsotopic i).filter_mono inf_le_left] with s y l q
 obtain ⟨e, r, v⟩ := q
 refine ⟨e, funext v, r, ?_, ?_⟩
 have e0 : (⇑e) = perturb id n b s := funext v

 rw [e0]
 exact agreesToFirstOrder_perturb s (fun x _ => SmoothAt.id _) d a (by simpa)
 rw [show (⇑e) = perturb id n b s from funext v, ←w]
 exact l y

variable {R K U : Set Y}

lemma TransverseFamilies.disjoint {L : Set Y} {m n d : ℕ} {g : Y→Y}
    (h : TransverseFamilies g R A B)
    (a : SmoothCover m K A)(b : SmoothCover n L B)(j : K ⊆ R)
    (r : m+n < d)(y : HasDimension Y d) : Disjoint (g '' K) L := by
 apply disjoint_left.mpr
 rintro _ ⟨t, i, rfl⟩ l
 obtain ⟨p, u, x, f, m', rfl⟩ := a _ i
 obtain ⟨q, v, w, c, n', e⟩ := b _ l
 have h' := (h _ u _ v _ _ f c (j i) (by rw [y];omega) e.symm).localDim_le
 rw [y] at h';omega

lemma exists_transverse_ambientIsotopy (k : IsCompact K) (u : U∈𝓝ˢ K)
    (a : A.Countable)(b : B.Countable) :
    ∃ᶠg in compactOpenNhds (univ : Set Y) id, ∃e : Y≃ₜY,⇑e = g ∧ AmbientIsotopic e U ∧
      TransverseFamilies ⇑e K A B := by
 obtain ⟨r, c, w, j⟩ := exists_smoothCutoff k (p := fun x => x ∈ U) (mem_nhdsSet_iff_forall.1 u)
 have t : K ⊆ support r := fun x l => mem_support.2 (by rw[w.self_of_nhdsSet x l];exact one_ne_zero)
 exact (ambientIsotopic_transverseFamilies (Continuous.isOpen_support
       (continuous_iff_continuousAt.mpr fun x => (c.smoothAt x).cont)) c.compactSupport.isCompact j
     a b).mono fun _ g =>
    let ⟨e, m, h, _, v⟩ := g;⟨e, m, h, fun f n d q x z p u y => v _ n _ q _ _ p u (t y)⟩

end

end OAI.Geometry.DifferentialTopology
