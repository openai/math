module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.ResPeriodImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Existence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NeutralImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NilPullback
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Translate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl

open CategoryTheory AlgebraicGeometry

/-! ## Neutral components and connected parameter spaces -/

variable {k l : Type} [Field k] [Field l]

section Connectivity

abbrev compGroup (G : GS k) [G.LocallyFiniteType] :=
  G.component.group (.id k)

lemma mem_bc (G : GS k) [G.LocallyFiniteType] (a : k →+* l) (x : G.pt (.id k)) :
    G.map a rfl x ∈ compGroup (G.bc a) ↔ x ∈ compGroup G := by
  refine (G.originComp_rat_bc a _).symm.trans ?_
  change _ ↔ G.originComp.contains x
  rw [G.originComp_contains, G.originComp_contains]
  change G.space.support (G.space.map _ _ _) ∈ _ ↔ _
  rw [Sch.support_map]

lemma mem_of_conn (G : GS k) [G.LocallyFiniteType]
    {D : Type} [CommRing D] [PreconnectedSpace (PrimeSpectrum D)]
    {a : k →+* D} {f g : D →+* k} (hf : f.comp a = .id k) (hg : g.comp a = .id k)
    (x : G.pt a) :
    G.map f hf x - G.map g hg x ∈ compGroup G := by
  refine G.originComp_sub_K ?_
  change G.space.support (G.space.map _ _ _) ∈ connectedComponent (G.space.support (G.space.map _ _ _))
  rw [Sch.support, Sch.support, Sch.probe_map, Sch.probe_map]
  have : PreconnectedSpace (Spec (.of D)) := inferInstanceAs (PreconnectedSpace (PrimeSpectrum D))
  have h := isPreconnected_range (G.space.probe x).continuous
  exact h.subset_connectedComponent (Set.mem_range_self _) (Set.mem_range_self _)

variable [IsAlgClosed k]

lemma connected_parameter (G : GS k) [G.IsSmooth] [G.GeomConnected]
    (x : G.pt (.id k)) :
    ∃ (D : Type) (_ : CommRing D) (_ : PreconnectedSpace (PrimeSpectrum D))
      (a : k →+* D) (f g : D →+* k) (hf : f.comp a = .id k) (hg : g.comp a = .id k)
      (w : G.pt a), G.map f hf w - G.map g hg w = x := by
  let t := G.translate x
  have : AlgebraicGeometry.IsIntegral G.space.scheme.left := G.integral_of_smooth_conn
  have : LocallyOfFiniteType G.space.scheme.hom :=
    inferInstanceAs (LocallyOfFiniteType G.scheme.hom)
  have : IsIso t.scheme.left := (Sch.isIso_scheme_iff _).mpr inferInstance
  obtain ⟨c,hc⟩ := G.space.exists_affChart G.origin
  let U : Set G.space.scheme.left := c.opens
  have ho : IsOpen U := c.opens.isOpen
  have ht := ho.preimage t.scheme.left.continuous
  have hne : U.Nonempty := ⟨_,hc⟩
  obtain ⟨_,⟨h₁,h₂⟩,y,rfl⟩ := Sch.dense_support.inter_open_nonempty _
    (ho.inter ht) (nonempty_preirreducible_inter ho ht hne
      (hne.preimage t.scheme.left.homeomorph.surjective))
  obtain ⟨g,hg,eg⟩ := c.exists_lift ((c.contains_iff y).mpr h₁)
  obtain ⟨f,hf,ef⟩ := c.exists_lift ((c.contains_iff (t.app _ y)).mpr
    (by rw [Sch.support_app]; exact h₂))
  have h : PreirreducibleSpace (PrimeSpectrum c.S) :=
    (G.space.probe c.pt).isOpenEmbedding.preirreducibleSpace
  refine ⟨_, inferInstance, inferInstance, _, f, g, hf, hg, c.pt, ?_⟩
  refine (congrArg₂ (fun x y : G.pt (.id k) => x - y) ef eg).trans ?_
  rw [G.translate_app]
  exact (add_sub_cancel_left ..).trans (G.map_id x)

lemma reflect {I : Type} [Finite I] (X : GS k) [X.LocallyFiniteType]
    (Y : I → GS k) [∀ i, (Y i).IsSmooth] (u : X ⟶ GS.pi Y)
    (hs : ∀ {D : Type} [CommRing D] (a : k →+* D), Function.Surjective (u.app a))
    (hk : (u.app (.id k)).ker ≤ compGroup X)
    (x : X.pt (.id k))
    (hx : ∀ i, (u.app _ x) i ∈ compGroup (Y i)) : x ∈ compGroup X := by
  classical
  let y := u.app _ x
  let H := (compGroup X).map (u.app (.id k))
  have h (i) : (GS.piι Y i).app _ (y i) ∈ H := by
    let v := (Y i).component.ι ≫ GS.piι Y i
    obtain ⟨D,r,t,a,f,g,hf,hg,w,e⟩ :=
      connected_parameter (Y i).component.obj ⟨_, hx i⟩
    obtain ⟨z,hz⟩ := hs a (v.app _ w)
    refine ⟨_, mem_of_conn X hf hg z, ?_⟩
    rw [map_sub, u.naturality, u.naturality, hz,
      ← v.naturality, ← v.naturality, ← map_sub, e]
    rfl
  let := Fintype.ofFinite I
  have e : ∑ i, (GS.piι Y i).app _ (y i) = y := by
    simp_rw [GS.piι_app]
    exact Finset.univ_sum_single (fun i => y i)
  rw [← AddSubgroup.comap_map_eq_self hk]
  change y ∈ H
  rw [← e]
  exact H.sum_mem (fun i _ => h i)

end Connectivity

/-! ## Interpolating points congruent modulo nilpotents -/

variable {R S A B D : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing D]

open Polynomial

lemma eval_c (t : A) (a : S →+* A) : (evalRingHom t).comp (C.comp a) = a :=
  RingHom.ext fun _ => eval_C

lemma interpolate (G : GS S) [G.IsSmooth] (a : S →+* A) (j : A →+* B)
    (hj : Function.Surjective j) (hn : IsNilpotent (RingHom.ker j))
    (x y : G.pt a) (e : G.map j rfl x = G.map j rfl y) :
    ∃ w : G.pt (C.comp a),
      G.map _ (eval_c 0 a) w = x ∧ G.map _ (eval_c 1 a) w = y := by
  -- First glue x and y over A ×_B A.
  let U := RingHom.fst A A
  let V := RingHom.snd A A
  let P := (j.comp U).eqLocus (j.comp V)
  let f := U.comp P.subtype
  let g := V.comp P.subtype
  let b := (a.prod a).codRestrict P (fun _ => rfl)
  have sq : SetPullback f g j j := ⟨fun z => z.property,
    fun h h' => Subtype.ext (Prod.ext h h'), fun r s h => ⟨⟨(r,s),h⟩,rfl,rfl⟩⟩
  obtain ⟨n,hn⟩ := hn
  have nj : NilSurj j := by
    refine ⟨hj, fun {t} h => ⟨n, ?_⟩⟩
    change t ^ n ∈ (0 : Ideal A)
    rw [← hn]
    exact Ideal.pow_mem_pow h _
  obtain ⟨z,hx,hy⟩ := (Sch.setPullback (X := G.space) (f := b) sq nj
    rfl rfl rfl rfl).lift x y e

  -- Map this fiber product into a nilpotent quotient of A[X] by linear
  -- interpolation; lift the point back to A[X] by smoothness.
  let q := ((evalRingHom (0 : A)).prod (evalRingHom 1)).prod (mapRingHom j)
  let i := P.subtype.prod (C.comp (j.comp f))
  have hi (p) : i p ∈ q.range := by
    refine ⟨C (f p) + X * C (g p - f p), Prod.ext (Prod.ext ?_ ?_) ?_⟩
    · change eval 0 _ = f p
      simp
    · change eval 1 _ = g p
      simp
    · change Polynomial.map j _ = C _
      simp [sq.comm p]
  let r := i.codRestrict _ hi
  have hcomm : q.rangeRestrict.comp (C.comp a) = r.comp b :=
    RingHom.ext fun _ => Subtype.ext
      (Prod.ext (Prod.ext eval_C eval_C) (map_C _))
  have nil : IsNilpotent (RingHom.ker q.rangeRestrict) := by
    have h : RingHom.ker q.rangeRestrict ≤ RingHom.ker (mapRingHom j) :=
      fun _ he => congrArg (fun t : q.range => t.val.2) he
    refine ⟨n, le_bot_iff.mp ((Ideal.pow_right_mono h _).trans ?_)⟩
    rw [ker_mapRingHom, ← Ideal.map_pow, hn]
    exact le_of_eq Ideal.map_bot
  obtain ⟨w,hw⟩ := G.surjective_map_nilpotent _ hcomm q.rangeRestrict_surjective nil
    (G.map r rfl z)

  let π := (RingHom.fst _ _).comp q.range.subtype
  have e₁ := congrArg (G.map (U.comp π) (g := a) rfl) hw
  have e₂ := congrArg (G.map (V.comp π) (g := a) rfl) hw
  rw [G.map_map, G.map_map] at e₁ e₂
  exact ⟨w, e₁.trans hx, e₂.trans hy⟩

/-! ## Evaluation along ring squares -/

lemma push_poly (f : D →+* A) :
    RingPushout f C C (mapRingHom f) := by
  refine .mk (RingHom.ext fun r => (map_C f).symm) ?_
  intro E _ a b h
  refine ⟨eval₂RingHom a (b X), ⟨RingHom.ext fun _ => eval₂_C .., ?_⟩, ?_⟩
  · apply ringHom_ext
    · intro r; simpa using RingHom.congr_fun h r
    · simp
  · rintro y ⟨ha,hb⟩
    subst a b
    apply ringHom_ext <;> simp

lemma eval_nat (f : D →+* A) {t : D} {v : A} (h : f t = v) :
    (evalRingHom v).comp (mapRingHom f) = f.comp (evalRingHom t) := by
  apply ringHom_ext <;> simp [h]

structure Nice (G : GS R) (a : R →+* D) {T : Type} [AddCommGroup T]
    (f : G.pt a →+ T) : Prop where
  surj : Function.Surjective f
  path {x : G.pt a} : f x = 0 →
    ∃ w : G.pt (C.comp a), G.map _ (eval_c 0 a) w = x ∧ G.map _ (eval_c 1 a) w = 0

section
variable [Algebra R S] {G : GS R} {H : GS S}
    {u : G.bc (algebraMap R S) ⟶ H}

local notation "η" => algebraMap R S

def ev (u : G.bc η ⟶ H) {a : R →+* D} {i : S →+* B} {j : D →+* B}
    (h : i.comp η = j.comp a) :
    G.pt a →+ H.pt i :=
  (u.app i).comp (G.map j h.symm)

variable (u) in
lemma map_ev {E : Type} [CommRing E]
    {a : R →+* D} {i : S →+* A} {j : D →+* A}
    {a' : R →+* E} {i' : S →+* B} {j' : E →+* B}
    (h : i.comp η = j.comp a) (h' : i'.comp η = j'.comp a')
    {p : D →+* E} {q : A →+* B} (hp : p.comp a = a') (hq : q.comp i = i')
    (c : q.comp j = j'.comp p) (x : G.pt a) :
    H.map q hq (ev u h x) = ev u h' (G.map p hp x) := by
  change H.map q hq (u.app _ _) = u.app _ _
  rw [← u.naturality]
  apply congrArg (u.app _)
  change G.map _ _ (G.map _ _ _) = G.map _ _ (G.map _ _ _)
  rw [G.map_map, G.map_map]
  exact G.map_congr c _

lemma nice_ev [H.IsSmooth] (hu : GS.IsResEval u)
    {a : R →+* D} {i : S →+* A} {j : D →+* A}
    (hp : RingPushout η a i j)
    {i' : S →+* B} {j' : D →+* B} (h' : i'.comp η = j'.comp a)
    (q : A →+* B) (hi : q.comp i = i') (hj : q.comp j = j')
    (hs : Function.Surjective q) (hn : IsNilpotent (RingHom.ker q)) :
    Nice G a (ev u h') := by
  have h : Function.Bijective (ev u hp.comm) := hu.bijective hp
  have e (x) : H.map q hi (ev u hp.comm x) = ev u h' x := by
    rw [map_ev u hp.comm h' (p := .id _) rfl hi hj, G.map_id]
  constructor
  · intro y
    obtain ⟨z,rfl⟩ := H.surjective_map_nilpotent q hi hs hn y
    obtain ⟨x,rfl⟩ := h.2 z
    exact ⟨x,(e x).symm⟩
  intro x hx
  obtain ⟨z,hzx,hz0⟩ := interpolate H i q hs hn (ev u hp.comm x) 0
    (by rw [map_zero]; subst i'; exact (e x).trans hx)
  have pp := (hp.flip.paste (push_poly j).flip).flip
  obtain ⟨w,rfl⟩ := (show Function.Bijective (ev u pp.comm) from hu.bijective pp).2 z
  refine ⟨w, h.1 ?_, h.1 ?_⟩
  · rw [← map_ev u pp.comm hp.comm _ (eval_c 0 i) (eval_nat j (map_zero j))]
    exact hzx
  · rw [← map_ev u pp.comm hp.comm _ (eval_c 1 i) (eval_nat j (map_one j)), map_zero]
    exact hz0

lemma nice_red_aux [H.IsSmooth] (hu : GS.IsResEval u)
    {r : R →+* k} {s : S →+* l} {t : k →+* l}
    (w : s.comp η = t.comp r)
    (hr : Function.Surjective r) (hs : Function.Surjective s)
    {n : ℕ} (hn : (RingHom.ker s)^n = (RingHom.ker r).map η)
    {a : k →+* D} {b : l →+* B} {c : D →+* B}
    (hb : RingPushout t a b c)
    (w' : (b.comp s).comp η = c.comp (a.comp r))
    {i : S →+* A} {j : D →+* A} (ha : RingPushout η (a.comp r) i j) :
    Nice G (a.comp r) (ev u w') := by
  let q := ha.desc _ _ w'
  have qi : q.comp i = b.comp s := ha.desc_left
  have qj : q.comp j = c := ha.desc_right

  -- Identify B = A/I by constructing a map backwards via the residue pushout.
  let I := (RingHom.ker s).map i
  let π := Ideal.Quotient.mk I
  let f := s.liftOfSurjective hs ⟨π.comp i, fun _ hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)⟩
  have fs : f.comp s = π.comp i := s.liftOfSurjective_comp _ _
  have fc : f.comp t = (π.comp j).comp a := (RingHom.cancel_right hr).mp (by
    rw [RingHom.comp_assoc, ← w, ← RingHom.comp_assoc, fs, RingHom.comp_assoc, ha.comm]
    rfl)
  let p := hb.desc _ _ fc
  have pb : (p.comp b).comp s = π.comp i := by
    unfold p
    rw [RingPushout.desc_left, fs]
  have pc : p.comp c = π.comp j := hb.desc_right
  have pq : p.comp q = π := ha.ext (by rw [RingHom.comp_assoc, qi]; exact pb)
    (by rw [RingHom.comp_assoc, qj, pc])

  have hI : I ≤ RingHom.ker q := Ideal.map_le_iff_le_comap.mpr (by
    change RingHom.ker s ≤ RingHom.ker (q.comp i)
    rw [qi]
    intro x hx
    exact (congrArg b hx).trans (map_zero b))
  let d := Ideal.Quotient.lift _ q hI
  have dp : d.comp p = RingHom.id B := hb.ext
    ((RingHom.cancel_right hs).mp (by
      change d.comp ((p.comp b).comp s) = _
      rw [pb]
      exact qi)) (by rw [RingHom.comp_assoc, pc]; exact qj)
  have ker : RingHom.ker q = I := le_antisymm (by
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π x = 0
    rw [← pq]
    exact (congrArg p hx).trans (map_zero p)) hI

  apply nice_ev hu ha w' q qi qj
  · intro y
    obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (p y)
    exact ⟨x,(congrArg d hx).trans (RingHom.congr_fun dp y)⟩
  · refine ⟨n, ?_⟩
    rw [ker]
    unfold I
    rw [← Ideal.map_pow, hn, Ideal.map_map, ha.comm]
    apply le_bot_iff.mp
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    exact (congrArg (j.comp a) hx).trans (map_zero _)

end

/-! ## Evaluation over fields -/

section

variable [Algebra k l] {G : GS k} {H : GS l}
    (u : G.bc (algebraMap k l) ⟶ H)

local notation "t" => algebraMap k l

def GoodEval : Prop :=
  ∀ {A B : Type} [CommRing A] [CommRing B]
    {a : k →+* A} {b : l →+* B} {c : A →+* B}
    (h : RingPushout t a b c), Nice G a (ev u h.comm)

abbrev evSelf := ev u (RingPushout.id t).comm

variable {Ω : Type} [Field Ω] {e : k →+* Ω} {s : l →+* Ω}

lemma coord_w (h : s.comp t = e) (a : Ω →+* A) :
    (a.comp s).comp t = (RingHom.id A).comp (a.comp e) := by subst e; rfl

def coord (h : s.comp t = e) : G.bc e ⟶ H.bc s where
  app a := ev u (coord_w h a)
  naturality {_ _ _ _ a b} p hp x := by
    subst b
    exact (map_ev u (coord_w h a) (coord_w h (p.comp a)) (p := p) (q := p) rfl rfl rfl x).symm

lemma coord_self (h : s.comp t = e) (x : G.pt (.id k)) :
    (coord u h).app (.id Ω) (G.map e rfl x) = H.map s rfl (evSelf u x) :=
  (map_ev u (RingPushout.id t).comm (coord_w h (.id Ω))
    (p := e) (q := s) rfl rfl h x).symm

variable {I : Type} [Finite I] {σ : I → l →+* Ω}
    (hσ : RingPushout (algebraMap k l) e (.pi σ) (.pi fun _ => .id Ω))

lemma nice_pi (hu : GoodEval u) (a : Ω →+* A) :
    Nice (G.bc e) a ((GS.piLift fun i => coord u (hσ.pi_comm i)).app a) := by
  have h := hσ.pi_bc (fun _ => (RingPushout.id a).flip)
  let P := H.ptPi (fun i => a.comp (σ i))
  have eq (x) : P (ev u h.comm x) =
      (GS.piLift fun i => coord u (hσ.pi_comm i)).app a x := by
    funext i
    have r := map_ev u h.comm (coord_w (hσ.pi_comm i) a) (p := .id A)
      (q := Pi.evalRingHom _ i) rfl rfl rfl x
    exact r.trans (congrArg (ev u (coord_w (hσ.pi_comm i) a)) (G.map_id x))
  constructor
  · intro y
    obtain ⟨z,rfl⟩ := P.surjective y
    obtain ⟨x,rfl⟩ := (hu h).surj z
    exact ⟨x,(eq x).symm⟩
  · intro x hx
    exact (hu h).path (P.injective ((eq x).trans (hx.trans (map_zero P).symm)))

variable [G.IsSmooth] [H.IsSmooth]

include hσ in
lemma back [IsAlgClosed Ω] (hu : GoodEval u)
    {x : G.pt (.id k)} (hx : evSelf u x ∈ compGroup H) :
    x ∈ compGroup G := by
  refine (mem_bc G e x).mp ?_
  refine reflect _ _ (GS.piLift fun i => coord u (hσ.pi_comm i))
    (fun a => (nice_pi u hσ hu a).surj) ?_ _ ?_
  · intro z hz
    obtain ⟨w,h₁,h₂⟩ := (nice_pi u hσ hu (.id Ω)).path hz
    have hm := mem_of_conn _ (eval_c 0 _) (eval_c 1 _) w
    rwa [h₁, h₂, sub_zero] at hm
  · intro i
    exact (congrArg (· ∈ compGroup (H.bc (σ i))) (coord_self u (hσ.pi_comm i) x)).mpr
      ((mem_bc _ _ _).mpr hx)

lemma evSelf_preimage [FiniteDimensional k l] [Algebra.IsSeparable k l]
    (hu : GoodEval u) :
    (compGroup H).comap (evSelf u) = compGroup G := by
  ext x
  exact ⟨back u (RingPushout.embeddings k l (AlgebraicClosure k)) hu,
    fun hx => (G.bc t).originComp_map u ((mem_bc G t x).mpr hx)⟩

lemma index_eq [FiniteDimensional k l] [Algebra.IsSeparable k l]
    (hu : GoodEval u) : (compGroup G).index = (compGroup H).index := by
  rw [← evSelf_preimage u hu]
  exact AddSubgroup.index_comap_of_surjective _ (hu (RingPushout.id t)).surj

end

/-! ## Application -/

open IsLocalRing
open scoped LocalIntAlgebra

lemma tam_index {F : Type} [NontriviallyNormedField F] [LocalFld F] (X : AV F) :
    X.localTamagawa = (compGroup X.special).index :=
  congrArg AddSubgroup.index (AddSubgroup.ext ((isNeutral X.special).range_app))

lemma tam_local : TamOfModelRes := by
  intro F L _ _ _ _ _ X Y u hu
  let η := algebraMap (LocalInt F) (LocalInt L)
  let r := residue (LocalInt F)
  let s := residue (LocalInt L)
  let t := algebraMap (LocalRes F) (LocalRes L)
  have w : s.comp η = t.comp r := rfl
  let v : X.special.bc t ⟶ Y.special := u.bc s
  rw [tam_index, tam_index]
  apply index_eq v
  intro A₀ B₀ _ _ a b c h
  have hn : (RingHom.ker s) ^ localRam F L = (RingHom.ker r).map η := by
    unfold r s
    rw [ker_residue, ker_residue]
    exact (LocalFld.map_maximalIdeal F L).symm
  have z := nice_red_aux hu w residue_surjective residue_surjective hn h
    (congrArg (fun f => RingHom.comp f r) h.comm) (Weil.BC.push _ _)
  exact ⟨z.surj, z.path⟩

public theorem tamagawa_res {k K : Type} [Field k] [NumberField k] [Places k]
    [Field K] [NumberField K] [Places K] [Algebra k K] (Y : AV K) (v : FPlace k) :
    (Y.res k).tamagawa v =
      ∏ w : {w : FPlace K // w.below k = v}, Y.tamagawa w :=
  tamagawa_res_of_local Y v tam_local

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl
