module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.CubicChart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Lie
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Stalk

/-!
# Contact product

Over a local domain, on a smooth cubic, take distinct nonzero points
reducing to the origin, killed by `n`. The product of their parameters
divides `n`. We argue on the stalk at the special-fiber origin.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol.Contact
open Common Cubic IsLocalRing
open scoped DualNumber

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {W : WeierstrassCurve R} [W.IsElliptic]

def Param (p : Point W) (x : R) : Prop := ∃ z h, p = Point.near x z h

open Classical in
def θ (p : Point W) : R := if h : ∃ x, Param p x then h.choose else 0

omit [W.IsElliptic] in
lemma Param.eq {p : Point W} {x} (h : Param p x) : θ p = x := by
  have hp := Exists.intro x h
  rw [θ, _root_.dite_eq_left hp]
  obtain ⟨_, _, h₁⟩ := hp.choose_spec
  obtain ⟨_, _, h₂⟩ := h
  exact (Point.near_eq_near.mp (h₁.symm.trans h₂)).1

lemma zero : θ (0 : Point W) = 0 :=
  Param.eq ⟨_, _, Point.zero_eq_origin.trans (Point.near_zero _).symm⟩

def Tight (p : Point W) : Prop :=
  ∃ x z h, p = Point.near x z h ∧ IsUnit (Point.factor W x z)

omit [W.IsElliptic] in
lemma Tight.map {p : Point W} (h : Tight p) (i : R →+* S) {V : WeierstrassCurve S}
    (e : W.map i = V) :
    Tight (p.map i e) ∧ θ (p.map i e) = i (θ p) := by
  obtain ⟨x, z, r, hr, hu⟩ := h
  rw [Param.eq ⟨_, _, hr⟩, hr, Point.map_near]
  exact ⟨⟨_, _, _, rfl, by rw [← Point.map_factor i e]; exact hu.map i⟩,
    Param.eq ⟨_, _, rfl⟩⟩

lemma Tight.zero {p : Point W} (h : Tight p) (hθ : θ p = 0) : p = 0 := by
  obtain ⟨x, z, r, hr, hu⟩ := h
  rw [Param.eq ⟨_, _, hr⟩] at hθ
  subst x
  have hz : z = 0 := hu.mul_right_cancel (by rw [r, zero_mul]; simp)
  rw [Point.zero_eq_origin, ← Point.near_zero, hr]
  exact Point.near_eq_near.mpr ⟨rfl,hz⟩

variable [Algebra R S] [Algebra R T]

def t (p : (grp W).pts S) : S := θ p

def Close (p : (grp W).pts S) : Prop := Tight p

lemma t_zero (W : WeierstrassCurve R) [W.IsElliptic] :
    t (0 : (grp W).pts S) = 0 := zero

lemma t_map {p : (grp W).pts S} (h : Close p) (i : S →ₐ[R] T) :
    i (t p) = t ((grp W).mapPts i p) :=
  (Tight.map h i.toRingHom (map_triangle W i.comp_algebraMap)).2.symm

lemma close [IsLocalRing S] [IsLocalRing T]
    (i : S →ₐ[R] T) [IsLocalHom i.toRingHom]
    {p : (grp W).pts S} (h : (grp W).mapPts i p = 0) :
    Close p := by
  have e : i.toRingHom.comp (algebraMap R S) = algebraMap R T := i.comp_algebraMap
  have he := map_triangle W e
  have hp : (space W).map _ e p = Point.origin _ :=
    h.trans Point.zero_eq_origin
  obtain ⟨x, z, r, hr⟩ := (xz_contains W p).mp
    (((Plane.xz.chart W).contains_map_local_iff p _ e).mp
      (by rw [hp]; exact Plane.xz_contains_origin _ _))
  change Point.map p _ he = _ at hp
  rw [hr, Point.map_near, ← Point.near_zero, Point.near_eq_near] at hp
  refine ⟨x, z, r, hr, (isUnit_map_iff i.toRingHom _).mp ?_⟩
  rw [Point.map_factor _ he, hp.1, hp.2, Point.factor_zero]
  exact isUnit_one

private lemma principal (D : (grp W).pts S)
    (univ : ∀ {A : Type} [CommRing A] [Algebra R A] (i j : S →ₐ[R] A),
      (grp W).mapPts i D = (grp W).mapPts j D → i = j)
    (x : (grp W).pts R) (hc : Close (D + (grp W).extend R S x))
    (v : S →ₐ[R] R) (hx : (grp W).mapPts v D = -x)
    (u : S) (hu : v u = 0) :
    t (D + (grp W).extend R S x) ∣ u := by
  let I := Ideal.span {t (D + (grp W).extend R S x)}
  let i := Ideal.Quotient.mkₐ R I
  let j := Algebra.ofId R (S ⧸ I)
  have he : (grp W).mapPts i (D + (grp W).extend R S x) = 0 := by
    have ht := Tight.map hc i.toRingHom (map_triangle W i.comp_algebraMap)
    apply ht.1.zero
    rw [ht.2]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have eq : i = j.comp v := univ _ _ (by
    rw [← GS.mapPts_mapPts, hx, map_neg]
    rw [map_add, GS.mapPts_extend] at he
    exact eq_neg_iff_add_eq_zero.mpr he)
  have : i u = 0 := by rw [eq, AlgHom.comp_apply, hu, map_zero]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp this)

private lemma principal_many [IsDomain R] (D : (grp W).pts S)
    (univ : ∀ {A : Type} [CommRing A] [Algebra R A] (i j : S →ₐ[R] A),
      (grp W).mapPts i D = (grp W).mapPts j D → i = j)
    (n : ℕ) (hn : Close (n • D))
    {I : Type} [Fintype I] (x : I → (grp W).pts R) (hx : Function.Injective x)
    (hc : ∀ i, Close (D + (grp W).extend R S (x i)))
    (ev : ∀ i, ∃ v : S →ₐ[R] R, (grp W).mapPts v D = -x i)
    (ht : ∀ i, n • x i = 0) :
    ∏ i, t (D + (grp W).extend R S (x i)) ∣ t (n • D) := by
  classical
  choose v hv using ev
  let r (i) := t (D + (grp W).extend R S (x i))
  have ne {i j} (h : j ≠ i) : v j (r i) ≠ 0 := by
    intro h0
    have he : (grp W).mapPts (v j) (D + (grp W).extend R S (x i)) = 0 := by
      have hmap := Tight.map (hc i) (v j).toRingHom (map_triangle W (v j).comp_algebraMap)
      exact hmap.1.zero (hmap.2.trans h0)
    rw [map_add, hv, GS.mapPts_extend, GS.extend_self, neg_add_eq_zero] at he
    exact h (hx he)
  suffices ∀ s : Finset I, ∀ u, (∀ i ∈ s, v i u = 0) → ∏ i ∈ s, r i ∣ u by
    exact this _ _ (fun i _ ↦ by rw [t_map hn, map_nsmul, hv, smul_neg, ht, neg_zero, t_zero])
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro u hu
    obtain ⟨a, ha⟩ := principal D univ _ (hc i) _ (hv i) _ (hu i (Finset.mem_insert_self ..))
    rw [Finset.prod_insert hi, ha]
    refine mul_dvd_mul_left (r i) (ih a fun j hj ↦ ?_)
    exact (mul_eq_zero.mp
      (((map_mul (v j) (r i) a).symm.trans (congrArg (v j) ha.symm)).trans
        (hu j (Finset.mem_insert_of_mem hj)))).resolve_left (ne (ne_of_mem_of_not_mem hj hi))

open TrivSqZeroExt
private lemma tangent (W : WeierstrassCurve R) [W.IsElliptic] :
    ∃ E : (grp W).pts R[ε], (grp W).mapPts (fstHom R R R) E = 0 ∧
      t E = ε ∧ ∀ n : ℕ, (t (n • E)).snd = n := by
  let E : (grp W).pts R[ε] := Point.near ε 0 (by simp [pow_succ])
  have h : (grp W).mapPts (fstHom R R R) E = 0 := by
    exact (Point.map_near _ (map_triangle W (fstHom R R R).comp_algebraMap) ..).trans
      ((Point.near_zero _).trans Point.zero_eq_origin.symm)
  refine ⟨E, h, Param.eq ⟨_, _, rfl⟩, fun n ↦ ?_⟩
  let x : (grp W).Lie := ⟨E,h⟩
  let j : R[ε] →ₐ[R] R[ε] := { DualNum.scale (n : R) with
    commutes' := RingHom.congr_fun (DualNum.scale_comp_algebraMap _) }
  let v : (grp W).Lie →+ (grp W).pts R[ε] := ⟨⟨GS.Lie.val, rfl⟩, fun _ _ ↦ rfl⟩
  have he : n • E = (grp W).mapPts j E := by
    change n • v x = _
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul R]
    exact GS.Lie.smul_val (n : R) x
  have ht : t ((grp W).mapPts j E) = DualNum.scale (n : R) ε :=
    Param.eq ⟨_, _, Point.map_near _ (map_triangle W j.comp_algebraMap) ..⟩
  rw [he, ht, DualNum.scale_snd]
  exact mul_one _

variable [IsLocalRing T]

private lemma probe (W : WeierstrassCurve R) [W.IsElliptic]
    (T : Type) [CommRing T] [IsLocalRing T] [Algebra R T] :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : IsLocalRing A)
      (D : (grp W).pts A),
    (∀ {B : Type} [CommRing B] [Algebra R B] (i j : A →ₐ[R] B),
      (grp W).mapPts i D = (grp W).mapPts j D → i = j) ∧
    (∀ {B : Type} [CommRing B] [Algebra R B] [IsLocalRing B]
      (g : B →ₐ[R] T) [IsLocalHom g.toRingHom]
      (y : (grp W).pts B), (grp W).mapPts g y = 0 →
        ∃ v : A →ₐ[R] B, (grp W).mapPts v D = y ∧ IsLocalHom v.toRingHom) := by
  let X := space W
  let p := X.support (0 : (grp W).pts T)
  refine ⟨X.stalk p, inferInstance, inferInstance, inferInstance, X.localPt p,
    fun _ _ h ↦ X.localPt_inj' _ h, ?_⟩
  intro B _ _ _ g _ y hy
  have hp : X.support y = p :=
    (Sch.support_map (X := X) g.toRingHom g.comp_algebraMap y).symm.trans
      (congrArg X.support hy)
  obtain ⟨v, e, hv, loc⟩ := Sch.exists_map_localPt_of_eq hp
  exact ⟨{ v with commutes' := RingHom.congr_fun e }, hv, loc⟩

variable [IsLocalRing R] [IsDomain R]

lemma contact_product [IsLocalHom (algebraMap R T)]
    {I : Type} [Fintype I] (x : I → (grp W).pts R) (hx : Function.Injective x)
    (ne : ∀ i, x i ≠ 0)
    (hr : ∀ i, (grp W).extend R T (x i) = 0)
    (n : ℕ) (ht : ∀ i, n • x i = 0) :
    ∏ i, t (x i) ∣ (n : R) := by
  obtain ⟨A, _, _, _, D, univ, specialize⟩ := probe W T
  let y (i : Option I) := i.elim 0 x
  have inj : Function.Injective y := by
    rintro (_|i) (_|j) h
    · rfl
    · exact (ne j h.symm).elim
    · exact (ne i h).elim
    · exact congrArg some (hx h)
  have red (i) : (grp W).extend R T (y i) = 0 := by
    cases i with
    | none => exact map_zero _
    | some i => exact hr _
  let g := Algebra.ofId R T
  have : IsLocalHom g.toRingHom := inferInstanceAs (IsLocalHom (algebraMap R T))
  have ev (i) : ∃ v : A →ₐ[R] R, (grp W).mapPts v D = -y i := by
    have h : (grp W).mapPts g (-y i) = 0 := by
      change (grp W).extend R T _ = _
      rw [map_neg, red, neg_zero]
    exact (specialize g _ h).imp (fun _ ↦ And.left)
  obtain ⟨E, hE, εE, sE⟩ := tangent W
  let b := fstHom R R R
  have : IsLocalHom b.toRingHom := ⟨fun _ ↦ isUnit_iff_isUnit_fst.mpr⟩
  have : IsLocalRing R[ε] := b.toRingHom.domain_isLocalRing
  have : IsLocalHom (g.comp b).toRingHom := RingHom.isLocalHom_comp g.toRingHom b.toRingHom
  change (grp W).mapPts b E = 0 at hE
  obtain ⟨v, hv, loc⟩ := specialize (g.comp b) E (by rw [← GS.mapPts_mapPts, hE, map_zero])
  let w := b.comp v
  let j := g.comp w
  have : IsLocalHom w.toRingHom := RingHom.isLocalHom_comp b.toRingHom v.toRingHom
  have : IsLocalHom j.toRingHom := RingHom.isLocalHom_comp g.toRingHom w.toRingHom
  have hw : (grp W).mapPts w D = 0 := by rw [← GS.mapPts_mapPts, hv, hE]
  have hj : (grp W).mapPts j D = 0 := by rw [← GS.mapPts_mapPts, hw, map_zero]
  have hD := close w hw
  have hn : Close (n • D) := close w (by rw [map_nsmul, hw, smul_zero])
  have hc (i) : Close (D + (grp W).extend R A (y i)) :=
    close j (by rw [map_add, hj, GS.mapPts_extend, red, add_zero])
  have ht' (i) : n • y i = 0 := by
    cases i with
    | none => exact smul_zero _
    | some i => exact ht _
  obtain ⟨a, ha⟩ := principal_many D univ n hn y inj hc ev ht'
  rw [Fintype.prod_option, show y none = 0 from rfl, map_zero, add_zero, mul_assoc] at ha
  let r (i) := t (D + (grp W).extend R A (y (some i)))
  have H := congrArg v ha
  rw [t_map hn, map_nsmul, hv, map_mul, t_map hD, hv, εE] at H
  have e (z : R[ε]) : (ε * z).snd = z.fst := by simp
  have hr' (i) : w (r i) = t (x i) := by
    unfold r
    rw [t_map (hc _), map_add, hw, GS.mapPts_extend, GS.extend_self, zero_add]
    rfl
  refine ⟨w a, ?_⟩
  rw [← sE, H, e]
  change w ((∏ i, r i)*a) = _
  rw [map_mul, map_prod]
  simp only [hr']

variable [IsLocalHom (algebraMap R T)]

omit [IsDomain R] in
lemma behavior {x : (grp W).pts R} (h : (grp W).extend R T x = 0) :
    Close x ∧ algebraMap R T (t x) = 0 := by
  let i := Algebra.ofId R T
  have : IsLocalHom i.toRingHom := inferInstanceAs (IsLocalHom (algebraMap R T))
  change (grp W).mapPts i x = 0 at h
  have hc := close i h
  exact ⟨hc, (t_map hc i).trans (by rw [h, t_zero])⟩

lemma inject {x : (grp W).pts R} (h : (grp W).extend R T x = 0)
    {n : ℕ} (ht : n • x = 0) (hne : (n : T) ≠ 0) : x = 0 := by
  by_contra hx
  have hd := contact_product (fun _ : Unit ↦ x) (fun _ _ _ ↦ rfl) (fun _ ↦ hx)
    (fun _ ↦ h) n (fun _ ↦ ht)
  rw [Fintype.prod_unique] at hd
  have hd' := map_dvd (algebraMap R T) hd
  rw [(behavior h).2, map_natCast, zero_dvd_iff] at hd'
  exact hne hd'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol.Contact
