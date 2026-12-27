module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent.Linear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Column.Rim

/-!
# Unit matching, rigidity and recognition
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent

open Hub Cyc Filter Topology

variable {p : Nat.Primes} {H K : Level p} {m d n : ℕ} {C D : Column p}
  {σ τ : J p}

variable {x x' : C.F} {y y' : D.F}

/-- Local unit match at station pair. -/
def Bond (A : Station C H m) (B : Station D H m) (x : C.F) (y : D.F) :=
  ∃ σ ∈ H, A.χ σ = x ∧ B.χ σ = y

namespace Bond
variable {A : Station C H m} {B : Station D H m}

lemma one : Bond A B 1 1 := ⟨1,one_mem H,A.one,B.one⟩

lemma mul (h : Bond A B x y) (h' : Bond A B x' y') : Bond A B (x*x') (y*y') := by
  obtain ⟨σ,hσ,rfl,rfl⟩ := h
  obtain ⟨τ,hτ,rfl,rfl⟩ := h'
  exact ⟨_,mul_mem hσ hτ,A.mul hσ hτ,B.mul hσ hτ⟩

lemma prod {ι : Type} {f : ι → C.F} {g : ι → D.F} (s : Finset ι)
    (h : ∀ i, Bond A B (f i) (g i)) :
    Bond A B (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.prod_empty]; exact one
  | cons i _ _ ih => simpa using (h i).mul ih

lemma ramified (h : Bond A B x y) (le : K ≤ H)
    (A' : Station C K m) (B' : Station D K m) :
    Bond A' B' x y := by
  obtain ⟨σ,hσ,rfl,rfl⟩ := h
  obtain ⟨r,v,e,hr,hv,dist,he⟩ := tiles H K _ (rel_pos ..) rfl hσ
  rw [A.ramified A' le hσ r v e hr hv dist he, B.ramified B' le hσ r v e hr hv dist he]
  exact prod _ fun i => ⟨_,hv i,rfl,rfl⟩

lemma refine [IsSepClosed C.F] [IsSepClosed D.F] (h : Bond A B x y)
    (le : K ≤ H) (dvd : m ∣ n)
    (A' : Station C K n) (B' : Station D K n) :
    Bond A' B' x y := by
  obtain ⟨a,ha⟩ := A.raised A'.pos dvd (A'.central.mono le)
  obtain ⟨b,hb⟩ := B.raised B'.pos dvd (B'.central.mono le)
  apply ramified (A := a) (B := b) _ le
  obtain ⟨σ,hσ,rfl,rfl⟩ := h
  obtain ⟨c,he⟩ := dvd
  rw [A.unramified a ha c he hσ, B.unramified b hb c he hσ]
  exact prod _ fun i => ⟨_,(A.round _).mem.mpr hσ,rfl,rfl⟩

end Bond

/-- Global unit correspondence. -/
def Align (C D : Column p) (x : C.F) (y : D.F) :=
  ∃ (H : Level p) (m : ℕ) (A : Station C H m) (B : Station D H m), Bond A B x y

namespace Align

lemma smul (h : Align C D x y) (j : J p) : Align C D (j • x) (j • y) := by
  obtain ⟨H,m,A,B,σ,hσ,rfl,rfl⟩ := h
  exact ⟨_,_,A,B,_,(A.round _).mem.mpr hσ,A.χ_act j hσ,B.χ_act j hσ⟩

lemma apply_S (h : Align C D x y) : Align C D (C.S x) (D.S y) := by
  obtain ⟨H,m,A,B,σ,hσ,rfl,rfl⟩ := h
  exact ⟨_,_,A,B,_,(A.round _).mem.mpr hσ,A.χ_S hσ,B.χ_S hσ⟩

lemma swap : Align C D x y ↔ Align D C y x := by
  constructor <;> rintro ⟨H,m,A,B,σ,hσ,hx,hy⟩ <;> exact ⟨_,_,B,A,_,hσ,hy,hx⟩

lemma total (A : Station C H m) (B : Station D H m)
    (hx : x ∈ C.fixed H m) (xn : ‖x‖ = 1) :
    ∃ y ∈ D.fixed H m, Align C D x y := by
  obtain ⟨σ,hσ,rfl⟩ := A.surjective hx xn
  exact ⟨_,B.mem hσ,_,_,A,B,_,hσ,rfl,rfl⟩

lemma club (A : Station C H m) (B : Station D H m) :
    Club (Align C D) (C.fixed H m) (D.fixed H m) := by
  refine ⟨D.compact B.pos H, fun x hx h => total A B hx ?_⟩
  simpa using norm_absorb (x := x) (y := 1) (by simpa)

variable [IsSepClosed C.F] [IsSepClosed D.F]

lemma pair (h : Align C D x y) (h' : Align C D x' y') :
    ∃ (H : Level p) (m : ℕ) (A : Station C H m) (B : Station D H m),
      Bond A B x y ∧ Bond A B x' y' := by
  obtain ⟨H,m,A,B,h⟩ := h
  obtain ⟨K,n,E,F,h'⟩ := h'
  obtain ⟨L,le,r⟩ := exists_round (H ⊓ K)
  obtain ⟨d,⟨⟨⟨a⟩,⟨b⟩⟩,hm⟩,hn⟩ :=
    ((((Station.often C r).and (Station.often D r)).and (eventually_dvd A.pos)).and
      (eventually_dvd E.pos)).exists
  exact ⟨_,_,a,b,h.refine (le.trans inf_le_left) hm a b,
    h'.refine (le.trans inf_le_right) hn a b⟩

lemma mul (h : Align C D x y) (h' : Align C D x' y') :
    Align C D (x*x') (y*y') := by
  obtain ⟨_,_,_,_,a,b⟩ := pair h h'
  exact ⟨_,_,_,_,a.mul b⟩

lemma isometric (hc : C.Match D) (h : Align C D x y) (h' : Align C D x' y') :
    ‖x-x'‖ = ‖y-y'‖ := by
  obtain ⟨_,_,A,B,⟨σ,hσ,rfl,rfl⟩,τ,hτ,rfl,rfl⟩ := pair h h'
  rw [A.dist_cyclic hτ hσ, B.dist_cyclic hτ hσ]
  exact A.same_size B hc (mul_mem (inv_mem hτ) hσ)

lemma levels (x : C.F) (y : D.F) :
    ∃ (H : Level p) (m : ℕ), Nonempty (Station C H m) ∧ Nonempty (Station D H m) ∧
      x ∈ C.fixed H m ∧ y ∈ D.fixed H m := by
  obtain ⟨H,hx⟩ := C.smooth x
  obtain ⟨K,hy⟩ := D.smooth y
  obtain ⟨L,le,r⟩ := exists_round (H ⊓ K)
  refine ⟨L, ((Station.often C r).and ((Station.often D r).and ?_)).exists⟩
  exact (C.eventually_mem_fixed (C.layer_anti (le.trans inf_le_left) hx)).and
    (D.eventually_mem_fixed (D.layer_anti (le.trans inf_le_right) hy))

lemma units : (∃ y, Align C D x y) ↔ ‖x‖ = 1 := by
  constructor
  · rintro ⟨_,_,_,A,_,_,hσ,rfl,_⟩; exact A.norm hσ
  intro xn
  obtain ⟨_,_,⟨A⟩,⟨B⟩,hx,-⟩ := levels x (0 : D.F)
  obtain ⟨_,_,h⟩ := total A B hx xn
  exact ⟨_,h⟩

lemma one : Align C D 1 1 := by
  obtain ⟨_,_,⟨A⟩,⟨B⟩,-⟩ := levels (0 : C.F) (0 : D.F)
  exact ⟨_,_,A,B,Bond.one⟩

end Align

/-- Small scale unit of length for zooming at 1. -/
lemma scale (C : Column p) :
    ∃ w ∈ C.fixed ⊤ 1, w ≠ 0 ∧ ‖w‖ < 1 := by
  obtain ⟨t,ht,rt⟩ := C.parameter ⊤
  obtain ⟨m,pos,e⟩ := C.periodic t
  have tn : t ≠ 0 := norm_pos_iff.mp (rt.symm ▸ ρ_pos _)
  let f (i : ℕ) := (C.S ^ i) t
  let w := ∏ i ∈ Finset.range m, f i
  have h : ‖w‖ = ρ (⊤ : Level p) ^ m := by
    simp only [w, f, norm_prod, C.norm_S_pow, rt, Finset.prod_const, Finset.card_range]
  refine ⟨w, C.mem_fixed.mpr ⟨?_, ?_⟩, norm_pos_iff.mp (h.symm ▸ pow_pos (ρ_pos _) _),
    h.trans_lt (pow_lt_one₀ (ρ_pos _).le (ρ_lt_one _) pos.ne')⟩
  · exact prod_mem fun _ _ => C.S_pow_mem_layer (stable_of_closed (H := ⊤) (fun _ _ => trivial)) ht
  rw [pow_one]
  apply mul_right_cancel₀ tn
  have step i : C.S (f i) = f (i+1) := by unfold f; rw [pow_succ', RingAut.mul_apply]
  calc
    _ = ∏ i ∈ Finset.range (m+1), f i := by
      unfold w
      rw [Finset.prod_range_succ', map_prod]
      simp_rw [step]
      rfl
    _ = _ := by rw [Finset.prod_range_succ, show f m = t from e]

lemma continuous_normed {F : Type} [NormedField F] (f : F →+* F) (h : ∀ x, ‖f x‖ = ‖x‖) :
    Continuous f :=
  (isometry_iff_dist_eq.mpr (fun x y => by rw [dist_eq_norm, dist_eq_norm, ← map_sub, h])).continuous

theorem additive [IsSepClosed C.F] [IsSepClosed D.F] (h : C.Match D) :
    ∃ f : C.F ≃+ D.F,
      f 1 = 1 ∧ (∀ x, ‖f x‖ = ‖x‖) ∧
      (∀ j : J p, ∀ x, f (j • x) = j • f x) ∧
      ∀ x, f (C.S x) = D.S (f x) := by
  obtain ⟨w,hw,wn,ws⟩ := scale C
  have clubs : ∀ x y, ∃ (M : Subfield C.F) (N : Subfield D.F),
      x ∈ M ∧ w ∈ M ∧ y ∈ N ∧ Club (Align C D) M N ∧ Club (Function.swap (Align C D)) N M := by
    intro x y
    obtain ⟨H,m,⟨A⟩,⟨B⟩,hx,hy⟩ := Align.levels x y
    refine ⟨_,_,hx,C.fixed_mono (one_dvd m) (C.fixed_anti le_top hw),hy,Align.club A B,?_⟩
    rw [show Function.swap (Align C D) = Align D C from funext fun _ => funext fun _ => propext Align.swap]
    exact Align.club B A
  obtain ⟨f,h1,hn,he⟩ := linearize (Align C D) w wn ws Align.one Align.mul (Align.isometric h) clubs
  refine ⟨f,h1,hn, fun j => ?_, ?_⟩
  · exact he (act C j) (act D j)
      (continuous_normed _ (C.norm_act j)) (continuous_normed _ (D.norm_act j))
      (hw.1 j trivial) (fun hx => hx.smul j)
  · have hw' := (C.mem_fixed.mp hw).2
    rw [pow_one] at hw'
    exact he C.S.toRingHom D.S.toRingHom
      (continuous_normed _ C.norm_S) (continuous_normed _ D.norm_S) hw' Align.apply_S

/-! ### Rigidity -/

theorem rigid (h : C.Closed) (T : C.F →+ C.F)
    (lip : ∃ r : ℝ, ∀ y, ‖T y‖ ≤ r * ‖y‖)
    (he : ∃ H : Level p, ∀ j ∈ H, ∀ y, j • T y = T (j • y))
    (x : C.F) : T x = T 1 * x := by
  obtain ⟨r,hr⟩ := lip
  obtain ⟨H,he⟩ := he
  obtain ⟨K,hx⟩ := C.smooth x
  obtain ⟨t,ht,rt⟩ := C.parameter (H ⊓ K)
  let σ (g : ↥(H ⊓ K)) := act C g
  apply rigid_additive p (C.layer (H ⊓ K)) σ T _ _ t ht
    (rt.trans_lt (ρ_lt_one _)) (rt.symm ▸ ρ_pos _)
    (fun y hy hn => rt.symm ▸ C.le_radius hy hn)
    h r hr (C.layer_anti inf_le_right hx)
  · exact fun y => ⟨fun h g => h _ g.prop, fun h j hj => h ⟨j,hj⟩⟩
  · exact fun g => he _ g.prop.1

section
variable (h : C.Closed) (P : C.F ≃+ D.F)
  (one : P 1 = 1) (normed : ∀ x, ‖P x‖ = ‖x‖)
  (equiv : ∀ j : J p, ∀ x, P (j • x) = j • P x)

include h one normed equiv

lemma multiplicative (x y : C.F) : P (x*y) = P x * P y := by
  let T : C.F →+ C.F :=
    { toFun := fun z => P.symm (P x * P z)
      map_zero' := by simp
      map_add' := by simp [mul_add] }
  have eq z : P (T z) = P x * P z := P.apply_symm_apply _
  have init : T 1 = x := P.injective (by rw [eq, one, mul_one])
  have lip z : ‖T z‖ ≤ ‖x‖ * ‖z‖ := by
    rw [← normed, eq, norm_mul, normed, normed]
  obtain ⟨H,hx⟩ := C.smooth x
  rw [← eq, rigid h T ⟨‖x‖,lip⟩, init]
  refine ⟨H,fun j hj z => P.injective ?_⟩
  rw [equiv, eq, eq, smul_mul', ← equiv, ← equiv, hx _ hj]

lemma unique_map (g : C.F →+* D.F) (gn : ∀ x, ‖g x‖ = ‖x‖)
    (ge : ∀ j : J p, ∀ x, g (j • x) = j • g x)
    (x) : g x = P x := by
  let T := P.symm.toAddMonoidHom.comp g.toAddMonoidHom
  have eq z : P (T z) = g z := P.apply_symm_apply _
  have init : T 1 = 1 := P.injective (by rw [eq, one, map_one])
  have lip z : ‖T z‖ ≤ 1 * ‖z‖ := by rw [← normed, eq, gn, one_mul]
  rw [← eq, rigid h T ⟨1,lip⟩, init, one_mul]
  exact ⟨⊤, fun j _ z => P.injective (by rw [equiv, eq, eq, ge])⟩

end

/-- The recovered field isomorphism actually induces the unit match. -/
lemma induced (f : C.F ≃+* D.F) (hn : ∀ x, ‖f x‖ = ‖x‖)
    (he : ∀ j : J p, ∀ x, f (j • x) = j • f x)
    (hs : ∀ x, f (C.S x) = D.S (f x)) (h : Align C D x y) :
    y = f x := by
  obtain ⟨H,m,A,B,σ,hσ,rfl,rfl⟩ := h
  refine A.transport B f.toRingHom hn ?_ hσ hσ (fun x => (he σ x).symm)
  change f A.t ∈ D.fixed H m
  have it k : f ((C.S ^ k) A.t) = (D.S ^ k) (f A.t) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', RingAut.mul_apply, hs, ih]; rfl
  exact D.mem_fixed.mpr ⟨fun j hj => by rw [← he, A.here.1 _ hj],
    (it m).symm.trans (congrArg f A.here.2)⟩

/-- Recovering the field from ramification breaks (given the action of S). -/
theorem recover (h : C.Closed) (h' : C.Match D) :
    ∃ f : C.F ≃+* D.F,
      (∀ x, ‖f x‖ = ‖x‖) ∧
      (∀ j : J p, ∀ x, f (j • x) = j • f x) ∧
      (∀ x, f (C.S x) = D.S (f x)) ∧
      ∀ g : C.F →+* D.F,
        (∀ x, ‖g x‖ = ‖x‖) →
        (∀ j : J p, ∀ x, g (j • x) = j • g x) →
        ∀ x, g x = f x := by
  have : IsSepClosed C.F := h.isSepClosed
  have : IsSepClosed D.F := (h.transfer h').isSepClosed
  obtain ⟨P,h1,hn,he,hs⟩ := additive h'
  let f : C.F ≃+* D.F := { P with map_mul' := multiplicative h P h1 hn he }
  exact ⟨f, hn, he, hs, unique_map h P h1 hn he⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent
