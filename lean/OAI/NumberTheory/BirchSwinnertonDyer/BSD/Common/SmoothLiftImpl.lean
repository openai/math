module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.TangentBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PiRing

/-!
# Smooth lifting

Implementation of `SmoothLift`.

Key descent trick: given `A → C` square-zero, local lifts over `B → D`,
and `A → B` injective, first get a lift over `P = C ×_D B` by
nilpotent pullback. Now `P → C` is square-zero as well and
`I = ker (A → C)` an ideal of P. To descend our lift from P to A,
we need its reduction mod I to be the prescribed split lift along
`C → P/I`. This can be achieved by adjusting via a tangent vector.
-/

@[expose] public section

noncomputable section


set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSD.Common

variable {R A B C D : Type} [CommRing R] [CommRing A] [CommRing B]
  [CommRing C] [CommRing D]
  {X : Sch R} {f : R →+* A}
  {p : A →+* C}

namespace Sch

section Descent

variable {P : Type} [CommRing P]


variable [Smooth X.scheme.hom]

lemma adjust_sqZero {i : A →+* B} (hi : Function.Surjective i)
    {p : B →+* C} (s : SqZero (p.comp i))
    (x : X.pt f) (y : X.pt (i.comp f))
    (e : X.map p rfl y = X.map (p.comp i) rfl x) :
    ∃ z : X.pt f, X.map i rfl z = y := by
  have s' : SqZero p := by
    refine ⟨fun c => ?_, fun {a b} ha hb => ?_⟩
    · obtain ⟨t,h⟩ := s.surj c
      exact ⟨i t,h⟩
    · obtain ⟨a,rfl⟩ := hi a
      obtain ⟨b,rfl⟩ := hi b
      rw [← map_mul, s.sq ha hb, map_zero]
  let L : RingHom.ker (p.comp i) →ₛₗ[i] RingHom.ker p :=
    { toFun := fun a => ⟨i a,a.property⟩
      map_add' := fun _ _ => Subtype.ext (map_add i _ _)
      map_smul' := fun _ _ => Subtype.ext (map_mul i _ _) }
  have hL : Function.Surjective L := by
    rintro ⟨b,hb⟩
    obtain ⟨a,rfl⟩ := hi b
    exact ⟨⟨a,hb⟩,rfl⟩
  obtain ⟨v,rfl⟩ := (Split.range_realize (x := X.map i rfl x)
    s'.ker_sq s' rfl rfl y).mpr (by rw [X.map_map, e])
  obtain ⟨w,rfl⟩ := X.surjective_split_map i rfl rfl L hL v
  exact ⟨_,Split.map_realize s.ker_sq s'.ker_sq i rfl rfl L (fun _ => rfl) w⟩

lemma lift_of_larger {u : A →+* P} (hinj : Function.Injective u)
    {q : P →+* C} (s : SqZero q)
    (hp : Function.Surjective p) (e : q.comp u = p)
    (x : X.pt (p.comp f)) (y : X.pt (u.comp f))
    (hy : X.map q (congrArg (·.comp f) e) y = x) :
    ∃ z : X.pt f, X.map p rfl z = x := by
  subst p
  -- I is an ideal of P.
  let I : Ideal P :=
    { carrier := {b | q b = 0 ∧ b ∈ u.range}
      zero_mem' := ⟨map_zero _,u.range.zero_mem⟩
      add_mem' := by
        rintro _ _ ⟨h₁,h₂⟩ ⟨k₁,k₂⟩
        exact ⟨by rw [map_add,h₁,k₁,add_zero], u.range.add_mem h₂ k₂⟩
      smul_mem' := by
        rintro a b ⟨h₁,h₂⟩
        refine ⟨by rw [smul_eq_mul, map_mul, h₁, mul_zero], ?_⟩
        obtain ⟨a',ha⟩ := hp (q a)
        have t := s.sq (x := u a' - a) (by rw [map_sub]; exact sub_eq_zero.mpr ha) h₁
        rw [sub_mul, sub_eq_zero] at t
        rw [smul_eq_mul, ← t]
        exact u.range.mul_mem ⟨_,rfl⟩ h₂ }
  let i := Ideal.Quotient.mk I
  let d := Ideal.Quotient.lift I q (fun _ h => h.1)
  let j := (q.comp u).liftOfSurjective hp ⟨i.comp u, fun a h =>
    Ideal.Quotient.eq_zero_iff_mem.mpr ⟨h,_,rfl⟩⟩
  have hj : j.comp (q.comp u) = i.comp u := RingHom.liftOfSurjective_comp ..
  have hj' : j.comp ((q.comp u).comp f) = i.comp (u.comp f) := congrArg (·.comp f) hj
  have hd : d.comp j = .id _ := by
    ext b
    obtain ⟨a,rfl⟩ := hp b
    rw [RingHom.comp_apply, ← RingHom.comp_apply j, hj]
    rfl
  have hi : NilSurj i :=
    ⟨Ideal.Quotient.mk_surjective, fun h =>
      s.nilSurj.nil (Ideal.Quotient.eq_zero_iff_mem.mp h).1⟩
  have sq : SetPullback (q.comp u) u j i := by
    refine ⟨RingHom.congr_fun hj, fun _ e => hinj e, ?_⟩
    intro c b h
    have e : c = q b := (RingHom.congr_fun hd c).symm.trans (congrArg d h)
    obtain ⟨a,rfl⟩ := hp c
    have k : i (b - u a) = 0 := by rw [map_sub, ← h, ← RingHom.comp_apply, hj]; exact sub_self _
    obtain ⟨-,t,ht⟩ := Ideal.Quotient.eq_zero_iff_mem.mp k
    have ht' : u (t+a) = b := by rw [map_add,ht,sub_add_cancel]
    exact ⟨_,(congrArg q ht').trans e.symm,ht'⟩
  obtain ⟨y',hy'⟩ := adjust_sqZero (p := d) hi.surj s y (X.map j hj' x)
    (((X.map_map_eq hd x).trans (X.map_id x)).trans hy.symm)
  obtain ⟨z,hz,-⟩ := (setPullback sq hi (f := f) rfl rfl hj' rfl).lift x y' hy'.symm
  exact ⟨z,hz⟩

lemma lift_via_pullback {i : A →+* B} {j : C →+* D} {r : B →+* D}
    (s : SqZero r) (hi : Function.Injective i)
    (hp : Function.Surjective p) (e : r.comp i = j.comp p)
    (x : X.pt (p.comp f)) (z : X.pt (i.comp f))
    (hz : X.map r (congrArg (·.comp f) e) z = X.map j rfl x) :
    ∃ y : X.pt f, X.map p rfl y = x := by
  -- First lift to the pullback.
  let P := RingHom.eqLocus (j.comp (RingHom.fst C B)) (r.comp (RingHom.snd C B))
  let q := (RingHom.fst C B).comp P.subtype
  let v := (RingHom.snd C B).comp P.subtype
  have sq : SetPullback q v j r :=
    ⟨fun a => a.property, fun h k => Subtype.ext (Prod.ext h k),
      fun a b h => ⟨⟨(a,b),h⟩,rfl,rfl⟩⟩
  have s' : SqZero q := by
    refine ⟨(sq.nilSurj s.nilSurj).surj, ?_⟩
    intro a b ha hb
    apply sq.ext
    · rw [map_mul,ha,zero_mul,map_zero]
    · rw [map_mul,map_zero]
      exact s.sq (by rw [← sq.comm,ha,map_zero]) (by rw [← sq.comm,hb,map_zero])
  let u := (p.prod i).codRestrict P (RingHom.congr_fun e.symm)
  obtain ⟨y,hy,-⟩ := (setPullback sq s.nilSurj (f := u.comp f) rfl rfl rfl _).lift x z hz.symm
  exact lift_of_larger (u := u) (fun _ _ h => hi (congrArg v h)) s' hp rfl x y hy

end Descent

end Sch

open BasicLoc

variable {I : Type}

lemma BasicCover.finite {s : I → A} (h : BasicCover s) :
    ∃ t : Finset I, BasicCover fun i : t => s i := by
  let U (i : I) : Set (PrimeSpectrum A) := PrimeSpectrum.basicOpen (s i)
  have hc : Set.univ ⊆ ⋃ i, U i := by
    intro x _
    rw [Set.mem_iUnion]
    exact h x
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U
    (fun i => (PrimeSpectrum.basicOpen (s i)).isOpen) hc
  refine ⟨t, fun x => ?_⟩
  have hx := ht (Set.mem_univ x)
  rw [Set.mem_iUnion₂] at hx
  obtain ⟨i,hi,hx⟩ := hx
  exact ⟨⟨i,hi⟩,hx⟩

lemma BasicCover.injective {s : I → A} (h : BasicCover s) :
    Function.Injective (RingHom.pi fun i => loc (s i)) := by
  intro x y e
  exact congrFun (Sch.ext_loc (X := Sch.affineSpace A Unit) (f := .id A) h
    (x := fun _ => x) (y := fun _ => y) (fun i => funext fun _ => congrFun e i)) ()

namespace Sch

variable [Smooth X.scheme.hom]

set_option backward.isDefEq.respectTransparency false in
lemma lift_via_cover [Finite I] {s : I → A} (hs : BasicCover s)
    (h : SqZero p) (x : X.pt (p.comp f))
    (y : ∀ k, X.pt ((loc (s k)).comp f))
    (hy : ∀ k, X.map _ (mapBase_loc (p := p) rfl rfl) (y k) = X.atLoc _ x) :
    ∃ z : X.pt f, X.map p rfl z = x := by
  let i := RingHom.pi fun k => loc (s k)
  let j := RingHom.pi fun k => loc (p (s k))
  let r := RingHom.pi fun k => (BasicLoc.map (s := s k) p rfl).comp (Pi.evalRingHom _ k)
  have hr : SqZero r := by
    refine ⟨?_, fun {a b} ha hb => funext fun k =>
      (h.locMap (s := s k) rfl).sq (x := a k) (y := b k) (congrFun ha k) (congrFun hb k)⟩
    intro a
    choose b hb using fun k => (h.locMap rfl).surj (a k)
    exact ⟨b,funext hb⟩
  have e : r.comp i = j.comp p :=
    RingHom.ext fun _ => funext fun k => BasicLoc.map_loc (s := s k) (p := p) rfl _
  obtain ⟨z,hz⟩ := (X.ptPi_bijective _).2 y
  apply lift_via_pullback hr hs.injective h.surj e x z
  apply (X.ptPi_bijective (fun k => (loc (p (s k))).comp (p.comp f))).1
  funext k
  dsimp only at hz ⊢
  rw [X.map_map, X.map_map]
  have hk := hy k
  rw [← hz, X.map_map] at hk
  exact hk

lemma lift_sq (h : SqZero p) (x : X.pt (p.comp f)) :
    ∃ z : X.pt f, X.map p rfl z = x := by
  choose s hs y hy using exists_local_lift_sq (f := f) h rfl x
  have cov : BasicCover s := fun m => ⟨m,hs m⟩
  obtain ⟨t,ht⟩ := cov.finite
  exact lift_via_cover ht h x (fun j => y j.val) (fun j => hy j.val)

lemma lift_nil (hp : Function.Surjective p) (h : IsNilpotent (RingHom.ker p))
    (x : X.pt (p.comp f)) : ∃ z : X.pt f, X.map p rfl z = x := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strong_induction_on generalizing C with
  | h n ih =>
    let I := RingHom.ker p
    by_cases hn' : n ≤ 2
    · have hz : I^2 = ⊥ := le_bot_iff.mp ((Ideal.pow_le_pow_right hn').trans hn.le)
      apply lift_sq ⟨hp,?_⟩ x
      intro a b ha hb
      rw [← Ideal.mem_bot, ← hz, pow_two]
      exact Ideal.mul_mem_mul ha hb
    let i := Ideal.Quotient.mk (I^2)
    let j := Ideal.Quotient.lift (I^2) p (fun _ e => show _ ∈ I from Ideal.pow_le_self (by decide) e)
    have hj : SqZero j := by
      refine ⟨fun c => by obtain ⟨a,h⟩ := hp c; exact ⟨i a,h⟩, ?_⟩
      intro a b ha hb
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_two]
      exact Ideal.mul_mem_mul ha hb
    obtain ⟨y,hy⟩ := lift_sq hj (f := i.comp f) x
    obtain ⟨z,hz⟩ := ih (n-1) (by omega) Ideal.Quotient.mk_surjective y (by
      rw [Ideal.mk_ker, ← pow_mul]
      exact le_bot_iff.mp ((Ideal.pow_le_pow_right (by omega : n ≤ 2 * (n-1))).trans hn.le))
    refine ⟨z,?_⟩
    rw [← hz, X.map_map] at hy
    exact hy

end Sch


namespace Arch.Impl

lemma smoothLiftSection {B C : CommRingCat.{0}} (i : B ⟶ C)
    (hi : Function.Surjective i.hom)
    (hn : IsNilpotent (RingHom.ker i.hom))
    {X : Scheme.{0}} (p : X ⟶ Spec B) [Smooth p]
    (x : Spec C ⟶ X) (h : x ≫ p = Spec.map i) :
    ∃ z : Spec B ⟶ X, Spec.map i ≫ z = x ∧ z ≫ p = 𝟙 _ := by
  obtain ⟨Y,e,he⟩ := Sch.exists_with_scheme (R := B) X p
  have : Smooth Y.scheme.hom := by rw [← he]; infer_instance
  obtain ⟨y,hy⟩ := Sch.exists_probe_of_over (X := Y) (f := i.hom) (x ≫ e.inv)
    (by rw [← he, Category.assoc, e.inv_hom_id_assoc]; exact h)
  obtain ⟨z,hz⟩ := Sch.lift_nil hi hn (f := .id B) y
  refine ⟨Y.probe z ≫ e.hom, ?_, ?_⟩
  · change spMap i.hom ≫ _ = _
    rw [← Category.assoc, ← Sch.probe_map i.hom rfl, hz, hy,
      Category.assoc, e.inv_hom_id, Category.comp_id]
  · rw [Category.assoc, he, Sch.probe_over, spMap_id]

end Arch.Impl
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
