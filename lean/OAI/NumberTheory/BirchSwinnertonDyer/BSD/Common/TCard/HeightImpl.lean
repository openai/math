module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TCard.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionScheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArchDual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TCard.Kernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TCard.Mark
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SquareLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent

/-!
# Transverse family argument
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TCard

variable {R S : Type} [CommRing R] [CommRing S]
variable {k : Type} [Field k]

open CategoryTheory

/-- fpqc kernel criterion. -/
private lemma factor {G H L : GS R} (u : G ⟶ H) (v : G ⟶ L)
    (hu : GS.FpqcEpi u)
    (hh : ∀ {S : Type} [CommRing S] (a : R →+* S) (p : G.pt a),
      u.app a p = 0 ↔ v.app a p = 0) :
    ∃ g : H ⟶ L, u ≫ g = v ∧
      ∀ {S : Type} [CommRing S] (a : R →+* S), Function.Injective (g.app a) := by
  have hh' {S : Type} [CommRing S] (a : R →+* S) (p p' : G.pt a) :
      u.app a p = u.app a p' ↔ v.app a p = v.app a p' := by
    simpa only [map_sub,sub_eq_zero] using hh a (p-p')
  obtain ⟨g,rfl⟩ := GS.FpqcEpi.desc hu v (fun _ _ _ => (hh' ..).mp)
  refine ⟨g,rfl,?_⟩
  intro S _ a x y e
  obtain ⟨T,_,j,hj,p,p',hp,hp'⟩ := Sch.FpqcEpi.pair hu x y
  apply H.map_injective_ff hj rfl
  change u.app _ p = H.map j rfl x at hp
  change u.app _ p' = H.map j rfl y at hp'
  rw [← hp,← hp', hh',GS.comp_app,GS.comp_app,hp,hp',g.naturality,g.naturality,e]

variable (q : Nat.Primes)
local instance qFactImpl : Fact q.val.Prime := ⟨q.prop⟩

variable [CharP k q.val]

private def power (i : k →+* R) : R →+* R where
  toFun x := x ^ (q.val ^ 4)
  map_one' := one_pow _
  map_mul' _ _ := mul_pow ..
  map_zero' := zero_pow (pow_ne_zero _ q.2.ne_zero)
  map_add' x y := by
    nontriviality R
    have : CharP R q.val := (i.charP_iff_charP q.val).mp inferInstance
    exact map_add (iterateFrobenius R q 4) x y

variable {s : TCard}

private lemma power_compat {a b : s.B →+* k}
    (hab : (iterateFrobenius k q 4).comp a = b)
    (i : k →+* R) :
    (power q i).comp (i.comp a) = i.comp b := by
  subst b; ext x; exact (map_pow i (a x) _).symm

private def fMap {a b : s.B →+* k} (hab : (iterateFrobenius k q 4).comp a = b) :
    s.E.bc a ⟶ s.E.bc b where
  app i := s.E.map _ (power_compat q hab i)
  naturality := by
    intro R S _ _ i i' j e p
    subst i'
    change s.E.map _ (power_compat q hab (j.comp i)) (s.E.map j rfl p) =
      s.E.map j rfl (s.E.map _ (power_compat q hab i) p)
    erw [GS.map_map,GS.map_map]
    apply GS.map_congr
    ext; simp [power]

variable [IsAlgClosed k]

private lemma frob_aux
    (a b : (atPrime q).B →+* k) (hab : (iterateFrobenius k q 4).comp a = b)
    (h : Subsingleton (((atPrime q).E.tors q).pt a)) :
    ∃ e : a = b, ∀ x,
      (atPrime q).E.map (iterateFrobenius k q 4) (hab.trans e.symm) x = mult q • x := by
  let s := atPrime q
  let A := s.E.bc a
  let n := q.val ^ 2
  have hn : 0 < n := pow_pos q.2.pos _
  have : A.IsAV := (s.abDim.bc a).isAV
  let u := mult q • 𝟙 A
  have signs : mult q = n ∨ mult q = -(n : ℤ) := by simpa [n] using mult_eq q
  have hu : GS.FpqcEpi u := by
    have ff : GS.FpqcEpi (n • 𝟙 A) :=
      ((GS.IsAV.finiteHeight A).finiteIsogeny hn).exact.fpqcEpi
    unfold u
    rcases signs with e|e
    · simpa [e]
    · apply GS.FpqcEpi.of_comp (u := -𝟙 A)
      simpa [e]
  have ht : Subsingleton ((A.tors n).pt (.id k)) := by
    have one (p : A.pt (.id k)) (hp : q.val • p = 0) : p = 0 :=
      congrArg Subtype.val (h.elim ⟨p,hp⟩ 0)
    have zero (x : (A.tors n).pt (.id k)) : x = 0 := by
      have hj : n • x.val = 0 := x.property
      rw (occs := .pos [1]) [show n = _ from pow_two _] at hj
      rw [mul_smul] at hj
      exact Subtype.ext (one _ (one _ hj))
    exact ⟨fun x y => (zero x).trans (zero y).symm⟩
  obtain ⟨g,hg,inj⟩ := factor u (fMap q hab) hu (by
    intro R _ i p
    unfold u; rw [GS.zsmul_app,GS.id_app]
    trans n • p = 0
    · rcases signs with h|h <;> simp [h]
    let V := (s.W s.T).map a
    have : Subsingleton (((Cubic.grp V).tors n).pt (.id k)) := ht
    refine (tors_iff_frob V hn p (power q i)
      (fun x => by rw [show n^2 = q.val ^ 4 by unfold n; ring]; rfl)).trans ?_
    have z {c} (e : (power q i).comp (i.comp a) = c) :
        s.E.map (power q i) (f := i.comp a) rfl p = 0 ↔
        s.E.map (power q i) e p = 0 := by subst c; rfl
    exact z (power_compat q hab i))
  have app (x : s.E.pt a) : g.app (.id k) (mult q • x) =
      s.E.map (iterateFrobenius k q 4) hab x := by
    have e := GS.comp_app u g (.id k) x
    rw [hg] at e; dsimp only [u] at e; rw [GS.zsmul_app] at e
    exact e.symm
  have sm : mult q • s.mark a = s.mark a := by
    obtain ⟨c,hc⟩ := dvd_mult_sub q
    rw [sub_eq_iff_eq_add.mp hc,mul_comm _ c,add_smul,mul_smul]
    simp [s, tors_mark]
  have fix := app (s.mark a)
  rw [sm,map_mark] at fix
  obtain rfl := s.rigid g inj fix
  exact ⟨rfl,fun x => (app x).symm.trans (s.rigid_field g inj fix _)⟩

lemma ss_frob_impl (a : (atPrime q).B →+* k)
    (h : Subsingleton (((atPrime q).E.tors q).pt a)) :
    ∃ eq : (iterateFrobenius k q 4).comp a = a,
      ∀ x, (atPrime q).E.map (iterateFrobenius k q 4) eq x = mult q • x :=
  let ⟨e,g⟩ := frob_aux q a _ rfl h
  ⟨e.symm,g⟩

private lemma triv_sq {ε : R} (sq : ε ^ 2 = 0)
    [IsLocalRing R] (K : GS R)
    (h : ∀ {S : Type} [CommRing S] (i : R →+* S), i ε = 0 → Subsingleton (K.pt i))
    (i : R →+* S) : Subsingleton (K.pt i) := by
  obtain ⟨c,hc⟩ := K.space.exists_affChart_contains (0 : K.pt (.id R))
  let I {T : Type} [CommRing T] (j : R →+* T) := Ideal.span {j ε}
  have quot {T : Type} [CommRing T] (j : R →+* T) :
      Subsingleton (K.pt ((Ideal.Quotient.mk (I j)).comp j)) :=
    h _ (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
  have z (x : K.pt i) : c.contains x := by
    have hh : (I i)^2 = ⊥ := by
      simp [I, Ideal.span_singleton_pow, ← map_pow, sq]
    apply c.contains_of_nilSurj (SqZero.quotient _ hh).nilSurj rfl
    rw [show K.space.map _ _ x = (0 : K.pt _) from (quot i).elim _ _]
    exact c.contains_zero hc _
  have aux (b : c.S) : ∃ r y, b = c.a r + c.a ε * y := by
    let u := Ideal.Quotient.mk (I c.a)
    have ha : ((u.comp c.a).comp (c.lift hc)).comp c.a = u.comp c.a := by
      rw [RingHom.comp_assoc,c.lift_a,RingHom.comp_id]
    have e := c.map_inj (hi := ha) (hj := rfl) ((quot _).elim _ _)
    have d : b - c.a (c.lift hc b) ∈ I c.a := Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [map_sub]; exact sub_eq_zero.mpr (DFunLike.congr_fun e.symm b))
    obtain ⟨y,g⟩ := Ideal.mem_span_singleton.mp d
    exact ⟨_,y,sub_eq_iff_eq_add'.mp g⟩
  have sur : Function.Surjective c.a := by
    intro b
    obtain ⟨r,y,e⟩ := aux b
    obtain ⟨w,t,g⟩ := aux y
    refine ⟨r + ε*w, ?_⟩
    rw [e,g,map_add,map_mul,mul_add,← mul_assoc (c.a ε) (c.a ε),←pow_two,
      ← map_pow,sq,map_zero,zero_mul,add_zero]
  refine ⟨fun x y => c.eq_of_coord_eq (z x) (z y) ?_⟩
  rintro b; obtain ⟨r,rfl⟩ := sur b
  rw [c.coord_const (z x),c.coord_const (z y)]

private lemma nsmul_square {T : Type} [CommRing T] (G : GS R)
    (n : ℕ) {p : S →+* T} (h : SqZero p) (hn : (n : S) = 0)
    {f : R →+* S} (x y : G.pt f) (e : G.map p rfl x = G.map p rfl y) :
    n • x = n • y := by
  have e' : G.map p rfl (x-y) = G.map p rfl 0 := by simp [e]
  let sq := h.ker_sq
  obtain ⟨v,hv⟩ := (Sch.Split.range_realize (X := G.space) (x := (0 : G.pt f)) sq h rfl rfl (x-y)).mpr e'
  have ez : n • (G.realizeHom f sq v) = 0 := by
    rw [← map_nsmul,← Nat.cast_smul_eq_nsmul S,hn,zero_smul,map_zero]
  apply sub_eq_zero.mp
  rw [← smul_sub,← hv]
  exact congrArg Subtype.val ez

open DualNumber
omit [IsAlgClosed k]
variable (a : s.B →+* DualNumber k)

private def constA : s.B →+* k[ε] :=
  (algebraMap k k[ε]).comp ((DualNum.proj k).comp a)

private def constI (i : k[ε] →+* S) : k →+* S := i.comp (algebraMap k _)

private def test (i : k[ε] →+* S) : s.B →+* S[ε] :=
  (DualNum.map (constI i)).comp a

private def ev (i : k[ε] →+* S) : S[ε] →+* S :=
  (DualNumber.lift ⟨(AlgHom.id S S, i ε), by change i ε * i ε = _; simp [← map_mul],
    fun _ => Commute.all ..⟩).toRingHom

private lemma ev_apply (i : k[ε] →+* S) (x : S[ε]) :
    ev i x = x.fst + x.snd * i ε := rfl

private lemma ev_test (i : k[ε] →+* S) :
    (ev i).comp (test a i) = i.comp a := by
  ext x
  simp [ev_apply,test,constI, ← map_add, ← map_mul]
  congr 1
  ext <;> simp

private def rd (i : k[ε] →+* S) :
    s.E.pt (test a i) →+ s.E.pt (i.comp (constA a)) :=
  s.E.map (DualNum.proj _) rfl

private lemma rd_sur (i : k[ε] →+* S) : Function.Surjective (rd a i) :=
  have sq : SqZero (DualNum.proj S) := SqZero.proj S S
  have := s.abDim.isSmooth
  s.E.surjective_map_nilpotent _ rfl sq.surj ⟨2,sq.ker_sq⟩

private lemma app_ex (i : k[ε] →+* S) :
    ∃ g : s.E.pt (i.comp (constA a)) →+ s.E.pt (i.comp a),
      ∀ x, g (rd a i x) = s.E.map _ (ev_test a i) (q.val • x) := by
  obtain ⟨lift,h⟩ := (rd_sur a i).hasRightInverse
  have hz : (q.val : S[ε]) = 0 := by
    rw [← map_natCast ((algebraMap S S[ε]).comp (constI i)), CharP.cast_eq_zero,map_zero]
  let g x := s.E.map _ (ev_test a i) (q.val • lift x)
  have hg (x) : g (rd a i x) = s.E.map _ (ev_test a i) (q.val • x) :=
    congrArg (s.E.map _ (ev_test a i)) (nsmul_square s.E _ (show SqZero (DualNum.proj S) from .proj _ _) hz _ x (h (rd a i x)))
  exact ⟨{
    toFun := g
    map_zero' := by simpa using hg 0
    map_add' := by
      intro x y
      obtain ⟨x,rfl⟩ := rd_sur a i x
      obtain ⟨y,rfl⟩ := rd_sur a i y
      rw [← map_add,hg,hg,hg,smul_add,map_add]
  }, hg⟩

private def vHom : s.E.bc (constA a) ⟶ s.E.bc a where
  app i := (app_ex q a i).choose
  naturality := by
    intro R S _ _ i i' j e x
    subst i'
    obtain ⟨x,rfl⟩ := rd_sur a i x
    change (app_ex q a (j.comp i)).choose (s.E.map j rfl (rd a i x)) =
      s.E.map j rfl ((app_ex q a i).choose (rd a i x))
    have ed : (DualNum.map j).comp (test a i) = test a (j.comp i) := rfl
    have h : s.E.map j rfl (rd a i x) =
        rd a (j.comp i) (s.E.map (DualNum.map j) ed x) := by
      unfold rd
      rw [GS.map_map,GS.map_map]
      rfl
    rw [h, (app_ex ..).choose_spec, (app_ex ..).choose_spec, ← map_nsmul,
      GS.map_map,GS.map_map]
    apply GS.map_congr
    exact RingHom.ext fun z => by simp [ev_apply]

private lemma v_app (i : k[ε] →+* S) (x) :
    (vHom q a).app i (rd a i x) = s.E.map _ (ev_test a i) (q.val • x) :=
  (app_ex q a i).choose_spec x

private lemma v_zero (i : k[ε] →+* S) (hi : i ε = 0) (x)
    (h : (vHom q a).app i x = 0) : q.val • x = 0 := by
  obtain ⟨y,rfl⟩ := rd_sur a i x
  rw [v_app] at h
  have e : ev i = DualNum.proj S := RingHom.ext fun z => by simp [ev_apply,hi]
  have z {g} (f) (hf : RingHom.comp f (test a i) = g) (h : s.E.map f hf (q.val • y) = 0)
      (he : f = DualNum.proj S) : q.val • rd a i y = 0 := by
    subst g f; rw [←map_nsmul]; exact h
  exact z _ _ h e

private def LiftHyp : Prop :=
  ∀ (S : Type) [CommRing S] [IsLocalRing S] (i : k →+* S),
    Function.Surjective ((s.E.tors q).map (DualNum.proj S)
      (f := (DualNum.map i).comp a) rfl)

private lemma v_kills (h : LiftHyp q a) (i : k[ε] →+* S)
    (x : (s.E.bc (constA a)).pt i) (hx : q.val • x = 0) :
    (vHom q a).app i x = 0 := by
  let X := s.E.bc a
  apply Sch.pt_ext_local (X := X.space)
  intro T _ _ j
  change X.map j rfl _ = X.map j rfl 0
  unfold X; rw [map_zero,← (vHom q a).naturality]
  let y := (s.E.bc (constA a)).map j rfl x
  have hy : q.val • y = 0 := by simp [y, ←map_nsmul,hx]
  obtain ⟨z,hz⟩ := h T (constI (j.comp i)) ⟨y,hy⟩
  have e : rd a (j.comp i) z.val = y := congrArg Subtype.val hz
  have tz : q.val • z.val = 0 := z.property
  rw [show (s.E.bc (constA a)).map j rfl x = _ from e.symm, v_app]
  exact (congrArg (s.E.map _ (ev_test a _)) tz).trans (map_zero _)

omit [CharP k q.val] in
private lemma fpqc :
    GS.FpqcEpi (q.val • 𝟙 (s.E.bc (constA a))) := by
  let A := s.E.bc ((DualNum.proj k).comp a)
  have : A.IsAV := (s.abDim.bc _).isAV
  have hf : GS.FpqcEpi (q.val • 𝟙 A) := ((GS.IsAV.finiteHeight A).finiteIsogeny q.prop.pos).exact.fpqcEpi
  intro S _ i x
  exact hf (f := constI i) x

local instance dual_local : IsLocalRing k[ε] :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => by
    simp only [TrivSqZeroExt.isUnit_iff_isUnit_fst,TrivSqZeroExt.fst_sub,TrivSqZeroExt.fst_one]
    exact IsLocalRing.isUnit_or_isUnit_of_add_one (by abel)

private lemma rigid_app (h : LiftHyp q a) (cop : q.val.Coprime s.r) : constA a = a := by
  let X := s.E.bc (constA a)
  obtain ⟨g,hg⟩ := GS.FpqcEpi.desc (fpqc q a) (vHom q a) (by
    intro S _ i x y e
    rw [GS.nsmul_app,GS.nsmul_app] at e
    rw [←sub_eq_zero, ←map_sub]
    exact v_kills q a h _ _ (by rw [smul_sub]; exact sub_eq_zero.mpr e))
  have gv {S : Type} [CommRing S] (i : k[ε] →+* S) (x) :
      g.app i (q.val • x) = (vHom q a).app i x := by
    rw [← hg, GS.comp_app, GS.nsmul_app]; rfl
  apply s.rigid g
  · intro S _ i
    have hh : Subsingleton ((GS.ker g).pt i) := by
      refine triv_sq eps_pow_two _ ?_ i
      intro T _ j hj
      have z (x : X.pt j) (hx : g.app j x = 0) : x = 0 := by
        obtain ⟨U,_,l,hl,y,hy⟩ := fpqc q a x
        change (q.val • 𝟙 X).app _ y = X.map l rfl x at hy
        rw [GS.nsmul_app,GS.id_app] at hy
        apply X.map_injective_ff hl rfl
        rw [map_zero, ←hy]
        apply v_zero q a (l.comp j) (by simp [hj])
        rw [← gv,hy,g.naturality,hx,map_zero]
      exact ⟨fun x y => Subtype.ext ((z _ x.2).trans (z _ y.2).symm)⟩
    exact (injective_iff_map_eq_zero _).mpr fun x hx =>
      congrArg Subtype.val (hh.elim ⟨x,hx⟩ 0)
  · let i := RingHom.id k[ε]
    have ev : (vHom q a).app i (s.mark (i.comp (constA a))) =
        q.val • s.mark (i.comp a) := by
      have z := v_app q a i (s.mark _)
      unfold rd at z
      rw [map_mark,map_nsmul,map_mark] at z
      exact z
    obtain ⟨u,v,e⟩ := cop.isCoprime
    have z (b : s.B →+* k[ε]) : u • q.val • s.mark b = s.mark b := by
      simpa [add_smul,mul_smul,tors_mark] using congrArg (· • s.mark b) e
    have hz : g.app i (u • q.val • s.mark (i.comp (constA a))) =
        u • q.val • s.mark (i.comp a) := by
      rw [map_zsmul,gv,ev]
    rw [z,z] at hz
    exact hz

theorem obstruct_impl (a : (atPrime q).B →+* k[ε])
    (h : (a (atPrime q).T).snd ≠ 0) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S) (i : k →+* S),
      ¬ Function.Surjective (((atPrime q).E.tors q).map (DualNum.proj S)
        (f := (DualNum.map i).comp a) rfl) := by
  by_contra! hall
  apply h
  rw [← rigid_app q a hall (q.prop.coprime_iff_not_dvd.mpr (not_dvd q))]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TCard
