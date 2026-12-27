module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CP.Space
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Cube
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Base change

In ultrametric Banach modules, universal property for extension of
scalars, and preservation of quasi-isomorphism from a finite free model
under base change. This is used for specialization of models of the
cube.

We also prove a lemma on base change for a cokernel when the map is
injective with finite free cokernel.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.LocalEps.CP

open Function Trio

variable {p : Nat.Primes} {R S : Coeff p} {σ : R →+* S}
    {W X Y Z : Space R} {W' X' Y' Z' : Space S}

/-- Base change of spaces. -/
structure Change (X : Space R) (X' : Space S) (i : X →ₛₗ[σ] X') : Prop where
  cont : Continuous i
  ext {T : Space S} (f g : X' →L[S] T) :
    (∀ x, f (i x) = g (i x)) → ∀ x, f x = g x
  extend {T : Space S} (f : X →ₛₗ[σ] T) :
    Continuous f → ∃ g : X' →L[S] T, ∀ x, g (i x) = f x

namespace Change

variable {i : X →ₛₗ[σ] X'} {j : Y →ₛₗ[σ] Y'}

def pair (i : X →ₛₗ[σ] X') (j : Y →ₛₗ[σ] Y') :
    X.prod Y →ₛₗ[σ] X'.prod Y' where
  toFun z := (i z.1, j z.2)
  map_add' _ _ := Prod.ext (map_add i ..) (map_add j ..)
  map_smul' _ _ := Prod.ext (map_smulₛₗ i ..) (map_smulₛₗ j ..)

@[simp] lemma pair_mk (x y) : pair i j (x,y) = (i x, j y) := rfl

lemma prod (hi : Change X X' i) (hj : Change Y Y' j) :
    Change (X.prod Y) (X'.prod Y') (pair i j) where
  cont := (hi.cont.comp continuous_fst).prodMk (hj.cont.comp continuous_snd)
  ext f g h := by
    rintro ⟨x,y⟩
    have hx : f (x,0) = g (x,0) :=
      hi.ext (f.comp (.inl ..)) (g.comp (.inl ..)) (fun z => by simpa [pair] using h (z,0)) x
    have hy : f (0,y) = g (0,y) :=
      hj.ext (f.comp (.inr ..)) (g.comp (.inr ..)) (fun z => by simpa [pair] using h (0,z)) y
    rw [show (x,y) = (x,0) + (0,y) by simp, map_add, map_add, hx, hy]
  extend f h := by
    obtain ⟨a,ha⟩ := hi.extend (f.comp (.inl ..)) (h.comp (continuous_id.prodMk continuous_const))
    obtain ⟨b,hb⟩ := hj.extend (f.comp (.inr ..)) (h.comp (continuous_const.prodMk continuous_id))
    refine ⟨a.coprod b, ?_⟩
    rintro ⟨x,y⟩
    change a (i x) + b (j y) = _
    simp [ha,hb,← map_add]

lemma free (hσ : Continuous σ) {ι : Type} [Fintype ι]
    {f : Space.free R ι →ₛₗ[σ] Space.free S ι}
    (hf : InTune (Pi.basisFun R ι) (Pi.basisFun S ι) f) :
    Change (Space.free R ι) (Space.free S ι) f where
  cont := Space.continuous_free_semi f hσ
  ext k l h := by
    change ∀ x, k.toLinearMap x = l.toLinearMap x
    exact DFunLike.congr_fun (hf.ext (g := k.toLinearMap) (g' := l.toLinearMap) h)
  extend {T} g _ :=
    let l := byEar (.id S) (Pi.basisFun S ι) fun i => g (Pi.basisFun R ι i)
    ⟨⟨l,Space.continuous_free l⟩,hf.extend (.id S) g (fun _ => rfl)⟩

lemma push (hi : Change X X' i) (hj : Change Y Y' j) (f : X →L[R] Y) :
    ∃ f' : X' →L[S] Y', ∀ x, f' (i x) = j (f x) :=
  hi.extend (j.comp f.toLinearMap) (hj.cont.comp f.cont)

lemma bijective (hi : Change X X' i) (hj : Change Y Y' j)
    (f : X →L[R] Y) (f' : X' →L[S] Y') (h : ∀ x, f' (i x) = j (f x))
    (hf : Bijective f) : Bijective f' := by
  let e : X ≃ₗ[R] Y := LinearEquiv.ofBijective f.toLinearMap hf
  have op : IsOpenMap f := (f.restrictScalars ℚ_[p]).isOpenMap hf.2
  have ce : Continuous e.symm := by
    apply (op.isQuotientMap f.cont hf.2).continuous_iff.mpr
    change Continuous (fun x => e.symm (e x))
    simp only [e.symm_apply_apply]
    exact continuous_id
  obtain ⟨g,hg⟩ := hj.push hi ⟨e.symm.toLinearMap,ce⟩
  have gf : LeftInverse g f' :=
    hi.ext (g.comp f') (.id ..) fun x => by
      rw [ContinuousLinearMap.comp_apply, h, hg]
      exact congrArg i (e.symm_apply_apply x)
  have fg : RightInverse g f' :=
    hj.ext (f'.comp g) (.id ..) fun y => by
      rw [ContinuousLinearMap.comp_apply, hg, h]
      exact congrArg j (e.apply_symm_apply y)
  exact ⟨gf.injective,fg.surjective⟩

/-- Base-change of a splitting contracts the target complex. -/
lemma exactFour
    {l : W →ₛₗ[σ] W'} {k : Z →ₛₗ[σ] Z'}
    (hl : Change W W' l) (hi : Change X X' i) (hj : Change Y Y' j) (hk : Change Z Z' k)
    {u : W →L[R] X} {v : X →L[R] Y} {w : Y →L[R] Z} (s : Split u v w)
    {u' : W' →L[S] X'} {v' : X' →L[S] Y'} {w' : Y' →L[S] Z'}
    (vu : ∀ x, v' (u' x) = 0) (wv : ∀ y, w' (v' y) = 0)
    (hu : ∀ x, u' (l x) = i (u x))
    (hv : ∀ x, v' (i x) = j (v x))
    (hw : ∀ x, w' (j x) = k (w x)) :
    ExactFour u'.toLinearMap v'.toLinearMap w'.toLinearMap := by
  obtain ⟨a,ha⟩ := hi.push hl s.a
  obtain ⟨b,hb⟩ := hj.push hi s.b
  obtain ⟨c,hc⟩ := hk.push hj s.c
  apply exact_of_contract vu wv a b c
  · exact hl.ext (a.comp u') (.id ..) fun x => by simp [hu,ha,s.au]
  · exact hi.ext (u'.comp a + b.comp v') (.id ..)
      fun x => by simp [ha,hb,hu,hv,← map_add,s.ua]
  · exact hj.ext (v'.comp b + c.comp w') (.id ..)
      fun x => by simp [hb,hc,hv,hw,← map_add,s.vb]
  · exact hk.ext (w'.comp c) (.id ..) fun x => by simp [hc,hw,s.wc]

end Change

namespace Lane
variable {I : Tracks} {G : Grid X Y Z} {G' : Grid X' Y' Z'}
    (i : Map σ G.trio G'.trio)

lemma quasi_change_model
    (hx : X.Projective) (hy : Y.Projective) (hz : Z.Projective)
    (h0 : Change X X' i.f0) (h1 : Change Y Y' i.f1) (h2 : Change Z Z' i.f2)
    {F : Model R I} {F' : Model S I} (j : Map σ F.trio F'.trio)
    (j0 : Change (A R I) (A S I) j.f0)
    (j1 : Change (B R I) (B S I) j.f1)
    (j2 : Change (C R I) (C S I) j.f2)
    {f : Hom F.trio G.trio} {g : Hom F'.trio G'.trio}
    (e : (i.comp f : Map σ _ _) = g.comp j) (hf : f.Quasi) :
    g.Quasi := by
  obtain ⟨s⟩ := split f hx hy hz hf
  apply (quasi_iff g).mpr
  refine j0.exactFour (h0.prod j1) (h1.prod j2) h2 s (vu g) (wv g) ?_ ?_ ?_
  · intro x
    apply Prod.ext
    · exact congrArg (fun k => k.f0 x) e.symm
    · change -F'.trio.d0 (j.f0 x) = j.f1 (-F.trio.d0 x)
      rw [j.comm0,map_neg]
  · rintro ⟨x,y⟩
    apply Prod.ext
    · change G'.trio.d0 (i.f0 x) + g.f1 (j.f1 y) = i.f1 (G.trio.d0 x + f.f1 y)
      rw [map_add,i.comm0]
      exact congrArg (_ + ·) (congrArg (fun k => k.f1 y) e.symm)
    · change -F'.trio.d1 (j.f1 y) = j.f2 (-F.trio.d1 y)
      rw [j.comm1,map_neg]
  · rintro ⟨x,y⟩
    change G'.trio.d1 (i.f1 x) + g.f2 (j.f2 y) = i.f2 (G.trio.d1 x + f.f2 y)
    rw [map_add,i.comm1]
    exact congrArg (_ + ·) (congrArg (fun k => k.f2 y) e.symm)

/-- Specialization of a quasi-isomorphism from finite free models to
projective trios. -/
lemma quasi_change (hσ : Continuous σ)
    (hx : X.Projective) (hy : Y.Projective) (hz : Z.Projective)
    (h0 : Change X X' i.f0) (h1 : Change Y Y' i.f1) (h2 : Change Z Z' i.f2)
    {M : Music R I} {N : Music S I} (j : Music.Map σ M N)
    {f : Hom M.C G.trio} {g : Hom N.C G'.trio}
    (e : (i.comp f : Map σ _ _) = g.comp j.m) (hf : f.Quasi) :
    g.Quasi := by
  let k : Music.Map σ (M.push (.id R)) (N.push (.id S)) :=
    (N.pushMap _).comp (j.comp (backMusic M))
  have ek : (j.comp (backMusic M) : Music.Map σ _ _) = (backMusic N).comp k :=
    Subsingleton.elim ..
  suffices (g.comp (back N) : Hom _ _).Quasi from
    (Map.comp_quasi_iff_left (quasi_back N)).mp this
  refine quasi_change_model i hx hy hz h0 h1 h2
    (F := model M) (F' := model N) k.m
    (Change.free hσ k.b0) (Change.free hσ k.b1) (Change.free hσ k.b2)
    ?_ (hf.comp (quasi_back M))
  calc
    _ = (g.comp j.m).comp (back M) :=
      by exact congrArg (fun k => k.comp (back M)) e
    _ = _ := by exact congrArg (fun l => g.comp l.m) ek

end Lane

namespace Change

section
variable {Q : Type} [AddCommGroup Q] [Module R Q] (v : X →L[R] Y) (q : Y →ₗ[R] Q)

/-- Augment to a bijection iff the complement models the cokernel. -/
lemma coprod_bijective (ex : Exact v q) (hq : Surjective q) (a : Z →L[R] Y) :
    Bijective (v.coprod a) ↔ Injective v ∧ Bijective (q.comp a.toLinearMap) := by
  have qv x : q (v x) = 0 := ex.apply_apply_eq_zero x
  constructor
  · intro h
    refine ⟨fun x y e => ?_,(injective_iff_map_eq_zero _).mpr ?_,?_⟩
    · have : (x,(0:Z)) = (y,0) := h.1 (show v x + a 0 = v y + a 0 by rw [e])
      exact congrArg Prod.fst this
    · intro z hz
      obtain ⟨x,hx⟩ := (ex (a z)).mp hz
      have : ((0:X),z) = (x,0) := h.1 (show v 0 + a z = v x + a 0 by simp [hx])
      exact congrArg Prod.snd this
    · rintro t
      obtain ⟨y,rfl⟩ := hq t
      obtain ⟨⟨x,z⟩,rfl⟩ := h.2 y
      exact ⟨z,show q (a z) = q (v x + a z) by simp [qv]⟩
  · rintro ⟨hv,ha⟩
    refine ⟨(injective_iff_map_eq_zero _).mpr ?_,?_⟩
    · rintro ⟨x,z⟩ (e : v x + a z = 0)
      have hz : z = 0 := ha.1 (by simpa [qv] using congrArg q e)
      subst z
      exact Prod.ext (hv (by simpa using e)) rfl
    · intro y
      obtain ⟨z,hz⟩ := ha.2 (q y)
      change q (a z) = q y at hz
      obtain ⟨x,hx⟩ := (ex (y - a z)).mp (by simp [hz])
      exact ⟨(x,z), (eq_sub_iff_add_eq.mp hx)⟩

variable {Q' : Type} [AddCommGroup Q'] [Module S Q'] {j : Y →ₛₗ[σ] Y'}

/-- An injective operator with finite free cokernel specializes to the
same description, compatibly with bases. -/
lemma coker {ι : Type} [Fintype ι]
    (v' : X' →L[S] Y') (q' : Y' →ₗ[S] Q') (k : Q →ₛₗ[σ] Q') (hσ : Continuous σ)
    (ex : Exact v q) (hq : Surjective q) (ex' : Exact v' q') (hq' : Surjective q')
    {i : X →ₛₗ[σ] X'} (hi : Change X X' i) (hj : Change Y Y' j)
    (hv : ∀ x, v' (i x) = j (v x)) (hk : ∀ y, k (q y) = q' (j y))
    (h : Injective v) (b : Module.Basis ι R Q) :
    Injective v' ∧ ∃ b' : Module.Basis ι S Q', InTune b b' k := by
  let c := Pi.basisFun R ι
  let c' := Pi.basisFun S ι
  let l : Space.free R ι →ₛₗ[σ] Space.free S ι := byEar σ c c'
  have tl : InTune c c' l := InTune.byEar'
  have hl := free hσ tl
  choose y hy using fun i => hq (b i)
  let f : Space.free R ι →ₗ[R] Y := byEar _ c y
  let a : Space.free R ι →L[R] Y := ⟨f,Space.continuous_free f⟩
  have t : InTune c b (q.comp a.toLinearMap) := by
    intro i
    change q (byEar _ c y (c i)) = _
    rw [byEar_basis,hy]
  obtain ⟨a',ha⟩ := hl.push hj a
  have hs : Bijective (v.coprod a) :=
    (coprod_bijective v q ex hq a).mpr
      ⟨h,t.injective injective_id,t.surjective surjective_id⟩
  have hs' : Bijective (v'.coprod a') := by
    refine (hi.prod hl).bijective hj _ _ ?_ hs
    rintro ⟨x,z⟩
    change v' (i x) + a' (l z) = j (v x + a z)
    rw [hv,ha,map_add]
  obtain ⟨h',ha'⟩ := (coprod_bijective v' q' ex' hq' a').mp hs'
  let e := LinearEquiv.ofBijective _ ha'
  refine ⟨h',c'.map e,fun i => ?_⟩
  rw [Module.Basis.map_apply,← tl i,← t i]
  change k (q (a (c i))) = q' (a' (l (c i)))
  rw [hk,ha]

end
end Change

end BSD.P6.LocalEps.CP

namespace BSD.P6.LocalEps.CP
open Function Trio Common Common.Hodge Band

/-! ### Application to the cube -/

variable {p : Nat.Primes} {R S : Coeff p}
    (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ)

lemma change_box (E : Type) [NormedAddCommGroup E] [NormedSpace ℚ_[p] E] :
    Change (Space.box R E) (Space.box S E) (Box.coeff σ hσ).toLinearMap where
  cont := (Box.coeff σ hσ).cont
  ext f g h := DFunLike.congr_fun (Box.ext_R p f g fun x => by
    have eq : f (Box.coeff σ hσ (Box.tmul 1 x)) =
        g (Box.coeff σ hσ (Box.tmul 1 x)) := h (Box.tmul 1 x)
    rwa [Box.coeff_tmul, map_one] at eq)
  extend {T} f cf := by
    let f₀ : Box R E →L[ℚ_[p]] T :=
      ⟨⟨⟨f,map_add _⟩,Box.add_smul_Qp p (map_add f) cf⟩,cf⟩
    let g : Box S E →L[S] T := Box.extend p (f₀.comp (Box.single p))
    refine ⟨g,Box.ext_cont (g.cont.comp (Box.coeff σ hσ).cont) cf
      (by simp) (map_add f) (fun r x => ?_)⟩
    change Box.extend p _ (Box.coeff σ hσ _) = f _
    rw [Box.coeff_tmul, Box.extend_tmul, ← Box.smul_single p, map_smulₛₗ]
    rfl

variable {V : CRep ℚ_[p] (Gp p)} (c : Coord V)

abbrev Xc (R : Coeff p) := Space.box R (c.D (core p))
abbrev Zc (R : Coeff p) := Space.box R (c.D (pt Band.c))

/-- The cube viewed as a grid on Spaces. -/
abbrev cube (a w : R) :
    Grid (Xc c R) ((Xc c R).prod (Zc c R)) (Zc c R) where
  d := (c.v w _).prod (c.u a)
  δ := (c.u a).comp (.fst ..) - (c.v w _).comp (.snd ..)
  sq := (c.cube a w).sq

variable {a w : R} {a' w' : S}

theorem quasi_specialize (ha : σ a = a') (hw : σ w = w')
    {I : Tracks} {M : Music R I} {N : Music S I}
    (i : Music.Map σ.toRingHom M N)
    {f : Hom M.C (c.cube a w)}
    {g : Hom N.C (c.cube a' w')}
    (e : ((c.cubeMap σ hσ ha hw).comp f : Map σ.toRingHom _ _) = g.comp i.m)
    (hf : f.Quasi) : g.Quasi :=
  have hx : (Xc c R).Projective := Space.projective_box R _
  have hz : (Zc c R).Projective := Space.projective_box R _
  have ch := change_box σ hσ (c.D (core p))
  have ch' := change_box σ hσ (c.D (pt Band.c))
  Lane.quasi_change (G := cube c a w) (G' := cube c a' w')
    (c.cubeMap σ hσ ha hw) hσ hx (hx.prod hz) hz ch (ch.prod ch') ch' i e hf

theorem coker_specialize (hw : σ w = w') {J : Band} {ι : Type} [Finite ι]
    (h : Function.Injective (c.v w J)) (b : Module.Basis ι R (c.coker w J)) :
    Function.Injective (c.v w' J) ∧
      ∃ b' : Module.Basis ι S (c.coker w' J), ∀ i, c.cokerMap σ hσ hw (b i) = b' i := by
  let := Fintype.ofFinite ι
  have ch := change_box σ hσ (c.D J)
  exact Change.coker (c.v w J) (c.qv w J) (c.v w' J) (c.qv w' J)
    (c.cokerMap σ hσ hw) hσ
    (fun _ => c.qv_eq_zero w) (c.qv_surjective w J)
    (fun _ => c.qv_eq_zero w') (c.qv_surjective w' J)
    ch ch (fun x => (c.coeff_v σ hσ hw x).symm) (c.cokerMap_qv σ hσ hw) h b

end BSD.P6.LocalEps.CP

end OAI.NumberTheory.BirchSwinnertonDyer
