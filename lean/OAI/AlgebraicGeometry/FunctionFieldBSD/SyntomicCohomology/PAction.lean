module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.FixedLocal
import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Integrator

/-!
# Frobenius-power action on tangents

Given a `D`-constant base, `pAction` takes the logarithmic derivative
along `D` to the logarithmic derivative along `D^p`.
Constructed by integration over differential-algebra extensions.

Its specialization at the zero derivation will be the restricted
power operation.
-/

public section
noncomputable section

open CategoryTheory Limits DualNumber _root_.AlgebraicGeometry

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  {D : Derivation ℤ R R} {E : Derivation ℤ A A} {F : Derivation ℤ B B}

namespace OAI.NumberTheory.Transcendence.AGp

namespace PAction

/-- A pushout of differential rings; a splitting on rings extends. -/
private lemma amalgamate (i : R →+* A) (j : R →+* B)
    (hi : ∀ x, E (i x) = i (D x)) (hj : ∀ x, F (j x) = j (D x))
    (r : A →+* R) (hr : r.comp i = .id R) :
    ∃ (C : Type) (_ : CommRing C) (L : Derivation ℤ C C)
      (f : A →+* C) (g : B →+* C) (s : C →+* B),
      f.comp i = g.comp j ∧ s.comp f = j.comp r ∧ s.comp g = .id B ∧
      (∀ x, L (f x) = f (E x)) ∧ ∀ x, L (g x) = g (F x) := by
  obtain ⟨C, _, f, g, sq⟩ :
      ∃ (C : Type) (_ : CommRing C) (f : A →+* C) (g : B →+* C),
        IsPushout (CommRingCat.ofHom i) (CommRingCat.ofHom j)
          (CommRingCat.ofHom f) (CommRingCat.ofHom g) :=
    ⟨_, _, (pushout.inl (CommRingCat.ofHom i) (CommRingCat.ofHom j)).hom,
      (pushout.inr (CommRingCat.ofHom i) (CommRingCat.ofHom j)).hom, IsPushout.of_hasPushout ..⟩
  have comm := congrArg CommRingCat.Hom.hom sq.w
  change f.comp i = g.comp j at comm
  have desc {X : Type} [CommRing X] (u : A →+* X) (v : B →+* X)
      (h : u.comp i = v.comp j) : ∃ w : C →+* X, w.comp f = u ∧ w.comp g = v :=
    ⟨(sq.desc (CommRingCat.ofHom u) (CommRingCat.ofHom v) (CommRingCat.hom_ext h)).hom,
      congrArg CommRingCat.Hom.hom (sq.inl_desc ..), congrArg CommRingCat.Hom.hom (sq.inr_desc ..)⟩
  obtain ⟨s, sf, sg⟩ := desc (j.comp r) (.id B) (by simp [RingHom.comp_assoc, hr])
  obtain ⟨l, lf, lg⟩ := desc ((mapCoeff f).comp E.edge) ((mapCoeff g).comp F.edge)
    (RingHom.ext fun x => by
      apply TrivSqZeroExt.ext
      · exact DFunLike.congr_fun comm _
      · change f (E (i x)) = g (F (j x))
        rw [hi, hj]; exact DFunLike.congr_fun comm _)
  have redl : CommRingCat.ofHom ((red C).comp l) = CommRingCat.ofHom (.id C) := by
    apply sq.hom_ext
    · exact CommRingCat.hom_ext (congrArg ((red C).comp ·) lf)
    · exact CommRingCat.hom_ext (congrArg ((red C).comp ·) lg)
  obtain ⟨L, rfl⟩ := Derivation.exists_edge l (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom redl))
  exact ⟨C, _, L, f, g, s, comm, sf, sg,
    fun x => congrArg TrivSqZeroExt.snd (DFunLike.congr_fun lf x),
    fun x => congrArg TrivSqZeroExt.snd (DFunLike.congr_fun lg x)⟩

end PAction

variable {S T : Scheme.{0}} {s : S.pt R} {t : T.pt R} {G H : AGp S}
  {p : ℕ} [Fact p.Prime]

lemma tanMap_left_inv {i : R →+* A} {s' : S.pt A} (e : s.map i = s')
    {r : A →+* R} (e' : s'.map r = s) (ri : r.comp i = .id R) (v : G.Tan s) :
    G.tanMap r e' (G.tanMap i e v) = v := by
  rw [tanMap_tanMap, tanMap_congr ri (h' := s.map_id), tanMap_id]

lemma tanMap_inj_of_split {i : R →+* A} {s' : S.pt A} (e : s.map i = s')
    {r : A →+* R} (ri : r.comp i = .id R) :
    Function.Injective (G.tanMap i e) :=
  Function.LeftInverse.injective
    (tanMap_left_inv e (by rw [← e, s.map_map, ri, s.map_id]) ri)

namespace PAction

private lemma dlog_iter_congr (hp : (p : R) = 0) (h : D.Fixed s)
    {x y : G.pt s} (e : G.dlogD s D h x = G.dlogD s D h y) :
    G.dlogD s _ (h.frobIter p hp) x = G.dlogD s _ (h.frobIter p hp) y := by
  rw [← sub_eq_zero, ← map_sub, dlogD_eq_zero_iff] at e ⊢
  exact e.frobIter p hp

omit [Fact p.Prime] in
private lemma cast_target (hp : (p : R) = 0) (i : R →+* A) : (p : A) = 0 := by
  rw [← map_natCast i, hp, map_zero]

private lemma exists_action (hp : (p : R) = 0) (h : D.Fixed s) (v : G.Tan s) :
    ∃ w : G.Tan s, ∀ {B : Type} [CommRing B] (j : R →+* B) {F : Derivation ℤ B B}
      (c : ∀ x, F (j x) = j (D x)) (y : G.pt (s.map j)),
      G.dlogD _ F (h.map j c) y = G.tanMap j rfl v →
      G.dlogD _ _ ((h.map j c).frobIter p (cast_target hp j)) y = G.tanMap j rfl w := by
  obtain ⟨A, _, i, r, E, c, x, ri, hx⟩ := OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.integrate p hp h v
  have e : (s.map i).map r = s := by rw [s.map_map, ri, s.map_id]
  have ha := cast_target hp i
  have hE := (h.map i c).frobIter p ha
  refine ⟨G.tanMap r e (G.dlogD _ _ hE x), ?_⟩
  intro B _ j F d y hy
  obtain ⟨C, _, L, f, g, k, fg, kf, kg, cf, cg⟩ := amalgamate i j c d r ri
  have b : (s.map i).map f = (s.map j).map g := by rw [s.map_map, s.map_map, fg]
  have hL := (h.map j d).map g cg
  have hd : G.dlogD _ _ hL (G.map g rfl y) = G.dlogD _ _ hL (G.map f b x) := by
    rw [dlogD_map _ _ (h.map j d) _ cg, dlogD_map _ _ (h.map i c) _ cf, hx, hy,
      tanMap_tanMap, tanMap_tanMap]
    exact tanMap_congr fg.symm _
  have hb := cast_target hp j
  have hc := cast_target hb g
  have eq := dlog_iter_congr hc hL hd
  rw [dlogD_map _ _ ((h.map j d).frobIter p hb) _ (F.frobIter_map hb L hc g cg),
      dlogD_map _ _ hE _ (E.frobIter_map ha L hc f cf)] at eq
  apply_fun G.tanMap k (show ((s.map j).map g).map k = s.map j by
    rw [Scheme.pt.map_map, kg, Scheme.pt.map_id]) at eq
  rw [tanMap_left_inv _ _ kg, tanMap_tanMap] at eq
  rw [eq, tanMap_tanMap]
  exact tanMap_congr kf _

private def fn (hp : (p : R) = 0) (h : D.Fixed s) (v : G.Tan s) : G.Tan s :=
  (exists_action hp h v).choose

private lemma spec (hp : (p : R) = 0) (h : D.Fixed s) {v : G.Tan s}
    {s' : S.pt A} {i : R →+* A} (c : ∀ x, E (i x) = i (D x))
    {h' : E.Fixed s'} {e : s.map i = s'} {x : G.pt s'}
    (hx : G.dlogD _ _ h' x = G.tanMap i e v) :
    G.dlogD _ _ (h'.frobIter p (cast_target hp i)) x = G.tanMap i e (fn hp h v) := by
  subst s'
  exact (exists_action hp h v).choose_spec i c x hx

private lemma fn_map (hp : (p : R) = 0) (h : D.Fixed s)
    {s' : S.pt A} (ha : (p : A) = 0) (h' : E.Fixed s')
    (i : R →+* A) (e : s.map i = s') (c : ∀ x, E (i x) = i (D x)) (v : G.Tan s) :
    fn ha h' (G.tanMap i e v) = G.tanMap i e (fn hp h v) := by
  obtain ⟨B, _, j, r, F, d, x, rj, hx⟩ := OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.integrate p ha h' (G.tanMap i e v)
  apply tanMap_inj_of_split rfl rj
  rw [← spec ha h' d hx, tanMap_tanMap]
  rw [tanMap_tanMap] at hx
  exact spec hp h (by intro; simp [d,c]) hx

private lemma fn_add_sol (hp : (p : R) = 0) (h : D.Fixed s)
    (x : G.pt s) (v : G.Tan s) :
    fn hp h (G.dlogD _ _ h x + v) = fn hp h (G.dlogD _ _ h x) + fn hp h v := by
  obtain ⟨A, _, i, r, E, c, y, ri, hy⟩ := OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.integrate p hp h v
  have hx := dlogD_map i rfl h (h.map i c) c x
  apply tanMap_inj_of_split rfl ri
  rw [map_add, ← spec hp h c hx, ← spec hp h c hy, ← map_add]
  exact (spec hp h c (by rw [map_add, map_add, hx, hy])).symm

private lemma fn_add (hp : (p : R) = 0) (h : D.Fixed s) (v w : G.Tan s) :
    fn hp h (v + w) = fn hp h v + fn hp h w := by
  obtain ⟨A, _, i, r, E, c, x, ri, hx⟩ := OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.integrate p hp h v
  apply tanMap_inj_of_split rfl ri
  have eq := fn_map hp h (cast_target hp i) (h.map i c) i rfl c (G := G)
  rw [map_add, ← eq, ← eq, ← eq, map_add, ← hx, fn_add_sol]

end PAction

/-- Transport of logarithmic derivatives along restricted power. -/
def pAction (G : AGp S) (p : ℕ) [Fact p.Prime] (hp : (p : R) = 0)
    (s : S.pt R) (D : Derivation ℤ R R) (h : D.Fixed s) : G.Tan s →+ G.Tan s :=
  .mk' _ (PAction.fn_add hp h)

lemma pAction_map (hp : (p : R) = 0) (h : D.Fixed s)
    {s' : S.pt A} (ha : (p : A) = 0) (h' : E.Fixed s')
    (i : R →+* A) (e : s.map i = s') (c : ∀ x, E (i x) = i (D x)) (v : G.Tan s) :
    G.pAction p ha s' E h' (G.tanMap i e v) = G.tanMap i e (G.pAction p hp s D h v) :=
  PAction.fn_map hp h ha h' i e c v

lemma pAction_dlogD (hp : (p : R) = 0) (h : D.Fixed s) (x : G.pt s) :
    G.pAction p hp s D h (G.dlogD s D h x) = G.dlogD s _ (h.frobIter p hp) x := by
  rw [← tanMap_id (G.pAction p hp s D h _)]
  exact (PAction.spec hp h (fun _ => rfl) (tanMap_id _).symm).symm

lemma Hom.pAction_tan (f : G ⟶ H) (hp : (p : R) = 0) (h : D.Fixed s) (v : G.Tan s) :
    H.pAction p hp s D h (f.tanPt s v) = f.tanPt s (G.pAction p hp s D h v) := by
  obtain ⟨A, _, i, r, E, c, x, ri, hx⟩ := OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.integrate p hp h v
  have ha := PAction.cast_target hp i
  have h' := h.map i c
  apply tanMap_inj_of_split rfl ri
  rw [← pAction_map hp h ha h' i rfl c, ← tan_tanMap, ← tan_tanMap,
    ← pAction_map hp h ha h' i rfl c, ← hx, ← dlogD_pt, pAction_dlogD, pAction_dlogD, dlogD_pt]

lemma Cart.pAction_tan {g : S ⟶ T} {L : AGp T}
    (a : Cart g G L) (e : g.pt s = t)
    (hp : (p : R) = 0) (h : D.Fixed s) (k : D.Fixed t) (v : G.Tan s) :
    L.pAction p hp t D k (a.tanPt e v) = a.tanPt e (G.pAction p hp s D h v) := by
  obtain ⟨A, _, i, r, E, c, x, ri, hx⟩ := OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.integrate p hp h v
  have ha := PAction.cast_target hp i
  have h' := h.map i c
  have k' := k.map i c
  have e' : g.pt (s.map i) = t.map i := by rw [Scheme.pt.pt_map, e]
  apply tanMap_inj_of_split rfl ri
  rw [← pAction_map hp k ha k' i rfl c, ← a.tan_tanMap e e' i rfl rfl,
    ← a.tan_tanMap e e' i rfl rfl, ← pAction_map hp h ha h' i rfl c, ← hx,
    ← a.dlogD_pt e' h' k', pAction_dlogD, pAction_dlogD]
  exact a.dlogD_pt ..

lemma dlogD_congr {D' : Derivation ℤ R R} (e : D = D')
    {h : D.Fixed s} {h' : D'.Fixed s} (x : G.pt s) :
    G.dlogD s D h x = G.dlogD s D' h' x := by subst e; rfl

lemma pAction_scale (hp : (p : R) = 0) (h : D.Fixed s) (v : G.Tan s)
    {b : R} (hb : D b = 0) :
    G.pAction p hp s (b • D) (h.smul b) (b • v) = b ^ p • G.pAction p hp s D h v := by
  obtain ⟨A, _, i, r, E, c, x, ri, hx⟩ := OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.integrate p hp h v
  have ha := PAction.cast_target hp i
  have h' := h.map i c
  have d (z : R) : (i b • E) (i z) = i ((b • D) z) := by simp [c]
  apply tanMap_inj_of_split rfl ri
  rw [← pAction_map hp _ ha (h'.smul _) i rfl d, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ,
      map_pow, ← pAction_map hp h ha h' i rfl c, ← hx, ← dlogD_smul,
      pAction_dlogD, pAction_dlogD, ← dlogD_smul]
  exact dlogD_congr (E.frobIter_smul ha (by rw [c, hb, map_zero])) _

lemma pAction_congr (hp : (p : R) = 0) {D' : Derivation ℤ R R} (e : D = D')
    {h : D.Fixed s} {h' : D'.Fixed s} :
    G.pAction p hp s D h = G.pAction p hp s D' h' := by subst e; rfl

end OAI.NumberTheory.Transcendence.AGp
