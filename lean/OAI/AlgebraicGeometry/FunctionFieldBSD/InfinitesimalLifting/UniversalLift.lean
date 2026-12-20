module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.UVE

/-! # Universal property: lifting to vector extensions -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.AGp.UVBase


variable {K : Type} [CommRing K] {R : Type} [CommRing R] {s : K →+* R}
variable {A : AGp (Sp K)} {U : A.UVBase} {test : Test}

variable {ι : Type}

instance : Zero (Cocy A test s) :=
  ⟨⟨fun _ _ _ _ _ => 0, by intros; rfl, by simp⟩⟩

@[simp] lemma zero_val {T D : Type} [CommRing T] [CommRing D] {i : R →+* T} {j : R →+* D}
    (t : test T) (d : test D) (φ : T →+* D) (h : φ.comp i = j) (x : A.atPt (i.comp s)) :
    (0 : Cocy A test s).val t d φ h x = 0 := rfl

/-- Natural scalar-valued functions on E vanishing at zero, affine along vectors,
are zero. -/
lemma IsUniversal.zero
    (univ : U.IsUniversal test s)
    (f : ∀ {T : Type} [CommRing T] (_t : test T) (i : R →+* T), U.E.atPt (i.comp s) → T)
    (zero : ∀ {T : Type} [CommRing T] (t : test T) (i : R →+* T), f t i 0 = 0)
    (affine : ∀ {T : Type} [CommRing T] (t : test T) (i : R →+* T) (z : U.E.atPt (i.comp s)) (r : T) (v : Fin U.n → T),
      f t i (z + U.i _ (r • v)) = f t i z + r * f t i (U.i _ v))
    (nat : ∀ {T D : Type} [CommRing T] [CommRing D] {i : R →+* T} {j : R →+* D}
    (t : test T) (d : test D) (φ : T →+* D) (h : φ.comp i = j) (z : U.E.atPt (i.comp s)),
      f d j (U.E.mapPt φ (over s h) z) = φ (f t i z))
    {T : Type} [CommRing T] (t : test T) (i : R →+* T) (z : U.E.atPt (i.comp s)) : f t i z = 0 := by
  let F : U.Split (0 : Cocy A test s) := ⟨f, zero, affine, fun t d φ h z => by simp; exact nat t d φ h z⟩
  let G : U.Split (0 : Cocy A test s) :=
    ⟨fun _ _ _ => 0, by simp, by simp, by simp⟩
  exact congrArg (·.val t i z) (univ.unique_split F G)

/-- Rigidity applied to functions on E×E descending to A×A. -/
lemma IsUniversal.zero₂ (univ : U.IsUniversal test s)
    (f : ∀ {T : Type} [CommRing T] (_t : test T) (i : R →+* T),
      U.E.atPt (i.comp s) → U.E.atPt (i.comp s) → T)
    (zero : ∀ {T : Type} [CommRing T] (t : test T) (i : R →+* T), f t i 0 0 = 0)
    (inv : ∀ {T : Type} [CommRing T] (t : test T) (i : R →+* T) (z w : U.E.atPt (i.comp s))
      (u v : Fin U.n → T),
      f t i (z + U.i _ u) (w + U.i _ v) = f t i z w)
    (nat : ∀ {T D : Type} [CommRing T] [CommRing D] {i : R →+* T} {j : R →+* D}
    (t : test T) (d : test D) (φ : T →+* D) (h : φ.comp i = j) (z w : U.E.atPt (i.comp s)),
      f d j (U.E.mapPt φ (over s h) z) (U.E.mapPt φ (over s h) w) = φ (f t i z w))
    {T : Type} [CommRing T] (t : test T) (i : R →+* T) (z w : U.E.atPt (i.comp s)) : f t i z w = 0 := by
  let g {T : Type} [CommRing T] (t : test T) (i : R →+* T) (x y : A.atPt (i.comp s)) :=
    f t i (U.surj _ x).choose (U.surj _ y).choose
  have rwg {T : Type} [CommRing T] (t : test T) (i : R →+* T) (z w : U.E.atPt (i.comp s)) :
      g t i (U.p.pt _ z) (U.p.pt _ w) = f t i z w := by
    obtain ⟨u,hu⟩ := U.exists_add_i (U.surj _ (U.p.pt _ z)).choose_spec.symm
    obtain ⟨v,hv⟩ := U.exists_add_i (U.surj _ (U.p.pt _ w)).choose_spec.symm
    unfold g
    rw [hu,hv,inv]
  rw [← rwg, ← zero t i, ← rwg, map_zero]
  apply univ.rigidity
  intro T D _ _ i j t d φ h x y
  obtain ⟨a,rfl⟩ := U.surj _ x
  obtain ⟨b,rfl⟩ := U.surj _ y
  rw [← U.p.pt_mapPt, ← U.p.pt_mapPt, rwg, rwg, nat t d φ h]

/-- A test vector extension presented as relation (e.g., pullback of
an extension along some hom). Fibres are principal homogeneous vector spaces. -/
structure Problem (A : AGp (Sp K)) (test : Test) (s : K →+* R) (ι : Type) where
  Y {T : Type} [CommRing T] (t : test T) (i : R →+* T) : Type
  [grp {T : Type} [CommRing T] (t : test T) (i : R →+* T) : AddCommGroup (Y t i)]
  ok {T : Type} [CommRing T] (t : test T) (i : R →+* T) : A.atPt (i.comp s) → Y t i → Prop
  sub {T : Type} [CommRing T] {t : test T} {i : R →+* T} {x y : A.atPt (i.comp s)} {a b : Y t i} :
    ok t i x a → ok t i y b → ok t i (x-y) (a-b)
  dom {T : Type} [CommRing T] (t : test T) (i : R →+* T) (x : A.atPt (i.comp s)) :
    ∃ a, ok t i x a
  vec {T : Type} [CommRing T] (t : test T) (i : R →+* T) : (ι → T) →+ Y t i
  inj {T : Type} [CommRing T] (t : test T) (i : R →+* T) : Injective (vec t i)
  ker {T : Type} [CommRing T] (t : test T) (i : R →+* T) (a : Y t i) :
    ok t i 0 a ↔ ∃ m, vec t i m = a
  map {T D : Type} [CommRing T] [CommRing D] {i : R →+* T} {j : R →+* D}
    (t : test T) (d : test D) (φ : T →+* D) (h : φ.comp i = j) : Y t i →+ Y d j
  map_vec {T D : Type} [CommRing T] [CommRing D] {i : R →+* T} {j : R →+* D}
    (t : test T) (d : test D) (φ : T →+* D) (h : φ.comp i = j) (m : ι → T) :
    map t d φ h (vec t i m) = vec d j (fun a => φ (m a))
  map_ok {T D : Type} [CommRing T] [CommRing D] {i : R →+* T} {j : R →+* D}
    (t : test T) (d : test D) (φ : T →+* D) (h : φ.comp i = j)
    {x : A.atPt (i.comp s)} {a : Y t i} :
    ok t i x a → ok d j (A.mapPt φ (over s h) x) (map t d φ h a)
  map_map {T D B : Type} [CommRing T] [CommRing D] [CommRing B]
    {i : R →+* T} {j : R →+* D} {l : R →+* B}
    (t : test T) (d : test D) (b : test B)
    (φ : T →+* D) (h : φ.comp i = j) (ψ : D →+* B) (k : ψ.comp j = l) (a : Y t i) :
    map d b ψ k (map t d φ h a) =
      map t b (ψ.comp φ) (by rw [RingHom.comp_assoc,h,k]) a

attribute [instance] Problem.grp

/-- Solution to vector extension problem. -/
structure Solution (U : A.UVBase) (P : Problem A test s ι) where
  val {T : Type} [CommRing T] (t : test T) (i : R →+* T) : U.E.atPt (i.comp s) →+ P.Y t i
  ok {T : Type} [CommRing T] (t : test T) (i : R →+* T) (z : U.E.atPt (i.comp s)) :
    P.ok t i (U.p.pt _ z) (val t i z)
  naturality {T D : Type} [CommRing T] [CommRing D] {i : R →+* T} {j : R →+* D}
    (t : test T) (d : test D) (φ : T →+* D) (h : φ.comp i = j) (z : U.E.atPt (i.comp s)) :
    val d j (U.E.mapPt φ (over s h) z) = P.map t d φ h (val t i z)
  linear {T : Type} [CommRing T] (t : test T) (i : R →+* T) (r : T)
    {v : Fin U.n → T} {m : ι → T} :
    val t i (U.i _ v) = P.vec t i m →
      val t i (U.i _ (r • v)) = P.vec t i (r • m)

@[ext (iff := false)] lemma Solution.ext {P : Problem A test s ι} {F G : U.Solution P}
    (h : ∀ {T : Type} [CommRing T] (t : test T) (i : R →+* T) (z : U.E.atPt (i.comp s)),
      F.val t i z = G.val t i z) : F = G := by
  cases F
  cases G
  congr
  funext
  ext
  apply h

namespace Problem

variable (P : Problem A test s ι) {T D : Type} [CommRing T] [CommRing D]

lemma ok_vec (t : test T) (i : R →+* T) (m : ι → T) :
    P.ok t i 0 (P.vec t i m) :=
  (P.ker ..).mpr ⟨_,rfl⟩

lemma ok_zero (t : test T) (i : R →+* T) : P.ok t i 0 0 := by
  simpa using P.ok_vec t i 0

lemma add {t : test T} {i : R →+* T} {x y : A.atPt (i.comp s)} {a b : P.Y t i}
    (ha : P.ok t i x a) (hb : P.ok t i y b) : P.ok t i (x+y) (a+b) := by
  simpa using P.sub ha (P.sub (P.ok_zero t i) hb)

def unvec (t : test T) (i : R →+* T) : P.Y t i → (ι → T) := invFun (P.vec t i)

lemma vec_unvec {t : test T} {i : R →+* T} {a : P.Y t i} (ha : P.ok t i 0 a) :
    P.vec t i (P.unvec t i a) = a :=
  invFun_eq ((P.ker ..).mp ha)

@[simp] lemma unvec_vec (t : test T) (i : R →+* T) (m : ι → T) :
    P.unvec t i (P.vec t i m) = m :=
  leftInverse_invFun (P.inj t i) m

@[simp] lemma unvec_zero (t : test T) (i : R →+* T) : P.unvec t i 0 = 0 := by
  simpa using P.unvec_vec t i 0

lemma unvec_map {i : R →+* T} {j : R →+* D}
    (t : test T) (d : test D) (φ : T →+* D) (h : φ.comp i = j) {a : P.Y t i} (ha : P.ok t i 0 a) (r : ι) :
    P.unvec d j (P.map t d φ h a) r = φ (P.unvec t i a r) := by
  rw [← P.vec_unvec ha, P.map_vec, P.unvec_vec, P.unvec_vec]

private def rep (t : test T) (i : R →+* T) (x : A.atPt (i.comp s)) : P.Y t i :=
  (P.dom t i x).choose - (P.dom t i 0).choose

@[simp] private lemma rep_zero (t : test T) (i : R →+* T) : P.rep t i 0 = 0 := sub_self _

private lemma ok_rep (t : test T) (i : R →+* T) (x : A.atPt (i.comp s)) :
    P.ok t i x (P.rep t i x) := by
  simpa [rep] using P.sub (P.dom t i x).choose_spec (P.dom t i 0).choose_spec

private def co {i : R →+* T} {j : R →+* D}
    (t : test T) (d : test D) (φ : T →+* D) (h : φ.comp i = j) (x : A.atPt (i.comp s)) : ι → D :=
  P.unvec d j (P.map t d φ h (P.rep t i x) - P.rep d j (A.mapPt φ (over s h) x))

private lemma vec_co {i : R →+* T} {j : R →+* D}
    (t : test T) (d : test D) (φ : T →+* D) (h : φ.comp i = j) (x : A.atPt (i.comp s)) :
    P.vec d j (P.co t d φ h x) =
      P.map t d φ h (P.rep t i x) - P.rep d j (A.mapPt φ (over s h) x) := by
  apply P.vec_unvec
  simpa using P.sub (P.map_ok t d φ h (P.ok_rep t i x))
    (P.ok_rep d j (A.mapPt φ (over s h) x))

private def cocy (r : ι) : Cocy A test s where
  val t d φ h x := P.co t d φ h x r
  zero := by simp [co]
  comp := by
    intro T D B _ _ _ i j l t d b φ h ψ k x
    suffices P.co t b (ψ.comp φ) (j := l) (by rw [RingHom.comp_assoc,h,k]) x =
        (fun r => ψ (P.co t d φ h x r)) + P.co d b ψ k (A.mapPt φ (over s h) x) from
      congrFun this r
    apply P.inj
    rw [map_add, ← P.map_vec d b ψ k, P.vec_co, P.vec_co, P.vec_co, map_sub, P.map_map,
      AGp.mapPt_mapPt]
    abel

variable (univ : U.IsUniversal test s)

private def vv (univ : U.IsUniversal test s) (t : test T) (i : R →+* T) (z : U.E.atPt (i.comp s)) : ι → T :=
  fun r => (univ.exists_split (P.cocy r)).some.val t i z

@[simp] private lemma vv_zero (t : test T) (i : R →+* T) :
    P.vv univ t i 0 = 0 := funext fun _ => Split.zero ..

private lemma vv_nat {i : R →+* T} {j : R →+* D}
    (t : test T) (d : test D) (φ : T →+* D) (h : φ.comp i = j) (z : U.E.atPt (i.comp s)) :
    P.vv univ d j (U.E.mapPt φ (over s h) z) =
      (fun r => φ (P.vv univ t i z r)) + P.co t d φ h (U.p.pt _ z) := by
  funext r
  exact (univ.exists_split (P.cocy r)).some.naturality t d φ h z

private lemma vv_affine (t : test T) (i : R →+* T) (z : U.E.atPt (i.comp s)) (r : T) (v : Fin U.n → T) :
    P.vv univ t i (z + U.i _ (r • v)) =
      P.vv univ t i z + r • P.vv univ t i (U.i _ v) := by
  funext a
  exact (univ.exists_split (P.cocy a)).some.affine t i z r v

private def lift (univ : U.IsUniversal test s) (t : test T) (i : R →+* T) (z : U.E.atPt (i.comp s)) : P.Y t i :=
  P.rep t i (U.p.pt _ z) + P.vec t i (P.vv univ t i z)

private lemma ok_lift (t : test T) (i : R →+* T) (z : U.E.atPt (i.comp s)) :
    P.ok t i (U.p.pt _ z) (P.lift univ t i z) := by
  simpa [lift] using P.add (P.ok_rep t i (U.p.pt _ z)) (P.ok_vec t i (P.vv univ t i z))

@[simp] private lemma lift_zero (t : test T) (i : R →+* T) :
    P.lift univ t i 0 = 0 := by simp [lift, P.vv_zero univ]

private lemma lift_translate (t : test T) (i : R →+* T) (z : U.E.atPt (i.comp s)) (v : Fin U.n → T) :
    P.lift univ t i (z + U.i _ v) =
      P.lift univ t i z + P.lift univ t i (U.i _ v) := by
  have h := P.vv_affine univ t i z 1 v
  rw [one_smul, one_smul] at h
  simp [lift,h,add_assoc]

private lemma lift_nat {i : R →+* T} {j : R →+* D}
    (t : test T) (d : test D) (φ : T →+* D) (h : φ.comp i = j) (z : U.E.atPt (i.comp s)) :
    P.lift univ d j (U.E.mapPt φ (over s h) z) = P.map t d φ h (P.lift univ t i z) := by
  unfold lift
  rw [U.p.pt_mapPt, P.vv_nat univ t d φ h, map_add, map_add,
      P.vec_co, P.map_vec]
  abel

private lemma lift_add (t : test T) (i : R →+* T) (z w : U.E.atPt (i.comp s)) :
    P.lift univ t i (z+w) = P.lift univ t i z + P.lift univ t i w := by
  let g {T : Type} [CommRing T] (t : test T) (i : R →+* T) (z w : U.E.atPt (i.comp s)) :=
    P.lift univ t i (z+w) - (P.lift univ t i z + P.lift univ t i w)
  have ok {T : Type} [CommRing T] (t : test T) (i : R →+* T) (z w : U.E.atPt (i.comp s)) :
      P.ok t i 0 (g t i z w) := by
    simpa [g] using P.sub (P.ok_lift univ t i (z+w))
      (P.add (P.ok_lift univ t i z) (P.ok_lift univ t i w))
  apply sub_eq_zero.mp
  change g t i z w = 0
  suffices P.unvec t i (g t i z w) = 0 by
    rw [← P.vec_unvec (ok ..), this, map_zero]
  funext a
  apply univ.zero₂ (fun t i z w => P.unvec t i (g t i z w) a)
  · simp [g, P.lift_zero univ]
  · intro T _ t i z w u v
    apply congrArg (fun x => P.unvec t i x a)
    dsimp [g]
    rw [add_add_add_comm z _ w _, ← map_add, P.lift_translate univ, map_add,
      P.lift_translate univ, P.lift_translate univ, P.lift_translate univ]
    abel
  · intro T D _ _ i j t d φ h z w
    rw [← P.unvec_map t d φ h (ok ..)]
    dsimp [g]
    rw [map_sub, map_add, ← map_add (U.E.mapPt ..)]
    simp only [P.lift_nat univ t d φ h]

end Problem

@[no_expose] def IsUniversal.solve (univ : U.IsUniversal test s) (P : Problem A test s ι) :
    U.Solution P where
  val t i := {
    toFun := P.lift univ t i
    map_zero' := P.lift_zero univ t i
    map_add' := P.lift_add univ t i }
  ok := P.ok_lift univ
  naturality := P.lift_nat univ
  linear := by
    intro T _ t i r v m
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Problem.lift, p_i, Problem.rep_zero, zero_add]
    intro h
    rw [← P.inj t i h]
    congr 1
    simpa [P.vv_zero univ] using P.vv_affine univ t i 0 r v

variable {P : Problem A test s ι}

namespace Solution

private lemma val_i_ok (F : U.Solution P) {T : Type} [CommRing T] (t : test T) (i : R →+* T) (v : Fin U.n → T) :
    P.ok t i 0 (F.val t i (U.i _ v)) := by
  simpa using F.ok t i (U.i _ v)

def onVec (F : U.Solution P) {T : Type} [CommRing T] (t : test T) (i : R →+* T) :
    (Fin U.n → T) →ₗ[T] (ι → T) where
  toFun v := P.unvec t i (F.val t i (U.i _ v))
  map_add' u v := by
    apply P.inj
    rw [P.vec_unvec (F.val_i_ok ..), map_add (P.vec ..),
      P.vec_unvec (F.val_i_ok ..), P.vec_unvec (F.val_i_ok ..)]
    simp
  map_smul' r v := by
    apply P.inj
    rw [P.vec_unvec (F.val_i_ok ..)]
    exact F.linear _ _ _ (P.vec_unvec (F.val_i_ok ..)).symm

lemma val_i (F : U.Solution P) {T : Type} [CommRing T] (t : test T) (i : R →+* T) (v : Fin U.n → T) :
    F.val t i (U.i _ v) = P.vec t i (F.onVec t i v) :=
  (P.vec_unvec (F.val_i_ok ..)).symm

end Solution

lemma IsUniversal.solution_unique (univ : U.IsUniversal test s)
    (F G : U.Solution P) : F = G := by
  let g {T : Type} [CommRing T] (t : test T) (i : R →+* T) (z : U.E.atPt (i.comp s)) :=
    P.unvec t i (F.val t i z - G.val t i z)
  have ok {T : Type} [CommRing T] (t : test T) (i : R →+* T) (z : U.E.atPt (i.comp s)) :
      P.ok t i 0 (F.val t i z - G.val t i z) := by
    simpa using P.sub (F.ok t i z) (G.ok t i z)
  have eval {T : Type} [CommRing T] (t : test T) (i : R →+* T) (z : U.E.atPt (i.comp s)) :
      P.vec t i (g t i z) = F.val t i z - G.val t i z := P.vec_unvec (ok ..)
  apply Solution.ext
  intro T _ t i z
  suffices g t i z = 0 by
    rw [← sub_eq_zero, ← eval, this, map_zero]
  funext a
  apply univ.zero (fun t i z => g t i z a)
  · simp [g]
  · intro T _ t i z r v
    have h : g t i (U.i _ v) = F.onVec t i v - G.onVec t i v := by
      apply P.inj
      rw [eval, map_sub, F.val_i, G.val_i]
    suffices g t i (z + U.i _ (r • v)) = g t i z + r • g t i (U.i _ v) from congrFun this a
    apply P.inj
    rw [eval, map_add (P.vec ..), eval,
      map_add (F.val ..), map_add (G.val ..), F.val_i, G.val_i,
      h, smul_sub, map_sub, map_smul (F.onVec ..), map_smul (G.onVec ..)]
    abel
  · intro T D _ _ i j t d φ h z
    unfold g
    rw [← P.unvec_map t d φ h (ok ..), map_sub, F.naturality, G.naturality]

end OAI.NumberTheory.Transcendence.AGp.UVBase
