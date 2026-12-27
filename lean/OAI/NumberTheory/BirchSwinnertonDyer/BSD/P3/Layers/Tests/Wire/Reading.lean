module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tests.Wire.Matrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tests.Protocol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tests.Glue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Quizzes.Match
public import OAI.NumberTheory.BirchSwinnertonDyer.MapIso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tests.Faithful

/-!
# Reading a net by length measurements

Apply composition tests to a net model; this gives the wired presheaf at the tests.
Hence measurements on this diagram suffice for unwiring.

Only need the measurements themselves, not knowledge of the wiring functor.
For interval detection, finite measurements suffice (finite category and ring).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Layers.Tests
open BSDSpec.Laurent.Layers.Unwire
open _root_.HomologicalComplex HomologicalComplex Function

universe u v
variable {J : Type u} [Category.{0} J] {R : Type} [CommRing R]

namespace Wire

variable {D E : Type*} [Category* D] [Abelian D] [Category* E] [Abelian E]

open Quizzes

/-! A diagram of tests, with a possible second axis (such as precisions). -/

variable (J R)

abbrev Sites (K : Type) := Test J R × K

abbrev Dots (K : Type) [SmallCategory K] (v w : Sites J R K) :=
  (w.1.obj ⟶ v.1.obj) × (v.2 ⟶ w.2)

abbrev Checks (K : Type) [SmallCategory K] := Quiz (Dots J R K)

variable {J R}
  {K : Type} [SmallCategory K] {L : Type u} [Category.{0} L]
  (b : K ⥤ J ⥤ L) {X Y : Net L R D}
  {v w : Sites J R K} {i j : K}

def line (X : Net L R D) (i : K) : Net J R D :=
  ⟨b.obj i ⋙ X.diag, (pushEnd ((Functor.whiskeringLeft _ _ _).obj (b.obj i)) _).comp X.act⟩

def turn (X : Net L R D) (e : i ⟶ j) : Arrow (line b X i) (line b X j) where
  map := Functor.whiskerRight (b.map e) X.diag
  comm r := by
    apply NatTrans.ext; funext a
    exact ((X.act r).naturality ((b.map e).app a)).symm

def lineArrow (f : Arrow X Y) (i : K) : Arrow (line b X i) (line b Y i) where
  map := Functor.whiskerLeft (b.obj i) f.map
  comm r := by
    apply NatTrans.ext; funext a
    exact NatTrans.congr_app (f.comm r) _

abbrev testComplex (X : Net L R D) (v : Sites J R K) :=
  bundle v.1 (line b X v.2)

def between (X : Net L R D) (p : Dots J R K v w) :
    testComplex b X v ⟶ testComplex b X w :=
  before p.1 _ ≫ after w.1 (turn b X p.2)

/-- The presheaf diagram, including transitions along the K-axis. -/
def traceOf (X : Net L R D) : Graph (Dots J R K) D where
  obj v := (testComplex b X v).homology 0
  arr p := homologyMap (between b X p) 0

lemma between_after (f : Arrow X Y) (p : Dots J R K v w) :
    between b X p ≫ after w.1 (lineArrow b f w.2) =
      after v.1 (lineArrow b f v.2) ≫ between b Y p := by
  have h : (turn b X p.2).map ≫ (lineArrow b f w.2).map =
      (lineArrow b f v.2).map ≫ (turn b Y p.2).map := by
    apply NatTrans.ext; funext a
    exact f.map.naturality ((b.map p.2).app a)
  rw [between, between, Category.assoc, after_square _ _ _ _ _ h, commute_assoc]


def afterIso (f : Arrow X Y) (h : QE f.map) : (traceOf b X).Iso (traceOf b Y) where
  app v :=
    have := quasi v.1 (lineArrow b f v.2) (fun _ => h _)
    isoOfQuasiIsoAt (after v.1 (lineArrow b f v.2)) 0
  comm {v w} p := by
    change homologyMap (between b X p) _ ≫ homologyMap (after _ (lineArrow b f w.2)) _ =
      homologyMap (after _ (lineArrow b f v.2)) _ ≫ homologyMap (between b Y p) _
    rw [← homologyMap_comp, ← homologyMap_comp, between_after]

lemma by_xi (h : Xi X Y) : Nonempty ((traceOf b X).Iso (traceOf b Y)) := by
  induction h with
  | rel _ _ h => obtain ⟨f,e,c⟩ := h; exact ⟨afterIso b ⟨f,c⟩ e⟩
  | refl => exact ⟨.refl _⟩
  | symm _ _ _ ih => exact ih.map .symm
  | trans _ _ _ _ _ h k => exact ⟨h.some.trans k.some⟩

section

variable (W : D ⥤ E) [W.Additive] (X : Net L R D)

def send (v : Sites J R K) :
    (extend W).obj (testComplex b X v) ≅ testComplex b (push W X) v :=
  linkIso W v.1 (line b X v.2)

lemma send_between (p : Dots J R K v w) :
    (extend W).map (between b X p) ≫ (send b W X w).hom =
      (send b W X v).hom ≫ between b (push W X) p := by
  rw [between, between, Functor.map_comp, Category.assoc]
  exact (congrArg ((extend W).map (before p.1 (line b X v.2)) ≫ ·)
    (link_after W w.1 (turn b X p.2) (turn b (push W X) p.2) (fun _ _ => rfl))).trans
    (link_comm_assoc ..)

def across [W.PreservesHomology] :
    ((traceOf b X).push W).Iso (traceOf b (push W X)) where
  app v := ((testComplex b X v).mapHomologyIso W 0).symm ≪≫
    homologyMapIso (send b W X v) 0
  comm {v w} p := by
    change W.map (homologyMap (between b X p) 0) ≫
        ((testComplex b X w).mapHomologyIso W 0).inv ≫ homologyMap (send b W X w).hom 0 =
      (((testComplex b X v).mapHomologyIso W 0).inv ≫ homologyMap (send b W X v).hom 0) ≫
        homologyMap (between b (push W X) p) 0
    rw [mapHomologyIso_inv_naturality_assoc,
      ← homologyMap_comp, send_between, homologyMap_comp, ← Category.assoc]

end

/-! Ordinary reading. -/

variable {P Q : Chain J R} {A B : Test J R}

abbrev rawNet (P : Chain J R) := record (𝟭 _) P
abbrev small (A : Test J R) (P : Chain J R) := bundle A (rawNet P)

def rawArrow (f : P ⟶ Q) : Arrow (rawNet P) (rawNet Q) where
  map := Functor.whiskerRight f (extend (unscalar R))
  comm r := by
    ext a i x
    change (P.obj a).X i at x
    exact map_smul ((f.app a).f i).hom r x

def decode (A : Test J R) (P : Chain J R) (n : ℤ) :
    (small A P).homology n ≃+ (maps A.obj P).homology n :=
  ((directView P).cross A).coho n

lemma decode_pre (P : Chain J R) (u : B.obj ⟶ A.obj) (x : (small A P).homology 0) :
    decode B P 0 (homologyMap (before u (rawNet P)) 0 x) = pre u (decode A P 0 x) :=
  ((directView P).cross A).natural 0 ((directView P).cross B)
    ((extend (𝟭 _)).map (before u (rawNet P))) (mapsPre u P)
    (View.see_pre (directView P) (n:=0) u) x

abbrev smap (A : Test J R) (f : P ⟶ Q) : small A P ⟶ small A Q :=
  after A (rawArrow f)


lemma decode_post (f : P ⟶ Q) (x : (small A P).homology 0) :
    decode A Q 0 (homologyMap (smap A f) 0 x) = post f (decode A P 0 x) :=
  ((directView P).cross A).natural 0 ((directView Q).cross A)
    ((extend (𝟭 _)).map (smap A f)) (mapsPost A.obj f)
    (View.see_post_of (directView P) (directView Q) (rawArrow f) f (fun _ _ _ => rfl) (n:=0)) x

abbrev row (U : Chain L R) : K ⥤ Chain J R :=
  b ⋙ (Functor.whiskeringRight _ _ _).obj U

/-- Small-group version of the presheaf diagram. -/
def base (U : Chain L R) := traceOf b (rawNet U)

def read (U : Chain L R) (v : Sites J R K) :
    (base b U).obj v ≃+ H v.1.obj ((row b U).obj v.2) :=
  decode v.1 ((row b U).obj v.2) 0

lemma read_natural (U : Chain L R) (p : Dots J R K v w) (x : (base b U).obj v) :
    read b U w ((base b U).arr p x) =
    post ((row b U).map p.2) (pre p.1 (read b U v x)) := by
  let V := row b U
  change (small v.1 (V.obj v.2)).homology 0 at x
  change decode w.1 (V.obj w.2) 0
    (homologyMap
      (before (A := v.1) (B := w.1) p.1 (rawNet (V.obj v.2)) ≫ smap w.1 (V.map p.2)) 0 x)
    = post _ (pre _ (decode v.1 (V.obj v.2) 0 x))
  rw [homologyMap_comp, ModuleCat.comp_apply, decode_post, decode_pre]

lemma base_fin {U : Chain L R} (fin : FinCoh U) : FinGroups (base b U) := by
  intro v
  have : Finite (H v.1.obj ((row b U).obj v.2)) :=
    v.1.cells.finite_maps (fun _ i => fin _ i) 0
  exact Finite.of_injective _ (read b U v).injective

/-! Recovery criterion. -/

abbrev Tracer (J : Type u) [Category.{0} J] (R : Type) [CommRing R]
    (K : Type) [SmallCategory K] :=
  Graph (Dots J R K) (Quizzes.Mod ℤ)


/-- Identification of the test presheaf on P with the limit, along K, of T.

Expressed by the projections to each site. Only uses underlying sets;
the arrows in the criterion already include precomposition by all test maps.
-/
structure Projection (P : Chain J R) (T : Tracer J R K) where
  pt (v : Sites J R K) : H v.1.obj P → T.obj v
  compat {v w : Sites J R K} (p : Dots J R K v w) (x : H v.1.obj P) :
    T.arr p (pt v x) = pt w (pre p.1 x)
  unique (A : Test J R) (x y : H A.obj P) :
    (∀ i, pt (A,i) x = pt (A,i) y) → x = y
  onto (A : Test J R) (x : ∀ i, T.obj (A,i)) :
    (∀ (i j : K) (e : i ⟶ j),
      T.arr (show Dots J R K (A,i) (A,j) from (𝟙 _,e)) (x i) = x j) →
    ∃ h : H A.obj P, ∀ i, pt (A,i) h = x i

def Passes (report : Checks J R K → ℕ) (T : Tracer J R K) : Prop :=
  FinGroups T ∧ ∀ q, q.count T = report q

/-- The measurements admit a graph of test groups;
its limit along the extra axis gives the test presheaf of P. -/
def FitsReport (r : Regime R) (report : Checks J R K → ℕ) (P : Chain J R) : Prop :=
  Modest r P ∧ ∃ T, Passes report T ∧ Nonempty (Projection P T)


lemma pre_id (x : H A.obj P) : pre (𝟙 A.obj) x = x := by
  obtain ⟨f,rfl⟩ := exists_cl x
  rw [pre_cl, Category.id_comp]

private lemma transfer {S T : Tracer J R K} (p : Projection P S) (q : Projection Q T)
    (e : ∀ v, S.obj v ≃+ T.obj v)
    (he : ∀ {v w} (z : Dots J R K v w) x, e w (S.arr z x) = T.arr z (e v x)) :
    ∃ f : Op P Q, ∀ v x, q.pt v (f.app v.1 x) = e v (p.pt v x) := by
  choose g hg using fun (A : Test J R) (x : H A.obj P) =>
    q.onto A (fun i => e (A,i) (p.pt (A,i) x)) (by
      intro i j h
      rw [← he, p.compat]
      exact congrArg (e (A,j) <| p.pt (A,j) ·) (pre_id (A := A) x))
  refine ⟨⟨g, ?_⟩, fun v x => hg v.1 x v.2⟩
  intro A B u t
  refine q.unique A _ _ fun i => ?_
  let z : Dots J R K (B,i) (A,i) := (u,𝟙 _)
  exact (q.compat z _).symm.trans (by rw [hg, hg, ← he, p.compat])


variable {report : Checks J R K → ℕ} {r : Regime R}

/-- First recover the finite test diagram by quizzes.
Thus also the test presheaf of any fitting candidate.
Then composition detection. -/
theorem FitsReport.recover (past : ∀ j : J, Finite {k : J // Nonempty (k ⟶ j)})
    (hp : FitsReport r report P) (hq : FitsReport r report Q) :
    ∃ (M : Chain J R) (f : M ⟶ P) (g : M ⟶ Q), QE f ∧ QE g := by
  obtain ⟨fp,S,hs,⟨p⟩⟩ := hp
  obtain ⟨fq,T,ht,⟨q⟩⟩ := hq
  have m : Match S T := fun i => (hs.2 i).trans (ht.2 i).symm
  obtain ⟨e,he⟩ := m.align hs.1 ht.1
  obtain ⟨f,hf⟩ := transfer p q e he
  obtain ⟨g,hg⟩ := transfer q p (fun v => (e v).symm) (fun {v w} z x =>
    (e w).injective (by rw [AddEquiv.apply_symm_apply, he, AddEquiv.apply_symm_apply]))
  refine roof past fp fq f fun A => Equiv.bijective ⟨f.app A, g.app A, ?_, ?_⟩
  · intro x; refine p.unique A _ _ fun i => ?_
    rw [hg, hf, AddEquiv.symm_apply_apply]
  · intro x; refine q.unique A _ _ fun i => ?_
    rw [hf, hg, AddEquiv.apply_symm_apply]


private lemma along (f : Op P Q) (h : f.IsBij) (hp : Modest r P)
    (hq : FitsReport r report Q) : FitsReport r report P := by
  obtain ⟨_,T,ht,⟨q⟩⟩ := hq
  refine ⟨hp, T, ht, ⟨⟨fun v x => q.pt v (f.app v.1 x), ?_, ?_, ?_⟩⟩⟩
  · intro v w z x
    rw [q.compat, f.nat w.1 v.1]
  · intro A x y e
    exact (h A).1 (q.unique A _ _ e)
  · intro A x hx
    obtain ⟨y,hy⟩ := q.onto A x hx
    obtain ⟨z,rfl⟩ := (h A).2 y
    exact ⟨z,hy⟩

lemma fitsReport_iff (f : P ⟶ Q) (h : QE f) :
    FitsReport r report P ↔ FitsReport r report Q := by
  constructor
  · intro hp
    obtain ⟨g,hg,_⟩ := (bij_operation f h).inverse
    exact along g hg (fun a i => (hp.1 a i).quotient
      (homologyMap (f.app a) i).hom ((quasi_iff _).mp (h a) i).2) hp
  · intro hq
    exact along _ (bij_operation f h) (modest_source hq.1 h) hq

/-- Measurements from a model on the wire. No usage of a wiring functor. -/
def scan (size : D → ℕ) (X : Net L R D) (q : Checks J R K) :=
  size (q.solution (traceOf b X))

variable (W : ModuleCat.{0} ℤ ⥤ D) [W.Additive]
  [PreservesFiniteLimits W] [PreservesFiniteColimits W]


lemma on_wire {U : Chain L R} (hx : Xi (record W U) X) :
    Nonempty (((base b U).push W).Iso (traceOf b X)) := by
  have c : ((base b U).push W).Iso (traceOf b (record W U)) :=
    across b W (rawNet U)
  exact (by_xi b hx).map c.trans

theorem scan_passes {U : Chain L R} {size : D → ℕ}
    (h : Meter W size) (fin : FinCoh U) (hx : Xi (record W U) X) :
    Passes (scan b size X) (base b U) :=
  ⟨base_fin b fin, read_count h _ (base_fin b fin) (on_wire b W hx).some⟩

/-! Finite version. No extra axis. -/

abbrev One := Discrete Unit

def single : One ⥤ J ⥤ J := (CategoryTheory.Functor.const _).obj (𝟭 _)

abbrev site (A : Test J R) : Sites J R One := (A, ⟨()⟩)

def Pass (report : Checks J R One → ℕ) (P : Chain J R) : Prop :=
  FinCoh P ∧ Passes report (base single P)


lemma single_read (u : B.obj ⟶ A.obj) (x : (base single P).obj (site A)) :
    read single P (site B)
      ((base single P).arr (show Dots J R One (site A) (site B) from (u,𝟙 _)) x) =
      pre u (read single P (site A) x) := by
  rw [read_natural]
  change post ((row single P).map (𝟙 (site A).2)) _ = _
  rw [CategoryTheory.Functor.map_id]
  exact op_id B _

lemma Pass.fits {report : Checks J R One → ℕ} (hp : Pass report P) :
    FitsReport .finite report P := by
  refine ⟨hp.1, _, hp.2, ⟨⟨fun v => (read single P v).symm, ?_, ?_, ?_⟩⟩⟩
  · rintro ⟨A, ⟨⟨⟩⟩⟩ ⟨B, ⟨⟨⟩⟩⟩ ⟨u,e⟩ x
    have : e = 𝟙 _ := Subsingleton.elim ..
    subst e
    apply (read single P (site B)).injective
    rw [single_read (A := A) (B := B), AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  · intro A x y h
    exact (read single P (site A)).symm.injective (h _)
  · intro A x _
    exact ⟨read single P (site A) (x _), by rintro ⟨⟨⟩⟩; exact AddEquiv.symm_apply_apply ..⟩


variable {X : Net J R D}

/-- Two such candidates are quasi-isomorphic. -/
theorem recover (past : ∀ j : J, Finite {k : J // Nonempty (k ⟶ j)})
    {report : Checks J R One → ℕ} (hp : Pass report P) (hq : Pass report Q) :
    ∃ (M : Chain J R) (f : M ⟶ P) (g : M ⟶ Q), QE f ∧ QE g :=
  FitsReport.recover past hp.fits hq.fits

/-- The original passes using measurements from any model. -/
theorem passes {size : D → ℕ} (h : Meter W size) (fin : FinCoh P)
    (hx : Xi (record W P) X) : Pass (scan single size X) P :=
  ⟨fin, scan_passes single W h fin hx⟩

/-- The standalone user's unwiring theorem. -/
theorem unwire (counts : Detects W)
    (past : ∀ j : J, Finite {k : J // Nonempty (k ⟶ j)})
    (fp : FinCoh P) (fq : FinCoh Q) (h : Xi (record W P) (record W Q)) :
    ∃ (M : Chain J R) (f : M ⟶ P) (g : M ⟶ Q), QE f ∧ QE g := by
  obtain ⟨size,hs⟩ := exists_meter W counts
  exact recover past (passes W hs fp h) (passes W hs fq (.refl _))

/-! Interval detection. -/

variable (q : Query J R)

def checkQuery : Checks J R One where
  I := PUnit
  J := ULift.{u+1} q.ι
  finI := inferInstance
  finJ := inferInstance
  x _ := site q.test
  eqn t := ⟨site (q.src t.down), .arr (i := site q.test) (q.arrow t.down, 𝟙 _) (.var ⟨⟩)⟩

lemma check_eq (P : Chain J R) :
    (checkQuery q).count (base single P) = answer P q := by
  let e : (∀ i, (base single P).obj ((checkQuery q).x i)) ≃ H q.test.obj P :=
    ⟨fun x => read single P (site q.test) (x ⟨⟩),fun y _ => (read single P (site q.test)).symm y,
      fun x => funext fun _ => AddEquiv.symm_apply_apply .., AddEquiv.apply_symm_apply _⟩
  refine Nat.card_congr (Equiv.subtypeEquiv e (fun x => ?_))
  let y : (base single P).obj (site q.test) := x ⟨⟩
  change (∀ t : ULift.{u+1} q.ι,
    (base single P).arr (show Dots J R One (site q.test) (site (q.src t.down))
      from (q.arrow t.down, 𝟙 _)) y = 0) ↔ _
  refine Equiv.ulift.forall_congr (fun t => ?_)
  rw [← (read single P (site (q.src t.down))).injective.eq_iff, map_zero, single_read]
  rfl

lemma Pass.answer {r : Checks J R One → ℕ} (hp : Pass r P) :
    r (checkQuery q) = answer P q :=
  (hp.2.2 _).symm.trans (check_eq ..)

/-- Finite detection from wire measurements: combining the pieces. -/
theorem detects [Finite J] [∀ a b : J, Finite (a ⟶ b)] [Finite R]
    {size : D → ℕ} (h : Meter W size) (fin : FinCoh P)
    (hx : Xi (record W P) X)
    (L : Window) (n : L.Orders J) (m : L.Choices R n) (data : L.Questions R n → ℕ)
    (h₁ : ∀ s, n s = scan single size X (checkQuery (L.openQuery R s)))
    (h₂ : ∀ t, data t = scan single size X (checkQuery (L.request R n m t))) :
    L.Detects R n data P := by
  have hp := passes W h fin hx
  exact L.detects R n data m fin (fun s => (h₁ s).trans (hp.answer _))
    (fun t => (h₂ t).trans (hp.answer _))

end Wire
end BSD.P3.Layers.Tests

end OAI.NumberTheory.BirchSwinnertonDyer
