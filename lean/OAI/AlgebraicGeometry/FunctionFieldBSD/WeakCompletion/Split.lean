module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Relation
import Mathlib.Tactic.Abel

/-!
# Existence of weak splittings from probe H¹ surjectivity

Given a test-category cocycle, trivialize it on the probe (by evaluating
it on the representing tester). Modify the trivialization so its discrepancy
on probe pairs is algebraic; this uses exactly H¹ surjectivity. Choosing
lifts to the probe, the original cocycle is now cohomologous to the restriction
of an algebraic cocycle. Hence it splits over the universal extension.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Probe

open CategoryTheory _root_.AlgebraicGeometry AGp.UVBase

variable {K R T S : Type} [CommRing K] [CommRing R] [CommRing T] [CommRing S]
    {A : AGp (Sp K)}

variable {p : ℕ} {s : K →+* R}

structure Triv (P : Probe A) (c : Cocy A (WTest p) s) where
  val {T : Type} [CommRing T] (t : WTest p T) (i : R →+* T) (x : P.B →+* T)
    (hx : x.comp P.base = i.comp s) : T
  nat {T S : Type} [CommRing T] [CommRing S] {i : R →+* T} {j : R →+* S}
    (t : WTest p T) (d : WTest p S) (φ : T →+* S) (h : φ.comp i = j)
    (x : P.B →+* T) (hx : x.comp P.base = i.comp s)
    (hy : (φ.comp x).comp P.base = j.comp s) :
    val d j (φ.comp x) hy = φ (val t i x hx) + c.val t d φ h (P.atPt x hx)

lemma pt_ext {s : K →+* T} {x y : A.atPt s} (e : x.val.hom = y.val.hom) : x = y :=
  AGp.pt.ext (Scheme.pt.ext e)

private lemma cocy_congr (c : Cocy A (WTest p) s)
    {t : WTest p T} {d : WTest p S} {i : R →+* T} {j : R →+* S}
    {φ ψ : T →+* S} {h : φ.comp i = j} {k : ψ.comp i = j} {z : A.atPt (i.comp s)}
    (e : φ = ψ) : c.val t d φ h z = c.val t d ψ k z := by subst ψ; rfl

lemma exists_triv (P : Probe A) (hR : WTest p R) (c : Cocy A (WTest p) s) :
    Nonempty (Triv P c) := by
  obtain ⟨F⟩ : Nonempty (Tester p s P.base) := inferInstance
  have tf := F.test P.flat hR
  let z := P.atPt _ F.over
  refine ⟨⟨fun t i x hx => c.val tf t (F.eval t.wc i x hx) (F.eval_i ..) z,?_⟩⟩
  intro T S _ _ i j t d φ h x hx hy
  subst j
  have e := c.comp tf t d _ (F.eval_i t.wc i x hx) φ rfl z
  refine ((cocy_congr c (F.eval_nat _ _ _ _ _ _).symm).trans e).trans ?_
  congr 2
  apply pt_ext
  exact (P.proj_comp _ _).symm.trans (congrArg _ (F.eval_x ..))

variable {P : Probe A}

lemma algebraize (hR : WTest p R) (c : Cocy A (WTest p) s)
    (H : P.H1Surj (WTest p) s) :
    ∃ (g : Triv P c) (a : Transition P allTest s),
      a.Cocycle ∧ ∀ {T : Type} [CommRing T] (t : WTest p T)
        (i : R →+* T) (x y : P.B →+* T) (h : Match P s i x y),
        a.val trivial i x y h = g.val t i y h.right - g.val t i x h.left := by
  obtain ⟨g⟩ := exists_triv P hR c
  let δ : Transition P (WTest p) s :=
    { val t i x y h := g.val t i y h.right - g.val t i x h.left
      natural t d φ i x y h := by
        have e : P.atPt x h.left = P.atPt y h.right := pt_ext h.proj
        rw [map_sub, g.nat t d φ rfl y h.right,g.nat t d φ rfl x h.left,e]
        abel }
  obtain ⟨a,b,ha,hab⟩ := H δ (by intro T _ t i x y z h k; dsimp only [δ]; abel)
  refine ⟨⟨fun t i x hx => g.val t i x hx - b.val t i x hx,?_⟩, a,ha,?_⟩
  · intro T S _ _ i j t d φ h x hx hy
    subst j
    rw [g.nat t d φ rfl x hx,map_sub,b.natural _ d]
    abel
  · intro T _ t i x y h
    dsimp only
    rw [eq_sub_iff_add_eq.mpr (hab t i x y h).symm]
    dsimp only [δ]
    abel

def pick (P : Probe A) {r : K →+* T} (z : A.atPt r) : P.B →+* T :=
  (P.proj_surjective z.val.hom).choose

lemma proj_pick {r : K →+* T} (z : A.atPt r) : P.proj (P.pick z) = z.val.hom :=
  (P.proj_surjective _).choose_spec

lemma pick_base {r : K →+* T} (z : A.atPt r) : (P.pick z).comp P.base = r :=
  P.base_of_proj (proj_pick z)

section

variable (a : Transition P allTest s)
    {i : R →+* T} {j : R →+* S}

lemma pick_match (φ : T →+* S) (h : φ.comp i = j) (z : A.atPt (i.comp s)) :
    Match P s j (φ.comp (P.pick z)) (P.pick (A.mapPt φ (over s h) z)) := by
  subst j
  exact ⟨over_comp (pick_base z) _,by rw [proj_comp,proj_pick,proj_pick]; rfl⟩

def raw (φ : T →+* S) (h : φ.comp i = j) (z : A.atPt (i.comp s)) : S :=
  a.val trivial j _ _ (pick_match φ h z)

lemma raw_comp (ha : a.Cocycle)
    {D : Type} [CommRing D] {l : R →+* D}
    (φ : T →+* S) (h : φ.comp i = j) (ψ : S →+* D) (k : ψ.comp j = l)
    (m : (ψ.comp φ).comp i = l) (z : A.atPt (i.comp s)) :
    raw a (ψ.comp φ) m z =
      ψ (raw a φ h z) + raw a ψ k (A.mapPt φ (over s h) z) := by
  subst l
  unfold raw
  rw [a.natural _ trivial,
    ← ha trivial _ _ _ _ ((pick_match φ h z).map ψ) (pick_match ψ rfl _)]
  congr 1
  rw [AGp.mapPt_mapPt]

def pickCocy (ha : a.Cocycle) : Cocy A allTest s where
  val _ _ φ h z := raw a φ h z - raw a φ h 0
  zero _ _ _ _ := sub_self _
  comp _ _ _ φ h ψ k z := by
    rw [raw_comp a ha φ h ψ k, raw_comp a ha φ h ψ k,map_zero,map_sub]
    abel

end

lemma split (U : A.UVE) (hR : WTest p R) (c : Cocy A (WTest p) s)
    (H : P.H1Surj (WTest p) s) : Nonempty (U.toUVBase.Split c) := by
  obtain ⟨g,a,ha,e⟩ := algebraize hR c H
  obtain ⟨f⟩ := (U.universal s).exists_split (pickCocy a ha)
  let b {T : Type} [CommRing T] (t : WTest p T) (i : R →+* T) (z : A.atPt (i.comp s)) :=
    g.val t i (P.pick z) (pick_base _)
  refine ⟨⟨fun t i z => b t i (U.p.pt _ z) - b t i 0 - f.val trivial i z,?_,?_,?_⟩⟩
  · intro T _ t i
    rw [map_zero,sub_self,f.zero,sub_zero]
  · intro T _ t i z r v
    rw [map_add,p_i,p_i,add_zero,sub_self,f.affine,zero_sub,mul_neg]
    abel
  intro T S _ _ i j t d φ h z
  have cob (y : A.atPt (i.comp s)) :
      raw a φ h y = b d j (A.mapPt φ (over s h) y) -
        (φ (b t i y) + c.val t d φ h y) := by
    unfold raw
    rw [e d, g.nat t d φ h _ (pick_base _),
      show P.atPt (P.pick y) (pick_base _) = y from pt_ext (proj_pick _)]
  rw [AGp.Hom.pt_mapPt,f.naturality trivial trivial φ h]
  dsimp only [pickCocy]
  rw [cob,cob,map_zero,c.zero,map_sub,map_sub]
  abel

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Probe
