module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure.Criterion
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Spread.MapDescent

/-!
# Forks via spreading
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure

open OAI.NumberTheory.Transcendence PurePeriod OAI.NumberTheory.Transcendence.Curves.Paths CategoryTheory _root_.AlgebraicGeometry AG Route Filter

variable {s : PureDomain} {k l : Fieldlet}
variable (V : PeriodQuotient s) [QForm V.X]

/-- The arithmetic realization of a venue. -/
abbrev Hull (V : PeriodQuotient s) [QForm V.X] (k : Fieldlet) := Model (qmodel V.X) k

abbrev vessel (M : Hull V k) : GeometricSystem V where
  Y := M.V.X
  base := M.base
  spot := M.spot
  exact_spot := by
    have := V.smooth
    have := V.surj.pathConnectedSpace V.cover.continuous
    exact M.exact_spot

abbrev loopMarking (M : Hull V k) := (vessel V M).loopMarking

def shrink (M : Hull V k) (h : k ≤ l) : LoopMarking.Map (loopMarking V (M.raise h)) (loopMarking V M) :=
  ⟨M.cas h,.id _,fun _ => M.cas_spot ..⟩

lemma factors_color (M : Hull V k) (a : (loopMarking V M).A) :
    ∃ r : ComplexEtalePath k.pin k.pin, color k.base r = (loopMarking V M).χ a :=
  ⟨mapEtalePath _ (M.spot_over _) (M.spot_over _) a,color_send ..⟩

structure Knot (t : s.H) extends Hecke V t.val where
  [q : QForm U.X]
  cm (x) : x ∈ s.cm → QPt (U.p x)
  ql : QMorph fst.map
  qr : QMorph snd.map
  sat (g) : g ∈ U.Γ ↔ g ∈ V.Γ ∧ t.val * g * t.val⁻¹ ∈ V.Γ
  finite : (U.Γ.subgroupOf V.Γ).FiniteIndex

attribute [instance] Knot.q

namespace Knot
variable {V} {t : s.H} (T : Knot V t)

lemma sub : T.U.Γ ≤ V.Γ := fun _ h => ((T.sat _).mp h).1

abbrev F (N : Hull T.U l) (M : Hull V k) :=
  Fork (vessel T.U N) (vessel V M) t

def make (N : Hull T.U l) (M : Hull V k) (f g : N.V.X ⟶ M.V.X)
    (hf : ∀ x, f.pt (N.spot x) = M.spot (T.fst.map x))
    (hg : ∀ x, g.pt (N.spot x) = M.spot (T.snd.map x)) :
    T.F N M where
  l := ⟨f,.id _, fun x => (hf (T.U.p x)).trans (by rw [T.fst.eqn,one_smul];rfl)⟩
  r := ⟨g, ⟨fun x => t.val • x, continuous_iff_continuousAt.mpr fun _ => (s.hol ..).continuousAt⟩,
    fun x => (hg (T.U.p x)).trans (by rw [T.snd.eqn];rfl)⟩
  l_act _ := rfl
  r_act _ := rfl
  sub := T.sub
  finite := T.finite
  conj g := T.snd.conj g.val g.property

lemma fork (M : Hull V k) :
    ∃ (b : Fieldlet) (N : Hull T.U b), Nonempty (T.F N M) := by
  obtain ⟨j,⟨N⟩⟩ := (eventually_model (qmodel T.U.X)).exists
  obtain ⟨b,⟨hl,hr⟩,h⟩ := (((N.drop M T.ql).and (N.drop M T.qr)).and
    (eventually_ge_atTop j)).exists
  obtain ⟨f,hf⟩ := hl h
  obtain ⟨g,hg⟩ := hr h
  exact ⟨_,_,⟨T.make _ _ _ _ hf hg⟩⟩

open PeriodBounds.MarkedSystems

lemma matching (M : Hull V k) (N : Hull T.U k) (f : T.F N M)
    {x : s.D} (hx : t.val • x = x)
    (q : Sp k.E ⟶ N.V.X) (hq : q.pt k.pin = (loopMarking T.U N).mark x) :
    f.Matching := by
  intro a
  obtain ⟨r,hr⟩ := factors_color V M a
  refine ⟨(loopMarking T.U N).read x x (mapEtalePath q hq hq r),
    ((LoopMarking.χ_read ..).trans (color_send ..)).trans hr, ?_⟩
  have lx := f.l_act x
  have rx := (f.r_act x).trans hx
  have le := f.l.comm x
  have re := f.r.comm x
  rw [lx] at le
  rw [rx] at re
  have e : (q ≫ f.l.spec).pt k.pin = (loopMarking V M).mark x := by
    rw [Scheme.pt.pt_comp, hq]; exact le
  have eq : q ≫ f.l.spec = q ≫ f.r.spec :=
    Fieldlet.ext_pin (e.trans (by rw [Scheme.pt.pt_comp,hq]; exact re.symm))
  rw [f.l.read_eq _ lx lx le le, f.r.read_eq _ rx rx re re,
    mapEtalePath_comp_of_eq _ _ _ eq _ _ _ _ _ e e, mapEtalePath_comp_of_eq _ _ _ rfl _ _ _ _ _ e e]

lemma forks (M : Hull V k) (ell : t ∈ elliptic s) :
    ∀ᶠ b : Fieldlet in atTop, ∀ h : k ≤ b,
      ∃ (N : Hull T.U b) (f : T.F N (M.raise h)), f.Matching := by
  obtain ⟨x,cm,hx⟩ := ell
  obtain ⟨j,⟨N⟩⟩ := (eventually_model (qmodel T.U.X)).exists
  filter_upwards [N.pass M T.ql,N.pass M T.qr,N.sec (T.cm _ cm),eventually_ge_atTop j]
    with b hl hr sec i h
  obtain ⟨l,hl⟩ := hl i h
  obtain ⟨r,hr⟩ := hr i h
  obtain ⟨q,hq⟩ := sec i
  exact ⟨_, T.make _ _ _ _ hl hr, T.matching _ _ _ hx q hq⟩

end Knot

def HeckeSpread : Prop := ∀ t, Nonempty (Knot V t)

lemma forks (M : Hull V k) (h : HeckeSpread V)
    (S : Set s.H) (sub : S ⊆ elliptic s) (fin : S.Finite) :
    ∀ᶠ b : Fieldlet in atTop, ∀ hb : k ≤ b, Forks V S (vessel V (M.raise hb)) := by
  let T (t) := Classical.choice (h t)
  have each (t) (ht : t ∈ S) := (T t).forks M (sub ht)
  filter_upwards [(eventually_all_finite fin).mpr each] with b hb i t ht
  obtain ⟨_,f,hf⟩ := hb t ht i
  exact ⟨_,_,f,hf⟩

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure
